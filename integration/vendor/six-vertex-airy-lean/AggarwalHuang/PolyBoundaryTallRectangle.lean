import AggarwalHuang.ImprovedMediumPosition
import AggarwalHuang.MediumScaleGibbs
import AggarwalHuang.RecenteringOnScaleEstimates
import AggarwalHuang.SpatialRegularityReduction
import AggarwalHuang.TallRectangleExactAspect

/-!
# Constant-`B` polynomial-aspect BTR on `spatialProfileTopControl` (Lemma 15.3 & Proposition 15.1)

Combines Proposition 7.7 (`improvedMediumPosition_probability`) with unconditional
Theorem 3.8 (`HasOnScaleEstimates`) at a fixed finite ladder of scales `n_r` (`0 ≤ r ≤ 4 D + 1`)
and a single outer scale `M_big = k^(80 D^2)` — all contained inside
`spatialProfileTopControl k (polyTopQ : ℝ)⁻¹ c_top C_top` — to prove that
`boundaryTallRectangleEvent N k A B_btr L ∩ onScaleGapEvent N (onScaleInterval k A) R_gap`
holds with **constant** `(B_btr, R_gap)` at polynomial aspect `L = tallExactAspect (k^(2^999)) = k^(2^5000)`
and exact natural rank `N = (tallExactAspectRoot (k^(2^999)))^3 * k = L^(3/2) * k`.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 1500000

/-! ### Part 1: Symbolic polynomial-aspect parameters (`D = 2^5000`, `Q = 128 * D^2`) -/

/-- The paper's polynomial aspect exponent `D = 2^5000`. -/
irreducible_def polyAspectExp : ℕ := 2 ^ 5000

/-- The resolution integer `Q = 128 * D^2` for `spatialProfileTopControl`. -/
irreducible_def polyTopQ : ℕ := 128 * polyAspectExp ^ 2

/-- The exact-aspect base parameter `q(k) = k^(2^999)` so that
`tallExactAspect (q k) = k^(2^5000)` and `(tallExactAspectRoot (q k))^3 * k = L^(3/2) * k`. -/
def polyAspectBase (k : ℕ) : ℕ := k ^ (2 ^ 999)

/-- Ladder scale `n_r(k) = ⌈k^(1 + 3 r / 8)⌉₊` for `r = 0 .. 4 D + 1`. -/
def polyLadderScale (k r : ℕ) : ℕ := ⌈(k : ℝ) ^ (1 + 3 * (r : ℝ) / 8)⌉₊

theorem polyAspectExp_eq_two_mul : polyAspectExp = 2 * 2 ^ 4999 := by
  rw [polyAspectExp_def, pow_succ']

theorem polyAspectExp_ge_eight : 8 ≤ polyAspectExp := by
  rw [polyAspectExp_def]
  exact (show 8 = 2 ^ 3 by decide).le.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem polyAspectExp_pos : 0 < polyAspectExp := by
  have := polyAspectExp_ge_eight; omega

theorem polyTopQ_ge_three : 3 ≤ polyTopQ := by
  rw [polyTopQ_def]
  have h1 : 1 ≤ polyAspectExp ^ 2 := one_le_pow₀ (by have := polyAspectExp_pos; omega)
  omega

theorem tallExactAspectRoot_polyAspectBase (k : ℕ) :
    tallExactAspectRoot (polyAspectBase k) = k ^ (2 ^ 4999) := by
  with_unfolding_all change (k ^ (2 ^ 999)) ^ (2 ^ 4000) = k ^ (2 ^ 4999)
  rw [← pow_mul, ← pow_add]

theorem tallExactAspect_polyAspectBase (k : ℕ) :
    tallExactAspect (polyAspectBase k) = (k : ℝ) ^ polyAspectExp := by
  unfold tallExactAspect
  rw [tallExactAspectRoot_polyAspectBase, Nat.cast_pow, ← pow_mul, polyAspectExp_eq_two_mul, mul_comm]

private theorem two_pow_nat_mul_zpow_neg (n : ℕ) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
  rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero n (by norm_num))]

theorem polyAspectExp_mul_tallRectangleChi : (polyAspectExp : ℝ) * tallRectangleChi = 1 := by
  have hCast : (polyAspectExp : ℝ) = (2 : ℝ) ^ (5000 : ℕ) :=
    (congrArg (fun n : ℕ => (n : ℝ)) polyAspectExp_def).trans
      ((Nat.cast_pow 2 5000).trans (congrArg (fun y : ℝ => y ^ (5000 : ℕ)) (by norm_num)))
  have hChi : tallRectangleChi = (2 : ℝ) ^ (-(Int.ofNat 5000)) := by
    with_unfolding_all rfl
  exact (congrArg₂ (fun x y : ℝ => x * y) hCast hChi).trans (two_pow_nat_mul_zpow_neg 5000)

theorem tallExactAspect_polyAspectBase_chi_half {k : ℕ} (hk : 0 < k) :
    (tallExactAspect (polyAspectBase k)) ^ (tallRectangleChi / 2) = (k : ℝ) ^ (1 / 2 : ℝ) := by
  have hExp : (polyAspectExp : ℝ) * (tallRectangleChi / 2) = 1 / 2 := by
    rw [← mul_div_assoc, polyAspectExp_mul_tallRectangleChi]
  rw [tallExactAspect_polyAspectBase, ← Real.rpow_natCast (k : ℝ) polyAspectExp,
    ← Real.rpow_mul (Nat.cast_nonneg k), hExp]

theorem polyLadderScale_zero (k : ℕ) : polyLadderScale k 0 = k := by
  unfold polyLadderScale
  simp

theorem polyLadderScale_last_ge {k : ℕ} (hk : 2 ≤ k) :
    (tallExactAspectRoot (polyAspectBase k)) ^ 3 * k + 1 ≤ polyLadderScale k (4 * polyAspectExp + 1) := by
  unfold polyLadderScale
  rw [tallExactAspectRoot_polyAspectBase, ← pow_mul, ← pow_succ]
  have hExpEq : 1 + 3 * ((4 * polyAspectExp + 1 : ℕ) : ℝ) / 8 =
      ((2 ^ 4999 * 3 + 1 : ℕ) : ℝ) + 3 / 8 := by
    rw [polyAspectExp_eq_two_mul]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [hExpEq]
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hK38 : (k : ℝ) ^ (2 ^ 4999 * 3 + 1) + 1 ≤ (k : ℝ) ^ (((2 ^ 4999 * 3 + 1 : ℕ) : ℝ) + 3 / 8) := by
    rw [Real.rpow_add hkPos, Real.rpow_natCast]
    have hGe : (2 : ℝ) ^ (3 / 8 : ℝ) ≤ (k : ℝ) ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hk) (by norm_num)
    have h2_38 : (1 : ℝ) + (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 8 : ℝ) := by
      have h8 : ((5 / 4 : ℝ) : ℝ) ^ 8 ≤ ((2 : ℝ) ^ (3 / 8 : ℝ)) ^ 8 := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h := le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) h8
      linarith only [h]
    have hPowGe : (4 : ℝ) ≤ (k : ℝ) ^ (2 ^ 4999 * 3 + 1) := by
      have h2le : (2 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) 2
      have hExp : 2 ≤ 2 ^ 4999 * 3 + 1 := by
        have : 1 ≤ 2 ^ 4999 := one_le_pow₀ (by decide)
        omega
      exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (h2le.trans (pow_le_pow_right₀ hk1 hExp))
    nlinarith only [hGe, h2_38, hPowGe]
  exact Nat.cast_le.mp ((by exact_mod_cast hK38 : (((k ^ (2 ^ 4999 * 3 + 1) + 1 : ℕ) : ℝ)) ≤ _).trans (Nat.le_ceil _))

theorem polyLadderScale_step_le {k r : ℕ} (hk : 1 ≤ k) :
    (polyLadderScale k (r + 1) : ℝ) ≤ 2 * (k : ℝ) ^ (3 / 8 : ℝ) * (polyLadderScale k r : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk1
  have hBase1 : 1 ≤ (k : ℝ) ^ (1 + 3 * ((r + 1 : ℕ) : ℝ) / 8) :=
    Real.one_le_rpow hk1 (by positivity)
  have hCeil : (polyLadderScale k (r + 1) : ℝ) ≤ 2 * (k : ℝ) ^ (1 + 3 * ((r + 1 : ℕ) : ℝ) / 8) := by
    unfold polyLadderScale
    have hLt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ (1 + 3 * ((r + 1 : ℕ) : ℝ) / 8))).le
    linarith only [hLt, hBase1]
  have hSplit : (k : ℝ) ^ (1 + 3 * ((r + 1 : ℕ) : ℝ) / 8) =
      (k : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ) ^ (1 + 3 * (r : ℝ) / 8) := by
    rw [← Real.rpow_add hkPos]
    congr 1
    push_cast
    ring
  rw [hSplit] at hCeil
  refine hCeil.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)) (by norm_num)

/-! ### Part 2: Lemma 15.3 (`l:cEandIMP`) -/

/-- Lemma 15.3 (`l:cEandIMP`): the intersection of `GAP_N` on `[-A k^(1/3), A k^(1/3)]` and
`IMP_{n_r}(2 A; B; C; n_r^(3 D + 1))` for `r = 0 .. 4 D + 1` implies `BTR_N(A, C + R + 2; k, L)`. -/
theorem boundaryTallRectangle_of_improvedMedium {k : ℕ} {A B C R : ℝ}
    (hk : 2 ≤ k) (hA : 1 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C) (hR : 2 ≤ R)
    (hLogK : (Real.log ((tallExactAspectRoot (polyAspectBase k) ^ 3 * k : ℕ) : ℝ)) ^ 25 ≤ onScaleTime k ^ 2)
    (hK4 : 2 * C ≤ (k : ℝ) ^ (1 / 4 : ℝ))
    {X : Ensemble} (hOrd : StrictlyOrdered X)
    (hGap : X ∈ onScaleGapEvent ((tallExactAspectRoot (polyAspectBase k)) ^ 3 * k) (onScaleInterval k A) R)
    (hImp : ∀ r : Fin (4 * polyAspectExp + 2),
      X ∈ improvedMediumEvent (polyLadderScale k r.val) (2 * A) B C
        ((polyLadderScale k r.val) ^ (3 * polyAspectExp + 1))) :
    X ∈ boundaryTallRectangleEvent ((tallExactAspectRoot (polyAspectBase k)) ^ 3 * k) k A
      (C + R + 2) (tallExactAspect (polyAspectBase k)) := by
  let q := polyAspectBase k
  let L := tallExactAspect q
  let N := (tallExactAspectRoot q) ^ 3 * k
  let B₀ := C + R + 2
  have hkPos : 0 < k := by omega
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
  have hB₀C : C ≤ B₀ := by dsimp only [B₀]; linarith only [hR]
  have hB₀R : R + 2 ≤ B₀ := by dsimp only [B₀]; linarith only [hC]
  have hB₀pos : 0 < B₀ := by dsimp only [B₀]; linarith only [hC, hR]
  have hCpos : 0 < C := by linarith only [hC]
  have hInvLe : B₀⁻¹ ≤ C⁻¹ := inv_anti₀ hCpos hB₀C
  have hAnti (t : ℝ) : Antitone (fun i : ℕ => X i t) :=
    antitone_nat_of_succ_le fun i => (hOrd i t).le
  -- Check `IMP_k` (`r = 0`) covers `N + 1`: `N + 1 ≤ k^(3 D + 1)`.
  have hN1Le : N + 1 ≤ k ^ (3 * polyAspectExp + 1) := by
    dsimp only [N, q]
    rw [tallExactAspectRoot_polyAspectBase, ← pow_mul, ← pow_succ]
    have hExp : 2 ^ 4999 * 3 + 1 < 3 * polyAspectExp + 1 := by
      rw [polyAspectExp_eq_two_mul]
      have hPos : 0 < 2 ^ 4999 := pow_pos (by omega) 4999
      omega
    have hStep : k ^ (2 ^ 4999 * 3 + 1) * 2 ≤ k ^ (3 * polyAspectExp + 1) := by
      calc
        k ^ (2 ^ 4999 * 3 + 1) * 2 ≤ k ^ (2 ^ 4999 * 3 + 1) * k := Nat.mul_le_mul_left _ hk
        _ = k ^ ((2 ^ 4999 * 3 + 1) + 1) := (pow_succ _ _).symm
        _ ≤ k ^ (3 * polyAspectExp + 1) := Nat.pow_le_pow_right hkPos (by omega)
    have hPos1 : 1 ≤ k ^ (2 ^ 4999 * 3 + 1) := one_le_pow₀ hkPos
    omega
  have hImp0 := hImp ⟨0, by omega⟩
  rw [polyLadderScale_zero] at hImp0
  -- Helper: `X i t ∈ tallRectangleLocation k i B₀` for all `i ≤ N` and `t ∈ onScaleInterval k A`!
  have hLocAll : ∀ i ≤ N, ∀ t ∈ onScaleInterval k A, X i t ∈ tallRectangleLocation k i B₀ := by
    intro i hiN t ht
    have ht2A : t ∈ onScaleInterval k (2 * A) := by
      have hAS : 0 ≤ A * onScaleTime k := mul_nonneg (by positivity) (onScaleTime_pos hkPos).le
      exact ⟨by linarith only [ht.1, hAS], by linarith only [ht.2, hAS]⟩
    have hRankNN : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
    have hS2NN : 0 ≤ onScaleTime k ^ 2 := sq_nonneg _
    by_cases hik : k ≤ i + 1
    · have hCeilLe : ⌈(k : ℝ) / B⌉₊ ≤ i + 1 :=
        (Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg k) (by linarith only [hB]))).trans hik
      have hIn := hImp0 i hCeilLe (by omega) t ht2A
      constructor
      · have : 0 ≤ C⁻¹ * onScaleTime k ^ 2 := by positivity
        nlinarith only [hIn.1, this, hB₀C, hRankNN, hS2NN, hB₀pos]
      · nlinarith only [hIn.2, hB₀C, hInvLe, hRankNN, hS2NN]
    · -- `i + 1 < k`: sandwich using `X (k - 1) t` and `GAP_N`!
      have hikLt : i < k - 1 := by omega
      have hKm1 : k - 1 + 1 = k := by omega
      have hCeilK : ⌈(k : ℝ) / B⌉₊ ≤ k - 1 + 1 := by
        rw [hKm1]; exact Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg k) (by linarith only [hB]))
      have hInK := hImp0 (k - 1) hCeilK (by rw [hKm1]; exact le_self_pow₀ hkPos (by omega)) t ht2A
      have hRankK : onScaleRankHeight (k - 1) = onScaleTime k ^ 2 := by
        rw [onScaleRankHeight, onScaleTime_sq, ← Nat.cast_add_one, hKm1]
      rw [hRankK] at hInK
      have hLow : -B₀ * onScaleRankHeight i - B₀ * onScaleTime k ^ 2 ≤ X i t := by
        have hGeK : X (k - 1) t ≤ X i t := hAnti t (by omega)
        have hCinvNN : 0 ≤ C⁻¹ * onScaleTime k ^ 2 := by positivity
        nlinarith only [hGeK, hInK.1, hCinvNN, hB₀C, hRankNN, hS2NN, hB₀pos]
      have hUp : X i t ≤ B₀ * onScaleTime k ^ 2 - B₀⁻¹ * onScaleRankHeight i := by
        have hKN : k - 1 < N := by
          have : k ≤ N := Nat.le_mul_of_pos_left k (pow_pos (tallExactAspectRoot_pos (pow_pos hkPos _)) 3)
          omega
        have hG := hGap i (k - 1) hikLt hKN t ht
        unfold gapAllowance at hG
        rw [hRankK] at hG
        have hInv1 : onScaleInverseRank i ≤ 1 := by
          unfold onScaleInverseRank
          simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
            (by linarith only [Nat.cast_nonneg (α := ℝ) i] : (1 : ℝ) ≤ (i : ℝ) + 1) (by norm_num)
        have hLogNN : 0 ≤ (Real.log (N : ℝ)) ^ 25 :=
          pow_nonneg (Real.log_nonneg (by
            have : 1 ≤ N := hkPos.trans_le (Nat.le_mul_of_pos_left k (pow_pos (tallExactAspectRoot_pos (pow_pos hkPos _)) 3))
            exact_mod_cast this)) _
        have hRankLeK : onScaleRankHeight i ≤ onScaleTime k ^ 2 := by
          rw [onScaleRankHeight, onScaleTime_sq]
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show i + 1 ≤ k by omega)) (by norm_num)
        have hB₀invLe1 : B₀⁻¹ ≤ 1 := (inv_le_one₀ hB₀pos).mpr (by linarith only [hB₀C, hC])
        have hDiffLe : X i t - X (k - 1) t ≤ (R + 1) * onScaleTime k ^ 2 := by
          have hLogN : (Real.log (N : ℝ)) ^ 25 * onScaleInverseRank i ≤ onScaleTime k ^ 2 :=
            (mul_le_of_le_one_right hLogNN hInv1).trans hLogK
          nlinarith only [hG, hLogN, hRankNN, hR]
        -- Note `X (k - 1) t ≤ C * S^2 - C⁻¹ * S^2 ≤ C * S^2`!
        have hXkm1 : X (k - 1) t ≤ C * onScaleTime k ^ 2 := by
          have : 0 ≤ C⁻¹ * onScaleTime k ^ 2 := by positivity
          linarith only [hInK.2, this]
        -- Therefore `X i t ≤ (C + R + 1) * S^2 = B₀ * S^2 - S^2 ≤ B₀ * S^2 - B₀⁻¹ * rankHeight i`!
        nlinarith only [hDiffLe, hXkm1, hRankLeK, hB₀invLe1, hRankNN, hS2NN]
      exact ⟨hLow, hUp⟩
  -- Assemble all three parts of `boundaryTallRectangleEvent`!
  refine ⟨fun i hi t ht => hLocAll i hi.le t ?_, fun t ht => hLocAll N le_rfl t ht, ?_⟩
  · -- `onScaleEndpoints k A ⊆ onScaleInterval k A`.
    have hAS : 0 ≤ A * onScaleTime k := mul_nonneg (by positivity) (onScaleTime_pos hkPos).le
    rcases (show t = -A * onScaleTime k ∨ t = A * onScaleTime k by
      simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using ht) with rfl | rfl
    · exact ⟨le_rfl, by linarith only [hAS]⟩
    · exact ⟨by linarith only [hAS], le_rfl⟩
  · -- Part 3: lower bound `-L^(χ/2) * (i+1)^(2/3) ≤ X i t` at `t ∈ onScaleEndpoints (i+1) (2 A)`!
    intro i hik hiN t ht
    -- Find the first `r` with `i + 1 ≤ polyLadderScale k r`!
    have hEx : ∃ r : ℕ, r ≤ 4 * polyAspectExp + 1 ∧ i + 1 ≤ polyLadderScale k r :=
      ⟨4 * polyAspectExp + 1, le_rfl,
        (show i + 1 ≤ (tallExactAspectRoot (polyAspectBase k)) ^ 3 * k + 1 by omega).trans
          (polyLadderScale_last_ge hk)⟩
    classical
    let r := Nat.find hEx
    have hrSpec := Nat.find_spec hEx
    have hrLe : r ≤ 4 * polyAspectExp + 1 := hrSpec.1
    have hiLeNr : i + 1 ≤ polyLadderScale k r := hrSpec.2
    have hNrPos : 0 < polyLadderScale k r := by omega
    have hNrGe : polyLadderScale k r - 1 + 1 = polyLadderScale k r := by omega
    have hImpR := hImp ⟨r, by omega⟩
    have htInNr : t ∈ onScaleInterval (polyLadderScale k r) (2 * A) := by
      have hTimeLe : onScaleTime (i + 1) ≤ onScaleTime (polyLadderScale k r) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hiLeNr) (by norm_num)
      have h2A : 0 ≤ 2 * A := by linarith only [hA]
      rcases (show t = -(2 * A) * onScaleTime (i + 1) ∨ t = (2 * A) * onScaleTime (i + 1) by
        simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using ht) with rfl | rfl
      · constructor <;> nlinarith only [hTimeLe, h2A, onScaleTime_pos (Nat.succ_pos i)]
      · constructor <;> nlinarith only [hTimeLe, h2A, onScaleTime_pos (Nat.succ_pos i)]
    have hCeilR : ⌈(polyLadderScale k r : ℝ) / B⌉₊ ≤ polyLadderScale k r - 1 + 1 := by
      rw [hNrGe]; exact Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (by linarith only [hB]))
    have hInR := hImpR (polyLadderScale k r - 1) hCeilR
      (by rw [hNrGe]; exact le_self_pow₀ hNrPos (by omega)) t htInNr
    have hRankNr : onScaleRankHeight (polyLadderScale k r - 1) = onScaleTime (polyLadderScale k r) ^ 2 := by
      rw [onScaleRankHeight, onScaleTime_sq, ← Nat.cast_add_one, hNrGe]
    rw [hRankNr] at hInR
    have hXge : -C * onScaleTime (polyLadderScale k r) ^ 2 ≤ X i t := by
      have hGe := hAnti t (show i ≤ polyLadderScale k r - 1 by omega)
      have hCinvNN : 0 ≤ C⁻¹ * onScaleTime (polyLadderScale k r) ^ 2 := by positivity
      linarith only [hGe, hInR.1, hCinvNN]
    -- Relate `onScaleTime (polyLadderScale k r) ^ 2` to `2 * k^(1/4) * onScaleRankHeight i`!
    have hNrBound : (polyLadderScale k r : ℝ) ≤ 2 * (k : ℝ) ^ (3 / 8 : ℝ) * ((i : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrPos
      · rw [hr0, polyLadderScale_zero]
        have hK38 : (1 : ℝ) ≤ (k : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
        have hikR : (k : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hik
        nlinarith only [hK38, hikR, hk1]
      · have hPrevLt : polyLadderScale k (r - 1) < i + 1 := by
          by_contra hNot
          push_neg at hNot
          have hMin := Nat.find_min hEx (show r - 1 < r by omega)
          exact hMin ⟨by omega, hNot⟩
        have hStep := polyLadderScale_step_le (r := r - 1) (show 1 ≤ k by omega)
        rw [Nat.sub_add_cancel hrPos] at hStep
        exact hStep.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hPrevLt.le) (by positivity))
    have hSqBound : onScaleTime (polyLadderScale k r) ^ 2 ≤ 2 * (k : ℝ) ^ (1 / 4 : ℝ) * onScaleRankHeight i := by
      rw [onScaleTime_sq, onScaleRankHeight]
      have hRpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hNrBound (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg k)] at hRpow
      norm_num at hRpow
      have h2_23 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      calc
        ((polyLadderScale k r : ℝ)) ^ (2 / 3 : ℝ)
          ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) * ((i : ℝ) + 1) ^ (2 / 3 : ℝ) := hRpow
        _ ≤ 2 * (k : ℝ) ^ (1 / 4 : ℝ) * ((i : ℝ) + 1) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_23 (by positivity)) (by positivity)
    have hLchi : L ^ (tallRectangleChi / 2) = (k : ℝ) ^ (1 / 2 : ℝ) :=
      tallExactAspect_polyAspectBase_chi_half hkPos
    have hCmul : C * (2 * (k : ℝ) ^ (1 / 4 : ℝ)) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
      have hSq : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by exact_mod_cast hkPos)]; norm_num
      calc
        C * (2 * (k : ℝ) ^ (1 / 4 : ℝ)) = (2 * C) * (k : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hK4 (by positivity)
        _ = (k : ℝ) ^ (1 / 2 : ℝ) := hSq
    rw [hLchi]
    have hRankNN : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
    calc
      -((k : ℝ) ^ (1 / 2 : ℝ)) * onScaleRankHeight i
        ≤ -(C * (2 * (k : ℝ) ^ (1 / 4 : ℝ))) * onScaleRankHeight i := by nlinarith only [hCmul, hRankNN]
      _ = -C * (2 * (k : ℝ) ^ (1 / 4 : ℝ) * onScaleRankHeight i) := by ring
      _ ≤ -C * onScaleTime (polyLadderScale k r) ^ 2 := by nlinarith only [hSqBound, hCpos]
      _ ≤ X i t := hXge

/-! ### Part 3: Containment of ladder and outer `topEvent`s in `spatialProfileTopControl` -/

private theorem spatialProfileTopControl_subset_polyLadder {k r : ℕ} (hk : 1 ≤ k)
    (hr : r ≤ 4 * polyAspectExp + 1) {c_top c_need C_top C_need : ℝ}
    (hcn : 0 ≤ c_need) (hc : c_top ≤ c_need) (hC : 2 * C_need ≤ C_top) :
    spatialProfileTopControl k (polyTopQ : ℝ)⁻¹ c_top C_top ⊆
      topEvent (c_need * onScaleTime (polyLadderScale k r) ^ 2)
        (onScaleInterval (polyLadderScale k r) C_need) := by
  have hQpos : (0 : ℝ) < (polyTopQ : ℝ) := by exact_mod_cast (show 0 < polyTopQ by have := polyTopQ_ge_three; omega)
  have hFloor : ⌊(((polyTopQ : ℝ)⁻¹) ^ 2)⁻¹⌋₊ = polyTopQ ^ 2 := by
    rw [inv_pow, inv_inv, ← Nat.cast_pow, Nat.floor_natCast]
  let mIdx : ℕ := polyTopQ + 3 * r * (16 * polyAspectExp ^ 2)
  have hIdxPos : 0 < mIdx := by dsimp only [mIdx]; have := polyTopQ_ge_three; omega
  have hIdxLt : mIdx - 1 < ⌊(((polyTopQ : ℝ)⁻¹) ^ 2)⁻¹⌋₊ := by
    rw [hFloor]
    have hD1 : 1 ≤ polyAspectExp := polyAspectExp_pos
    have hD8 : 8 ≤ polyAspectExp := polyAspectExp_ge_eight
    have hM : mIdx ≤ 128 * polyAspectExp ^ 2 + 3 * (4 * polyAspectExp + 1) * (16 * polyAspectExp ^ 2) := by
      dsimp only [mIdx]; rw [polyTopQ_def]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)) _
    have hQ2 : polyTopQ ^ 2 = 16384 * polyAspectExp ^ 4 := by rw [polyTopQ_def]; ring
    rw [hQ2]
    have hD2 : polyAspectExp ^ 2 ≤ polyAspectExp ^ 4 := Nat.pow_le_pow_right hD1 (by decide)
    have hD3 : polyAspectExp ^ 3 ≤ polyAspectExp ^ 4 := Nat.pow_le_pow_right hD1 (by decide)
    have hBound : 128 * polyAspectExp ^ 2 + 3 * (4 * polyAspectExp + 1) * (16 * polyAspectExp ^ 2) =
        176 * polyAspectExp ^ 2 + 192 * polyAspectExp ^ 3 := by ring
    omega
  let j : Fin ⌊(((polyTopQ : ℝ)⁻¹) ^ 2)⁻¹⌋₊ := ⟨mIdx - 1, hIdxLt⟩
  have hExpEq : (((j.val : ℝ) + 1) * (polyTopQ : ℝ)⁻¹) / 3 = (1 + 3 * (r : ℝ) / 8) / 3 := by
    congr 1
    have hCast : (j.val : ℝ) + 1 = (mIdx : ℝ) := by
      dsimp only [j]; rw [← Nat.cast_add_one, Nat.sub_add_cancel hIdxPos]
    rw [hCast]
    dsimp only [mIdx]; rw [polyTopQ_def]
    have hDne : (polyAspectExp : ℝ) ≠ 0 := by exact_mod_cast polyAspectExp_pos.ne'
    push_cast
    field_simp [hDne]
    ring
  intro L hL
  have hLj := mem_iInter.mp hL j
  dsimp only at hLj
  rw [hExpEq] at hLj
  let ξ := (k : ℝ) ^ ((1 + 3 * (r : ℝ) / 8) / 3)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hξPos : 0 < ξ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hk1) _
  have hξLe : ξ ≤ onScaleTime (polyLadderScale k r) := by
    dsimp only [ξ, onScaleTime, polyLadderScale]
    rw [show (1 + 3 * (r : ℝ) / 8) / 3 = (1 + 3 * (r : ℝ) / 8) * (1 / 3 : ℝ) by ring,
      Real.rpow_mul (Nat.cast_nonneg k)]
    exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil ((k : ℝ) ^ (1 + 3 * (r : ℝ) / 8))) (by norm_num)
  have hTLe : onScaleTime (polyLadderScale k r) ≤ 2 * ξ := by
    have hBase1 : 1 ≤ (k : ℝ) ^ (1 + 3 * (r : ℝ) / 8) := Real.one_le_rpow hk1 (by positivity)
    have hCeilLe : (polyLadderScale k r : ℝ) ≤ 2 * (k : ℝ) ^ (1 + 3 * (r : ℝ) / 8) := by
      unfold polyLadderScale
      have hLt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ (1 + 3 * (r : ℝ) / 8))).le
      linarith only [hLt, hBase1]
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hCeilLe (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg k),
      show (1 + 3 * (r : ℝ) / 8) * (1 / 3 : ℝ) = (1 + 3 * (r : ℝ) / 8) / 3 by ring] at h1
    have h2Le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    exact h1.trans (mul_le_mul_of_nonneg_right h2Le hξPos.le)
  refine topEvent_mono ?_ ?_ hLj
  · have hSq : ξ ^ 2 ≤ onScaleTime (polyLadderScale k r) ^ 2 := pow_le_pow_left₀ hξPos.le hξLe 2
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ξ)).trans (mul_le_mul_of_nonneg_left hSq hcn)
  · intro t ht
    have hInt : C_need * onScaleTime (polyLadderScale k r) ≤ C_top * ξ := by
      by_cases hCn : 0 ≤ C_need
      · calc
          C_need * onScaleTime (polyLadderScale k r) ≤ C_need * (2 * ξ) := mul_le_mul_of_nonneg_left hTLe hCn
          _ = (2 * C_need) * ξ := by ring
          _ ≤ C_top * ξ := mul_le_mul_of_nonneg_right hC hξPos.le
      · have hNeg : C_need * onScaleTime (polyLadderScale k r) < 0 :=
          mul_neg_of_neg_of_pos (lt_of_not_ge hCn) (hξPos.trans_le hξLe)
        linarith only [ht.1, ht.2, hNeg]
    exact ⟨by linarith only [ht.1, hInt], ht.2.trans hInt⟩

private theorem spatialProfileTopControl_subset_polyOuter {k : ℕ} (hk : 1 ≤ k)
    {c_top c_need C_top C_need : ℝ} (hc : c_top ≤ c_need) (hC : C_need ≤ C_top) :
    spatialProfileTopControl k (polyTopQ : ℝ)⁻¹ c_top C_top ⊆
      topEvent (c_need * onScaleTime (k ^ (80 * polyAspectExp ^ 2)) ^ 2)
        (onScaleInterval (k ^ (80 * polyAspectExp ^ 2)) C_need) := by
  have hFloor : ⌊(((polyTopQ : ℝ)⁻¹) ^ 2)⁻¹⌋₊ = polyTopQ ^ 2 := by
    rw [inv_pow, inv_inv, ← Nat.cast_pow, Nat.floor_natCast]
  let E_out : ℕ := 80 * polyAspectExp ^ 2
  have hEoutLt : E_out < polyTopQ := by
    dsimp only [E_out]; rw [polyTopQ_def]
    have : 0 < polyAspectExp ^ 2 := pow_pos polyAspectExp_pos 2
    omega
  have hIdxPos : 0 < E_out * polyTopQ :=
    Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos polyAspectExp_pos 2)) (by have := polyTopQ_ge_three; omega)
  have hIdxLt : E_out * polyTopQ - 1 < ⌊(((polyTopQ : ℝ)⁻¹) ^ 2)⁻¹⌋₊ := by
    rw [hFloor, pow_two]
    have h1 := Nat.mul_lt_mul_of_pos_right hEoutLt (show 0 < polyTopQ by have := polyTopQ_ge_three; omega)
    omega
  let j : Fin ⌊(((polyTopQ : ℝ)⁻¹) ^ 2)⁻¹⌋₊ := ⟨E_out * polyTopQ - 1, hIdxLt⟩
  have hQne : (polyTopQ : ℝ) ≠ 0 := by exact_mod_cast (show polyTopQ ≠ 0 by have := polyTopQ_ge_three; omega)
  have hXiEq : (k : ℝ) ^ ((((j.val : ℝ) + 1) * (polyTopQ : ℝ)⁻¹) / 3) = onScaleTime (k ^ E_out) := by
    have hCast : (j.val : ℝ) + 1 = (E_out : ℝ) * (polyTopQ : ℝ) := by
      dsimp only [j]; rw [← Nat.cast_add_one, Nat.sub_add_cancel hIdxPos, Nat.cast_mul]
    rw [hCast, mul_assoc, mul_inv_cancel₀ hQne, mul_one, onScaleTime, Nat.cast_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
    congr 1; ring
  intro L hL
  have hLj := mem_iInter.mp hL j
  dsimp only at hLj
  rw [hXiEq] at hLj
  refine topEvent_mono (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ?_ hLj
  intro t ht
  have hT0 : 0 ≤ onScaleTime (k ^ E_out) := (onScaleTime_pos (pow_pos (by omega) _)).le
  have hInt := mul_le_mul_of_nonneg_right hC hT0
  exact ⟨by linarith only [ht.1, hInt], ht.2.trans hInt⟩

/-! ### Part 4: Proposition 15.1 (`boundaryTallRectangle_poly_on_spatialProfileTopControl`) -/

/-- Proposition 15.1 (`p:cEpbound`) directly on `spatialProfileTopControl`:
for any `A ≥ 3` and any Brownian Gibbs ensemble `μ`, there exist **constants**
`c_top > 0`, `C_top > 1`, `B_btr ≥ 2`, `R_gap ≥ 2`, `M_rate > 0`, `c_rate > 0` such that
eventually for `k`, at `q = polyAspectBase k = k^(2^999)`, `L = tallExactAspect q = k^(2^5000)`,
`N = (tallExactAspectRoot q)^3 * k = L^(3/2) * k`, the constant-`B` event
`boundaryTallRectangleEvent N k A B_btr L ∩ onScaleGapEvent N (onScaleInterval k A) R_gap`
holds on `spatialProfileTopControl k (polyTopQ : ℝ)⁻¹ c_top C_top` outside failure
`M_rate * exp(-c_rate * (log k)^2)`. -/
theorem boundaryTallRectangle_poly_on_spatialProfileTopControl
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ℝ} (hA : 3 ≤ A) :
    ∃ (c_top C_top B_btr R_gap M_rate c_rate : ℝ),
      0 < c_top ∧ 1 < C_top ∧ 2 ≤ B_btr ∧ 2 ≤ R_gap ∧ 0 < M_rate ∧ 0 < c_rate ∧
      ∀ᶠ k : ℕ in atTop,
        let q := polyAspectBase k
        let L := tallExactAspect q
        let N := (tallExactAspectRoot q) ^ 3 * k
        μ (spatialProfileTopControl k (polyTopQ : ℝ)⁻¹ c_top C_top ∩
           (boundaryTallRectangleEvent N k A B_btr L ∩
            onScaleGapEvent N (onScaleInterval k A) R_gap)ᶜ) ≤
          ENNReal.ofReal (M_rate * Real.exp (-c_rate * (Real.log (k : ℝ)) ^ 2)) := by
  -- 1. Unconditional Theorem 3.8 (`HasOnScaleEstimates μ`).
  have hScale : HasOnScaleEstimates μ :=
    hasOnScaleEstimates_of_parts
      (hasMediumScaleEstimates_of_gibbs hG)
      (hasRegularEstimates_of_brownianGibbs hG)
      (hasGapEstimates_of_noWall hG hasLowerWallGapCoupling
        (hasSharpenedNoWallGapEstimates_of_smallSupportDyson hasSmallSupportDysonGapBounds))
  -- 2. Apply Proposition 7.7 (`improvedMediumPosition_probability`) with `2 A`, `B = 450`, `b = 1/50000`, `P = 80 D^2`.
  let P_out : ℕ := 80 * polyAspectExp ^ 2
  have hPout1 : 1 ≤ P_out := Nat.mul_pos (by decide) (pow_pos polyAspectExp_pos 2)
  obtain ⟨C₁_imp, C₂_imp, c_imp, hC₁gt450, hC₂gt1, hcImpPos, hImpProb⟩ :=
    improvedMediumPosition_probability hG (A := 2 * A) (B := 450) (b := 1 / 50000)
      (by linarith only [hA]) (by norm_num) ⟨by norm_num, by norm_num⟩ P_out hPout1
  -- 3. Apply `HasOnScaleEstimates` with `A_scl = max (C₁_imp + 2 * A) 2` and `B_scl = 1800`.
  let A_scl : ℝ := max (C₁_imp + 2 * A) 2
  obtain ⟨c_scl, hcSclPos, C₁_scl, hC₁scl, C₂_scl, hC₂scl, hSclBound⟩ :=
    hScale A_scl (le_max_right _ _) 1800 (by norm_num)
  let R_gap : ℝ := max C₂_scl 2
  have hRgap2 : 2 ≤ R_gap := le_max_right _ _
  have hRgapC2 : C₂_scl ≤ R_gap := le_max_left _ _
  let C_imp_use : ℝ := max C₂_imp 2
  have hCimp2 : 2 ≤ C_imp_use := le_max_right _ _
  let B_btr : ℝ := C_imp_use + R_gap + 2
  have hBbtr2 : 2 ≤ B_btr := by dsimp only [B_btr]; linarith only [hCimp2, hRgap2]
  -- 4. Choose `c_top` and `C_top` strong enough to supply BOTH `TOP` for `hSclBound` and `TOP` for `hImpProb`!
  let c_top : ℝ := min (min C₁_scl⁻¹ (1 / 50000)) 1
  have hcTopPos : 0 < c_top := lt_min (lt_min (inv_pos.mpr (zero_lt_one.trans hC₁scl)) (by norm_num)) zero_lt_one
  let C_top : ℝ := max (2 * max (max C₂_scl C₁_imp) (4 * A)) 2
  have hCtopGt1 : 1 < C_top := by dsimp only [C_top]; linarith only [le_max_right (2 * max (max C₂_scl C₁_imp) (4 * A)) 2]
  -- 5. Rate constants: union bound over `4 D + 2` ladder scales + 1 outer scale + 1 `N` scale!
  let c_rate : ℝ := min c_scl c_imp
  have hcRatePos : 0 < c_rate := lt_min hcSclPos hcImpPos
  let M_rate : ℝ := ((4 * polyAspectExp + 4 : ℕ) : ℝ) * (c_scl⁻¹ + c_imp⁻¹)
  have hMratePos : 0 < M_rate := by dsimp only [M_rate]; positivity
  refine ⟨c_top, C_top, B_btr, R_gap, M_rate, c_rate, hcTopPos, hCtopGt1, hBbtr2, hRgap2, hMratePos, hcRatePos, ?_⟩
  -- 6. Eventual threshold on `k` (note `n_r ≥ k`, so `∀ᶠ n` from `hImpProb` holds uniformly for all `r`!).
  have hDposR : (0 : ℝ) < (polyAspectExp : ℝ) := by exact_mod_cast polyAspectExp_pos
  have hC₁sclPos : 0 < C₁_scl := zero_lt_one.trans hC₁scl
  have hCimpPos : 0 < C_imp_use := by linarith only [hCimp2]
  have hRgapPos : 0 < R_gap := by linarith only [hRgap2]
  obtain ⟨K_imp, hKimp⟩ := eventually_atTop.mp hImpProb
  have hLog25 := (isLittleO_log_rpow_rpow_atTop (s := 2 / 3) 25 (by norm_num)).bound
    (show 0 < (1 / ((2 * (polyAspectExp : ℝ)) ^ 25)) by positivity)
  filter_upwards [
    eventually_ge_atTop (max (max K_imp 100) (max (⌈(2 * C_imp_use) ^ 4⌉₊) 18000)),
    tendsto_natCast_atTop_atTop.eventually hLog25
  ] with k hkBig hL25
  dsimp only
  let q := polyAspectBase k
  let L := tallExactAspect q
  let N := (tallExactAspectRoot q) ^ 3 * k
  let M_big := k ^ P_out
  let U := spatialProfileTopControl k (polyTopQ : ℝ)⁻¹ c_top C_top
  have hkKimp : K_imp ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hkBig)
  have hk100 : 100 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hkBig)
  have hkC4 : (2 * C_imp_use) ^ 4 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hkBig))
  have hk18000 : 18000 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hkBig)
  have hkPos : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
  have hMbigPos : 0 < M_big := pow_pos hkPos _
  -- Check `2 * C_imp_use ≤ k^(1/4)`.
  have hK4 : 2 * C_imp_use ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hkC4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  -- Check `N = polyLadderScale k (4 * polyAspectExp)`!
  have hNeq : N = polyLadderScale k (4 * polyAspectExp) := by
    dsimp only [N, q, polyLadderScale]
    rw [tallExactAspectRoot_polyAspectBase, ← pow_mul, ← pow_succ]
    have hExp : 1 + 3 * ((4 * polyAspectExp : ℕ) : ℝ) / 8 = ((2 ^ 4999 * 3 + 1 : ℕ) : ℝ) := by
      rw [polyAspectExp_eq_two_mul]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hExp, Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]
  -- Check `(log N)^25 ≤ onScaleTime k ^ 2`.
  have hLogN25 : (Real.log (N : ℝ)) ^ 25 ≤ onScaleTime k ^ 2 := by
    have hNle : (N : ℝ) ≤ (k : ℝ) ^ (2 * polyAspectExp) := by
      dsimp only [N, q]
      rw [tallExactAspectRoot_polyAspectBase, ← pow_mul, ← pow_succ, Nat.cast_pow]
      refine pow_le_pow_right₀ hk1 ?_
      rw [polyAspectExp_eq_two_mul]
      have hPos : 1 ≤ 2 ^ 4999 := one_le_pow₀ (by decide)
      omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      dsimp only [N]; exact_mod_cast Nat.mul_pos (pow_pos (tallExactAspectRoot_pos (pow_pos hkPos _)) 3) hkPos
    have hLogLe : Real.log (N : ℝ) ≤ (2 * (polyAspectExp : ℝ)) * Real.log (k : ℝ) := by
      calc
        Real.log (N : ℝ) ≤ Real.log ((k : ℝ) ^ (2 * polyAspectExp)) := Real.log_le_log hNpos hNle
        _ = ((2 * polyAspectExp : ℕ) : ℝ) * Real.log (k : ℝ) := Real.log_pow _ _
        _ = (2 * (polyAspectExp : ℝ)) * Real.log (k : ℝ) := by push_cast; ring
    have hL25' : (Real.log (k : ℝ)) ^ 25 ≤ (1 / ((2 * (polyAspectExp : ℝ)) ^ 25)) * (k : ℝ) ^ (2 / 3 : ℝ) := by
      change ‖Real.log (k : ℝ) ^ (25 : ℝ)‖ ≤ _ at hL25
      rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hk1) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hL25
      exact hL25
    rw [onScaleTime_sq]
    have hLogNN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
      have : 1 ≤ N := by
        dsimp only [N]; exact Nat.mul_pos (pow_pos (tallExactAspectRoot_pos (pow_pos hkPos _)) 3) hkPos
      exact_mod_cast this)
    calc
      (Real.log (N : ℝ)) ^ 25 ≤ ((2 * (polyAspectExp : ℝ)) * Real.log (k : ℝ)) ^ 25 :=
        pow_le_pow_left₀ hLogNN hLogLe 25
      _ = (2 * (polyAspectExp : ℝ)) ^ 25 * (Real.log (k : ℝ)) ^ 25 := mul_pow _ _ _
      _ ≤ (2 * (polyAspectExp : ℝ)) ^ 25 * ((1 / ((2 * (polyAspectExp : ℝ)) ^ 25)) * (k : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hL25' (by positivity)
      _ = (k : ℝ) ^ (2 / 3 : ℝ) := by
        have hNe : (2 * (polyAspectExp : ℝ)) ^ 25 ≠ 0 := by positivity
        field_simp [hNe]
  -- Define all ladder on-scale and outer on-scale events.
  let SclLadder (r : Fin (4 * polyAspectExp + 2)) : Set Ensemble :=
    onScaleEvent (polyLadderScale k r.val) A_scl 1800 R_gap
  let SclOuter : Set Ensemble := onScaleEvent M_big A_scl 1800 R_gap
  let ImpLadder (r : Fin (4 * polyAspectExp + 2)) : Set Ensemble :=
    improvedMediumEvent (polyLadderScale k r.val) (2 * A) 450 C_imp_use
      ((polyLadderScale k r.val) ^ (3 * polyAspectExp + 1))
  -- Check `spatialProfileTopControl` implies `topEvent` at every ladder scale and at `M_big`!
  have hU_scl_ladder (r : Fin (4 * polyAspectExp + 2)) :
      U ⊆ topEvent (C₁_scl⁻¹ * onScaleTime (polyLadderScale k r.val) ^ 2)
        (onScaleInterval (polyLadderScale k r.val) C₂_scl) := by
    refine spatialProfileTopControl_subset_polyLadder hkPos (Nat.le_of_lt_succ r.isLt)
      (inv_nonneg.mpr hC₁sclPos.le) ?_ ?_
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) (by norm_num)).trans (le_max_left _ _)
  have hU_top_ladder (r : Fin (4 * polyAspectExp + 2)) :
      U ⊆ topEvent ((1 / 50000) * onScaleTime (polyLadderScale k r.val) ^ 2)
        (onScaleInterval (polyLadderScale k r.val) (2 * (2 * A))) := by
    refine spatialProfileTopControl_subset_polyLadder hkPos (Nat.le_of_lt_succ r.isLt)
      (by norm_num) ?_ ?_
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have : 2 * (2 * (2 * A)) = 2 * (4 * A) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (le_max_left _ _)
  have hU_scl_outer :
      U ⊆ topEvent (C₁_scl⁻¹ * onScaleTime M_big ^ 2) (onScaleInterval M_big C₂_scl) :=
    spatialProfileTopControl_subset_polyOuter hkPos ((min_le_left _ _).trans (min_le_left _ _))
      (by
        have h1 : C₂_scl ≤ 2 * max (max C₂_scl C₁_imp) (4 * A) := by
          have := (le_max_left C₂_scl C₁_imp).trans (le_max_left _ (4 * A))
          linarith only [this, hC₂scl]
        exact h1.trans (le_max_left _ _))
  have hU_top_outer :
      U ⊆ topEvent (450 * onScaleTime M_big ^ 2) (onScaleEndpoints M_big C₁_imp) := by
    refine (spatialProfileTopControl_subset_polyOuter hkPos
      ((min_le_right _ _).trans (by norm_num : (1 : ℝ) ≤ 450))
      (by
        have h1 : C₁_imp ≤ 2 * max (max C₂_scl C₁_imp) (4 * A) := by
          have := (le_max_right C₂_scl C₁_imp).trans (le_max_left _ (4 * A))
          linarith only [this, hC₁gt450]
        exact h1.trans (le_max_left _ _))).trans (topEvent_mono le_rfl ?_)
    intro t ht
    have hPos : 0 ≤ C₁_imp * onScaleTime M_big := mul_nonneg (by linarith only [hC₁gt450]) (onScaleTime_pos hMbigPos).le
    rcases (show t = -C₁_imp * onScaleTime M_big ∨ t = C₁_imp * onScaleTime M_big by
      simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using ht) with rfl | rfl
    · exact ⟨le_rfl, by linarith only [hPos]⟩
    · exact ⟨by linarith only [hPos], le_rfl⟩
  -- Bound 1: `μ (U ∩ (SclLadder r)ᶜ) ≤ c_scl⁻¹ * exp(-c_scl * (log k)^2)`.
  have hFailSclLadder (r : Fin (4 * polyAspectExp + 2)) :
      μ (U ∩ (SclLadder r)ᶜ) ≤ ENNReal.ofReal (c_scl⁻¹ * Real.exp (-c_scl * (Real.log (k : ℝ)) ^ 2)) := by
    have hNrGeK : k ≤ polyLadderScale k r.val := by
      unfold polyLadderScale
      have h1 : (k : ℝ) ≤ (k : ℝ) ^ (1 + 3 * (r.val : ℝ) / 8) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1
          (show (1 : ℝ) ≤ 1 + 3 * (r.val : ℝ) / 8 by linarith only [show (0 : ℝ) ≤ 3 * (r.val : ℝ) / 8 by positivity])
      exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
    have h1 := (measure_mono (inter_subset_inter_left _ (hU_scl_ladder r))).trans
      (hSclBound R_gap hRgapC2 (polyLadderScale k r.val) (hkPos.trans_le hNrGeK))
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)))
    have hLogLe := Real.log_le_log (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hkPos)
      (show (k : ℝ) ≤ (polyLadderScale k r.val : ℝ) by exact_mod_cast hNrGeK)
    have hSqLe := pow_le_pow_left₀ (Real.log_nonneg hk1) hLogLe 2
    nlinarith only [hSqLe, hcSclPos]
  -- Bound 2: `μ (U ∩ SclOuterᶜ) ≤ c_scl⁻¹ * exp(-c_scl * (log k)^2)`.
  have hFailSclOuter :
      μ (U ∩ SclOuterᶜ) ≤ ENNReal.ofReal (c_scl⁻¹ * Real.exp (-c_scl * (Real.log (k : ℝ)) ^ 2)) := by
    have hMgeK : k ≤ M_big := le_self_pow₀ hkPos (by omega : P_out ≠ 0)
    have h1 := (measure_mono (inter_subset_inter_left _ hU_scl_outer)).trans
      (hSclBound R_gap hRgapC2 M_big hMbigPos)
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)))
    have hLogLe := Real.log_le_log (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hkPos)
      (show (k : ℝ) ≤ (M_big : ℝ) by exact_mod_cast hMgeK)
    have hSqLe := pow_le_pow_left₀ (Real.log_nonneg hk1) hLogLe 2
    nlinarith only [hSqLe, hcSclPos]
  -- Bound 3: `μ (U ∩ SclLadder r ∩ SclOuter ∩ (ImpLadder r)ᶜ) ≤ c_imp⁻¹ * exp(-c_imp * (log k)^2)`.
  have hFailImpLadder (r : Fin (4 * polyAspectExp + 2)) :
      μ (U ∩ SclLadder r ∩ SclOuter ∩ (ImpLadder r)ᶜ) ≤
        ENNReal.ofReal (c_imp⁻¹ * Real.exp (-c_imp * (Real.log (k : ℝ)) ^ 2)) := by
    let nr := polyLadderScale k r.val
    let n_max := nr ^ (3 * polyAspectExp + 1)
    have hNrGeK : k ≤ nr := by
      dsimp only [nr, polyLadderScale]
      have h1 : (k : ℝ) ≤ (k : ℝ) ^ (1 + 3 * (r.val : ℝ) / 8) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1
          (show (1 : ℝ) ≤ 1 + 3 * (r.val : ℝ) / 8 by linarith only [show (0 : ℝ) ≤ 3 * (r.val : ℝ) / 8 by positivity])
      exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
    have hNrLe : (nr : ℝ) ≤ (k : ℝ) ^ (2 * polyAspectExp) := by
      dsimp only [nr, polyLadderScale]
      have hExpLe : 1 + 3 * (r.val : ℝ) / 8 ≤ (2 * polyAspectExp - 1 : ℕ) := by
        have hrLe : (r.val : ℝ) ≤ 4 * (polyAspectExp : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
        have hD8 : (8 : ℝ) ≤ (polyAspectExp : ℝ) := by exact_mod_cast polyAspectExp_ge_eight
        have hSub : ((2 * polyAspectExp - 1 : ℕ) : ℝ) = 2 * (polyAspectExp : ℝ) - 1 := by
          rw [Nat.cast_sub (by have := polyAspectExp_pos; omega)]; push_cast; ring
        rw [hSub]; linarith only [hrLe, hD8]
      have hBaseLe : (k : ℝ) ^ (1 + 3 * (r.val : ℝ) / 8) ≤ (k : ℝ) ^ (2 * polyAspectExp - 1) :=
        (Real.rpow_le_rpow_of_exponent_le hk1 hExpLe).trans_eq (Real.rpow_natCast _ _)
      have hCeilLe : (⌈(k : ℝ) ^ (1 + 3 * (r.val : ℝ) / 8)⌉₊ : ℝ) ≤ 2 * (k : ℝ) ^ (2 * polyAspectExp - 1) := by
        have hBase1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 + 3 * (r.val : ℝ) / 8) := Real.one_le_rpow hk1 (by positivity)
        have hLt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ (1 + 3 * (r.val : ℝ) / 8))).le
        linarith only [hLt, hBase1, hBaseLe]
      calc
        (⌈(k : ℝ) ^ (1 + 3 * (r.val : ℝ) / 8)⌉₊ : ℝ) ≤ 2 * (k : ℝ) ^ (2 * polyAspectExp - 1) := hCeilLe
        _ ≤ (k : ℝ) * (k : ℝ) ^ (2 * polyAspectExp - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) (by positivity)
        _ = (k : ℝ) ^ (2 * polyAspectExp) := by
          rw [← pow_succ', Nat.sub_add_cancel (by have := polyAspectExp_pos; omega)]
    have hnMaxLeN : n_max ≤ nr ^ P_out := by
      dsimp only [n_max, P_out]
      refine Nat.pow_le_pow_right (hkPos.trans_le hNrGeK) ?_
      have hD8 := polyAspectExp_ge_eight
      have hD2 : polyAspectExp ≤ polyAspectExp ^ 2 := le_self_pow₀ polyAspectExp_pos (by decide)
      omega
    have hMLeN : M_big ≤ nr ^ P_out := Nat.pow_le_pow_left hNrGeK P_out
    have hnMaxBound : (n_max : ℝ) ≤ (k : ℝ) ^ (2 * polyAspectExp * (3 * polyAspectExp + 1)) := by
      change ((nr ^ (3 * polyAspectExp + 1) : ℕ) : ℝ) ≤ _
      rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hNrLe _).trans_eq (pow_mul _ _ _).symm
    have h2nMax : 2 * n_max ≤ M_big := by
      have hExp : 2 * polyAspectExp * (3 * polyAspectExp + 1) + 1 ≤ P_out := by
        dsimp only [P_out]
        have hD8 := polyAspectExp_ge_eight
        have hD2 : polyAspectExp ≤ polyAspectExp ^ 2 := le_self_pow₀ polyAspectExp_pos (by decide)
        nlinarith only [hD8, hD2]
      have hCast : ((2 * n_max : ℕ) : ℝ) ≤ (M_big : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, show (M_big : ℝ) = (k : ℝ) ^ P_out from Nat.cast_pow k P_out]
        calc
          2 * (n_max : ℝ) ≤ (k : ℝ) * (k : ℝ) ^ (2 * polyAspectExp * (3 * polyAspectExp + 1)) :=
            mul_le_mul (by exact_mod_cast hk2) hnMaxBound (Nat.cast_nonneg _) (by positivity)
          _ = (k : ℝ) ^ (2 * polyAspectExp * (3 * polyAspectExp + 1) + 1) := (pow_succ' _ _).symm
          _ ≤ (k : ℝ) ^ P_out := pow_le_pow_right₀ hk1 hExp
      exact_mod_cast hCast
    have hNmax4 : (n_max : ℝ) ^ 4 ≤ onScaleTime M_big := by
      have hM : onScaleTime M_big = (k : ℝ) ^ ((P_out : ℝ) * (1 / 3 : ℝ)) := by
        dsimp only [onScaleTime, M_big]
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
      rw [hM]
      calc
        (n_max : ℝ) ^ 4 ≤ ((k : ℝ) ^ (2 * polyAspectExp * (3 * polyAspectExp + 1))) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hnMaxBound 4
        _ = (k : ℝ) ^ ((8 * polyAspectExp * (3 * polyAspectExp + 1) : ℕ) : ℝ) := by
          rw [← pow_mul, show 2 * polyAspectExp * (3 * polyAspectExp + 1) * 4 =
            8 * polyAspectExp * (3 * polyAspectExp + 1) by ring, ← Real.rpow_natCast]
        _ ≤ (k : ℝ) ^ ((P_out : ℝ) * (1 / 3 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hk1
          dsimp only [P_out]
          have hD8 : (8 : ℝ) ≤ (polyAspectExp : ℝ) := by exact_mod_cast polyAspectExp_ge_eight
          push_cast
          nlinarith only [hD8]
    -- Show `U ∩ SclLadder r ∩ SclOuter` implies all 4 hypotheses of `hKimp nr`!
    have hSub : U ∩ SclLadder r ∩ SclOuter ∩ (ImpLadder r)ᶜ ⊆
        (improvedMediumEvent nr (2 * A) 450 C₂_imp n_max)ᶜ ∩
        topEvent (450 * onScaleTime M_big ^ 2) (onScaleEndpoints M_big C₁_imp) ∩
        mediumEvent (M_big - 1) (-450 * onScaleTime M_big ^ 2) (450 * onScaleTime M_big ^ 2)
          (onScaleEndpoints M_big C₁_imp) ∩
        topEvent ((1 / 50000) * onScaleTime nr ^ 2) (onScaleInterval nr (2 * (2 * A))) ∩
        mediumEvent (⌈(nr : ℝ) / (4 * 450)⌉₊ - 1) (2 * (1 / 50000) * onScaleTime nr ^ 2)
          (450 * onScaleTime nr ^ 2) (onScaleInterval nr (2 * A)) := by
      rintro L ⟨⟨⟨hU, hSL⟩, hSO⟩, hBadImp⟩
      refine ⟨⟨⟨⟨?_, hU_top_outer hU⟩, ?_⟩, hU_top_ladder r hU⟩, ?_⟩
      · -- `improvedMediumEvent` is monotone in `C`: `C₂_imp ≤ C_imp_use`!
        intro hGood
        apply hBadImp
        intro i hi1 hi2 t ht
        have h := hGood i hi1 hi2 t ht
        have hLe : C₂_imp ≤ C_imp_use := le_max_left _ _
        have hInv : C_imp_use⁻¹ ≤ C₂_imp⁻¹ := inv_anti₀ (zero_lt_one.trans hC₂gt1) hLe
        have hS2NN : 0 ≤ onScaleTime nr ^ 2 := sq_nonneg _
        have hRnn : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
        exact ⟨by nlinarith only [h.1, hLe, hInv, hS2NN, hRnn],
               by nlinarith only [h.2, hLe, hInv, hS2NN, hRnn]⟩
      · -- `mediumEvent (M_big - 1) (-450 * S_M^2) (450 * S_M^2) (onScaleEndpoints M_big C₁_imp)` from `SclOuter`!
        have hMidx := mem_iInter.mp hSO.1 (M_big - 1)
        have hInRan : M_big - 1 + 1 ∈ Icc ⌈(M_big : ℝ) / 1800⌉₊ ⌊1800 * (M_big : ℝ)⌋₊ := by
          rw [Nat.sub_add_cancel hMbigPos]
          refine ⟨Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (by norm_num)),
            Nat.le_floor (by nlinarith only [show (0 : ℝ) ≤ (M_big : ℝ) from Nat.cast_nonneg _])⟩
        rw [if_pos hInRan] at hMidx
        intro t ht
        have htIn : t ∈ onScaleInterval M_big (3 * A_scl) := by
          have hC1Le : C₁_imp ≤ 3 * A_scl := by
            have := le_max_left (C₁_imp + 2 * A) 2
            dsimp only [A_scl]; linarith only [this, hA, hC₁gt450]
          have hT0 : 0 ≤ onScaleTime M_big := (onScaleTime_pos hMbigPos).le
          rcases (show t = -C₁_imp * onScaleTime M_big ∨ t = C₁_imp * onScaleTime M_big by
            simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using ht) with rfl | rfl
          · exact ⟨by nlinarith only [hC1Le, hT0], by nlinarith only [hC1Le, hT0, hC₁gt450]⟩
          · exact ⟨by nlinarith only [hC1Le, hT0, hC₁gt450], by nlinarith only [hC1Le, hT0]⟩
        have hM := hMidx.1 t htIn
        have hReq : onScaleRankHeight (M_big - 1) = onScaleTime M_big ^ 2 := by
          rw [onScaleRankHeight, onScaleTime_sq, ← Nat.cast_add_one, Nat.sub_add_cancel hMbigPos]
        rw [hReq] at hM
        exact ⟨by nlinarith only [hM.1, sq_nonneg (onScaleTime M_big)], hM.2⟩
      · -- `mediumEvent (⌈nr / 1800⌉₊ - 1) ((1/25000) * S_nr^2) (450 * S_nr^2) (onScaleInterval nr (2 A))` from `SclLadder r`!
        let im := ⌈(nr : ℝ) / (4 * 450)⌉₊ - 1
        have hCeilPos : 1 ≤ ⌈(nr : ℝ) / (4 * 450)⌉₊ := Nat.ceil_pos.mpr (by
          have : 0 < nr := hkPos.trans_le hNrGeK; positivity)
        have hIm1 : im + 1 = ⌈(nr : ℝ) / 1800⌉₊ := by
          dsimp only [im]; rw [Nat.sub_add_cancel hCeilPos]; norm_num
        have hInRan : im + 1 ∈ Icc ⌈(nr : ℝ) / 1800⌉₊ ⌊1800 * (nr : ℝ)⌋₊ := by
          rw [hIm1]
          refine ⟨le_rfl, Nat.le_floor ?_⟩
          have hLt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (nr : ℝ) / 1800)).le
          have hNr1 : (1 : ℝ) ≤ (nr : ℝ) := by exact_mod_cast (hkPos.trans_le hNrGeK)
          linarith only [hLt, hNr1]
        have hMidx := mem_iInter.mp hSL.1 im
        rw [if_pos hInRan] at hMidx
        intro t ht
        have htIn : t ∈ onScaleInterval nr (3 * A_scl) := by
          have hLe : 2 * A ≤ 3 * A_scl := by
            have := le_max_left (C₁_imp + 2 * A) 2
            dsimp only [A_scl]; linarith only [this, hA, hC₁gt450]
          have hT0 : 0 ≤ onScaleTime nr := (onScaleTime_pos (hkPos.trans_le hNrGeK)).le
          exact ⟨by nlinarith only [ht.1, hLe, hT0], by nlinarith only [ht.2, hLe, hT0]⟩
        have hM := hMidx.1 t htIn
        -- Check `(onScaleRankHeight im) / 100 ≥ (1 / 25000) * onScaleTime nr ^ 2` and `onScaleRankHeight im ≤ onScaleTime nr ^ 2`!
        have hImGe : (nr : ℝ) / 1800 ≤ ((im : ℝ) + 1) := by
          rw [← Nat.cast_add_one, hIm1]; exact Nat.le_ceil _
        have hImLe : ((im : ℝ) + 1) ≤ (nr : ℝ) := by
          rw [← Nat.cast_add_one, hIm1]
          have hLt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (nr : ℝ) / 1800)).le
          have hNr18 : (18000 : ℝ) ≤ (nr : ℝ) := by exact_mod_cast (hk18000.trans hNrGeK)
          linarith only [hLt, hNr18]
        have hRankLB : (1 / 200 : ℝ) * onScaleTime nr ^ 2 ≤ onScaleRankHeight im := by
          rw [onScaleTime_sq, onScaleRankHeight]
          have h1 := Real.rpow_le_rpow (by positivity) hImGe (by norm_num : (0 : ℝ) ≤ 2 / 3)
          rw [Real.div_rpow (Nat.cast_nonneg nr) (by norm_num : (0 : ℝ) ≤ 1800)] at h1
          have h1800 : (1800 : ℝ) ^ (2 / 3 : ℝ) ≤ 200 := by
            have h3 : ((1800 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (200 : ℝ) ^ 3 := by
              rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1800)]; norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num) h3
          refine (le_trans ?_ h1)
          rw [show (1 / 200 : ℝ) * (nr : ℝ) ^ (2 / 3 : ℝ) = (nr : ℝ) ^ (2 / 3 : ℝ) / 200 by ring]
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg nr) _) (by positivity) h1800
        have hRankUB : onScaleRankHeight im ≤ onScaleTime nr ^ 2 := by
          rw [onScaleTime_sq, onScaleRankHeight]
          exact Real.rpow_le_rpow (by positivity) hImLe (by norm_num)
        change -(L im) t - t ^ 2 / Real.sqrt 2 ∈ Icc _ _
        exact ⟨by nlinarith only [hM.1, hRankLB, sq_nonneg (onScaleTime nr)],
               by nlinarith only [hM.2, hRankUB]⟩
    have hBound := (measure_mono hSub).trans (hKimp nr (hkKimp.trans hNrGeK) M_big n_max hnMaxLeN hMLeN h2nMax hNmax4)
    refine hBound.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)))
    have hLogLe := Real.log_le_log (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hkPos)
      (show (k : ℝ) ≤ (nr : ℝ) by exact_mod_cast hNrGeK)
    have hSqLe := pow_le_pow_left₀ (Real.log_nonneg hk1) hLogLe 2
    nlinarith only [hSqLe, hcImpPos]
  -- Deterministic inclusion: `U ∩ (BTR ∩ GAP)ᶜ` is covered by `SclLadder` failures, `SclOuter` failure, `ImpLadder` failures, and `¬ StrictlyOrdered`!
  have hCover : U ∩ (boundaryTallRectangleEvent N k A B_btr L ∩ onScaleGapEvent N (onScaleInterval k A) R_gap)ᶜ ⊆
      {X | ¬ StrictlyOrdered X} ∪
      (U ∩ SclOuterᶜ) ∪
      (⋃ r : Fin (4 * polyAspectExp + 2), U ∩ (SclLadder r)ᶜ) ∪
      (⋃ r : Fin (4 * polyAspectExp + 2), U ∩ SclLadder r ∩ SclOuter ∩ (ImpLadder r)ᶜ) := by
    rintro X ⟨hU, hBad⟩
    by_cases hO : StrictlyOrdered X
    · by_cases hSO : X ∈ SclOuter
      · by_cases hSL : ∀ r : Fin (4 * polyAspectExp + 2), X ∈ SclLadder r
        · by_cases hIL : ∀ r : Fin (4 * polyAspectExp + 2), X ∈ ImpLadder r
          · exfalso
            apply hBad
            -- Extract `onScaleGapEvent N (onScaleInterval k A) R_gap` from `SclLadder (4 * polyAspectExp)`!
            have hGapN : X ∈ onScaleGapEvent N (onScaleInterval k A) R_gap := by
              have hSclN := hSL ⟨4 * polyAspectExp, by omega⟩
              dsimp only [SclLadder] at hSclN
              rw [← hNeq] at hSclN
              intro i j hij hj t ht
              apply hSclN.2 i j hij hj t
              have hKA : A * onScaleTime k ≤ A_scl * onScaleTime N := by
                have hAle : A ≤ A_scl := by
                  have := le_max_left (C₁_imp + 2 * A) 2
                  dsimp only [A_scl]; linarith only [this, hA, hC₁gt450]
                have hkLeN : k ≤ N := Nat.le_mul_of_pos_left k (pow_pos (tallExactAspectRoot_pos (pow_pos hkPos _)) 3)
                have hTle : onScaleTime k ≤ onScaleTime N :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkLeN) (by norm_num)
                exact mul_le_mul hAle hTle (onScaleTime_pos hkPos).le (by linarith only [hA, hAle])
              exact ⟨by linarith only [ht.1, hKA], ht.2.trans hKA⟩
            exact ⟨boundaryTallRectangle_of_improvedMedium hk2 (by linarith only [hA]) (by norm_num)
              hCimp2 hRgap2 hLogN25 hK4 hO hGapN hIL, hGapN⟩
          · push_neg at hIL
            obtain ⟨r, hr⟩ := hIL
            exact Or.inr (mem_iUnion.mpr ⟨r, ⟨⟨⟨hU, hSL r⟩, hSO⟩, hr⟩⟩)
        · push_neg at hSL
          obtain ⟨r, hr⟩ := hSL
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨r, ⟨hU, hr⟩⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hU, hSO⟩))
    · exact Or.inl (Or.inl (Or.inl hO))
  -- Sum the finite union bound!
  refine (measure_mono hCover).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl).trans ?_
  rw [ae_iff.mp hG.2.1, zero_add]
  have hU1 : μ (⋃ r : Fin (4 * polyAspectExp + 2), U ∩ (SclLadder r)ᶜ) ≤
      ENNReal.ofReal (((4 * polyAspectExp + 2 : ℕ) : ℝ) * (c_scl⁻¹ * Real.exp (-c_scl * (Real.log (k : ℝ)) ^ 2))) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun r _ => hFailSclLadder r).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hU2 : μ (⋃ r : Fin (4 * polyAspectExp + 2), U ∩ SclLadder r ∩ SclOuter ∩ (ImpLadder r)ᶜ) ≤
      ENNReal.ofReal (((4 * polyAspectExp + 2 : ℕ) : ℝ) * (c_imp⁻¹ * Real.exp (-c_imp * (Real.log (k : ℝ)) ^ 2))) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun r _ => hFailImpLadder r).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (add_le_add (add_le_add hFailSclOuter hU1) hU2).trans ?_
  have hNN1 : 0 ≤ c_scl⁻¹ * Real.exp (-c_scl * (Real.log (k : ℝ)) ^ 2) :=
    mul_nonneg (inv_nonneg.mpr hcSclPos.le) (Real.exp_nonneg _)
  have hNN2 : 0 ≤ ((4 * polyAspectExp + 2 : ℕ) : ℝ) * (c_scl⁻¹ * Real.exp (-c_scl * (Real.log (k : ℝ)) ^ 2)) :=
    mul_nonneg (Nat.cast_nonneg _) hNN1
  have hNN3 : 0 ≤ ((4 * polyAspectExp + 2 : ℕ) : ℝ) * (c_imp⁻¹ * Real.exp (-c_imp * (Real.log (k : ℝ)) ^ 2)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (inv_nonneg.mpr hcImpPos.le) (Real.exp_nonneg _))
  rw [← ENNReal.ofReal_add hNN1 hNN2, ← ENNReal.ofReal_add (add_nonneg hNN1 hNN2) hNN3]
  apply ENNReal.ofReal_le_ofReal
  have hExpScl : Real.exp (-c_scl * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_rate * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
  have hExpImp : Real.exp (-c_imp * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_rate * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _))
  have hPosExp := Real.exp_pos (-c_rate * (Real.log (k : ℝ)) ^ 2)
  have hSclSum : c_scl⁻¹ * Real.exp (-c_scl * (Real.log (k : ℝ)) ^ 2) +
      ((4 * polyAspectExp + 2 : ℕ) : ℝ) * (c_scl⁻¹ * Real.exp (-c_scl * (Real.log (k : ℝ)) ^ 2)) ≤
      ((4 * polyAspectExp + 4 : ℕ) : ℝ) * c_scl⁻¹ * Real.exp (-c_rate * (Real.log (k : ℝ)) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hExpScl (inv_pos.mpr hcSclPos).le
    push_cast
    nlinarith only [h1, hPosExp, inv_pos.mpr hcSclPos]
  have hImpSum : ((4 * polyAspectExp + 2 : ℕ) : ℝ) * (c_imp⁻¹ * Real.exp (-c_imp * (Real.log (k : ℝ)) ^ 2)) ≤
      ((4 * polyAspectExp + 4 : ℕ) : ℝ) * c_imp⁻¹ * Real.exp (-c_rate * (Real.log (k : ℝ)) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hExpImp (inv_pos.mpr hcImpPos).le
    push_cast
    nlinarith only [h1, hPosExp, inv_pos.mpr hcImpPos]
  dsimp only [M_rate]
  linarith only [hSclSum, hImpSum]

end

end AggarwalHuang
