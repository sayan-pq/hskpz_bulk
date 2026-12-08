import AHPortCompat
import AggarwalHuang.PolyBoundaryTallRectangle
import AggarwalHuang.TallRectangleFullLocation
import AggarwalHuang.TallRectangleCoarseHolder
import AggarwalHuang.TallDensityToHolder
import AggarwalHuang.AiryIndependentBrownianGibbs

/-!
# Completed tall rectangles, coarse Hölder, first Hölder, and density-to-Hölder at polynomial aspect

Generalizes Sections 12–14 location, coarse Hölder, first Hölder, and density-to-Hölder
estimates to the polynomial aspect `q(k) = polyAspectBase k = k^(2^999)`,
`L(k) = tallExactAspect q = k^(2^5000)`, `N(k) = (tallExactAspectRoot q)^3 * k ≤ k^polyD`,
with additive Hölder padding `k^(-polyD)` matching `L' ≤ k^polyD` in Corollary 12.10/12.11.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 1600000

/-! ### Part 0: Polynomial-aspect scales, mesh size, and rate definitions -/

/-- Polynomial upper exponent `polyD = 2 * 2^5000 = 2^5001` dominating `N(k) = L(k)^(3/2) * k`. -/
def polyD : ℕ := 2 * polyAspectExp

/-- Fine polynomial mesh exponent ensuring all mesh-rounding errors are `≪ k^(-polyD)`. -/
def polyMeshExp : ℕ := 6 * polyD + 100

/-- Fine polynomial time-mesh spacing `k^(-polyMeshExp)`. -/
def polyMeshSize (k : ℕ) : ℝ := (k : ℝ) ^ (-(polyMeshExp : ℝ))

/-- Outer rank `N(k) = L(k)^(3/2) * k` at `q(k) = polyAspectBase k`. -/
def polyTallRank (k : ℕ) : ℕ := (tallExactAspectRoot (polyAspectBase k)) ^ 3 * k

/-- Outer aspect `L(k) = tallExactAspect (polyAspectBase k) = k^(2^5000)`. -/
def polyTallAspect (k : ℕ) : ℝ := tallExactAspect (polyAspectBase k)

theorem polyD_pos : 0 < polyD := Nat.mul_pos (by decide) polyAspectExp_pos

theorem polyD_ge_16 : 16 ≤ polyD := by
  unfold polyD
  have := polyAspectExp_ge_eight
  omega

theorem polyMeshSize_pos {k : ℕ} (hk : 0 < k) : 0 < polyMeshSize k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hk) _

theorem polyTallRank_pos {k : ℕ} (hk : 0 < k) : 0 < polyTallRank k :=
  Nat.mul_pos (pow_pos (tallExactAspectRoot_pos (pow_pos hk _)) 3) hk

theorem polyTallRank_le_pow {k : ℕ} (hk : 1 ≤ k) : polyTallRank k ≤ k ^ polyD := by
  unfold polyTallRank polyD
  rw [tallExactAspectRoot_polyAspectBase, ← pow_mul, ← pow_succ, polyAspectExp_def]
  refine pow_le_pow_right₀ hk ?_
  have hSplit : (2 : ℕ) ^ 5000 = 2 * 2 ^ 4999 := by rw [pow_succ']
  have hPos : 1 ≤ 2 ^ 4999 := one_le_pow₀ (by decide)
  omega

theorem polyTallAspect_eq_pow (k : ℕ) : polyTallAspect k = (k : ℝ) ^ polyAspectExp :=
  tallExactAspect_polyAspectBase k

theorem polyTallAspect_one_le {k : ℕ} (hk : 1 ≤ k) : 1 ≤ polyTallAspect k :=
  tallExactAspect_one_le (one_le_pow₀ hk)

theorem polyTallAspect_chi_half {k : ℕ} (hk : 0 < k) :
    (polyTallAspect k) ^ (tallRectangleChi / 2) = (k : ℝ) ^ (1 / 2 : ℝ) :=
  tallExactAspect_polyAspectBase_chi_half hk

theorem polyTallAspect_chi {k : ℕ} (hk : 0 < k) :
    (polyTallAspect k) ^ tallRectangleChi = (k : ℝ) := by
  rw [polyTallAspect_eq_pow, ← Real.rpow_natCast (k : ℝ) polyAspectExp,
    ← Real.rpow_mul (Nat.cast_nonneg k), polyAspectExp_mul_tallRectangleChi, Real.rpow_one]

/-- Absorption of any polynomial factor `K * k^P` into `exp(-c (log k)^2)`. -/
theorem eventually_poly_mul_exp_neg_log_sq_le {c : ℝ} (hc : 0 < c) (K : ℝ) (P : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      K * (k : ℝ) ^ P * Real.exp (-c * (Real.log (k : ℝ)) ^ 2) ≤
        Real.exp (-(c / 2) * (Real.log (k : ℝ)) ^ 2) := by
  have hLog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let R := max 1 (2 * ((P : ℝ) + |K| + 1) / c)
  filter_upwards [hLog.eventually_ge_atTop R, eventually_ge_atTop 3] with k hk hk3
  have hkPos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hL1 : 1 ≤ Real.log (k : ℝ) := (le_max_left _ _).trans hk
  have hL2 : 2 * ((P : ℝ) + |K| + 1) / c ≤ Real.log (k : ℝ) := (le_max_right _ _).trans hk
  have hKLe : K ≤ Real.exp |K| := (le_abs_self K).trans (by linarith only [Real.add_one_le_exp |K|])
  have hKP : (k : ℝ) ^ P = Real.exp ((P : ℝ) * Real.log (k : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hkPos, mul_comm]
  have hProd : K * (k : ℝ) ^ P * Real.exp (-c * (Real.log (k : ℝ)) ^ 2) ≤
      Real.exp (|K| + (P : ℝ) * Real.log (k : ℝ) - c * (Real.log (k : ℝ)) ^ 2) := by
    rw [hKP, sub_eq_add_neg, ← neg_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKLe (Real.exp_pos _).le) (Real.exp_pos _).le
  refine hProd.trans (Real.exp_le_exp.mpr ?_)
  have hMul := (div_le_iff₀ hc).mp hL2
  have hSq : ((P : ℝ) + |K| + 1) * Real.log (k : ℝ) ≤ (c / 2) * (Real.log (k : ℝ)) ^ 2 := by
    nlinarith only [hMul, hL1]
  have hKLog : |K| ≤ |K| * Real.log (k : ℝ) := le_mul_of_one_le_right (abs_nonneg K) hL1
  nlinarith only [hSq, hKLog, hL1]

/-- Absorption of any polynomial factor `K * k^P` into `exp(-k)` down to `exp(-(log k)^2)`. -/
theorem eventually_poly_mul_exp_neg_k_le (K : ℝ) (P : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      K * (k : ℝ) ^ P * Real.exp (-(k : ℝ)) ≤ Real.exp (-(Real.log (k : ℝ)) ^ 2) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P : ℝ) (1 / 2) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (max K 1)
  simp only [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one, eventually_log_squared_le_half_rank] with k hk hLog
  change max K 1 * ((k : ℝ) ^ (P : ℝ) * Real.exp (-(1 / 2) * (k : ℝ))) ≤ 1 at hk
  rw [Real.rpow_natCast] at hk
  have hK : K * (k : ℝ) ^ P * Real.exp (-(1 / 2) * (k : ℝ)) ≤ 1 := by
    have h1 : K * ((k : ℝ) ^ P * Real.exp (-(1 / 2) * (k : ℝ))) ≤
        max K 1 * ((k : ℝ) ^ P * Real.exp (-(1 / 2) * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left K 1)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) P) (Real.exp_nonneg (-(1 / 2) * (k : ℝ))))
    linarith only [h1, hk]
  calc
    K * (k : ℝ) ^ P * Real.exp (-(k : ℝ))
      = (K * (k : ℝ) ^ P * Real.exp (-(1 / 2) * (k : ℝ))) * Real.exp (-(1 / 2) * (k : ℝ)) := by
        rw [show Real.exp (-(k : ℝ)) = Real.exp (-(1 / 2) * (k : ℝ)) * Real.exp (-(1 / 2) * (k : ℝ)) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
    _ ≤ 1 * Real.exp (-(1 / 2) * (k : ℝ)) := mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)
    _ = Real.exp (-(1 / 2) * (k : ℝ)) := one_mul _
    _ ≤ Real.exp (-(Real.log (k : ℝ)) ^ 2) := Real.exp_le_exp.mpr (by linarith only [hLog])

/-- Log-squared failure rate on the polynomial-aspect outer tall rectangle `BTR(N(k), k, 4, B, L(k))`. -/
def PolyTallRate (μ : Measure Ensemble) (B : ℝ) (F : ℕ → Set Ensemble) : Prop :=
  ∃ M > 0, ∃ c > 0, ∀ᶠ k : ℕ in atTop,
    μ (boundaryTallRectangleEvent (polyTallRank k) k 4 B (polyTallAspect k) \ F k) ≤
      ENNReal.ofReal (M * Real.exp (-c * (Real.log (k : ℝ)) ^ 2))

/-- Relative log-squared failure rate on `BTR(N(k), k, 4, B, L(k)) ∩ F k`. -/
def PolyTallRelativeRate (μ : Measure Ensemble) (B : ℝ) (F G : ℕ → Set Ensemble) : Prop :=
  ∃ M > 0, ∃ c > 0, ∀ᶠ k : ℕ in atTop,
    μ ((boundaryTallRectangleEvent (polyTallRank k) k 4 B (polyTallAspect k) ∩ F k) \ G k) ≤
      ENNReal.ofReal (M * Real.exp (-c * (Real.log (k : ℝ)) ^ 2))

theorem polyTallRate_of_relative {μ : Measure Ensemble} {B : ℝ} {F G : ℕ → Set Ensemble}
    (hF : PolyTallRate μ B F) (hG : PolyTallRelativeRate μ B F G) :
    PolyTallRate μ B G := by
  obtain ⟨M₁, hM₁, c₁, hc₁, hF⟩ := hF
  obtain ⟨M₂, hM₂, c₂, hc₂, hG⟩ := hG
  let c := min c₁ c₂
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, c, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [hF, hG] with k h₁ h₂
  let E := boundaryTallRectangleEvent (polyTallRank k) k 4 B (polyTallAspect k)
  have hSub : E \ G k ⊆ (E \ F k) ∪ ((E ∩ F k) \ G k) := by
    rintro X ⟨hE, hBad⟩
    by_cases hIn : X ∈ F k
    · exact Or.inr ⟨⟨hE, hIn⟩, hBad⟩
    · exact Or.inl ⟨hE, hIn⟩
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hRate (e : ℝ) (he : c ≤ e) :
      Real.exp (-e * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg _))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hRate c₁ (min_le_left ..)) hM₁.le)
    (mul_le_mul_of_nonneg_left (hRate c₂ (min_le_right ..)) hM₂.le)

/-- Polynomial-aspect `r`-th improved Hölder event (with additive padding `k^(-polyD)`). -/
def polyHolderIterationEvent (k r : ℕ) (R : ℝ) : Set Ensemble :=
  tallImprovedHolderEvent k (tallHolderRank (polyAspectBase k) r k) (polyTallAspect k) (polyD : ℝ)
    (tallHolderTime r) (tallHolderExponent r) R (tallHolderCutoff r)

/-- Polynomial-aspect `r`-th density step event. -/
def polyHolderDensityStepEvent (k r : ℕ) (R : ℝ) : Set Ensemble :=
  tallDensityEvent k (polyTallRank k) (tallHolderRank (polyAspectBase k) (r + 1) k) (polyTallAspect k)
    (tallHolderTime (r + 1)) (2 * tallHolderExponent r - 7 / 8) R (tallHolderCutoff (r + 1))

/-! ### Part 1: Completed Tall Rectangle at Polynomial Aspect (Lemma 12.6) -/

private theorem scale_sqrt_mul_sqrt' (k : ℕ) :
    Real.sqrt (onScaleTime k) * Real.sqrt (k : ℝ) = onScaleTime k ^ 2 := by
  have hT : 0 ≤ onScaleTime k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hC : onScaleTime k ^ 3 = (k : ℝ) := by
    unfold onScaleTime
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [← Real.sqrt_mul hT, ← hC,
    show onScaleTime k * onScaleTime k ^ 3 = (onScaleTime k ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg (onScaleTime k))]

private theorem scale_sqrt_rank_le' (k i : ℕ) :
    Real.sqrt (onScaleTime k) * Real.sqrt ((i : ℝ) + 1) ≤
      onScaleRankHeight i + onScaleTime k ^ 2 := by
  have hi : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
  by_cases h : i + 1 ≤ k
  · have hr : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg (onScaleTime k))
    rw [scale_sqrt_mul_sqrt'] at hh
    exact hh.trans (le_add_of_nonneg_left hi)
  · have hk : (k : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast (show k ≤ i + 1 by omega)
    have hRank : onScaleTime k ≤ onScaleTime (i + 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk) (by norm_num)
    have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRank) (Real.sqrt_nonneg ((i : ℝ) + 1))
    rw [← Nat.cast_succ i, scale_sqrt_mul_sqrt', onScaleTime_sq] at hh
    have hEq : ((i + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = onScaleRankHeight i := by
      simp only [onScaleRankHeight, Nat.cast_add, Nat.cast_one]
    rw [hEq] at hh
    simpa only [Nat.cast_succ] using hh.trans (le_add_of_nonneg_right (sq_nonneg (onScaleTime k)))

private theorem polyLowerLocation_path {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {N k i : ℕ} {B L ε : ℝ} (hk : 0 < k) (hi : i < N)
    (hB : 1 ≤ B) (hLog : Real.log (k : ℝ) ≤ Real.sqrt (k : ℝ)) (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hTail : hermitianBridgeEigenMeasure (i + 1)
      {p | 3 * Real.sqrt ((i + 1 : ℕ) : ℝ) + Real.log (k : ℝ) < ‖p‖} ≤ ENNReal.ofReal ε) :
    μ (boundaryTallRectangleEvent N k 4 B L ∩ {X | ∃ t ∈ onScaleInterval k 4,
      X i t < -(192 * B ^ 3) * onScaleRankHeight i - (192 * B ^ 3) * onScaleTime k ^ 2}) ≤
        ENNReal.ofReal (2 * ε) := by
  let T := onScaleTime k
  let a := -4 * T
  let b := 4 * T
  let σ := Real.sqrt (b - a)
  let H := onScaleRankHeight i + T ^ 2
  let M := B * H / σ
  let r := 3 * Real.sqrt ((i + 1 : ℕ) : ℝ) + Real.log (k : ℝ)
  let R := r + 1
  let E := boundaryTallRectangleEvent N k 4 B L
  let F : Set (Block i) := {p | ∃ t : UnitTime, p (Fin.last i) t < -σ * (M + 1 + R)}
  have hT : 0 < T := onScaleTime_pos hk
  have hab : a < b := by dsimp only [a, b]; linarith only [hT]
  have hσ : 0 < σ := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  have hH : 0 ≤ H := add_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg T)
  have hEM : MeasurableSet[exteriorSigma 0 i a b] E := by
    have hN : (N - 1) + 1 = N := Nat.sub_add_cancel (by omega)
    have he := measurableSet_boundaryTallRectangle_exterior (N - 1) k (A := 4) (B := B) (L := L)
      (by norm_num)
    rw [hN] at he
    apply (show exteriorSigma 0 (N - 1) a b ≤ exteriorSigma 0 i a b from ?_) _ he
    unfold exteriorSigma
    exact iSup_le fun j => iSup_le fun t => iSup_le fun hn =>
      le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le (fun hm =>
        hn ⟨⟨hm.1.1, by have h := hm.1.2; omega⟩, hm.2⟩) le_rfl))
  have hF : MeasurableSet F := by
    apply IsOpen.measurableSet
    have hEq : F = ⋃ t : UnitTime, {p : Block i | p (Fin.last i) t < -σ * (M + 1 + R)} := by
      ext p; simp only [F, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact isOpen_iUnion fun t =>
      isOpen_lt ((continuous_eval_const t).comp (continuous_apply (Fin.last i))) continuous_const
  have hU : σ ≤ 3 * Real.sqrt T := by
    dsimp only [σ]
    rw [show b - a = 8 * T by dsimp only [a, b]; ring, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num : 0 ≤ (3 : ℝ) ∧ (8 : ℝ) ≤ 3 ^ 2))
      (Real.sqrt_nonneg _)
  have hSig : σ * (M + 1 + R) ≤ 192 * B ^ 3 * H := by
    have hSM : σ * M = B * H := by dsimp only [M]; exact mul_div_cancel₀ _ hσ.ne'
    have hc := scale_sqrt_rank_le' k i
    rw [← Nat.cast_succ i] at hc
    have hR₁ : σ * (3 * Real.sqrt ((i + 1 : ℕ) : ℝ)) ≤ 9 * H := by
      have h₁ := mul_le_mul_of_nonneg_right hU (show 0 ≤ 3 * Real.sqrt ((i + 1 : ℕ) : ℝ) by positivity)
      nlinarith only [h₁, hc]
    have hL : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
    have hScale : Real.sqrt T * Real.sqrt (k : ℝ) = T ^ 2 := scale_sqrt_mul_sqrt' k
    have hR₂ : σ * Real.log (k : ℝ) ≤ 3 * T ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_right hU hL
      have h₂ := mul_le_mul_of_nonneg_left hLog (show 0 ≤ 3 * Real.sqrt T by positivity)
      exact h₁.trans (by simpa only [mul_assoc, hScale] using h₂)
    have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hR₃ : σ * 2 ≤ 6 * T ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_right hU (show 0 ≤ (2 : ℝ) by norm_num)
      have h₂ : Real.sqrt T ≤ T ^ 2 := by
        have hK := Real.sqrt_le_sqrt hk₁
        rw [Real.sqrt_one] at hK
        have h := mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg T)
        rwa [mul_one, hScale] at h
      linarith only [h₁, h₂]
    have hC : B + 18 ≤ 192 * B ^ 3 := by
      have h₁ := le_self_pow₀ hB (by decide : (3 : ℕ) ≠ 0)
      have h₂ := one_le_pow₀ (n := 3) hB
      linarith only [h₁, h₂]
    have hHH : T ^ 2 ≤ H := le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
    have hE : σ * (M + 1 + R) = σ * M + σ * (3 * Real.sqrt ((i + 1 : ℕ) : ℝ)) +
        σ * Real.log (k : ℝ) + σ * 2 := by dsimp only [R, r]; ring
    rw [hE, hSM]
    exact (show B * H + σ * (3 * Real.sqrt ((i + 1 : ℕ) : ℝ)) + σ * Real.log (k : ℝ) + σ * 2 ≤ (B + 18) * H
      by linarith only [hR₁, hR₂, hR₃, hHH]).trans (mul_le_mul_of_nonneg_right hC hH)
  have hSub : E ∩ {X | ∃ t ∈ onScaleInterval k 4,
      X i t < -(192 * B ^ 3) * onScaleRankHeight i - (192 * B ^ 3) * T ^ 2} ⊆
      E ∩ extractBlock a b 0 i ⁻¹' F := by
    rintro X ⟨hX, s, hs, hZ⟩
    let u := unitTimeOfInterval a b hab ⟨s, hs⟩
    have hTime : physicalTime a b u = s := physicalTime_unitTimeOfInterval hab ⟨s, hs⟩
    refine ⟨hX, ⟨u, ?_⟩⟩
    simp only [extractBlock, zero_add, Fin.val_last, ContinuousMap.comp_apply, hTime]
    linarith only [hSig, hZ, show 192 * B ^ 3 * H = 192 * B ^ 3 * onScaleRankHeight i + 192 * B ^ 3 * T ^ 2 by
      dsimp only [H]; ring]
  refine (measure_mono hSub).trans ?_
  rw [((hG.2.2 a b 0 i hab).2 F hF).2 E hEM]
  have hBound : ∀ᵐ X ∂μ.restrict E, avoidanceBlockMeasure 1 a b 0 i X F ≤ ENNReal.ofReal (2 * ε) := by
    filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hEM),
      ae_restrict_of_ae hG.2.1, ae_restrict_of_ae (hG.2.2 a b 0 i hab).1] with X hX hO hP
    have hEnd (t : ℝ) (ht : t ∈ onScaleEndpoints k 4) (j : Fin (i + 1)) : -M ≤ X j.val t / σ := by
      have hBtr := (hX.1 i hi t ht).1
      have hh : StrictAnti (fun j : Fin (i + 1) => X j.val t) :=
        Fin.strictAnti_iff_succ_lt.mpr fun j => hO j.val t
      have hV : X i t ≤ X j.val t := hh.antitone (Fin.le_last j)
      have hA : -(B * H) ≤ X j.val t := by dsimp only [H]; linarith only [hBtr, hV]
      dsimp only [M]; rw [← neg_div]
      exact div_le_div_of_nonneg_right hA hσ.le
    exact avoidanceBlockMeasure_bottom_pathLowerTail hab i hO hP
      (hEnd a (by simp [onScaleEndpoints, a, T])) (hEnd b (by simp [onScaleEndpoints, b, T]))
      (lt_add_one r) hε hε' hTail
  refine (lintegral_mono_ae hBound).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' prob_le_one

private theorem polyTallLowerLocation_estimate {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {B : ℝ} (hB : 1 ≤ B) :
    PolyTallRate μ B (fun k => tallPathLowerLocationEvent k (polyTallRank k) (192 * B ^ 3)) := by
  obtain ⟨C, hC, hSpec⟩ := exists_hermitianBridgeEigenMeasure_spectrumExcessTail
  refine ⟨2 * C, by positivity, 1 / 4, by norm_num, ?_⟩
  have hLog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSq := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hLog
  have hRate : Tendsto (fun k : ℕ => C * Real.exp (-(1 / 2) * (Real.log (k : ℝ)) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (hSq.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))).const_mul C
  have hLogSqrt : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 1 (by norm_num)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h, eventually_ge_atTop (1 : ℕ)] with k hk h₁
    change ‖(Real.log (k : ℝ)) ^ (1 : ℝ)‖ ≤ 1 * ‖(k : ℝ) ^ (1 / 2 : ℝ)‖ at hk
    rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast h₁)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hk
    rwa [Real.sqrt_eq_rpow]
  filter_upwards [hLog.eventually_ge_atTop (4 * (polyD : ℝ) + 4),
    hRate.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4), hLogSqrt,
    eventually_ge_atTop (1 : ℕ)] with k hCut hBudget hL hk
  let N := polyTallRank k
  let u := Real.log (k : ℝ)
  let ε := C * Real.exp (-u ^ 2 / 2)
  let E := boundaryTallRectangleEvent N k 4 B (polyTallAspect k)
  let I (i : Fin N) := E ∩ {X | ∃ t ∈ onScaleInterval k 4,
    X i.val t < -(192 * B ^ 3) * onScaleRankHeight i.val - (192 * B ^ 3) * onScaleTime k ^ 2}
  have hkPos : 0 < k := by omega
  have hR : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hk)
  have hε : 0 < ε := mul_pos hC (Real.exp_pos _)
  have hε' : ε < 1 / 4 := by
    dsimp only [ε, u]
    rw [show -(Real.log (k : ℝ)) ^ 2 / 2 = -(1 / 2) * (Real.log (k : ℝ)) ^ 2 by ring]
    exact hBudget
  have hEach (i : Fin N) : μ (I i) ≤ ENNReal.ofReal (2 * ε) := by
    apply polyLowerLocation_path hG hkPos i.isLt hB hL hε hε'
    refine (hSpec (i.val + 1) u hR).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by have hn := Nat.cast_nonneg (α := ℝ) (i.val + 1); dsimp only [u]; linarith only [hn])) hC.le
  have hSub : E \ tallPathLowerLocationEvent k N (192 * B ^ 3) ⊆ ⋃ i : Fin N, I i := by
    rintro X ⟨hX, hBad⟩
    change ¬ ∀ i < N, ∀ t ∈ onScaleInterval k 4,
      -(192 * B ^ 3) * onScaleRankHeight i - (192 * B ^ 3) * onScaleTime k ^ 2 ≤ X i t at hBad
    push_neg at hBad
    obtain ⟨i, hi, t, ht, hZ⟩ := hBad
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hX, t, ht, hZ⟩
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ I).trans
    ((Finset.sum_le_sum fun i _ => hEach i).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  have hNle : (N : ℝ) ≤ (k : ℝ) ^ polyD := by exact_mod_cast polyTallRank_le_pow hk
  have hExp : (k : ℝ) ^ polyD ≤ Real.exp (u ^ 2 / 4) := by
    have hPow : (k : ℝ) ^ polyD = Real.exp ((polyD : ℝ) * u) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hkR, mul_comm]
    rw [hPow]
    apply Real.exp_le_exp.mpr
    nlinarith only [hCut, hR]
  calc
    (N : ℝ) * (2 * ε) ≤ Real.exp (u ^ 2 / 4) * (2 * ε) :=
      mul_le_mul_of_nonneg_right (hNle.trans hExp) (by positivity)
    _ = 2 * C * Real.exp (-(1 / 4) * u ^ 2) := by
      dsimp only [ε]
      rw [show Real.exp (u ^ 2 / 4) * (2 * (C * Real.exp (-u ^ 2 / 2))) =
        2 * C * (Real.exp (u ^ 2 / 4) * Real.exp (-u ^ 2 / 2)) by ring, ← Real.exp_add]
      congr 2; ring

private theorem polyTallAiryReferenceBand_exponential
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    ∃ c > 0, ∀ {D : ℝ}, 0 ≤ D → ∀ᶠ k : ℕ in atTop,
      ((A : Measure Ensemble).map scaledParabolicAiry)
        (tallAiryReferenceBand (polyTallRank k + 1) (max 1 (D * onScaleTime k)) ((Real.log (k : ℝ)) ^ 2))ᶜ ≤
          ENNReal.ofReal (Real.exp (-c * (Real.log (k : ℝ)) ^ 2)) := by
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  obtain ⟨B, C, c, hB, hC, hc, hTail⟩ := airyReferenceDeviation_path hA hAG
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro D hD
  have hLog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (max 2 (B * ((polyD : ℝ) + 3))),
    eventually_poly_mul_exp_neg_log_sq_le hc (2 * C * (D + 1)) (polyD + 1),
    eventually_ge_atTop (2 : ℕ)] with k hL hAbs hk2
  have hkPos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
  let T := max 1 (D * onScaleTime k)
  let r := Real.log (k : ℝ)
  let n := polyTallRank k + 1
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hL
  have hrB : B * ((polyD : ℝ) + 3) ≤ r := (le_max_right _ _).trans hL
  have hr : 0 ≤ r := by linarith only [hr2]
  have hT : 1 ≤ T := le_max_left _ _
  have hBound (i : Fin n) : B * Real.log ((i : ℝ) + 2) ≤ r ^ 2 := by
    have hNi : (i : ℝ) ≤ (k : ℝ) ^ polyD := by
      have hI : i.val ≤ polyTallRank k := Nat.le_of_lt_succ i.isLt
      exact (by exact_mod_cast hI : (i : ℝ) ≤ (polyTallRank k : ℝ)).trans (by exact_mod_cast polyTallRank_le_pow hkPos)
    have hArg : (i : ℝ) + 2 ≤ (k : ℝ) ^ (polyD + 2) := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ polyD := one_le_pow₀ hk1
      have h12 : (1 : ℝ) + (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [h2]
      calc
        (i : ℝ) + 2 ≤ (k : ℝ) ^ polyD + (k : ℝ) ^ polyD * (k : ℝ) := by nlinarith only [hNi, h1, h2]
        _ = (k : ℝ) ^ polyD * (1 + (k : ℝ)) := by ring
        _ ≤ (k : ℝ) ^ polyD * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h12 (zero_le_one.trans h1)
        _ = (k : ℝ) ^ (polyD + 2) := (pow_add _ _ _).symm
    have hLogi := (Real.log_le_log (by positivity : 0 < (i : ℝ) + 2) hArg).trans_eq (Real.log_pow _ _)
    push_cast at hLogi
    nlinarith only [hLogi, hrB, hr, hB]
  let E (i : Fin n) := {X : Ensemble | ∃ t ∈ Icc (-T) T,
    r ^ 2 * airyRankScale i.val < |airyReferenceResidual i.val t X|}
  have hAiryLe (i : ℕ) : airyRankScale i ≤ 1 := by
    unfold airyRankScale
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
      (by norm_num : (0 : ℝ) < 1) (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) i)) (by norm_num : -(1 / 3 : ℝ) ≤ 0)
  have hSub : (tallAiryReferenceBand n T (r ^ 2))ᶜ ⊆ ⋃ i : Fin n, E i := by
    intro X hX
    change ¬ ∀ i < n, ∀ t ∈ Icc (-T) T, |X i t - airyReferenceHeight i t| ≤ r ^ 2 at hX
    push_neg at hX
    obtain ⟨i, hi, t, ht, hX⟩ := hX
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, t, ht, (mul_le_of_le_one_right (sq_nonneg r) (hAiryLe i)).trans_lt hX⟩
  have hEach (i : Fin n) : μ (E i) ≤ ENNReal.ofReal (C * T * Real.exp (-c * r ^ 2)) :=
    hTail i.val T (r ^ 2) hT (hBound i)
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ E).trans ?_)
  refine (Finset.sum_le_sum fun i _ => hEach i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hT' : T ≤ (D + 1) * (k : ℝ) := by
    have hK : onScaleTime k ≤ (k : ℝ) := by
      simpa only [onScaleTime, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ) / 3 ≤ 1)
    exact max_le (by nlinarith only [hk1, mul_nonneg hD hkR.le]) (by nlinarith only [mul_le_mul_of_nonneg_left hK hD])
  have hN : (n : ℝ) ≤ 2 * (k : ℝ) ^ polyD := by
    have h1 : (polyTallRank k : ℝ) ≤ (k : ℝ) ^ polyD := by exact_mod_cast polyTallRank_le_pow hkPos
    dsimp only [n]; push_cast; linarith only [h1, one_le_pow₀ hk1 (n := polyD)]
  have hNE : (n : ℝ) * (C * T * Real.exp (-c * r ^ 2)) ≤
      (2 * C * (D + 1)) * (k : ℝ) ^ (polyD + 1) * Real.exp (-c * r ^ 2) := by
    calc
      (n : ℝ) * (C * T * Real.exp (-c * r ^ 2))
        ≤ (2 * (k : ℝ) ^ polyD) * (C * ((D + 1) * (k : ℝ)) * Real.exp (-c * r ^ 2)) :=
          mul_le_mul hN (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' hC.le) (Real.exp_nonneg _))
            (by positivity) (by positivity)
      _ = (2 * C * (D + 1)) * ((k : ℝ) ^ polyD * (k : ℝ)) * Real.exp (-c * r ^ 2) := by ring
      _ = (2 * C * (D + 1)) * (k : ℝ) ^ (polyD + 1) * Real.exp (-c * r ^ 2) := by rw [← pow_succ]
  exact hNE.trans hAbs

private def polyAiryDepth : ℝ := (2 : ℝ) ^ (-(7 / 6 : ℝ)) * (3 * Real.pi) ^ (2 / 3 : ℝ)

private theorem polyAiryDepth_pos : 0 < polyAiryDepth := by unfold polyAiryDepth; positivity

private theorem polyAiryDepth_cube : 16 * polyAiryDepth ^ 3 / Real.sqrt 2 = 9 * Real.pi ^ 2 := by
  have hTwo : ((2 : ℝ) ^ (-(7 / 6 : ℝ))) ^ 3 = (2 : ℝ) ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hPi : ((3 * Real.pi) ^ (2 / 3 : ℝ)) ^ 3 = (3 * Real.pi) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h : (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h, Real.rpow_natCast]
  have hS : (2 : ℝ) ^ (-(7 / 2 : ℝ)) / Real.sqrt 2 = (1 : ℝ) / 16 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      show -(7 / 2 : ℝ) - 1 / 2 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
    norm_num
  unfold polyAiryDepth
  rw [mul_pow, hTwo, hPi]
  calc
    _ = 16 * ((2 : ℝ) ^ (-(7 / 2 : ℝ)) / Real.sqrt 2) * (3 * Real.pi) ^ 2 := by ring
    _ = _ := by rw [hS]; ring

private theorem polyTallAirySupersolution_exponential
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    ∃ c > 0, ∀ {B : ℝ}, 1 ≤ B → ∀ᶠ k : ℕ in atTop, ∃ ν : ProbabilityMeasure Ensemble,
      HasBrownianGibbs 1 (ν : Measure Ensemble) ∧
      (ν : Measure Ensemble) (tallAirySupersolutionBand (polyTallRank k + 1) k B)ᶜ ≤
        ENNReal.ofReal (Real.exp (-c * (Real.log (k : ℝ)) ^ 2)) := by
  obtain ⟨c, hc, hWindow⟩ := polyTallAiryReferenceBand_exponential hA hAG
  refine ⟨c, hc, ?_⟩
  intro B hB
  let σ := polyAiryDepth * B
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hσ : 0 < σ := mul_pos polyAiryDepth_pos hB'
  let D := 4 * σ ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hShiftErr : ∀ᶠ k : ℕ in atTop, 2 * (σ⁻¹ * (Real.log (k : ℝ)) ^ 2) ≤ onScaleTime k ^ 2 := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 2 / 3) 2 (by norm_num)).bound (half_pos hσ)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with k hk
    change ‖(Real.log (k : ℝ)) ^ (2 : ℝ)‖ ≤ σ / 2 * ‖(k : ℝ) ^ (2 / 3 : ℝ)‖ at hk
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hk
    change (Real.log (k : ℝ)) ^ 2 ≤ σ / 2 * (k : ℝ) ^ (2 / 3 : ℝ) at hk
    rw [← onScaleTime_sq] at hk
    have h1 := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * σ⁻¹ by positivity)
    rwa [show 2 * σ⁻¹ * (σ / 2 * onScaleTime k ^ 2) = onScaleTime k ^ 2 by field_simp, mul_assoc] at h1
  filter_upwards [hWindow hD, hShiftErr, eventually_gt_atTop (0 : ℕ)] with k hWin hε hk
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  let T := onScaleTime k
  let ε := σ⁻¹ * (Real.log (k : ℝ)) ^ 2
  let b := B * T ^ 2 + 16 * T ^ 2 * σ ^ 3 / Real.sqrt 2 + ε
  let F := affineShift 0 b ∘ parabolicRescale σ
  have hFm : Measurable F := (measurable_affineShift 0 b).comp (measurable_parabolicRescale σ)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  let ν : ProbabilityMeasure Ensemble := ⟨μ.map F, Measure.isProbabilityMeasure_map hFm.aemeasurable⟩
  refine ⟨ν, ?_, ?_⟩
  · change HasBrownianGibbs 1 (μ.map F)
    rw [← Measure.map_map (measurable_affineShift _ _) (measurable_parabolicRescale _)]
    exact (hAG.parabolic_rescale hσ).add_affine 0 b
  · let E := tallAiryReferenceBand (polyTallRank k + 1) (max 1 (D * T)) ((Real.log (k : ℝ)) ^ 2)
    let Q := tallAirySupersolutionBand (polyTallRank k + 1) k B
    have hGood : E ⊆ F ⁻¹' Q := by
      intro X hX i hi t ht
      have ht' : |t| ≤ 4 * T := abs_le.mpr ⟨by simpa [T, onScaleInterval, neg_mul] using ht.1, ht.2⟩
      have htime : σ ^ 2 * t ∈ Icc (-(max 1 (D * T))) (max 1 (D * T)) := by
        rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg (sq_nonneg σ)]
        exact (mul_le_mul_of_nonneg_left ht' (sq_nonneg σ)).trans
          (by convert le_max_right 1 (D * T) using 1; dsimp [D]; ring)
      have hRes := abs_le.mp (hX i hi (σ ^ 2 * t) htime)
      have hRes₁ := mul_le_mul_of_nonneg_left hRes.1 (inv_nonneg.mpr hσ.le)
      have hRes₂ := mul_le_mul_of_nonneg_left hRes.2 (inv_nonneg.mpr hσ.le)
      have hP : σ⁻¹ * airyReferenceHeight i (σ ^ 2 * t) =
          -(σ ^ 3 * t ^ 2 / Real.sqrt 2) - B⁻¹ * onScaleRankHeight i := by
        have hD' : σ⁻¹ * polyAiryDepth = B⁻¹ := by
          change (polyAiryDepth * B)⁻¹ * polyAiryDepth = B⁻¹
          field_simp [polyAiryDepth_pos.ne', hB'.ne']
        have hT' : σ⁻¹ * ((σ ^ 2 * t) ^ 2 / Real.sqrt 2) = σ ^ 3 * t ^ 2 / Real.sqrt 2 := by
          field_simp [hσ.ne', show Real.sqrt 2 ≠ 0 by positivity]
        unfold airyReferenceHeight onScaleRankHeight
        rw [mul_sub, mul_neg, hT', ← mul_assoc]
        change _ - (σ⁻¹ * polyAiryDepth) * ((i : ℝ) + 1) ^ (2 / 3 : ℝ) = _
        rw [hD']
      rw [mul_sub, hP] at hRes₁ hRes₂
      have hParab : σ ^ 3 * t ^ 2 / Real.sqrt 2 ≤ 16 * T ^ 2 * σ ^ 3 / Real.sqrt 2 := by
        have h₂ := pow_le_pow_left₀ (abs_nonneg t) ht' 2
        rw [sq_abs] at h₂
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        have hh := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hσ.le 3)
        nlinarith only [hh]
      have hNon : 0 ≤ σ ^ 3 * t ^ 2 / Real.sqrt 2 := by positivity
      have hC' : 16 * σ ^ 3 / Real.sqrt 2 ≤ 144 * B ^ 3 := by
        have hEq : 16 * σ ^ 3 / Real.sqrt 2 = (16 * polyAiryDepth ^ 3 / Real.sqrt 2) * B ^ 3 := by
          dsimp [σ]; rw [mul_pow]; ring
        rw [hEq, polyAiryDepth_cube]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB'.le 3)
        have hSq := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
        linarith only [hSq]
      have hScale : 16 * T ^ 2 * σ ^ 3 / Real.sqrt 2 ≤ 144 * B ^ 3 * T ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hC' (sq_nonneg T)
        rwa [show 16 * σ ^ 3 / Real.sqrt 2 * T ^ 2 = 16 * T ^ 2 * σ ^ 3 / Real.sqrt 2 by ring] at h
      have hB₃ := one_le_pow₀ hB (n := 3)
      have hL := mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide : (3 : ℕ) ≠ 0)) (sq_nonneg T)
      have hOne := mul_le_mul_of_nonneg_right hB₃ (sq_nonneg T)
      change 2 * ε ≤ T ^ 2 at hε
      change B * T ^ 2 - B⁻¹ * onScaleRankHeight i ≤ affineShift 0 b (parabolicRescale σ X) i t ∧
        affineShift 0 b (parabolicRescale σ X) i t ≤ 147 * B ^ 3 * T ^ 2 - B⁻¹ * onScaleRankHeight i
      simp only [affineShift_apply, parabolicRescale_apply, zero_mul, zero_add]
      dsimp [b]
      constructor
      · nlinarith only [hRes₁, hParab]
      · nlinarith only [hRes₂, hScale, hL, hOne, hε, hNon, mul_nonneg (pow_nonneg hB'.le 3) (sq_nonneg T)]
    change μ.map F Qᶜ ≤ _
    rw [Measure.map_apply hFm (isClosed_tallAirySupersolutionBand _ _ _).measurableSet.compl]
    exact (measure_mono (compl_subset_compl.mpr hGood)).trans hWin

private theorem polyTallUpperLocation_estimate {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B : ℝ} (hB : 1 ≤ B) :
    PolyTallRate μ B (fun k => tallPathUpperLocationEvent k (polyTallRank k) (192 * B ^ 3)) := by
  obtain ⟨c, hc, hSupAll⟩ := polyTallAirySupersolution_exponential hA hAG
  refine ⟨2, by norm_num, c, hc, ?_⟩
  have hLog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSq := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hLog
  have hRate : Tendsto (fun k : ℕ => Real.exp (-c * (Real.log (k : ℝ)) ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hSq.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  filter_upwards [hSupAll hB, hRate.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℕ)] with k hSup hBudget hk
  obtain ⟨ν, hν, hBand⟩ := hSup
  let N := polyTallRank k
  let m := N - 1
  let T := onScaleTime k
  let a := -4 * T
  let b := 4 * T
  let L := polyTallAspect k
  let H := tallAirySupersolutionBand (N + 1) k B
  let D : Set Ensemble :=
    {Y | (∀ i < m + 1, ∀ t ∈ onScaleEndpoints k 4, B * T ^ 2 - B⁻¹ * onScaleRankHeight i ≤ Y i t) ∧
      (∀ t ∈ onScaleInterval k 4, B * T ^ 2 - B⁻¹ * onScaleRankHeight (m + 1) ≤ Y (m + 1) t)}
  let E := boundaryTallRectangleEvent N k 4 B L
  let ε := Real.exp (-c * (Real.log (k : ℝ)) ^ 2)
  let z (i : ℕ) := 192 * B ^ 3 * T ^ 2 - (192 * B ^ 3)⁻¹ * onScaleRankHeight i
  let F : Set (Block m) := {p | ∃ (i : Fin (m + 1)) (t : UnitTime), z i.val < p i t}
  have hN : 0 < N := polyTallRank_pos hk
  have hm : m + 1 = N := Nat.sub_add_cancel hN
  have hT : 0 < T := onScaleTime_pos hk
  have hab : a < b := by dsimp only [a, b]; linarith only [hT]
  have hEM : MeasurableSet[exteriorSigma 0 m a b] E := by
    dsimp only [E]; rw [← hm]
    exact measurableSet_boundaryTallRectangle_exterior m k (by norm_num)
  have hDM : MeasurableSet[exteriorSigma 0 m a b] D := by
    letI : MeasurableSpace Ensemble := exteriorSigma 0 m a b
    let S (i : ℕ) := B * T ^ 2 - B⁻¹ * onScaleRankHeight i
    have hA' (i : ℕ) : Measurable (fun X : Ensemble => X i a) :=
      measurable_eval_exterior 0 m i a b a (fun h => lt_irrefl _ h.2.1)
    have hB' (i : ℕ) : Measurable (fun X : Ensemble => X i b) :=
      measurable_eval_exterior 0 m i a b b (fun h => lt_irrefl _ h.2.2)
    have hW (t : ℝ) : Measurable (fun X : Ensemble => X (m + 1) t) :=
      measurable_eval_exterior 0 m (m + 1) a b t (fun h => by have := h.1.2; omega)
    have hWall : MeasurableSet {Y : Ensemble | ∀ t ∈ onScaleInterval k 4, S (m + 1) ≤ Y (m + 1) t} := by
      simpa only [sub_nonpos] using measurableSet_forall_continuous_nonpos_on (onScaleInterval k 4)
        (fun (X : Ensemble) t => S (m + 1) - X (m + 1) t)
        (fun X => continuous_const.sub (X (m + 1)).continuous)
        (fun t => measurable_const.sub (hW t))
    have hEq : D = (⋂ i : Fin (m + 1), {Y : Ensemble | S i.val ≤ Y i.val a} ∩ {Y : Ensemble | S i.val ≤ Y i.val b}) ∩
        {Y : Ensemble | ∀ t ∈ onScaleInterval k 4, S (m + 1) ≤ Y (m + 1) t} := by
      ext Y; simp only [D, S, mem_inter_iff, mem_setOf_eq, mem_iInter]
      have hT' (i : ℕ) : (∀ t ∈ onScaleEndpoints k 4, S i ≤ Y i t) ↔ S i ≤ Y i a ∧ S i ≤ Y i b := by
        change (∀ t ∈ ({a, b} : Set ℝ), _) ↔ _; simp
      exact and_congr_left fun _ => ⟨fun h i => (hT' i).mp (h i i.isLt), fun h i hi => (hT' i).mpr (h ⟨i, hi⟩)⟩
    rw [hEq]
    exact (MeasurableSet.iInter fun i : Fin (m + 1) => (measurableSet_le measurable_const (hA' i.val)).inter
      (measurableSet_le measurable_const (hB' i.val))).inter hWall
  have hPhysMem (t : UnitTime) : physicalTime a b t ∈ onScaleInterval k 4 := by
    change -4 * T ≤ -4 * T + (4 * T - (-4 * T)) * (t : ℝ) ∧ -4 * T + (4 * T - (-4 * T)) * (t : ℝ) ≤ 4 * T
    constructor <;> nlinarith only [mul_nonneg hT.le t.2.1, mul_nonneg hT.le (sub_nonneg.mpr t.2.2)]
  have hDom : ∀ X ∈ E, ∀ Y ∈ D, TallBridgeExteriorLE a b m X Y := by
    intro X hX Y hY
    change X ∈ boundaryTallRectangleEvent N k 4 B L at hX
    rw [← hm] at hX
    refine ⟨fun i hi => ?_, fun t => (hX.2.1 _ (hPhysMem t)).2.trans (hY.2 _ (hPhysMem t))⟩
    have ha : a ∈ onScaleEndpoints k 4 := by simp [onScaleEndpoints, a, T]
    have hb : b ∈ onScaleEndpoints k 4 := by simp [onScaleEndpoints, b, T]
    exact ⟨(hX.1 i hi _ ha).2.trans (hY.1 i hi _ ha), (hX.1 i hi _ hb).2.trans (hY.1 i hi _ hb)⟩
  have hDprob : (1 : ℝ≥0∞) / 2 ≤ (ν : Measure Ensemble) D := by
    have hS : H ⊆ D := by
      intro Y hY
      refine ⟨fun i hi t ht => ?_, fun t ht => (hY (m + 1) (by omega) t ht).1⟩
      have htI : t ∈ onScaleInterval k 4 := by
        rcases (show t = -4 * T ∨ t = 4 * T by simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using ht)
          with rfl | rfl
        · exact ⟨le_rfl, by linarith only [hT]⟩
        · exact ⟨by linarith only [hT], le_rfl⟩
      exact (hY i (by omega) t htI).1
    have hP₀ : (ν : Measure Ensemble) Dᶜ ≤ ENNReal.ofReal (1 / 2) :=
      (measure_mono (compl_subset_compl.mpr hS)).trans (hBand.trans (ENNReal.ofReal_le_ofReal hBudget))
    rw [prob_compl_eq_one_sub (exteriorSigma_le _ _ _ _ _ hDM),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hP₀
    have hD₁ := tsub_le_iff_right.mp hP₀
    have h := tsub_le_iff_right.mpr (by simpa only [add_comm] using hD₁ : (1 : ℝ≥0∞) ≤ (ν : Measure Ensemble) D + 1 / 2)
    simpa only [one_div, ENNReal.one_sub_inv_two] using h
  have hF : MeasurableSet F := by
    apply IsOpen.measurableSet
    have hEq : F = ⋃ i : Fin (m + 1), ⋃ t : UnitTime, {p : Block m | z i.val < p i t} := by
      ext p; simp only [F, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact isOpen_iUnion fun i => isOpen_iUnion fun t =>
      isOpen_lt continuous_const ((continuous_eval_const t).comp (continuous_apply i))
  have hInc : ∀ ⦃p q : Block m⦄, (∀ i t, p i t ≤ q i t) → p ∈ F → q ∈ F := by
    rintro p q h ⟨i, t, hp⟩; exact ⟨i, t, hp.trans_le (h i t)⟩
  have hRef : (ν : Measure Ensemble) (extractBlock a b 0 m ⁻¹' F) ≤ ENNReal.ofReal ε := by
    refine (measure_mono ?_ : (ν : Measure Ensemble) (extractBlock a b 0 m ⁻¹' F) ≤ _).trans hBand
    rintro Y ⟨i, t, hY⟩ hGood
    have hV := (hGood i.val (by omega) _ (hPhysMem t)).2
    have hBR : B ≤ 192 * B ^ 3 := (le_self_pow₀ hB (by decide : (3 : ℕ) ≠ 0)).trans
      (by linarith only [one_le_pow₀ (n := 3) hB])
    have hInv : (192 * B ^ 3)⁻¹ ≤ B⁻¹ := inv_anti₀ (zero_lt_one.trans_le hB) hBR
    have hz : 147 * B ^ 3 * T ^ 2 - B⁻¹ * onScaleRankHeight i.val ≤ z i.val := by
      have hr : 0 ≤ onScaleRankHeight i.val := Real.rpow_nonneg (by positivity) _
      have hProd := mul_le_mul_of_nonneg_right hInv hr
      have hGap : 0 ≤ 45 * B ^ 3 * T ^ 2 := by positivity
      dsimp only [z]; linarith only [hProd, hGap]
    simp only [extractBlock, zero_add, ContinuousMap.comp_apply] at hY
    exact hY.not_ge (hV.trans hz)
  have hSub : E \ tallPathUpperLocationEvent k N (192 * B ^ 3) ⊆ E ∩ extractBlock a b 0 m ⁻¹' F := by
    rintro X ⟨hX, hBad⟩
    change ¬ ∀ i < N, ∀ s ∈ onScaleInterval k 4, X i s ≤ z i at hBad
    push_neg at hBad
    obtain ⟨i, hi, s, hs, hZ⟩ := hBad
    let u := unitTimeOfInterval a b hab ⟨s, hs⟩
    refine ⟨hX, ⟨⟨i, hi.trans_eq hm.symm⟩, u, ?_⟩⟩
    simpa only [extractBlock, zero_add, ContinuousMap.comp_apply, u, physicalTime_unitTimeOfInterval hab ⟨s, hs⟩] using hZ
  refine (measure_mono hSub).trans ((gibbs_restricted_increasing_le_reference
    hG hν hab m hEM hDM hDprob hDom hF hInc).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hRef _

/-- Completed tall rectangle estimate (Lemma 12.6) at polynomial aspect `q(k) = polyAspectBase k`. -/
theorem polyTallLocation_of_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B : ℝ} (hB : 1 ≤ B) :
    PolyTallRate μ B (fun k => completeTallRectangleEvent (polyTallRank k) k 4 (192 * B ^ 3) (polyTallAspect k)) := by
  obtain ⟨M₁, hM₁, c₁, hc₁, hLow⟩ := polyTallLowerLocation_estimate hG hB
  obtain ⟨M₂, hM₂, c₂, hc₂, hUp⟩ := polyTallUpperLocation_estimate hG hA hAG hB
  let c := min c₁ c₂
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, c, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [hLow, hUp] with k hL hU
  let N := polyTallRank k
  let D := 192 * B ^ 3
  let L := polyTallAspect k
  let E := boundaryTallRectangleEvent N k 4 B L
  have hD : B ≤ D := (le_self_pow₀ hB (by decide : (3 : ℕ) ≠ 0)).trans (by linarith only [one_le_pow₀ (n := 3) hB])
  have hLoc (i : ℕ) : tallRectangleLocation k i B ⊆ tallRectangleLocation k i D := by
    have hInv := inv_anti₀ (zero_lt_one.trans_le hB) hD
    have hi : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
    have hT := sq_nonneg (onScaleTime k)
    intro x hx
    exact ⟨(show -D * onScaleRankHeight i - D * onScaleTime k ^ 2 ≤ -B * onScaleRankHeight i - B * onScaleTime k ^ 2 by
        linarith only [mul_le_mul_of_nonneg_right hD hi, mul_le_mul_of_nonneg_right hD hT]).trans hx.1,
      hx.2.trans (show B * onScaleTime k ^ 2 - B⁻¹ * onScaleRankHeight i ≤ D * onScaleTime k ^ 2 - D⁻¹ * onScaleRankHeight i by
        linarith only [mul_le_mul_of_nonneg_right hD hT, mul_le_mul_of_nonneg_right hInv hi])⟩
  have hSub : E \ completeTallRectangleEvent N k 4 D L ⊆
      (E \ tallPathLowerLocationEvent k N D) ∪ (E \ tallPathUpperLocationEvent k N D) := by
    rintro X ⟨hX, hBad⟩
    by_cases h₁ : X ∈ tallPathLowerLocationEvent k N D
    · exact Or.inr ⟨hX, fun h₂ => hBad ⟨⟨fun i hi t ht => hLoc i (hX.1 i hi t ht),
        fun t ht => hLoc N (hX.2.1 t ht), hX.2.2⟩, fun i hi t ht => ⟨h₁ i hi t ht, h₂ i hi t ht⟩⟩⟩
    · exact Or.inl ⟨hX, h₁⟩
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hL hU).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hR (r : ℝ) (hr : c ≤ r) : Real.exp (-r * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (sq_nonneg _))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hR c₁ (min_le_left ..)) hM₁.le)
    (mul_le_mul_of_nonneg_left (hR c₂ (min_le_right ..)) hM₂.le)

/-! ### Part 2: Coarse 1/3-Hölder Estimate on Completed Polynomial Tall Rectangle -/

/-- Coarse `1/3`-Hölder event at polynomial aspect with constant `k^(polyD + 4)`. -/
def polyCoarseHolderEvent (k N : ℕ) (A : ℝ) : Set Ensemble :=
  {X | ∀ i < N, ∀ s ∈ onScaleInterval k A, ∀ t ∈ onScaleInterval k A, s < t →
    |X i t - X i s| ≤ (k : ℝ) ^ (polyD + 4) * (t - s) ^ (1 / 3 : ℝ)}

theorem polyCoarseHolderEvent_abs {k N : ℕ} {A : ℝ} {X : Ensemble}
    (h : X ∈ polyCoarseHolderEvent k N A) {i : ℕ} (hi : i < N)
    {s t : ℝ} (hs : s ∈ onScaleInterval k A) (ht : t ∈ onScaleInterval k A) :
    |X i t - X i s| ≤ (k : ℝ) ^ (polyD + 4) * |t - s| ^ (1 / 3 : ℝ) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · simpa only [abs_of_pos (sub_pos.mpr hst)] using h i hi s hs t ht hst
  · simp
  · simpa only [abs_sub_comm, abs_of_pos (sub_pos.mpr hts), abs_of_neg (sub_neg.mpr hts), neg_sub]
      using h i hi t ht s hs hts

private def polyCoarseExterior (k i : ℕ) : Set Ensemble :=
  {X | |X i (-4 * onScaleTime k)| ≤ (k : ℝ) ^ (polyD + 1) ∧
       |X i (4 * onScaleTime k)| ≤ (k : ℝ) ^ (polyD + 1) ∧
       ∀ t ∈ onScaleInterval k 4, X (i + 1) t ≤ (k : ℝ) ^ (polyD + 1)}

private theorem measurableSet_polyCoarseExterior (k i : ℕ) :
    MeasurableSet[exteriorSigma 0 i (-4 * onScaleTime k) (4 * onScaleTime k)] (polyCoarseExterior k i) := by
  let a := -4 * onScaleTime k
  let b := 4 * onScaleTime k
  letI : MeasurableSpace Ensemble := exteriorSigma 0 i a b
  have hA : Measurable (fun X : Ensemble => X i a) := measurable_eval_exterior 0 i i a b a (by simp)
  have hB : Measurable (fun X : Ensemble => X i b) := measurable_eval_exterior 0 i i a b b (by simp)
  have hW (t : ℝ) : Measurable (fun X : Ensemble => X (i + 1) t) :=
    measurable_eval_exterior 0 i (i + 1) a b t (fun h => by have := h.1.2; omega)
  have hw : MeasurableSet {X : Ensemble | ∀ t ∈ onScaleInterval k 4, X (i + 1) t ≤ (k : ℝ) ^ (polyD + 1)} := by
    simpa only [sub_nonpos] using measurableSet_forall_continuous_nonpos_on (onScaleInterval k 4)
      (fun (X : Ensemble) t => X (i + 1) t - (k : ℝ) ^ (polyD + 1))
      (fun X => (X (i + 1)).continuous.sub continuous_const)
      (fun t => (hW t).sub_const _)
  exact (measurableSet_le hA.abs measurable_const).inter ((measurableSet_le hB.abs measurable_const).inter hw)

/-- Coarse `1/3`-Hölder estimate on the completed polynomial-aspect tall rectangle. -/
theorem polyTallCoarseHolder_on_completed
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ℝ} (hA : A ∈ Ioo (0 : ℝ) 4) {B : ℝ} (hB : 1 ≤ B) :
    PolyTallRelativeRate μ B
      (fun k => completeTallRectangleEvent (polyTallRank k) k 4 (192 * B ^ 3) (polyTallAspect k))
      (fun k => polyCoarseHolderEvent k (polyTallRank k) A) := by
  obtain ⟨Q₀, hQ₀, C, hC, hH⟩ := exists_avoidingUnitBridge_bottom_holder_shifted
  let κ := (4 - A) / 8
  have hκ : 0 < κ := by dsimp only [κ]; linarith only [hA.2]
  have hκ' : κ < 1 / 2 := by dsimp only [κ]; linarith only [hA.1]
  refine ⟨C, hC, 1, zero_lt_one, ?_⟩
  let B₁ := 192 * B ^ 3
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  filter_upwards [
    eventually_ge_atTop (max 100 (⌈max Q₀ (max (8 * (18 * (1 + 4 / κ) + 2)) (4 * B₁))⌉₊)),
    eventually_poly_mul_exp_neg_k_le 1 polyD
  ] with k hkBig hAbs
  have hk100 : 100 ≤ k := (le_max_left _ _).trans hkBig
  have hkPos : 0 < k := by omega
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
  have hCeil : max Q₀ (max (8 * (18 * (1 + 4 / κ) + 2)) (4 * B₁)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hkBig)
  have hQ₀Le : Q₀ ≤ (k : ℝ) ^ (polyD + 1) :=
    ((le_max_left _ _).trans hCeil).trans (le_self_pow₀ hk1 (by omega))
  have hLarge : 8 * (18 * (1 + 4 / κ) + 2) ≤ (k : ℝ) ^ 2 :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans hCeil)).trans (le_self_pow₀ hk1 (by decide))
  have h4B₁ : 4 * B₁ ≤ (k : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hCeil)
  let N := polyTallRank k
  let T := onScaleTime k
  let a := -4 * T
  let b := 4 * T
  let D_len := b - a
  let d := Real.sqrt D_len
  let Q := (k : ℝ) ^ (polyD + 1)
  have hT : 0 < T := onScaleTime_pos hkPos
  have hD_len : D_len = 8 * T := by dsimp only [D_len, a, b]; ring
  have hD1 : 1 ≤ D_len := by rw [hD_len]; linarith only [one_le_onScaleTime hkPos]
  have hab : a < b := sub_pos.mp (zero_lt_one.trans_le hD1)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  have hd₁ : 1 ≤ d := by dsimp only [d]; exact Real.le_sqrt (by norm_num) (by positivity) |>.mpr (by simpa using hD1)
  have hdD : d ≤ D_len :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hD1, by nlinarith only [mul_nonneg (sub_nonneg.mpr hD1) (zero_le_one.trans hD1)]⟩
  have hNle : (N : ℝ) ≤ (k : ℝ) ^ polyD := by exact_mod_cast polyTallRank_le_pow hkPos
  -- Every completed tall rectangle lies in `polyCoarseExterior k i` for all `i < N`.
  have hExtSub {X : Ensemble} (hX : X ∈ completeTallRectangleEvent N k 4 B₁ (polyTallAspect k))
      {i : ℕ} (hi : i < N) : X ∈ polyCoarseExterior k i := by
    have ha : a ∈ onScaleInterval k 4 := ⟨le_rfl, by linarith only [hT]⟩
    have hb : b ∈ onScaleInterval k 4 := ⟨by linarith only [hT], le_rfl⟩
    have hU {j : ℕ} {t : ℝ} (hj : j ≤ N) (ht : t ∈ onScaleInterval k 4) : X j t ≤ B₁ * T ^ 2 := by
      have hLoc : X j t ∈ tallRectangleLocation k j B₁ := by
        rcases hj.lt_or_eq with h | rfl
        · exact hX.2 j h t ht
        · exact hX.1.2.1 t ht
      exact hLoc.2.trans (sub_le_self _ (mul_nonneg (inv_nonneg.mpr hB₁) (Real.rpow_nonneg (by positivity) _)))
    have hT2 : T ^ 2 ≤ (k : ℝ) := by
      rw [onScaleTime_sq]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
    have hRank : onScaleRankHeight i ≤ (k : ℝ) ^ polyD := by
      unfold onScaleRankHeight
      have hCount : (i : ℝ) + 1 ≤ (k : ℝ) ^ polyD :=
        (show (i : ℝ) + 1 ≤ (N : ℝ) by rw [← Nat.cast_add_one]; exact_mod_cast Nat.succ_le_of_lt hi).trans hNle
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) i] : (1 : ℝ) ≤ (i : ℝ) + 1)
        (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans (by simpa only [Real.rpow_one] using hCount)
    have hEnv : B₁ * (onScaleRankHeight i + T ^ 2) ≤ Q := by
      have hSum : onScaleRankHeight i + T ^ 2 ≤ 2 * (k : ℝ) ^ polyD := by
        have hKLe : (k : ℝ) ≤ (k : ℝ) ^ polyD := le_self_pow₀ hk1 polyD_pos.ne'
        linarith only [hRank, hT2, hKLe]
      calc
        B₁ * (onScaleRankHeight i + T ^ 2) ≤ B₁ * (2 * (k : ℝ) ^ polyD) := mul_le_mul_of_nonneg_left hSum hB₁
        _ = (2 * B₁) * (k : ℝ) ^ polyD := by ring
        _ ≤ (k : ℝ) * (k : ℝ) ^ polyD := mul_le_mul_of_nonneg_right (by linarith only [h4B₁, hB₁]) (by positivity)
        _ = Q := by dsimp only [Q]; rw [pow_succ']
    have hBT : B₁ * T ^ 2 ≤ Q := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)) hB₁).trans hEnv
    have hL (t : ℝ) (ht : t ∈ onScaleInterval k 4) : -Q ≤ X i t := by
      have hh := (hX.2 i hi t ht).1
      change -B₁ * onScaleRankHeight i - B₁ * T ^ 2 ≤ X i t at hh
      linarith only [hh, hEnv]
    exact ⟨abs_le.mpr ⟨hL _ ha, (hU hi.le ha).trans hBT⟩,
      abs_le.mpr ⟨hL _ hb, (hU hi.le hb).trans hBT⟩, fun _ ht => (hU (Nat.succ_le_of_lt hi) ht).trans hBT⟩
  -- Bound each rank `i < N` via `exists_avoidingUnitBridge_bottom_holder_shifted`.
  let H_hol := 18 * (Q + (Q + Q + 2 * Q) / κ) + 2 * Q
  have hH₀ : 0 ≤ H_hol := by dsimp only [H_hol, Q]; positivity
  have hCoef : d * H_hol ≤ (k : ℝ) ^ (polyD + 4) := by
    have hD' : D_len ≤ 8 * (k : ℝ) := by rw [hD_len]; exact mul_le_mul_of_nonneg_left (onScaleTime_le_natCast _) (by norm_num)
    have he : H_hol = (18 * (1 + 4 / κ) + 2) * Q := by dsimp only [H_hol, Q]; field_simp [hκ.ne']; ring
    have hMul := mul_le_mul_of_nonneg_right hLarge (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (polyD + 2))
    refine (mul_le_mul_of_nonneg_right (hdD.trans hD') hH₀).trans ?_
    rw [he]
    calc
      8 * (k : ℝ) * ((18 * (1 + 4 / κ) + 2) * (k : ℝ) ^ (polyD + 1))
        = 8 * (18 * (1 + 4 / κ) + 2) * (k : ℝ) ^ (polyD + 2) := by rw [pow_succ]; ring
      _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ (polyD + 2) := hMul
      _ = (k : ℝ) ^ (polyD + 4) := by rw [← pow_add]; congr 1; omega
  have hEach (i : Fin N) :
      μ (polyCoarseExterior k i.val ∩ {X | ∃ s ∈ onScaleInterval k A, ∃ t ∈ onScaleInterval k A, s < t ∧
        (k : ℝ) ^ (polyD + 4) * (t - s) ^ (1 / 3 : ℝ) < |X i.val t - X i.val s|}) ≤
        ENNReal.ofReal (C * Real.exp (-(k : ℝ))) := by
    let U := rankInteriorHolderFailure (Fin.last i.val) κ H_hol
    let S := normalizeTopBlock (m := i.val) a b 0
    let E_ext := polyCoarseExterior k i.val
    have hE : MeasurableSet[exteriorSigma 0 i.val a b] E_ext := measurableSet_polyCoarseExterior k i.val
    have hU : MeasurableSet U := (isOpen_rankInteriorHolderFailure ..).measurableSet
    have hSU : MeasurableSet (S ⁻¹' U) := (continuous_normalizeTopBlock a b 0 i.val).measurable hU
    have hT' (t : ℝ) (ht : t ∈ onScaleInterval k A) : t ∈ Icc a b ∧ κ ≤ (t - a) / D_len ∧ (t - a) / D_len ≤ 1 - κ := by
      have hP := mul_lt_mul_of_pos_right hA.2 hT
      refine ⟨⟨by dsimp only [a]; linarith only [ht.1, hP], by dsimp only [b]; linarith only [ht.2, hP]⟩, ?_, ?_⟩
      · apply (le_div_iff₀ (sub_pos.mpr hab)).mpr; dsimp only [κ, a, b]; nlinarith only [ht.1]
      · apply (div_le_iff₀ (sub_pos.mpr hab)).mpr; dsimp only [κ, a, b]; nlinarith only [ht.2]
    have hSub : E_ext ∩ {X | ∃ s ∈ onScaleInterval k A, ∃ t ∈ onScaleInterval k A, s < t ∧
        (k : ℝ) ^ (polyD + 4) * (t - s) ^ (1 / 3 : ℝ) < |X i.val t - X i.val s|} ⊆
        E_ext ∩ extractBlock a b 0 i.val ⁻¹' (S ⁻¹' U) := by
      rintro X ⟨hX, s, hs, t, ht, hst, hBad⟩
      obtain ⟨hsi, hSl, _⟩ := hT' s hs
      obtain ⟨hti, _, hTu⟩ := hT' t ht
      let u := unitTimeOfInterval a b hab ⟨s, hsi⟩
      let v := unitTimeOfInterval a b hab ⟨t, hti⟩
      have hu := physicalTime_unitTimeOfInterval hab ⟨s, hsi⟩
      have hv := physicalTime_unitTimeOfInterval hab ⟨t, hti⟩
      have huv : (v : ℝ) - (u : ℝ) = (t - s) / D_len := by
        dsimp only [u, v]; rw [unitTimeOfInterval_val, unitTimeOfInterval_val, ← sub_div]; congr 1; ring
      have hdif : 0 < (v : ℝ) - (u : ℝ) := by rw [huv]; exact div_pos (sub_pos.mpr hst) (sub_pos.mpr hab)
      refine ⟨hX, ⟨u, v, by simpa only [u, unitTimeOfInterval_val] using hSl, sub_pos.mp hdif,
        by simpa only [v, unitTimeOfInterval_val] using hTu, ?_⟩⟩
      simp only [S, normalizeTopBlock_apply, sub_zero, extractBlock, zero_add, Fin.val_last,
        ContinuousMap.comp_apply, u, v, hu, hv, ← sub_div, abs_div, huv]
      rw [abs_of_pos (show 0 < Real.sqrt (b - a) from hd)]
      apply (lt_div_iff₀ hd).mpr
      have hPow := Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hst.le) (sub_pos.mpr hab).le)
        (div_le_self (sub_nonneg.mpr hst.le) hD1) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hₚ := mul_le_mul_of_nonneg_left hPow (mul_nonneg hH₀ hd.le)
      have h := mul_le_mul_of_nonneg_right hCoef (Real.rpow_nonneg (sub_nonneg.mpr hst.le) (1 / 3 : ℝ))
      dsimp only [D_len]
      nlinarith only [hₚ, h, hBad]
    refine (measure_mono hSub).trans ?_
    rw [((hG.2.2 a b 0 i.val hab).2 _ hSU).2 E_ext hE]
    have hBound : ∀ᵐ X ∂μ.restrict E_ext, avoidanceBlockMeasure 1 a b 0 i.val X (S ⁻¹' U) ≤
        ENNReal.ofReal (C * Real.exp (-(k : ℝ))) := by
      filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hE),
        ae_restrict_of_ae (hG.2.2 a b 0 i.val hab).1] with X hX hP
      let f : UnitPath := d⁻¹ • (X (i.val + 1)).comp (physicalTime a b)
      have hf : normalizedFloor a b 0 i.val X = fun t => (f t : EReal) := by
        funext t; simp only [normalizedFloor, sub_zero, f, ContinuousMap.smul_apply, smul_eq_mul,
          ContinuousMap.comp_apply, div_eq_inv_mul, d, D_len]
      have hP' := normalizedTopBridge_pos hab 0 i.val X hP
      rw [hf] at hP'
      have hM (x : ℝ) (hx : |x| ≤ Q) : |x / d| ≤ Q := by
        rw [abs_div, abs_of_pos hd]; exact (div_le_self (abs_nonneg _) hd₁).trans hx
      have hx : |normalizedEndpoint a b 0 a i.val X (Fin.last i.val)| ≤ Q := by
        simpa only [normalizedEndpoint, Fin.val_last, sub_zero, d, D_len] using hM (X i.val a) hX.1
      have hy : |normalizedEndpoint a b 0 b i.val X (Fin.last i.val)| ≤ Q := by
        simpa only [normalizedEndpoint, Fin.val_last, sub_zero, d, D_len] using hM (X i.val b) hX.2.1
      have hW (t : UnitTime) : f t ≤ Q := by
        have ht : physicalTime a b t ∈ onScaleInterval k 4 := by
          have h := mul_le_mul_of_nonneg_left t.2.2 (sub_pos.mpr hab).le
          rw [physicalTime_apply]; exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hab).le t.2.1), by linarith only [h]⟩
        change d⁻¹ * X (i.val + 1) (physicalTime a b t) ≤ Q
        rw [← div_eq_inv_mul]; exact (div_le_iff₀ hd).mpr ((hX.2.2 _ ht).trans (le_mul_of_one_le_right (by positivity) hd₁))
      rw [← Measure.map_apply (continuous_normalizeTopBlock a b 0 i.val).measurable hU,
        avoidanceBlockMeasure_map_normalizeTopBlock hab, hf]
      refine (hH i.val _ _ f κ Q Q hκ hκ' (by positivity) (by positivity) hx hy hW hP' Q hQ₀Le).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
      have hiLe : ((i.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ polyD :=
        (show ((i.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.succ_le_of_lt i.isLt).trans hNle
      have hQsq : (k : ℝ) ^ (polyD + 1) * (k : ℝ) ^ (polyD + 1) = (k : ℝ) ^ (2 * polyD + 2) := by
        rw [← pow_add]; congr 1; omega
      have h100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
      have hKp1 : (k : ℝ) ^ polyD * (k : ℝ) ≤ (k : ℝ) ^ (2 * polyD + 2) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hk1 (by omega)
      have hK1 : (k : ℝ) ≤ (k : ℝ) ^ polyD := le_self_pow₀ hk1 polyD_pos.ne'
      have hPow1 : (1 : ℝ) ≤ (k : ℝ) ^ polyD := one_le_pow₀ hk1
      have hDom : 96 * (k : ℝ) ^ polyD ≤ Q ^ 2 := by
        dsimp only [Q]; rw [sq, hQsq]
        have h1 : 96 * (k : ℝ) ^ polyD ≤ (k : ℝ) ^ polyD * (k : ℝ) := by nlinarith only [h100, hPow1]
        exact h1.trans hKp1
      nlinarith only [hiLe, hK1, hDom]
    exact (lintegral_mono_ae hBound).trans (by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_of_le_one_right' prob_le_one)
  let E := boundaryTallRectangleEvent N k 4 B (polyTallAspect k) ∩ completeTallRectangleEvent N k 4 B₁ (polyTallAspect k)
  have hSub : E \ polyCoarseHolderEvent k N A ⊆
      ⋃ i : Fin N, polyCoarseExterior k i.val ∩ {X | ∃ s ∈ onScaleInterval k A, ∃ t ∈ onScaleInterval k A, s < t ∧
        (k : ℝ) ^ (polyD + 4) * (t - s) ^ (1 / 3 : ℝ) < |X i.val t - X i.val s|} := by
    rintro X ⟨hX, hBad⟩
    change ¬ ∀ i < N, ∀ s ∈ onScaleInterval k A, ∀ t ∈ onScaleInterval k A, s < t →
      |X i t - X i s| ≤ (k : ℝ) ^ (polyD + 4) * (t - s) ^ (1 / 3 : ℝ) at hBad
    push_neg at hBad
    obtain ⟨i, hi, s, hs, t, ht, hst, hgt⟩ := hBad
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hExtSub hX.2 hi, s, hs, t, ht, hst, hgt⟩
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => hEach i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : (N : ℝ) * (C * Real.exp (-(k : ℝ))) ≤ C * (1 * (k : ℝ) ^ polyD * Real.exp (-(k : ℝ))) := by
    have := mul_le_mul_of_nonneg_right hNle (mul_nonneg hC.le (Real.exp_nonneg (-(k : ℝ))))
    linarith only [this]
  rw [neg_one_mul]
  exact h1.trans (mul_le_mul_of_nonneg_left hAbs hC.le)

/-! ### Part 3: Poly-mesh Helpers & First Hölder at Polynomial Aspect (Lemma 14.1) -/

theorem polyMeshPoint_mem {k : ℕ} (hk : 0 < k) {A : ℝ} {p : ℤ}
    (hp : p ∈ meshIndices (polyMeshSize k) A) :
    meshPoint (polyMeshSize k) k p ∈ onScaleInterval k A := by
  have he := (mem_parabolicMesh (polyMeshSize_pos hk) hk _).mp ⟨p, hp, rfl⟩
  have h := abs_le.mp he.1
  exact ⟨by linarith only [h.1], h.2⟩

theorem polyMeshPoint_scaled_mem {k : ℕ} (hk : 0 < k) {A : ℝ} {p : ℤ}
    (hp : p ∈ meshIndices (polyMeshSize k) A) :
    (p : ℝ) * polyMeshSize k ∈ Icc (-A) A := by
  have hq := onScaleTime_pos hk
  have h := polyMeshPoint_mem hk hp
  change -A * onScaleTime k ≤ (p : ℝ) * (polyMeshSize k * onScaleTime k) ∧
    (p : ℝ) * (polyMeshSize k * onScaleTime k) ≤ A * onScaleTime k at h
  rw [← mul_assoc] at h
  exact ⟨le_of_mul_le_mul_right h.1 hq, le_of_mul_le_mul_right h.2 hq⟩

theorem polyMesh_card_le {k : ℕ} (hk : 0 < k) {A : ℝ} (hA : A ∈ Icc (0 : ℝ) 4) :
    ((meshIndices (polyMeshSize k) A).card : ℝ) ≤ 9 * (k : ℝ) ^ polyMeshExp := by
  let ε := polyMeshSize k
  have hε := polyMeshSize_pos hk
  have hF : 0 ≤ ⌊A / ε⌋ := Int.floor_nonneg.mpr (div_nonneg hA.1 hε.le)
  have hcard := Int.card_Icc_of_le (a := -⌊A / ε⌋) (b := ⌊A / ε⌋) (by omega)
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hcard
  push_cast at hcast
  have hCount : ((meshIndices ε A).card : ℝ) ≤ 2 * (A / ε) + 1 := by
    change ((Finset.Icc (-⌊A / ε⌋) ⌊A / ε⌋).card : ℝ) ≤ _
    linarith only [hcast, Int.floor_le (A / ε)]
  have hInv : ε⁻¹ = (k : ℝ) ^ polyMeshExp := by
    dsimp only [ε, polyMeshSize]
    rw [Real.rpow_neg (Nat.cast_nonneg _), inv_inv, Real.rpow_natCast]
  have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hP : 1 ≤ (k : ℝ) ^ polyMeshExp := one_le_pow₀ hk₁
  have hB : 2 * (A / ε) + 1 ≤ 9 * (k : ℝ) ^ polyMeshExp := by
    rw [div_eq_mul_inv, hInv]
    nlinarith only [mul_le_mul_of_nonneg_right hA.2 (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) polyMeshExp), hP]
  exact hCount.trans hB

private def polyPhysicalHolderAllowance (k i : ℕ) (L d : ℝ) : ℝ :=
  (L ^ tallRectangleChi / 2) * onScaleTime (max (i + 1) k) * d +
    (63 / 16) * Real.sqrt ((max (i + 1) k : ℕ) * d) + (k : ℝ) ^ (-(polyD + 2 : ℝ))

private def polyMeshHolderEvent (k N : ℕ) (L A : ℝ) : Set Ensemble :=
  {X | ∀ i < N, ∀ p ∈ meshIndices (polyMeshSize k) A, ∀ q ∈ meshIndices (polyMeshSize k) A,
    |X i (meshPoint (polyMeshSize k) k q) - X i (meshPoint (polyMeshSize k) k p)| ≤
      polyPhysicalHolderAllowance k i L |meshPoint (polyMeshSize k) k q - meshPoint (polyMeshSize k) k p|}

private theorem polyFirstHolderPhysical_eq {k : ℕ} (hk : 0 < k) (i : ℕ) (L D u : ℝ) :
    onScaleTime k ^ 2 * tallFirstHolderBound k i L D u =
      L ^ tallRectangleChi * onScaleTime (max (i + 1) k) * |u * onScaleTime k| +
        4 * Real.sqrt ((max (i + 1) k : ℕ) * |u * onScaleTime k|) + onScaleTime k ^ 2 * (k : ℝ) ^ (-D) := by
  let T := onScaleTime k
  let n := max (i + 1) k
  let r := (n : ℝ) / (k : ℝ)
  have hT : 0 < T := onScaleTime_pos hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hR : r ^ (1 / 3 : ℝ) = onScaleTime n / T := Real.div_rpow (Nat.cast_nonneg _) hk'.le _
  have hScale := scale_sqrt_mul_sqrt' k
  have hBrown : T ^ 2 * Real.sqrt r * Real.sqrt |u| = Real.sqrt ((n : ℝ) * |u * T|) := by
    rw [abs_mul, abs_of_pos hT, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (abs_nonneg _),
      show r = (n : ℝ) / (k : ℝ) from rfl, Real.sqrt_div (Nat.cast_nonneg _), ← hScale]
    dsimp only [T]
    field_simp [(Real.sqrt_pos_of_pos hk').ne']
  simp only [tallFirstHolderBound, abs_mul]
  have hBrown' : T ^ 2 * Real.sqrt r * Real.sqrt |u| = Real.sqrt ((n : ℝ) * (|u| * T)) := by
    simpa only [abs_mul, abs_of_pos hT] using hBrown
  change T ^ 2 * (L ^ tallRectangleChi * r ^ (1 / 3 : ℝ) * |u| + 4 * Real.sqrt r * Real.sqrt |u| + (k : ℝ) ^ (-D)) =
    L ^ tallRectangleChi * onScaleTime n * (|u| * |T|) + 4 * Real.sqrt ((n : ℝ) * (|u| * |T|)) + T ^ 2 * (k : ℝ) ^ (-D)
  rw [abs_of_pos hT, hR, ← hBrown']
  field_simp [hT.ne']

/-- First Hölder estimate (Lemma 14.1) with padding `k^(-polyD)` at polynomial aspect `q(k) = polyAspectBase k`. -/
theorem polyTallFirstHolder_of_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B : ℝ} (hB : 1 ≤ B) :
    PolyTallRate μ B (fun k => tallFirstHolderEvent k (polyTallRank k) (polyTallAspect k) (polyD : ℝ) (tallHolderTime 0)) := by
  let a := tallHolderTime 0
  have hA₀ := tallHolderTime_bounds (r := 0) (by decide)
  have hA' : a ∈ Ioo (0 : ℝ) 4 := ⟨(by norm_num : (0 : ℝ) < 2).trans_le hA₀.1, hA₀.2⟩
  have hA'' : a ∈ Icc (0 : ℝ) 4 := ⟨hA'.1.le, hA'.2.le⟩
  apply polyTallRate_of_relative (polyTallLocation_of_Airy hG hA hAG hB)
  obtain ⟨M_c, hMc, c_c, hcc, hCoarseAll⟩ := polyTallCoarseHolder_on_completed hG hA' hB
  refine ⟨M_c + 1, by positivity, min c_c 1, lt_min hcc zero_lt_one, ?_⟩
  filter_upwards [
    hCoarseAll,
    eventually_ge_atTop (max 100 (⌈(192 * B ^ 3) ^ 2⌉₊)),
    eventually_poly_mul_exp_neg_k_le 648 (polyD + 2 * polyMeshExp)
  ] with k hCoarse hkBig hAbs
  have hk100 : 100 ≤ k := (le_max_left _ _).trans hkBig
  have hkPos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
  let N := polyTallRank k
  let L := polyTallAspect k
  let T := onScaleTime k
  let E := boundaryTallRectangleEvent N k 4 B L ∩ completeTallRectangleEvent N k 4 (192 * B ^ 3) L
  have hL1 : 1 ≤ L := polyTallAspect_one_le hkPos
  have hLarge : 192 * B ^ 3 ≤ L ^ (tallRectangleChi / 2 : ℝ) := by
    rw [polyTallAspect_chi_half hkPos]
    have h1 : (192 * B ^ 3) ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hkBig)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one] at h2
  -- Mesh failure bound via `tallRectangle_downwardIncrement_of_completed`.
  have hMeshProb : μ (E \ polyMeshHolderEvent k N L a) ≤ ENNReal.ofReal (Real.exp (-(Real.log (k : ℝ)) ^ 2)) := by
    let D_idx := meshIndices (polyMeshSize k) a
    let Idx := Fin N × {j : ℤ // j ∈ D_idx} × {j : ℤ // j ∈ D_idx}
    let F (j : Idx) : Set Ensemble :=
      let s := meshPoint (polyMeshSize k) k j.2.1.val
      let t := meshPoint (polyMeshSize k) k j.2.2.val
      E ∩ {X | polyPhysicalHolderAllowance k j.1.val L |t - s| < |X j.1.val t - X j.1.val s|}
    have hEach (j : Idx) : μ (F j) ≤ ENNReal.ofReal (8 * Real.exp (-(k : ℝ))) := by
      let i := j.1.val
      let n := max (i + 1) k
      let s := meshPoint (polyMeshSize k) k j.2.1.val
      let t := meshPoint (polyMeshSize k) k j.2.2.val
      let Q := polyPhysicalHolderAllowance k i L |t - s|
      let e := (k : ℝ) ^ (-(polyD + 2 : ℝ))
      have he : 0 < e := Real.rpow_pos_of_pos hkR _
      have htMono : onScaleInterval k a ⊆ onScaleInterval k 4 := fun z hz => by
        have hh := mul_le_mul_of_nonneg_right hA''.2 (onScaleTime_pos hkPos).le
        exact ⟨by linarith only [hz.1, hh], hz.2.trans hh⟩
      have hs := htMono (polyMeshPoint_mem hkPos j.2.1.prop)
      have ht := htMono (polyMeshPoint_mem hkPos j.2.2.prop)
      have hkN : k ≤ N := Nat.le_mul_of_pos_left k (pow_pos (tallExactAspectRoot_pos (pow_pos hkPos _)) 3)
      have h₁ : μ (E ∩ {X | X i t - X i s ≤ -Q}) ≤ ENNReal.ofReal (4 * Real.exp (-(n : ℝ))) := by
        refine (measure_mono ?_).trans
          (tallRectangle_downwardIncrement_of_completed hG hkPos hkN j.1.isLt hB hL1 hLarge hs ht he)
        rintro X ⟨hX, hq⟩
        refine ⟨hX, ?_⟩
        change X i t - X i s ≤ -Q at hq
        simp only [Q, polyPhysicalHolderAllowance] at hq
        change X i t - X i s ≤ -(L ^ tallRectangleChi / 2) * onScaleTime n * |t - s| -
          (63 / 16) * Real.sqrt ((n : ℝ) * |t - s|) - e
        linarith only [hq]
      have h₂ : μ (E ∩ {X | X i s - X i t ≤ -Q}) ≤ ENNReal.ofReal (4 * Real.exp (-(n : ℝ))) := by
        refine (measure_mono ?_).trans
          (tallRectangle_downwardIncrement_of_completed hG hkPos hkN j.1.isLt hB hL1 hLarge ht hs he)
        rintro X ⟨hX, hq⟩
        refine ⟨hX, ?_⟩
        change X i s - X i t ≤ -Q at hq
        simp only [Q, polyPhysicalHolderAllowance] at hq
        change X i s - X i t ≤ -(L ^ tallRectangleChi / 2) * onScaleTime n * |s - t| -
          (63 / 16) * Real.sqrt ((n : ℝ) * |s - t|) - e
        rw [abs_sub_comm s t]; linarith only [hq]
      have hSub : F j ⊆ (E ∩ {X | X i t - X i s ≤ -Q}) ∪ (E ∩ {X | X i s - X i t ≤ -Q}) := by
        rintro X ⟨hX, hBad⟩
        rcases lt_abs.mp (show Q < |X i t - X i s| from hBad) with h | h
        · exact Or.inr ⟨hX, by change X i s - X i t ≤ -Q; linarith only [h]⟩
        · exact Or.inl ⟨hX, by change X i t - X i s ≤ -Q; linarith only [h]⟩
      refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (i + 1) k
      linarith only [Real.exp_le_exp.mpr (neg_le_neg hkn)]
    have hSub : E \ polyMeshHolderEvent k N L a ⊆ ⋃ j : Idx, F j := by
      rintro X ⟨hX, hBad⟩
      change ¬ ∀ i < N, ∀ p ∈ D_idx, ∀ q ∈ D_idx,
        |X i (meshPoint (polyMeshSize k) k q) - X i (meshPoint (polyMeshSize k) k p)| ≤ _ at hBad
      push_neg at hBad
      obtain ⟨i, hi, p, hp, q, hq, hgt⟩ := hBad
      exact mem_iUnion.mpr ⟨(⟨i, hi⟩, ⟨p, hp⟩, ⟨q, hq⟩), hX, hgt⟩
    refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ F).trans
      ((Finset.sum_le_sum fun j _ => hEach j).trans ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hCard : (Fintype.card Idx : ℝ) ≤ 81 * (k : ℝ) ^ (polyD + 2 * polyMeshExp) := by
      have hNle : (N : ℝ) ≤ (k : ℝ) ^ polyD := by exact_mod_cast polyTallRank_le_pow hkPos
      have hD' := polyMesh_card_le hkPos hA''
      simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
      calc
        (N : ℝ) * ((D_idx.card : ℝ) * (D_idx.card : ℝ))
          ≤ (k : ℝ) ^ polyD * ((9 * (k : ℝ) ^ polyMeshExp) * (9 * (k : ℝ) ^ polyMeshExp)) :=
            mul_le_mul hNle (mul_le_mul hD' hD' (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = 81 * ((k : ℝ) ^ polyD * ((k : ℝ) ^ polyMeshExp * (k : ℝ) ^ polyMeshExp)) := by ring
        _ = 81 * (k : ℝ) ^ (polyD + 2 * polyMeshExp) := by rw [← pow_add, ← pow_add]; congr 2; omega
    have h1 : (Fintype.card Idx : ℝ) * (8 * Real.exp (-(k : ℝ))) ≤
        648 * (k : ℝ) ^ (polyD + 2 * polyMeshExp) * Real.exp (-(k : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hCard (by positivity : 0 ≤ 8 * Real.exp (-(k : ℝ)))
      linarith only [this]
    exact h1.trans hAbs
  -- Deterministic mesh-to-continuum interpolation.
  have hRounding (i : ℕ) (hi : i < N) :
      let H := polyMeshSize k * T
      let n := max (i + 1) k
      (L ^ tallRectangleChi / 2) * onScaleTime n * (2 * H) + (63 / 16) * Real.sqrt (2 * (n : ℝ) * H) +
        (k : ℝ) ^ (-(polyD + 2 : ℝ)) + 2 * (k : ℝ) ^ (polyD + 4) * H ^ (1 / 3 : ℝ) ≤
        T ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)) := by
    dsimp only
    let H := polyMeshSize k * T
    let n := max (i + 1) k
    have hH0 : 0 ≤ H := mul_nonneg (polyMeshSize_pos hkPos).le (onScaleTime_pos hkPos).le
    have hHle : H ≤ (k : ℝ) ^ (-((6 * polyD + 99 : ℕ) : ℝ)) := by
      have hTle := onScaleTime_le_natCast k
      refine (mul_le_mul_of_nonneg_left hTle (polyMeshSize_pos hkPos).le).trans_eq ?_
      dsimp only [polyMeshSize, polyMeshExp]
      conv_lhs => rhs; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hkR]
      congr 1; push_cast; ring
    have hnLe : (n : ℝ) ≤ (k : ℝ) ^ polyD := by
      have hkLe : k ≤ N := Nat.le_mul_of_pos_left k (pow_pos (tallExactAspectRoot_pos (pow_pos hkPos _)) 3)
      have h1 : n ≤ N := max_le (Nat.succ_le_of_lt hi) hkLe
      exact (by exact_mod_cast h1 : (n : ℝ) ≤ (N : ℝ)).trans (by exact_mod_cast polyTallRank_le_pow hkPos)
    have hMono {r : ℝ} (hr : r ≤ -((polyD + 2 : ℕ) : ℝ)) : (k : ℝ) ^ r ≤ (k : ℝ) ^ (-(polyD + 2 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
      push_cast at hr ⊢; linarith only [hr]
    have hT1 : (L ^ tallRectangleChi / 2) * onScaleTime n * (2 * H) ≤ (k : ℝ) ^ (-(polyD + 2 : ℝ)) := by
      rw [polyTallAspect_chi hkPos]
      have hU : onScaleTime n ≤ (k : ℝ) ^ polyD := (onScaleTime_le_natCast n).trans hnLe
      calc
        ((k : ℝ) / 2) * onScaleTime n * (2 * H) = (k : ℝ) * onScaleTime n * H := by ring
        _ ≤ (k : ℝ) * (k : ℝ) ^ polyD * (k : ℝ) ^ (-((6 * polyD + 99 : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hU hkR.le) hHle hH0 (by positivity)
        _ = (k : ℝ) ^ (-((5 * polyD + 98 : ℕ) : ℝ)) := by
          rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_add hkR]
          congr 1; push_cast; ring
        _ ≤ (k : ℝ) ^ (-(polyD + 2 : ℝ)) := hMono (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) polyD])
    have hT2 : (63 / 16) * Real.sqrt (2 * (n : ℝ) * H) ≤ 6 * (k : ℝ) ^ (-(polyD + 2 : ℝ)) := by
      have hIn : 2 * (n : ℝ) * H ≤ 2 * (k : ℝ) ^ (-((5 * polyD + 99 : ℕ) : ℝ)) := by
        calc
          2 * (n : ℝ) * H ≤ 2 * (k : ℝ) ^ polyD * (k : ℝ) ^ (-((6 * polyD + 99 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnLe (by norm_num)) hHle hH0 (by positivity)
          _ = 2 * ((k : ℝ) ^ polyD * (k : ℝ) ^ (-((6 * polyD + 99 : ℕ) : ℝ))) := by ring
          _ = 2 * (k : ℝ) ^ (-((5 * polyD + 99 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hkR]; congr 2; push_cast; ring
      have hSq := Real.sqrt_le_sqrt hIn
      conv_rhs at hSq =>
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow ((k : ℝ) ^ _), ← Real.rpow_mul hkR.le]
      have hSq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr (by norm_num)
      have hExpLe : -((5 * polyD + 99 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ -((polyD + 2 : ℕ) : ℝ) := by
        push_cast; linarith only [Nat.cast_nonneg (α := ℝ) polyD]
      have hPow := hMono hExpLe
      calc
        (63 / 16 : ℝ) * Real.sqrt (2 * (n : ℝ) * H)
          ≤ (63 / 16) * (Real.sqrt 2 * (k : ℝ) ^ (-((5 * polyD + 99 : ℕ) : ℝ) * (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hSq (by norm_num)
        _ ≤ (63 / 16) * ((3 / 2) * (k : ℝ) ^ (-(polyD + 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hSq2 hPow (Real.rpow_nonneg hkR.le _) (by norm_num)) (by norm_num)
        _ ≤ 6 * (k : ℝ) ^ (-(polyD + 2 : ℝ)) := by nlinarith only [Real.rpow_nonneg hkR.le (-(polyD + 2 : ℝ))]
    have hT3 : 2 * (k : ℝ) ^ (polyD + 4) * H ^ (1 / 3 : ℝ) ≤ 2 * (k : ℝ) ^ (-(polyD + 2 : ℝ)) := by
      have hPowH : H ^ (1 / 3 : ℝ) ≤ (k : ℝ) ^ (-((2 * polyD + 33 : ℕ) : ℝ)) := by
        refine (Real.rpow_le_rpow hH0 hHle (by norm_num)).trans_eq ?_
        rw [← Real.rpow_mul hkR.le]; congr 1; push_cast; ring
      calc
        2 * (k : ℝ) ^ (polyD + 4) * H ^ (1 / 3 : ℝ)
          ≤ 2 * (k : ℝ) ^ (polyD + 4) * (k : ℝ) ^ (-((2 * polyD + 33 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hPowH (by positivity)
        _ = 2 * (k : ℝ) ^ (-((polyD + 29 : ℕ) : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hkR]; congr 2; push_cast; ring
        _ ≤ 2 * (k : ℝ) ^ (-(polyD + 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hMono (by push_cast; linarith)) (by norm_num)
    have h10 : 10 * (k : ℝ) ^ (-(polyD + 2 : ℝ)) ≤ T ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)) := by
      have h10k : (10 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
        nlinarith only [this]
      have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ (one_le_onScaleTime hkPos)
      calc
        10 * (k : ℝ) ^ (-(polyD + 2 : ℝ))
          ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ (-(polyD + 2 : ℝ)) := mul_le_mul_of_nonneg_right h10k (Real.rpow_nonneg hkR.le _)
        _ = (k : ℝ) ^ (-(polyD : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hkR]; congr 1; push_cast; ring
        _ ≤ T ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)) := le_mul_of_one_le_left (Real.rpow_nonneg hkR.le _) hT2
    linarith only [hT1, hT2, hT3, h10]
  have hDet {X : Ensemble} (hMesh : X ∈ polyMeshHolderEvent k N L a) (hC : X ∈ polyCoarseHolderEvent k N a) :
      X ∈ tallFirstHolderEvent k N L (polyD : ℝ) a := by
    intro i hi s hs t ht
    let H := polyMeshSize k * T
    let n := max (i + 1) k
    let x := s * T
    let y := t * T
    let d := |y - x|
    let α := (L ^ tallRectangleChi / 2) * onScaleTime n
    have hT : 0 < T := onScaleTime_pos hkPos
    have hH : 0 ≤ H := mul_nonneg (polyMeshSize_pos hkPos).le hT.le
    have hα : 0 ≤ α := mul_nonneg (div_nonneg (Real.rpow_nonneg (zero_le_one.trans hL1) _) (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hx : x ∈ onScaleInterval k a := ⟨mul_le_mul_of_nonneg_right hs.1 hT.le, mul_le_mul_of_nonneg_right hs.2 hT.le⟩
    have hy : y ∈ onScaleInterval k a := ⟨mul_le_mul_of_nonneg_right ht.1 hT.le, mul_le_mul_of_nonneg_right ht.2 hT.le⟩
    obtain ⟨p, hp, hpx⟩ := exists_meshPoint_near (polyMeshSize_pos hkPos) hkPos (interval_abs_le hx)
    obtain ⟨q, hq, hqy⟩ := exists_meshPoint_near (polyMeshSize_pos hkPos) hkPos (interval_abs_le hy)
    let u := meshPoint (polyMeshSize k) k p
    let v := meshPoint (polyMeshSize k) k q
    have hLength : |v - u| ≤ d + 2 * H := by
      rw [show v - u = (v - y) + (y - x) + (x - u) by ring]
      have h := (abs_add_le ((v - y) + (y - x)) (x - u)).trans (add_le_add_left (abs_add_le (v - y) (y - x)) _)
      rw [abs_sub_comm v y] at h
      linarith only [h, hpx, hqy]
    have hCo (z w : ℝ) (hz : z ∈ onScaleInterval k a) (hw : w ∈ onScaleInterval k a) (hzw : |z - w| ≤ H) :
        |X i z - X i w| ≤ (k : ℝ) ^ (polyD + 4) * H ^ (1 / 3 : ℝ) :=
      (polyCoarseHolderEvent_abs hC hi hw hz).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzw (by norm_num)) (by positivity))
    have hX := hCo x u hx (polyMeshPoint_mem hkPos hp) hpx
    have hY := hCo y v hy (polyMeshPoint_mem hkPos hq) hqy
    have hD₁ := mul_le_mul_of_nonneg_left hLength hα
    have hD₂ : Real.sqrt ((n : ℝ) * |v - u|) ≤ Real.sqrt ((n : ℝ) * d) + Real.sqrt (2 * (n : ℝ) * H) := by
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLength (Nat.cast_nonneg _))).trans ?_
      rw [show (n : ℝ) * (d + 2 * H) = (n : ℝ) * d + 2 * (n : ℝ) * H by ring]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (y - x))),
        Real.sq_sqrt (show 0 ≤ 2 * (n : ℝ) * H by positivity),
        mul_nonneg (Real.sqrt_nonneg ((n : ℝ) * d)) (Real.sqrt_nonneg (2 * (n : ℝ) * H))]
    have hPair := hMesh i hi p hp q hq
    have hTri : |X i y - X i x| ≤ |X i y - X i v| + |X i v - X i u| + |X i x - X i u| := by
      rw [show X i y - X i x = (X i y - X i v) + (X i v - X i u) - (X i x - X i u) by ring]
      exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have hR := hRounding i hi
    have hBnd : |X i y - X i x| ≤ α * d + (63 / 16) * Real.sqrt ((n : ℝ) * d) + T ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)) := by
      change |X i v - X i u| ≤ α * |v - u| + (63 / 16) * Real.sqrt ((n : ℝ) * |v - u|) + (k : ℝ) ^ (-(polyD + 2 : ℝ)) at hPair
      change α * (2 * H) + (63 / 16) * Real.sqrt (2 * (n : ℝ) * H) + (k : ℝ) ^ (-(polyD + 2 : ℝ)) +
        2 * (k : ℝ) ^ (polyD + 4) * H ^ (1 / 3 : ℝ) ≤ T ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)) at hR
      linarith only [hX, hY, hD₁, hD₂, hPair, hTri, hR]
    have he : (t - s) * T = y - x := by dsimp only [x, y]; ring
    rw [polyFirstHolderPhysical_eq hkPos i L (polyD : ℝ) (t - s), he]
    rw [show L ^ tallRectangleChi * onScaleTime n = 2 * α by dsimp only [α]; ring]
    nlinarith only [hBnd, mul_nonneg hα (abs_nonneg (y - x)), Real.sqrt_nonneg ((n : ℝ) * d)]
  have hSub : E \ tallFirstHolderEvent k N L (polyD : ℝ) a ⊆
      (E \ polyCoarseHolderEvent k N a) ∪ (E \ polyMeshHolderEvent k N L a) := by
    rintro X ⟨hE, hBad⟩
    by_cases hC : X ∈ polyCoarseHolderEvent k N a
    · exact Or.inr ⟨hE, fun hM => hBad (hDet hM hC)⟩
    · exact Or.inl ⟨hE, hC⟩
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hCoarse hMeshProb).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hExp1 : Real.exp (-c_c * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-min c_c 1 * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
  have hExp2 : Real.exp (-(Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-min c_c 1 * (Real.log (k : ℝ)) ^ 2) := by
    simpa only [neg_one_mul] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c_c 1)) (sq_nonneg _))
  nlinarith only [hExp1, hExp2, hMc]

/-! ### Part 4: Density-to-Hölder Step at Polynomial Aspect (Proposition 14.5) -/

private def polyDensityMeshEvent (k n : ℕ) (L A β R S : ℝ) : Set Ensemble :=
  {X | ∀ i < n, L ^ (3 * S * tallRectangleChi / 2 : ℝ) * (k : ℝ) ≤ (i : ℝ) + 1 →
    ∀ p ∈ meshIndices (polyMeshSize k) A, ∀ q ∈ meshIndices (polyMeshSize k) A,
      -(tallDensityBottomConstant R + 4) * onScaleTime k ^ 2 *
          tallDensityBottomAllowance k (i + 1) β |(q : ℝ) * polyMeshSize k - (p : ℝ) * polyMeshSize k| ≤
        X i (meshPoint (polyMeshSize k) k q) - X i (meshPoint (polyMeshSize k) k p)}

private theorem polyDensityLogModulus_le_larger {R x : ℝ} (hR : 100 ≤ R) (hx : 0 ≤ x) (hx' : x ≤ 8) :
    tallDensityLogModulus x ≤ x * (Real.log (R / x)) ^ 2 := by
  rcases hx.eq_or_lt with h₀ | hx
  · simp [← h₀, tallDensityLogModulus]
  have h0 : 0 < 100 / x := div_pos (by norm_num) hx
  have h1 : 1 ≤ 100 / x := (le_div_iff₀ hx).mpr (by norm_num; linarith only [hx'])
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg h1) (Real.log_le_log h0 (div_le_div_of_nonneg_right hR hx.le)) _) hx.le

private theorem polySecondHolder_of_density_mesh_and_coarse
    {k n N : ℕ} (hk : 0 < k) (hnN : n ≤ N)
    {L A β R S : ℝ} (hL : 1 ≤ L) (hS : 4 ≤ S) (hR : 1 ≤ R) (hA : A ∈ Icc (0 : ℝ) 4)
    (hε : polyMeshSize k ≤ 1 / 2)
    (hRound : ∀ j : ℕ, k ≤ j → j ≤ N →
      let ρ := (j : ℝ) / (k : ℝ)
      (tallDensityBottomConstant R + 4) * (Real.sqrt ρ * 160 + ρ ^ (β / 3 + 1 / 4 : ℝ)) *
        Real.sqrt (2 * polyMeshSize k) ≤ (k : ℝ) ^ (-(polyD : ℝ)))
    (hCoarseErr : 2 * (k : ℝ) ^ (polyD + 4) * (polyMeshSize k * onScaleTime k) ^ (1 / 3 : ℝ) ≤
      onScaleTime k ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)))
    {X : Ensemble} (hMesh : X ∈ polyDensityMeshEvent k n L A β R S)
    (hCoarse : X ∈ polyCoarseHolderEvent k N A)
    {i : ℕ} (hi : i < n) (hI : L ^ (3 * S * tallRectangleChi / 2 : ℝ) * (k : ℝ) ≤ (i : ℝ) + 1)
    {s t : ℝ} (hs : s ∈ Icc (-A) A) (ht : t ∈ Icc (-A) A) :
    |X i (t * onScaleTime k) - X i (s * onScaleTime k)| ≤
      onScaleTime k ^ 2 * tallSecondHolderBound k i (β / 2 + 3 / 8) (tallDensityHolderConstant R) (polyD : ℝ) (t - s) := by
  let T := onScaleTime k
  let ε := polyMeshSize k
  let x := s * T
  let y := t * T
  let d := |t - s|
  let ρ := ((i + 1 : ℕ) : ℝ) / (k : ℝ)
  let r := ρ ^ (β / 3 + 1 / 4 : ℝ)
  let C := tallDensityBottomConstant R + 4
  let D := tallDensityHolderConstant R
  have hT : 0 < T := onScaleTime_pos hk
  have hε₀ : 0 < ε := polyMeshSize_pos hk
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hρ _
  have hC : 0 ≤ C := by dsimp only [C]; linarith only [tallDensityBottomConstant_pos hR]
  have hD : 100 ≤ D := le_max_left _ _
  have hCD : C ≤ D := le_max_right _ _
  have hkI : k ≤ i + 1 := by
    have hχ : 0 ≤ tallRectangleChi := by unfold tallRectangleChi; positivity
    have hP := Real.one_le_rpow hL (show 0 ≤ 3 * S * tallRectangleChi / 2 by positivity)
    have h := (mul_le_mul_of_nonneg_right hP hK.le).trans hI
    rw [one_mul] at h; exact_mod_cast h
  have hx : x ∈ onScaleInterval k A := ⟨mul_le_mul_of_nonneg_right hs.1 hT.le, mul_le_mul_of_nonneg_right hs.2 hT.le⟩
  have hy : y ∈ onScaleInterval k A := ⟨mul_le_mul_of_nonneg_right ht.1 hT.le, mul_le_mul_of_nonneg_right ht.2 hT.le⟩
  obtain ⟨p, hp, hpx⟩ := exists_meshPoint_near hε₀ hk (interval_abs_le hx)
  obtain ⟨q, hq, hqy⟩ := exists_meshPoint_near hε₀ hk (interval_abs_le hy)
  let u := meshPoint ε k p
  let v := meshPoint ε k q
  let l := (p : ℝ) * ε
  let m := (q : ℝ) * ε
  let d' := |m - l|
  have hu : u = l * T := (mul_assoc ..).symm
  have hv : v = m * T := (mul_assoc ..).symm
  have hSround : |s - l| ≤ ε := by
    change |s * T - u| ≤ ε * T at hpx
    rw [hu, ← sub_mul, abs_mul, abs_of_pos hT] at hpx
    exact le_of_mul_le_mul_right hpx hT
  have hTround : |t - m| ≤ ε := by
    change |t * T - v| ≤ ε * T at hqy
    rw [hv, ← sub_mul, abs_mul, abs_of_pos hT] at hqy
    exact le_of_mul_le_mul_right hqy hT
  have hLd : d' ≤ d + 2 * ε := by
    dsimp only [d', d]
    rw [show m - l = (m - t) + (t - s) + (s - l) by ring]
    have h := (abs_add_le ((m - t) + (t - s)) (s - l)).trans (add_le_add_left (abs_add_le (m - t) (t - s)) _)
    rw [abs_sub_comm m t] at h
    linarith only [h, hSround, hTround]
  have hL₁ := polyMeshPoint_scaled_mem hk hp
  have hM₁ := polyMeshPoint_scaled_mem hk hq
  have hd : d ≤ 8 := abs_le.mpr ⟨by linarith only [ht.1, hs.2, hA.2], by linarith only [ht.2, hs.1, hA.2]⟩
  have hd' : d' ≤ 8 := abs_le.mpr ⟨by linarith only [hM₁.1, hL₁.2, hA.2], by linarith only [hM₁.2, hL₁.1, hA.2]⟩
  have hSmall : d + 2 * ε < 10 := by linarith only [hd, hε]
  have hG := tallDensityLogModulus_rounding (abs_nonneg (t - s)) (by positivity : 0 ≤ 2 * ε) (abs_nonneg (m - l)) hLd hSmall
  have hLog := (tallDensity_log20_le_modulus (abs_nonneg (m - l)) hd').trans
    (hG.trans (add_le_add_right (tallDensityLogModulus_le_sqrt (by positivity) (by linarith only [hε])) _))
  have hSqrt : Real.sqrt d' ≤ Real.sqrt d + Real.sqrt (2 * ε) := by
    refine (Real.sqrt_le_sqrt hLd).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith only [Real.sq_sqrt (abs_nonneg (t - s)), Real.sq_sqrt (show 0 ≤ 2 * ε by positivity),
      mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg (2 * ε))]
  have hPoly : tallDensityBottomAllowance k (i + 1) β d' ≤
      (Real.sqrt ρ * tallDensityLogModulus d + r * Real.sqrt d) + (Real.sqrt ρ * 160 + r) * Real.sqrt (2 * ε) := by
    change Real.sqrt ρ * d' * (Real.log (20 / d')) ^ 2 + r * Real.sqrt d' ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg ρ), mul_le_mul_of_nonneg_left hSqrt hr]
  have hForward := hMesh i hi hI p hp q hq
  have hBackward := hMesh i hi hI q hq p hp
  change -C * T ^ 2 * tallDensityBottomAllowance k (i + 1) β d' ≤ X i v - X i u at hForward
  change -C * T ^ 2 * tallDensityBottomAllowance k (i + 1) β |l - m| ≤ X i u - X i v at hBackward
  rw [abs_sub_comm l m] at hBackward
  have hPair : |X i v - X i u| ≤ C * T ^ 2 * tallDensityBottomAllowance k (i + 1) β d' :=
    abs_le.mpr ⟨by linarith only [hForward], by linarith only [hBackward]⟩
  have hCo (z w : ℝ) (hz : z ∈ onScaleInterval k A) (hw : w ∈ onScaleInterval k A) (hzw : |z - w| ≤ ε * T) :
      |X i z - X i w| ≤ (k : ℝ) ^ (polyD + 4) * (ε * T) ^ (1 / 3 : ℝ) :=
    (polyCoarseHolderEvent_abs hCoarse (hi.trans_le hnN) hw hz).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzw (by norm_num)) (by positivity))
  have hX := hCo x u hx (polyMeshPoint_mem hk hp) hpx
  have hY := hCo y v hy (polyMeshPoint_mem hk hq) hqy
  have hTri : |X i y - X i x| ≤ |X i y - X i v| + |X i v - X i u| + |X i x - X i u| := by
    rw [show X i y - X i x = (X i y - X i v) + (X i v - X i u) - (X i x - X i u) by ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hRest := hRound (i + 1) hkI ((Nat.succ_le_of_lt hi).trans hnN)
  have hFine : C * (Real.sqrt ρ * tallDensityLogModulus d + r * Real.sqrt d) ≤
      D * (Real.sqrt ρ * d * (Real.log (D / d)) ^ 2 + r * Real.sqrt d) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (polyDensityLogModulus_le_larger hD (abs_nonneg (t - s)) hd) (Real.sqrt_nonneg ρ)) _) hC).trans ?_
    rw [← mul_assoc (Real.sqrt ρ)]
    exact mul_le_mul_of_nonneg_right hCD (by positivity)
  have hMain : |X i y - X i x| ≤
      T ^ 2 * (D * (Real.sqrt ρ * d * (Real.log (D / d)) ^ 2 + r * Real.sqrt d) + 2 * (k : ℝ) ^ (-(polyD : ℝ))) := by
    have hPoly' := mul_le_mul_of_nonneg_left hPoly (mul_nonneg hC (sq_nonneg T))
    have hF' := mul_le_mul_of_nonneg_left hFine (sq_nonneg T)
    have hR' := mul_le_mul_of_nonneg_left hRest (sq_nonneg T)
    change 2 * (k : ℝ) ^ (polyD + 4) * (ε * T) ^ (1 / 3 : ℝ) ≤ T ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)) at hCoarseErr
    nlinarith only [hX, hY, hPair, hTri, hPoly', hF', hR', hCoarseErr]
  refine hMain.trans ?_
  unfold tallSecondHolderBound
  rw [show (2 * (β / 2 + 3 / 8) / 3 : ℝ) = β / 3 + 1 / 4 by ring]
  have hCast : ((i : ℝ) + 1) / (k : ℝ) = ρ := by simp only [ρ, Nat.cast_add, Nat.cast_one]
  simp only [hCast]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg T)
  have h2D : 2 * (k : ℝ) ^ (-(polyD : ℝ)) ≤ D * (k : ℝ) ^ (-(polyD : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.rpow_nonneg hK.le _)
  nlinarith only [h2D]

/-- Proposition 14.5 (density-to-Hölder step `r → r + 1`) at polynomial aspect `q(k) = polyAspectBase k`. -/
theorem polyTallDensityToHolder_of_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {𝒜 : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (𝒜 : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((𝒜 : Measure Ensemble).map scaledParabolicAiry))
    {B : ℝ} (hB : 1 ≤ B) {r : ℕ} (hr : r < 6) {R : ℝ} (hR : 1 ≤ R) :
    ∃ R' ≥ 4, PolyTallRelativeRate μ B
      (fun k => polyHolderDensityStepEvent k r R)
      (fun k => polyHolderIterationEvent k (r + 1) R') := by
  let A := tallHolderTime (r + 1)
  let β := 2 * tallHolderExponent r - 7 / 8
  let S := tallHolderCutoff (r + 1)
  let R' := tallDensityHolderConstant R
  have hA' := tallHolderTime_bounds (r := r + 1) (by omega)
  have hA₀ : A ∈ Ioo (0 : ℝ) 4 := ⟨(by norm_num : (0 : ℝ) < 2).trans_le hA'.1, hA'.2⟩
  have hA₁ : A ∈ Icc (0 : ℝ) 4 := ⟨hA₀.1.le, hA₀.2.le⟩
  have hβ : 0 ≤ β := (tallHolderExponent_density_bounds hr).1
  have hβUp : β ≤ 3 / 4 := (tallHolderExponent_density_bounds hr).2
  have hS : 4 ≤ S := le_self_pow₀ (by norm_num) (by omega : r + 2 ≠ 0)
  have hR' : 4 ≤ R' := (by norm_num : (4 : ℝ) ≤ 100).trans (le_max_left _ _)
  obtain ⟨M₁, hM₁, c₁, hc₁, hFirstAll⟩ := polyTallFirstHolder_of_Airy hG hA hAG hB
  obtain ⟨M₂, hM₂, c₂, hc₂, hCompAll⟩ := polyTallLocation_of_Airy hG hA hAG hB
  obtain ⟨M₃, hM₃, c₃, hc₃, hCoarseAll⟩ := polyTallCoarseHolder_on_completed hG hA₀ hB
  let c := min (min c₁ c₂) (min c₃ 1)
  refine ⟨R', hR', M₁ + M₂ + M₃ + 1, by positivity, c, lt_min (lt_min hc₁ hc₂) (lt_min hc₃ zero_lt_one), ?_⟩
  have hDposR : (0 : ℝ) < (polyD : ℝ) := by exact_mod_cast polyD_pos
  have hLog3 := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 3 (by norm_num)).bound
    (show 0 < (1 / ((polyD : ℝ) ^ 3)) by positivity)
  have hLog1 := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 1 (by norm_num)).bound
    (show 0 < (1 / (2 * (polyD : ℝ))) by positivity)
  let C_bot := tallDensityBottomConstant R + 4
  have hCbotPos : 0 < C_bot := by dsimp only [C_bot]; linarith only [tallDensityBottomConstant_pos hR]
  filter_upwards [
    hFirstAll, hCompAll, hCoarseAll,
    eventually_ge_atTop (max 100 (max (⌈(192 * B ^ 3) ^ 2⌉₊) (⌈2 * C_bot * 161 * Real.sqrt 2⌉₊))),
    tendsto_natCast_atTop_atTop.eventually hLog3,
    tendsto_natCast_atTop_atTop.eventually hLog1,
    eventually_poly_mul_exp_neg_log_sq_le (by norm_num : (0 : ℝ) < 16) 324 (3 * polyD + 2 * polyMeshExp)
  ] with k hFirst hComp hCoarse hkBig hL3 hLog1_k hMeshAbs
  have hk100 : 100 ≤ k := (le_max_left _ _).trans hkBig
  have hkPos : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
  let q := polyAspectBase k
  let N := polyTallRank k
  let n := tallHolderRank q (r + 1) k
  let L := polyTallAspect k
  let E := boundaryTallRectangleEvent N k 4 B L
  let G := polyHolderDensityStepEvent k r R
  let J := polyDensityMeshEvent k n L A β R S
  let F := tallFirstHolderEvent k N L (polyD : ℝ) (tallHolderTime 0)
  let H := completeTallRectangleEvent N k 4 (192 * B ^ 3) L
  let K := polyCoarseHolderEvent k N A
  let Z := polyHolderIterationEvent k (r + 1) R'
  have hq1 : 1 ≤ q := one_le_pow₀ hkPos
  have hn : n ≤ N := tallHolderRank_le_outer hq1 (r + 1) k
  have hL1 : 1 ≤ L := polyTallAspect_one_le hkPos
  have hNle : (N : ℝ) ≤ (k : ℝ) ^ polyD := by exact_mod_cast polyTallRank_le_pow hkPos
  have hLarge : 192 * B ^ 3 ≤ L ^ (tallRectangleChi / 2 : ℝ) := by
    rw [polyTallAspect_chi_half hkPos]
    have h1 : (192 * B ^ 3) ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hkBig))
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
  have hWide : 4 ≤ L ^ (2 * tallRectangleChi : ℝ) := by
    rw [show (2 * tallRectangleChi : ℝ) = tallRectangleChi * 2 by ring, Real.rpow_mul (zero_le_one.trans hL1),
      polyTallAspect_chi hkPos]
    have h100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith only [h100]
  -- Verify mesh budgets for `tallRectangle_density_downwardIncrement_of_completed`.
  have hBudget (i : ℕ) (hki : k ≤ i) (hiN : i ≤ N) :
      (Real.log (i : ℝ)) ^ 3 ≤ Real.sqrt (k : ℝ) ∧
      (⌈R * Real.log (N : ℝ) * Real.sqrt (i : ℝ)⌉₊ : ℝ) ≤ R * Real.sqrt ((i : ℝ) / (k : ℝ)) * (k : ℝ) := by
    have hiPos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (hkPos.trans_le hki)
    have hiLe : (i : ℝ) ≤ (k : ℝ) ^ polyD :=
      (show (i : ℝ) ≤ (N : ℝ) by exact_mod_cast hiN).trans hNle
    have hLogI : Real.log (i : ℝ) ≤ (polyD : ℝ) * Real.log (k : ℝ) :=
      (Real.log_le_log hiPos hiLe).trans_eq (Real.log_pow _ _)
    have hLogN : Real.log (N : ℝ) ≤ (polyD : ℝ) * Real.log (k : ℝ) :=
      (Real.log_le_log (by exact_mod_cast polyTallRank_pos hkPos) hNle).trans_eq (Real.log_pow _ _)
    have hDpos : (0 : ℝ) < (polyD : ℝ) := hDposR
    constructor
    · change ‖Real.log (k : ℝ) ^ (3 : ℝ)‖ ≤ (1 / ((polyD : ℝ) ^ 3)) * ‖(k : ℝ) ^ (1 / 2 : ℝ)‖ at hL3
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hk1) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hkR.le _), ← Real.sqrt_eq_rpow] at hL3
      calc
        (Real.log (i : ℝ)) ^ 3 ≤ ((polyD : ℝ) * Real.log (k : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (hkPos.trans_le hki))) hLogI 3
        _ = (polyD : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 := mul_pow _ _ _
        _ ≤ (polyD : ℝ) ^ 3 * ((1 / ((polyD : ℝ) ^ 3)) * Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hL3 (pow_nonneg hDpos.le 3)
        _ = Real.sqrt (k : ℝ) := by field_simp [hDpos.ne']
    · change ‖Real.log (k : ℝ) ^ (1 : ℝ)‖ ≤ (1 / (2 * (polyD : ℝ))) * ‖(k : ℝ) ^ (1 / 2 : ℝ)‖ at hLog1_k
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hk1),
        Real.norm_of_nonneg (Real.rpow_nonneg hkR.le _), ← Real.sqrt_eq_rpow] at hLog1_k
      have hLogHalf : Real.log (N : ℝ) ≤ Real.sqrt (k : ℝ) / 2 := by
        calc
          Real.log (N : ℝ) ≤ (polyD : ℝ) * Real.log (k : ℝ) := hLogN
          _ ≤ (polyD : ℝ) * ((1 / (2 * (polyD : ℝ))) * Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hLog1_k hDpos.le
          _ = Real.sqrt (k : ℝ) / 2 := by field_simp [hDpos.ne']
      have hRHS : R * Real.sqrt ((i : ℝ) / (k : ℝ)) * (k : ℝ) = R * Real.sqrt (i : ℝ) * Real.sqrt (k : ℝ) := by
        rw [Real.sqrt_div hiPos.le]
        have hSq := Real.mul_self_sqrt hkR.le
        field_simp [(Real.sqrt_pos_of_pos hkR).ne']
        nlinarith only [hSq]
      rw [hRHS]
      have hCeilLt := (Nat.ceil_lt_add_one
        (mul_nonneg (mul_nonneg (zero_le_one.trans hR)
          (Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.succ_le_of_lt (polyTallRank_pos hkPos))))
          (Real.sqrt_nonneg (i : ℝ)))).le
      have hSqrtI : 1 ≤ Real.sqrt (i : ℝ) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (i : ℝ) by exact_mod_cast (hkPos.trans_le hki))
      have hSqrtK : 2 ≤ Real.sqrt (k : ℝ) := (Real.le_sqrt (by norm_num) hkR.le).mpr (by
        have h100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
        linarith only [h100])
      have h1 : R * Real.log (N : ℝ) * Real.sqrt (i : ℝ) ≤ (1 / 2) * (R * Real.sqrt (i : ℝ) * Real.sqrt (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hLogHalf (mul_nonneg (zero_le_one.trans hR) (Real.sqrt_nonneg (i : ℝ)))
        linarith only [this]
      have h2 : 1 ≤ (1 / 2) * (R * Real.sqrt (i : ℝ) * Real.sqrt (k : ℝ)) := by
        have hRI : 1 ≤ R * Real.sqrt (i : ℝ) := one_le_mul_of_one_le_of_one_le hR hSqrtI
        nlinarith only [hRI, hSqrtK]
      linarith only [hCeilLt, h1, h2]
  -- Measure bound on `((E ∩ H) ∩ G) \ J`.
  have hMeshProb : μ (((E ∩ H) ∩ G) \ J) ≤ ENNReal.ofReal (Real.exp (-(Real.log (k : ℝ)) ^ 2)) := by
    let D_idx := meshIndices (polyMeshSize k) A
    let Idx := Fin n × {j : ℤ // j ∈ D_idx} × {j : ℤ // j ∈ D_idx}
    let t_pt (p : ℤ) := (p : ℝ) * polyMeshSize k
    let W (j : Idx) : Set Ensemble := {X |
      L ^ (3 * S * tallRectangleChi / 2 : ℝ) * (k : ℝ) ≤ (j.1.val : ℝ) + 1 ∧
        X j.1.val (t_pt j.2.2.val * onScaleTime k) - X j.1.val (t_pt j.2.1.val * onScaleTime k) <
          -C_bot * onScaleTime k ^ 2 * tallDensityBottomAllowance k (j.1.val + 1) β |t_pt j.2.2.val - t_pt j.2.1.val|}
    let F_j (j : Idx) := ((E ∩ H) ∩ G) ∩ W j
    have hEach (j : Idx) : μ (F_j j) ≤ ENNReal.ofReal (4 * (N : ℝ) ^ 2 * Real.exp (-(4 * Real.log (k : ℝ)) ^ 2)) := by
      let i := j.1.val
      let s := t_pt j.2.1.val
      let v := t_pt j.2.2.val
      by_cases hj : L ^ (3 * S * tallRectangleChi / 2 : ℝ) * (k : ℝ) ≤ (i : ℝ) + 1
      · by_cases he : s = v
        · have hZero : F_j j = ∅ := by
            ext X; simp [F_j, W, show t_pt j.2.1.val = t_pt j.2.2.val from he, tallDensityBottomAllowance]
          simp [hZero]
        have hRankBounds : k ≤ i + 1 ∧ L ^ (tallRectangleChi / 2 : ℝ) ≤ (((i + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (1 / 6 : ℝ) ∧
            4 ≤ (((i + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (1 / 3 : ℝ) := by
          let ρ := ((i + 1 : ℕ) : ℝ) / (k : ℝ)
          have hχ : 0 < tallRectangleChi := by unfold tallRectangleChi; positivity
          have hρ : L ^ (3 * S * tallRectangleChi / 2 : ℝ) ≤ ρ :=
            (le_div_iff₀ hkR).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using hj)
          have hOne : 1 ≤ L ^ (3 * S * tallRectangleChi / 2 : ℝ) := Real.one_le_rpow hL1 (by positivity)
          have hK : k ≤ i + 1 := by
            have hkr := (le_div_iff₀ hkR).mp (hOne.trans hρ); rw [one_mul] at hkr; exact_mod_cast hkr
          have hSix := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL1) _) hρ (by norm_num : 0 ≤ (1 / 6 : ℝ))
          have hThree := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL1) _) hρ (by norm_num : 0 ≤ (1 / 3 : ℝ))
          rw [← Real.rpow_mul (zero_le_one.trans hL1)] at hSix hThree
          refine ⟨hK, (Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith only [mul_le_mul_of_nonneg_right hS hχ.le, hχ])).trans hSix,
            hWide.trans ((Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith only [mul_le_mul_of_nonneg_right hS hχ.le])).trans hThree)⟩
        have hin := (Nat.succ_le_of_lt j.1.isLt).trans hn
        have hBud := hBudget (i + 1) hRankBounds.1 hin
        have hS₁ := polyMeshPoint_scaled_mem hkPos j.2.1.property
        have hV₁ := polyMeshPoint_scaled_mem hkPos j.2.2.property
        have hw : Icc (-A) A ⊆ Icc (-4 : ℝ) 4 := Icc_subset_Icc (neg_le_neg hA₁.2) hA₁.2
        have hProof := tallRectangle_density_downwardIncrement_of_completed hG hk2 hRankBounds.1 hin
          hB hβ hR hLarge hRankBounds.2.1 hRankBounds.2.2 (hw hS₁) (hw hV₁) he hBud.2 hBud.1
        refine (measure_mono ?_).trans (hProof.trans ?_)
        · intro X hX
          exact ⟨⟨hX.1.1, hX.1.2 (i + 1) (Nat.succ_le_of_lt j.1.isLt) (by simpa only [Nat.cast_add, Nat.cast_one] using hj) s hS₁⟩, hX.2.2⟩
        apply ENNReal.ofReal_le_ofReal
        have hPower : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hin) _
        have hLogs := Real.log_le_log hkR (by exact_mod_cast hRankBounds.1 : (k : ℝ) ≤ ((i + 1 : ℕ) : ℝ))
        have hExp : Real.exp (-(4 * Real.log ((i + 1 : ℕ) : ℝ)) ^ 2) ≤ Real.exp (-(4 * Real.log (k : ℝ)) ^ 2) :=
          Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_nonneg hk1))
            (mul_le_mul_of_nonneg_left hLogs (by norm_num)) _))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPower (by norm_num)) hExp (Real.exp_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg (N : ℝ)))
      · dsimp only [i] at hj
        have hZero : F_j j = ∅ := by ext X; simp [F_j, W, hj]
        simp [hZero]
    have hSub : ((E ∩ H) ∩ G) \ J ⊆ ⋃ j : Idx, F_j j := by
      intro X hX; by_contra h; apply hX.2; intro i hi hI p hp q hq
      apply le_of_not_gt; intro hBad
      exact h (mem_iUnion.mpr ⟨(⟨i, hi⟩, ⟨p, hp⟩, ⟨q, hq⟩), hX.1, hI, by simpa only [t_pt, C_bot, meshPoint, mul_assoc] using hBad⟩)
    refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ F_j).trans ((Finset.sum_le_sum fun j _ => hEach j).trans ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hCard : (Fintype.card Idx : ℝ) ≤ 81 * (k : ℝ) ^ (polyD + 2 * polyMeshExp) := by
      have hn' : (n : ℝ) ≤ (k : ℝ) ^ polyD := (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hn).trans hNle
      have hD' := polyMesh_card_le hkPos hA₁
      have hD9NN : 0 ≤ 9 * (k : ℝ) ^ polyMeshExp := mul_nonneg (by norm_num) (pow_nonneg hkR.le _)
      simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
      calc
        (n : ℝ) * ((D_idx.card : ℝ) * (D_idx.card : ℝ))
          ≤ (k : ℝ) ^ polyD * ((9 * (k : ℝ) ^ polyMeshExp) * (9 * (k : ℝ) ^ polyMeshExp)) :=
            mul_le_mul hn' (mul_le_mul hD' hD' (Nat.cast_nonneg _) hD9NN)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hkR.le _)
        _ = 81 * ((k : ℝ) ^ polyD * ((k : ℝ) ^ polyMeshExp * (k : ℝ) ^ polyMeshExp)) := by ring
        _ = 81 * (k : ℝ) ^ (polyD + 2 * polyMeshExp) := by rw [← pow_add, ← pow_add]; congr 2; omega
    have hN2 : (N : ℝ) ^ 2 ≤ (k : ℝ) ^ (2 * polyD) := by
      rw [pow_mul']; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNle 2
    have hExpEq : -(4 * Real.log (k : ℝ)) ^ 2 = -16 * (Real.log (k : ℝ)) ^ 2 := by ring
    rw [hExpEq]
    have hStep : (Fintype.card Idx : ℝ) * (4 * (N : ℝ) ^ 2 * Real.exp (-16 * (Real.log (k : ℝ)) ^ 2)) ≤
        324 * (k : ℝ) ^ (3 * polyD + 2 * polyMeshExp) * Real.exp (-16 * (Real.log (k : ℝ)) ^ 2) := by
      have h1 := mul_le_mul hCard (mul_le_mul_of_nonneg_left hN2 (by norm_num : (0 : ℝ) ≤ 4))
        (mul_nonneg (by norm_num) (sq_nonneg (N : ℝ))) (mul_nonneg (by norm_num) (pow_nonneg hkR.le _))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-16 * (Real.log (k : ℝ)) ^ 2))
      rw [← mul_assoc]
      refine h2.trans_eq ?_
      have hPow : (k : ℝ) ^ (polyD + 2 * polyMeshExp) * (k : ℝ) ^ (2 * polyD) = (k : ℝ) ^ (3 * polyD + 2 * polyMeshExp) := by
        rw [← pow_add]; congr 1; omega
      calc
        81 * (k : ℝ) ^ (polyD + 2 * polyMeshExp) * (4 * (k : ℝ) ^ (2 * polyD)) * Real.exp _
          = 324 * ((k : ℝ) ^ (polyD + 2 * polyMeshExp) * (k : ℝ) ^ (2 * polyD)) * Real.exp _ := by ring
        _ = _ := by rw [hPow]
    refine (hStep.trans hMeshAbs).trans (Real.exp_le_exp.mpr ?_)
    nlinarith only [sq_nonneg (Real.log (k : ℝ))]
  -- Verify rounding hypotheses for `polySecondHolder_of_density_mesh_and_coarse`.
  have hεHalf : polyMeshSize k ≤ 1 / 2 := by
    unfold polyMeshSize
    have hME1 : (1 : ℝ) ≤ (polyMeshExp : ℝ) := by
      exact_mod_cast (show 1 ≤ polyMeshExp by unfold polyMeshExp; omega)
    refine (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith only [hME1] : -(polyMeshExp : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one]; exact (inv_le_comm₀ hkR (by norm_num)).mpr (by norm_num; exact_mod_cast hk2)
  have hRound (j : ℕ) (hkj : k ≤ j) (hjN : j ≤ N) :
      C_bot * (Real.sqrt ((j : ℝ) / (k : ℝ)) * 160 + ((j : ℝ) / (k : ℝ)) ^ (β / 3 + 1 / 4 : ℝ)) *
        Real.sqrt (2 * polyMeshSize k) ≤ (k : ℝ) ^ (-(polyD : ℝ)) := by
    have hρ1 : 1 ≤ (j : ℝ) / (k : ℝ) := (one_le_div hkR).mpr (by exact_mod_cast hkj)
    have hρLe : (j : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ polyD :=
      (div_le_self (Nat.cast_nonneg j) hk1).trans ((show (j : ℝ) ≤ (N : ℝ) by exact_mod_cast hjN).trans hNle)
    have hPowLe : ((j : ℝ) / (k : ℝ)) ^ (β / 3 + 1 / 4 : ℝ) ≤ Real.sqrt ((j : ℝ) / (k : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hβUp])
    have hSqLe : Real.sqrt ((j : ℝ) / (k : ℝ)) ≤ (k : ℝ) ^ ((polyD : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      refine (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg j) hkR.le) hρLe (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkR.le]; congr 1; ring
    have hSqMesh : Real.sqrt (2 * polyMeshSize k) = Real.sqrt 2 * (k : ℝ) ^ (-((3 * polyD + 50 : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), polyMeshSize, Real.sqrt_eq_rpow ((k : ℝ) ^ _), ← Real.rpow_mul hkR.le]
      congr 2; unfold polyMeshExp; push_cast; ring
    have hCLe : C_bot * 161 * Real.sqrt 2 ≤ (k : ℝ) := by
      have h1 : 2 * C_bot * 161 * Real.sqrt 2 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hkBig))
      linarith only [h1, show 0 ≤ C_bot * 161 * Real.sqrt 2 by positivity]
    calc
      C_bot * (Real.sqrt ((j : ℝ) / (k : ℝ)) * 160 + ((j : ℝ) / (k : ℝ)) ^ (β / 3 + 1 / 4 : ℝ)) *
          Real.sqrt (2 * polyMeshSize k)
        ≤ C_bot * (161 * (k : ℝ) ^ ((polyD : ℝ) / 2)) * (Real.sqrt 2 * (k : ℝ) ^ (-((3 * polyD + 50 : ℕ) : ℝ))) := by
          rw [← hSqMesh]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCbotPos.le) (Real.sqrt_nonneg _)
          linarith only [hPowLe, hSqLe]
      _ = (C_bot * 161 * Real.sqrt 2) * ((k : ℝ) ^ ((polyD : ℝ) / 2) * (k : ℝ) ^ (-((3 * polyD + 50 : ℕ) : ℝ))) := by ring
      _ ≤ (k : ℝ) * (k : ℝ) ^ ((polyD : ℝ) / 2 + (-((3 * polyD + 50 : ℕ) : ℝ))) := by
          rw [← Real.rpow_add hkR]; exact mul_le_mul_of_nonneg_right hCLe (Real.rpow_nonneg hkR.le _)
      _ = (k : ℝ) ^ (1 + (polyD : ℝ) / 2 - ((3 * polyD + 50 : ℕ) : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_add hkR]; congr 1; ring
      _ ≤ (k : ℝ) ^ (-(polyD : ℝ)) := Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) polyD])
  have hCoarseErr : 2 * (k : ℝ) ^ (polyD + 4) * (polyMeshSize k * onScaleTime k) ^ (1 / 3 : ℝ) ≤
      onScaleTime k ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)) := by
    have hHle : polyMeshSize k * onScaleTime k ≤ (k : ℝ) ^ (-((6 * polyD + 99 : ℕ) : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left (onScaleTime_le_natCast k) (polyMeshSize_pos hkPos).le).trans_eq ?_
      dsimp only [polyMeshSize, polyMeshExp]
      conv_lhs => rhs; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hkR]; congr 1; push_cast; ring
    have hPowH : (polyMeshSize k * onScaleTime k) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ^ (-((2 * polyD + 33 : ℕ) : ℝ)) := by
      refine (Real.rpow_le_rpow (mul_nonneg (polyMeshSize_pos hkPos).le (onScaleTime_pos hkPos).le) hHle (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hkR.le]; congr 1; push_cast; ring
    calc
      2 * (k : ℝ) ^ (polyD + 4) * (polyMeshSize k * onScaleTime k) ^ (1 / 3 : ℝ)
        ≤ 2 * (k : ℝ) ^ (polyD + 4) * (k : ℝ) ^ (-((2 * polyD + 33 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hPowH (by positivity)
      _ = 2 * (k : ℝ) ^ (-((polyD + 29 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hkR]; congr 2; push_cast; ring
      _ ≤ (k : ℝ) * (k : ℝ) ^ (-((polyD + 29 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ k by omega)) (Real.rpow_nonneg hkR.le _)
      _ = (k : ℝ) ^ (-((polyD + 28 : ℕ) : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_add hkR]; congr 1; push_cast; ring
      _ ≤ (k : ℝ) ^ (-(polyD : ℝ)) := Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; linarith)
      _ ≤ onScaleTime k ^ 2 * (k : ℝ) ^ (-(polyD : ℝ)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hkR.le _) (one_le_pow₀ (one_le_onScaleTime hkPos))
  -- Combine all four events deterministically.
  have hIHR {X : Ensemble} (hF : X ∈ F) (hJ : X ∈ J) (hK : X ∈ K) : X ∈ Z := by
    have hTimeLe : A ≤ tallHolderTime 0 := by
      have hSh := tallHolderShrink_bounds
      have hp : 0 < tallHolderShrink := (by norm_num : (0 : ℝ) < 3 / 4).trans hSh.1
      unfold A tallHolderTime
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_iff_right_of_lt_one₀ hp hSh.2).mpr (Nat.succ_le_succ (Nat.zero_le (r + 1)))) (by norm_num)
    have hF' := tallFirstHolderEvent_mono hn hTimeLe hF
    intro i hi s hs t ht
    have hOne := hF' i hi s hs t ht
    change _ ≤ onScaleTime k ^ 2 * tallImprovedHolderAllowance k i L (polyD : ℝ) (tallHolderExponent (r + 1)) R' S (t - s)
    unfold tallImprovedHolderAllowance
    split_ifs with hI
    · rw [mul_min_of_nonneg _ _ (sq_nonneg (onScaleTime k))]
      refine le_min hOne ?_
      rw [← tallHolderExponent_step r]
      exact polySecondHolder_of_density_mesh_and_coarse hkPos hn hL1 hS hR hA₁ hεHalf hRound hCoarseErr hJ hK hi hI hs ht
    · exact hOne
  have hSub : (E ∩ G) \ Z ⊆ ((E \ F) ∪ (E \ H)) ∪ (((E ∩ H) \ K) ∪ (((E ∩ H) ∩ G) \ J)) := by
    rintro X ⟨hX, hZ⟩
    by_cases hF : X ∈ F
    · by_cases hH : X ∈ H
      · by_cases hK : X ∈ K
        · exact Or.inr (Or.inr ⟨⟨⟨hX.1, hH⟩, hX.2⟩, fun hJ => hZ (hIHR hF hJ hK)⟩)
        · exact Or.inr (Or.inl ⟨⟨hX.1, hH⟩, hK⟩)
      · exact Or.inl (Or.inr ⟨hX.1, hH⟩)
    · exact Or.inl (Or.inl ⟨hX.1, hF⟩)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
  refine (add_le_add (add_le_add hFirst hComp) (add_le_add hCoarse hMeshProb)).trans ?_
  repeat' rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hExp (d : ℝ) (hd : c ≤ d) : Real.exp (-d * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (sq_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left (hExp c₁ ((min_le_left _ _).trans (min_le_left _ _))) hM₁.le
  have h2 := mul_le_mul_of_nonneg_left (hExp c₂ ((min_le_left _ _).trans (min_le_right _ _))) hM₂.le
  have h3 := mul_le_mul_of_nonneg_left (hExp c₃ ((min_le_right _ _).trans (min_le_left _ _))) hM₃.le
  have h4 : Real.exp (-(Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c * (Real.log (k : ℝ)) ^ 2) := by
    simpa only [neg_one_mul] using hExp 1 ((min_le_right _ _).trans (min_le_right _ _))
  linarith only [h1, h2, h3, h4]

end

end AggarwalHuang
