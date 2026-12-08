import AggarwalHuang.FreeBridgeCoarseUpper
import AggarwalHuang.BridgeQuantileLogPadding

/-!
# The upper coarse positions in the normalization of Lemma 11.4

The physical duration is `k^(1/3)` and the observed unit bridge has
height scale `k^(-1/2)`.  The actual free-bridge upper bound therefore
gives the paper's constant `B+9B³π²/64+1`, uniformly for polynomial
particle counts `k ≤ n ≤ k^D`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 1000000

def freeBridgeNormalizedCoarseUpperConstant (B : ℝ) : ℝ :=
  B+9*B^3*Real.pi^2/64+1

def freeBridgeNormalizedCoarseUpperBand (B : ℝ) (k m : ℕ) : Set (Block m) :=
  {Z | ∀ (i : Fin (m+1)) (t : UnitTime), (k:ℝ)^(-(1/2:ℝ))*Z i t ≤
    freeBridgeNormalizedCoarseUpperConstant B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B}

theorem isClosed_freeBridgeNormalizedCoarseUpperBand (B : ℝ) (k m : ℕ) :
    IsClosed (freeBridgeNormalizedCoarseUpperBand B k m) := by
  have hEq : freeBridgeNormalizedCoarseUpperBand B k m=
      ⋂ (i : Fin (m+1)) (t : UnitTime), {Z : Block m |
        (k:ℝ)^(-(1/2:ℝ))*Z i t ≤ freeBridgeNormalizedCoarseUpperConstant B-
          (((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B} := by
    ext Z
    simp only [freeBridgeNormalizedCoarseUpperBand,mem_setOf_eq,mem_iInter]
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const

theorem eventually_poly_logSquare_le_two_thirds {D : ℝ} (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ ∀ n : ℕ, k ≤ n → (n:ℝ) ≤ (k:ℝ)^D →
      2*(Real.log n)^2 ≤ (k:ℝ)^(2/3:ℝ) := by
  have hAux := eventually_mul_logPow_le_sqrt 2 (show 0 < 2*D^2 by positivity)
  filter_upwards [hAux,eventually_ge_atTop (2:ℕ)] with k hk hk2
  refine ⟨hk2,?_⟩
  intro n hkn hn
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have hkP : 0 < (k:ℝ) := zero_lt_one.trans_le hk1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hnP : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hLog : Real.log n ≤ D*Real.log k := by
    simpa only [Real.log_rpow hkP] using Real.log_le_log hnP hn
  have hLog2 : (Real.log n)^2 ≤ D^2*(Real.log k)^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (Real.log_nonneg hn1) hLog 2
  have hRoot : Real.sqrt (k:ℝ) ≤ (k:ℝ)^(2/3:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  exact (by nlinarith only [hLog2,hk] : 2*(Real.log n)^2 ≤ Real.sqrt (k:ℝ)).trans hRoot

theorem coarse_bridge_height_identity {k : ℝ} (hk : 0 < k) (z : ℝ) :
    k^(2/3:ℝ)*(k^(-(1/2:ℝ))*z)=Real.sqrt (k^(1/3:ℝ))*z := by
  rw [←mul_assoc,←Real.rpow_add hk,Real.sqrt_eq_rpow,←Real.rpow_mul hk.le]
  congr 1
  norm_num

theorem coarse_bridge_ratio_depth {k J : ℝ} (hk : 0 < k) (hJ : 0 ≤ J) :
    k^(2/3:ℝ)*(J/k)^(2/3:ℝ)=J^(2/3:ℝ) := by
  rw [Real.div_rpow hJ hk.le]
  field_simp

theorem coarse_bridge_time_square {k : ℝ} (hk : 0 ≤ k) :
    (k^(1/3:ℝ))^2=k^(2/3:ℝ) := by
  rw [←Real.rpow_mul_natCast hk]
  norm_num

theorem normalized_coarse_endpoint_physical {k B x : ℝ} (hk : 0 < k)
    (J : ℝ) (hJ : 0 ≤ J)
    (h : k^(-(1/2:ℝ))*x ≤ B-(J/k)^(2/3:ℝ)/B) :
    Real.sqrt (k^(1/3:ℝ))*x ≤ B*k^(2/3:ℝ)-J^(2/3:ℝ)/B := by
  have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hk.le (2/3:ℝ))
  rw [coarse_bridge_height_identity hk,mul_sub,←mul_div_assoc,coarse_bridge_ratio_depth hk hJ] at h'
  simpa only [mul_comm B] using h'

theorem freeBridgeCoarseUpperBand_to_normalized {B : ℝ} {k m : ℕ}
    (hk : 0 < (k:ℝ))
    (hBudget : 2*(Real.log ((m+1:ℕ):ℝ))^2 ≤ (k:ℝ)^(2/3:ℝ)) :
    freeBridgeCoarseUpperBand B ((k:ℝ)^(1/3:ℝ)) (B*(k:ℝ)^(2/3:ℝ)) m ⊆
      freeBridgeNormalizedCoarseUpperBand B k m := by
  intro Z hZ i t
  have hK : 0 < (k:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos hk _
  apply (mul_le_mul_iff_right₀ hK).mp
  rw [coarse_bridge_height_identity hk]
  have hTarget : (k:ℝ)^(2/3:ℝ)*(freeBridgeNormalizedCoarseUpperConstant B-
      (((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B) =
      B*(k:ℝ)^(2/3:ℝ)+9*Real.pi^2*B^3*((k:ℝ)^(1/3:ℝ))^2/64-
        ((i.val:ℝ)+1)^(2/3:ℝ)/B+(k:ℝ)^(2/3:ℝ) := by
    rw [mul_sub,←mul_div_assoc,coarse_bridge_ratio_depth hk (by positivity),coarse_bridge_time_square hk.le]
    unfold freeBridgeNormalizedCoarseUpperConstant
    ring
  rw [hTarget]
  have h := hZ i t
  simp only [Nat.cast_add,Nat.cast_one] at hBudget
  linarith only [h,hBudget]

/-- The actual free ordered bridge satisfies the upper positions of
Lemma 11.4 with the paper's exact normalization and coarse constant. -/
theorem exists_freeBridgeNormalizedCoarseUpper_cutoff {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (k : ℕ), K ≤ k → ∀ (m : ℕ), k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
        ∀ {x y : Fin (m+1) → ℝ}, StrictAnti x → StrictAnti y →
          (∀ i, (k:ℝ)^(-(1/2:ℝ))*x i ≤ B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B ∧
            (k:ℝ)^(-(1/2:ℝ))*y i ≤ B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B) →
          freeOrderedBridgeMeasure x y (freeBridgeNormalizedCoarseUpperBand B k m)ᶜ ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log ((m+1:ℕ):ℝ))^2)) := by
  obtain ⟨K₁,hK₁,C,c,hC,hc,hTail⟩ := exists_freeBridgeCoarseUpper_cutoff_pos_time hB
    (by norm_num : (0:ℝ)≤1/3)
  obtain ⟨K₂,hK₂⟩ := eventually_atTop.mp (eventually_poly_logSquare_le_two_thirds hD)
  let K := max K₁ K₂
  refine ⟨K,hK₁.trans (le_max_left _ _),C,c,hC,hc,?_⟩
  intro k hk m hkm hPoly x y hx hy hEndpoints
  have hK₁k : K₁ ≤ k := (le_max_left _ _).trans hk
  have hK₂k : K₂ ≤ k := (le_max_right _ _).trans hk
  have hkP : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hkN : (k:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast hkm
  have hT : 0 < (k:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hkP _
  have hTn : (k:ℝ)^(1/3:ℝ) ≤ ((m+1:ℕ):ℝ)^(1/3:ℝ) :=
    Real.rpow_le_rpow hkP.le hkN (by norm_num)
  have hBudget := (hK₂ k hK₂k).2 (m+1) hkm hPoly
  have hPhysical := hTail m (hK₁k.trans hkm) ((k:ℝ)^(1/3:ℝ)) hT hTn
    (B*(k:ℝ)^(2/3:ℝ)) hx hy (fun i =>
      ⟨normalized_coarse_endpoint_physical hkP ((i.val:ℝ)+1) (by positivity) (hEndpoints i).1,
        normalized_coarse_endpoint_physical hkP ((i.val:ℝ)+1) (by positivity) (hEndpoints i).2⟩)
  simp only [Nat.cast_add,Nat.cast_one]
  refine (measure_mono ?_).trans hPhysical
  intro Z hBad hGood
  exact hBad (freeBridgeCoarseUpperBand_to_normalized hkP hBudget hGood)

end
end AggarwalHuang
