import AggarwalHuang.WallBridgeCoarseUpper
import AggarwalHuang.TallRectangleLimitUniqueness

/-!
# The coarse upper bound for every number of bridge paths

The large-size cutoff can be absorbed into the fixed probability
prefactor. The height bound and its exact constants are preserved.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem one_le_logGaussian_finiteCutoff {a b c : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) :
    1 ≤ Real.exp (c*(Real.log b)^2)*Real.exp (-c*(Real.log a)^2) := by
  have hLog : Real.log a ≤ Real.log b := Real.log_le_log (zero_lt_one.trans_le ha) hab
  have hLogNon : 0 ≤ Real.log a := Real.log_nonneg ha
  have hSquare := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLogNon hLog 2) hc
  rw [← Real.exp_add,Real.one_le_exp_iff]
  linarith only [hSquare]

/-- Every free ordered bridge obeys the upper height estimate of
Lemma 4.35 with fixed positive probability constants. -/
theorem exists_freeBridgeCoarseUpper_pos_time {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,∀ T : ℝ,0 < T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      (∀ i : Fin (m+1),Real.sqrt T*x i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B ∧
        Real.sqrt T*y i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B) →
      freeOrderedBridgeMeasure x y (freeBridgeCoarseUpperBand B T M m)ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+1))^2)) := by
  obtain ⟨K,hK,C,c,hC,hc,hLarge⟩ := exists_freeBridgeCoarseUpper_cutoff_pos_time hB hD
  let C' := C+Real.exp (c*(Real.log K)^2)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C',c,hC',hc,?_⟩
  intro m T hT hTn M x y hx hy hEndpoints
  by_cases hm : K ≤ m+1
  · exact (hLarge m hm T hT hTn M hx hy hEndpoints).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg _)))
  haveI := freeOrderedBridgeMeasure_isProbability hx hy
  have hFinite : (1:ℝ) ≤ C'*Real.exp (-c*(Real.log (m+1))^2) := by
    have h := one_le_logGaussian_finiteCutoff
      (show (1:ℝ) ≤ m+1 by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
      (show (m:ℝ)+1 ≤ K by exact_mod_cast (show m+1 ≤ K by omega)) hc.le
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _))
  exact (prob_le_one (μ := freeOrderedBridgeMeasure x y)).trans (by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hFinite)

theorem exists_freeBridgeCoarseUpper {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,∀ T : ℝ,1 ≤ T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      (∀ i : Fin (m+1),Real.sqrt T*x i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B ∧
        Real.sqrt T*y i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B) →
      freeOrderedBridgeMeasure x y (freeBridgeCoarseUpperBand B T M m)ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+1))^2)) := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_freeBridgeCoarseUpper_pos_time hB hD
  refine ⟨C,c,hC,hc,?_⟩
  intro m T hT hTn M x y hx hy hEndpoints
  exact h m T (zero_lt_one.trans_le hT) hTn M hx hy hEndpoints

/-- The upper height estimate also holds for every finite bridge law
above an allowed continuous lower wall, including an absent wall. -/
theorem exists_wallBridgeCoarseUpper_pos_time {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,∀ T : ℝ,0 < T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
      ∀ (x y : Fin (m+1) → ℝ) (l : UnitTime → EReal),Continuous l →
      0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)) →
      (∀ i : Fin (m+1),Real.sqrt T*x i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B ∧
        Real.sqrt T*y i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B) →
      (∀ t : UnitTime,l t ≤
        (((M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B)/Real.sqrt T:ℝ):EReal)) →
      normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
        (freeBridgeCoarseUpperBand B T M m)ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+1))^2)) := by
  obtain ⟨K,hK,C,c,hC,hc,hLarge⟩ := exists_wallBridgeCoarseUpper_cutoff_pos_time hB hD
  let C' := C+Real.exp (c*(Real.log K)^2)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C',c,hC',hc,?_⟩
  intro m T hT hTn M x y l hl hAccepted hEndpoints hFloor
  by_cases hm : K ≤ m+1
  · exact (hLarge m hm T hT hTn M x y l hl hAccepted hEndpoints hFloor).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg _)))
  haveI := normalizedRestriction_isProbability _ hAccepted
  have hFinite : (1:ℝ) ≤ C'*Real.exp (-c*(Real.log (m+1))^2) := by
    have h := one_le_logGaussian_finiteCutoff
      (show (1:ℝ) ≤ m+1 by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
      (show (m:ℝ)+1 ≤ K by exact_mod_cast (show m+1 ≤ K by omega)) hc.le
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _))
  exact (prob_le_one (μ := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent l (fun _ => ⊤)))).trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hFinite)

theorem exists_wallBridgeCoarseUpper {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,∀ T : ℝ,1 ≤ T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
      ∀ (x y : Fin (m+1) → ℝ) (l : UnitTime → EReal),Continuous l →
      0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)) →
      (∀ i : Fin (m+1),Real.sqrt T*x i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B ∧
        Real.sqrt T*y i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B) →
      (∀ t : UnitTime,l t ≤
        (((M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B)/Real.sqrt T:ℝ):EReal)) →
      normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
        (freeBridgeCoarseUpperBand B T M m)ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+1))^2)) := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_wallBridgeCoarseUpper_pos_time hB hD
  refine ⟨C,c,hC,hc,?_⟩
  intro m T hT hTn M x y l hl hAccepted hEndpoints hFloor
  exact h m T (zero_lt_one.trans_le hT) hTn M x y l hl hAccepted hEndpoints hFloor

end
end AggarwalHuang
