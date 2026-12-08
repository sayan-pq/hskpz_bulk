import SixVertexJams.Coupling
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Gluing two ordered couplings of finite measures
-/

namespace SixVertexJams.Coupling

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private def gluedMass {X : Type*} (q : X → ℝ) (L R : X → X → ℝ) (z : X × X × X) : ℝ :=
  L z.1 z.2.1 * R z.2.1 z.2.2 / q z.2.1

private theorem middleZero_left {X : Type*} [Fintype X] [Preorder X]
    {p q : X → ℝ} {L : X → X → ℝ} (hL : IsOrderedCoupling p q L)
    {y : X} (hy : q y = 0) (x : X) : L x y = 0 := by
  apply le_antisymm _ (hL.nonneg x y)
  have h := Finset.single_le_sum
    (fun z (_ : z ∈ Finset.univ) => hL.nonneg z y) (Finset.mem_univ x)
  rwa [hL.right, hy] at h

private theorem middleZero_right {X : Type*} [Fintype X] [Preorder X]
    {q r : X → ℝ} {R : X → X → ℝ} (hR : IsOrderedCoupling q r R)
    {y : X} (hy : q y = 0) (z : X) : R y z = 0 := by
  apply le_antisymm _ (hR.nonneg y z)
  have h := Finset.single_le_sum
    (fun x (_ : x ∈ Finset.univ) => hR.nonneg y x) (Finset.mem_univ z)
  rwa [hR.left, hy] at h

private theorem sum_glued_last {X : Type*} [Fintype X] [Preorder X]
    {p q r : X → ℝ} {L R : X → X → ℝ}
    (hL : IsOrderedCoupling p q L) (hR : IsOrderedCoupling q r R) (x y : X) :
    (∑ z : X, gluedMass q L R (x, y, z)) = L x y := by
  simp only [gluedMass, ← Finset.sum_div, ← Finset.mul_sum, hR.left]
  by_cases hy : q y = 0
  · simp only [hy, div_zero, middleZero_left hL hy]
  · exact mul_div_cancel_right₀ _ hy

private theorem sum_glued_first {X : Type*} [Fintype X] [Preorder X]
    {p q r : X → ℝ} {L R : X → X → ℝ}
    (hL : IsOrderedCoupling p q L) (hR : IsOrderedCoupling q r R) (y z : X) :
    (∑ x : X, gluedMass q L R (x, y, z)) = R y z := by
  simp only [gluedMass, ← Finset.sum_div, ← Finset.sum_mul, hL.right]
  by_cases hy : q y = 0
  · simp only [hy, div_zero, middleZero_right hR hy]
  · exact mul_div_cancel_left₀ _ hy

/-- Three probability masses with two ordered couplings have a common joint
law supported on ordered triples. -/
theorem exists_orderedTripleMeasure {X : Type*} [Fintype X] [Preorder X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p q r : X → ℝ}
    {L R : X → X → ℝ} (hL : IsOrderedCoupling p q L) (hR : IsOrderedCoupling q r R)
    (hp : ∑ x, p x = 1) :
    ∃ ν : ProbabilityMeasure (X × X × X),
      (∀ᵐ z ∂(ν : Measure (X × X × X)), z.1 ≤ z.2.1 ∧ z.2.1 ≤ z.2.2) ∧
      (∀ x : X, ((ν : Measure (X × X × X)).map Prod.fst) {x} = ENNReal.ofReal (p x)) ∧
      (∀ y : X, ((ν : Measure (X × X × X)).map (Prod.fst ∘ Prod.snd)) {y} = ENNReal.ofReal (q y)) ∧
      (∀ z : X, ((ν : Measure (X × X × X)).map (Prod.snd ∘ Prod.snd)) {z} = ENNReal.ofReal (r z)) := by
  classical
  let M := gluedMass q L R
  have hM (z : X × X × X) : 0 ≤ M z := by
    apply div_nonneg (mul_nonneg (hL.nonneg _ _) (hR.nonneg _ _))
    rw [← hL.right]
    exact Finset.sum_nonneg fun _ _ => hL.nonneg _ _
  have hF (x : X) : ∑ y : X, ∑ z : X, M (x, y, z) = p x := by
    simp only [M, sum_glued_last hL hR, hL.left]
  have hG (y : X) : ∑ x : X, ∑ z : X, M (x, y, z) = q y := by
    simp only [M, sum_glued_last hL hR, hL.right]
  have hH (z : X) : ∑ x : X, ∑ y : X, M (x, y, z) = r z := by
    rw [Finset.sum_comm]
    simp only [M, sum_glued_first hL hR, hR.right]
  have hsum : ∑ z, ENNReal.ofReal (M z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hM z)]
    simp only [Fintype.sum_prod_type, hF, hp, ENNReal.ofReal_one]
  let v := PMF.ofFintype (fun z => ENNReal.ofReal (M z)) hsum
  let ν : ProbabilityMeasure (X × X × X) := ⟨v.toMeasure, inferInstance⟩
  have hmap (f : X × X × X → X) (x : X) :
      ((ν : Measure (X × X × X)).map f) {x} =
        ENNReal.ofReal (∑ z : X × X × X, if f z = x then M z else 0) := by
    have hNonneg (z : X × X × X) :
        0 ≤ (if f z = x then M z else 0) := by
      split_ifs
      · exact hM z
      · exact le_rfl
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => hNonneg z)]
    simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, ← Finset.sum_filter]
    rw [show (ν : Measure (X × X × X)) = v.toMeasure from rfl,
      PMF.toMeasure_map f v (measurable_of_countable f)]
    change ((PMF.ofFintype _ hsum).map f).toMeasure {x} = _
    rw [PMF.map_ofFintype, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.ofFintype_apply]
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · have hz : (ν : Measure (X × X × X)) {z | ¬(z.1 ≤ z.2.1 ∧ z.2.1 ≤ z.2.2)} = 0 := by
      change v.toMeasure _ = 0
      rw [PMF.toMeasure_apply_fintype]
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : z.1 ≤ z.2.1 ∧ z.2.1 ≤ z.2.2
      · exact Set.indicator_of_notMem
          (show z ∉ {z | ¬(z.1 ≤ z.2.1 ∧ z.2.1 ≤ z.2.2)} from not_not.mpr h) _
      · rw [Set.indicator_of_mem (show z ∈ {z | ¬(z.1 ≤ z.2.1 ∧ z.2.1 ≤ z.2.2)} from h)]
        change ENNReal.ofReal (M z) = 0
        rcases not_and_or.mp h with h | h
        · simp only [M, gluedMass, hL.support _ _ h, zero_mul, zero_div, ENNReal.ofReal_zero]
        · simp only [M, gluedMass, hR.support _ _ h, mul_zero, zero_div, ENNReal.ofReal_zero]
    exact ae_iff.mpr hz
  · intro x
    rw [hmap]
    simp only [Fintype.sum_prod_type]
    congr 1
    calc
      _ = ∑ i : X, if i = x then ∑ y : X, ∑ z : X, M (i, y, z) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = x <;> simp [h]
      _ = p x := by simp [hF]
  · intro y
    rw [hmap]
    simp only [Fintype.sum_prod_type, Function.comp_apply]
    congr 1
    calc
      _ = ∑ x : X, ∑ i : X, if i = y then ∑ z : X, M (x, i, z) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = y <;> simp [h]
      _ = q y := by simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using hG y
  · intro z
    rw [hmap, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Function.comp_apply, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hH]

end

end SixVertexJams.Coupling
