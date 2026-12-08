import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Independent Gaussian linear forms

Finite linear forms in independent standard normals are Gaussian, with
variance equal to the sum of squared coefficients.
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

theorem gaussianReal_sum_independent_centered {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (v : ι → ℝ≥0)
    (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 (v i))
    (a : ι → ℝ) (s : Finset ι) :
    μ.map (fun ω => ∑ i ∈ s, a i * X i ω) =
      gaussianReal 0 (∑ i ∈ s, (a i ^ 2).toNNReal * v i) := by
  classical
  let Y := fun (i : ι) (ω : Ω) => a i * X i ω
  have hmY (i : ι) : Measurable (Y i) := measurable_const.mul (hm i)
  have hiY : iIndepFun Y μ :=
    hX.comp (fun i t => a i * t) (fun _ => measurable_const.mul measurable_id)
  have hY (i : ι) : μ.map (Y i) = gaussianReal 0 ((a i ^ 2).toNNReal * v i) := by
    change μ.map ((fun t => a i * t) ∘ X i) = _
    have ha : Measurable (fun t : ℝ => a i * t) := measurable_const.mul measurable_id
    rw [← Measure.map_map ha (hm i), hlaw,
      gaussianReal_map_const_mul]
    rw [mul_zero]
    apply congrArg (gaussianReal 0)
    apply congrArg (fun z : ℝ≥0 => z * v i)
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (sq_nonneg (a i))).symm
  change μ.map (fun ω => ∑ i ∈ s, Y i ω) = _
  induction s using Finset.induction_on with
  | empty =>
    simp [gaussianReal_zero_var]
  | @insert i s hi ih =>
    have hind : IndepFun (Y i) (fun ω => ∑ j ∈ s, Y j ω) μ :=
      by
        have hsum : (∑ j ∈ s, Y j) = fun ω => ∑ j ∈ s, Y j ω := by
          funext ω
          simp only [Finset.sum_apply]
        rw [← hsum]
        exact (hiY.indepFun_finsetSum_of_notMem hmY hi).symm
    simp only [Finset.sum_insert hi]
    simpa only [zero_add,Pi.add_def] using gaussianReal_add_gaussianReal_of_indepFun hind
      ⟨(hmY i).aemeasurable,hY i⟩
      ⟨(Finset.measurable_sum _ fun j _ ↦ hmY j).aemeasurable,ih⟩

theorem gaussianReal_sum_independent {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1)
    (a : ι → ℝ) (s : Finset ι) :
    μ.map (fun ω => ∑ i ∈ s, a i * X i ω) =
      gaussianReal 0 (∑ i ∈ s, (a i ^ 2).toNNReal) := by
  simpa only [mul_one] using gaussianReal_sum_independent_centered hX hm (fun _ => 1) hlaw a s

end

end SixVertexJams.Brownian
