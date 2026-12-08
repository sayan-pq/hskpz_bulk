import SixVertexJams.GaussianPolynomialHeat
import SixVertexJams.FiniteProductDensity
import SixVertexJams.HeatConvolution
import SixVertexJams.OrderedHeatRatio
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Product heat kernels and Gaussian polynomial integrals
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory MvPolynomial Dyson
open scoped BigOperators ENNReal NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

def independentHeatDensity (t : ℝ) (x z : ι → ℝ) : ℝ :=
  ∏ i, heatDensity t (z i - x i)

theorem independentHeatDensity_pos {t : ℝ} (ht : 0 < t) (x z : ι → ℝ) :
    0 < independentHeatDensity t x z :=
  Finset.prod_pos fun _ _ => Dyson.heatDensity_pos ht _

theorem measurable_independentHeatDensity (t : ℝ) (x : ι → ℝ) :
    Measurable (independentHeatDensity t x) := by
  unfold independentHeatDensity
  apply Finset.measurable_fun_prod
  intro i _
  unfold heatDensity
  fun_prop

theorem standardGaussianVectorMeasure_map_affine (x : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (standardGaussianVectorMeasure ι).map (fun z i => x i + Real.sqrt t * z i) =
      Measure.pi (fun i => gaussianReal (x i) t.toNNReal) := by
  unfold standardGaussianVectorMeasure
  rw [Measure.pi_map_pi (f := fun i z => x i + Real.sqrt t * z)
    (fun _ => (measurable_const.add (measurable_id.const_mul _)).aemeasurable)]
  congr 1
  funext i
  have he : (fun z : ℝ => x i + Real.sqrt t * z) =
      (fun w => x i + w) ∘ (fun z => Real.sqrt t * z) := rfl
  have hVar : (⟨(Real.sqrt t) ^ 2, sq_nonneg _⟩ : ℝ≥0) = t.toNNReal := by
    apply Subtype.ext
    simp [Real.sq_sqrt ht, Real.coe_toNNReal _ ht]
  have hA : Measurable (fun w : ℝ => x i + w) := by fun_prop
  have hM : Measurable (fun w : ℝ => Real.sqrt t * w) := by fun_prop
  rw [he, ← Measure.map_map hA hM, gaussianReal_map_const_mul, gaussianReal_map_const_add,
    mul_zero, zero_add, mul_one]
  exact congrArg (gaussianReal (x i)) hVar

theorem gaussianProduct_eq_withDensity_heat (x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Measure.pi (fun i => gaussianReal (x i) t.toNNReal) =
      (volume : Measure (ι → ℝ)).withDensity (fun z => ENNReal.ofReal (independentHeatDensity t x z)) := by
  have htNN : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  simp_rw [gaussianReal_of_var_ne_zero _ htNN]
  change Measure.pi (fun i => volume.withDensity
    (fun z => ENNReal.ofReal (gaussianPDFReal (x i) t.toNNReal z))) = _
  rw [pi_withDensity_ofReal (fun _ : ι => (volume : Measure ℝ))
    (fun i => gaussianPDFReal (x i) t.toNNReal)]
  · rw [← MeasureTheory.volume_pi]
    congr 1
    funext z
    simp only [independentHeatDensity, shiftedHeatDensity_eq_pdf ht.le]
  · intro i
    exact integrable_gaussianPDFReal _ _
  · intro i z
    exact gaussianPDFReal_nonneg _ _ _

theorem integrable_heatDensity_mul_eval (p : MvPolynomial ι ℝ) (x : ι → ℝ) {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun z => independentHeatDensity t x z * MvPolynomial.eval z p) volume := by
  let f (z : ι → ℝ) (i : ι) := x i + Real.sqrt t * z i
  have hf : Measurable f := Measurable.of_eval fun i =>
    measurable_const.add ((measurable_pi_apply i).const_mul _)
  have hP : Integrable (fun z => MvPolynomial.eval z p) ((standardGaussianVectorMeasure ι).map f) :=
    (integrable_map_measure p.continuous_eval.measurable.aestronglyMeasurable hf.aemeasurable).mpr
      (integrable_eval_gaussianShift p x (Real.sqrt t))
  rw [show (standardGaussianVectorMeasure ι).map f =
    Measure.pi (fun i => gaussianReal (x i) t.toNNReal) from standardGaussianVectorMeasure_map_affine x ht.le,
    gaussianProduct_eq_withDensity_heat x ht] at hP
  have hD : Measurable (fun z => ENNReal.ofReal (independentHeatDensity t x z)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_independentHeatDensity t x)
  have hi := (integrable_withDensity_iff_integrable_smul' hD
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hP
  simpa only [ENNReal.toReal_ofReal (independentHeatDensity_pos ht x _).le, smul_eq_mul] using hi

theorem gaussianPolynomialShift_eq_integral_heatDensity (p : MvPolynomial ι ℝ) (x : ι → ℝ)
    {t : ℝ} (ht : 0 < t) :
    gaussianPolynomialShift p x (Real.sqrt t) =
      ∫ z, independentHeatDensity t x z * MvPolynomial.eval z p := by
  let f (z : ι → ℝ) (i : ι) := x i + Real.sqrt t * z i
  have hf : Measurable f := Measurable.of_eval fun i =>
    measurable_const.add ((measurable_pi_apply i).const_mul _)
  have hD : Measurable (fun z => ENNReal.ofReal (independentHeatDensity t x z)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_independentHeatDensity t x)
  change (∫ z, MvPolynomial.eval (f z) p ∂standardGaussianVectorMeasure ι) = _
  rw [← integral_map hf.aemeasurable p.continuous_eval.measurable.aestronglyMeasurable,
    show (standardGaussianVectorMeasure ι).map f =
      Measure.pi (fun i => gaussianReal (x i) t.toNNReal) from standardGaussianVectorMeasure_map_affine x ht.le,
    gaussianProduct_eq_withDensity_heat x ht,
    integral_withDensity_eq_integral_toReal_smul hD (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (ENNReal.ofReal (independentHeatDensity t x z)).toReal • (eval z) p = _
    rw [ENNReal.toReal_ofReal (independentHeatDensity_pos ht x z).le, smul_eq_mul]

end

end SixVertexJams.Brownian
