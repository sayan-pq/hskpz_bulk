module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weak convergence under a bounded continuous probability tilt -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]

theorem integral_boundedWeight_pos (μ : ProbabilityMeasure S) (w : S →ᵇ ℝ) (hw : ∀ x, 0 < w x) :
    0 < ∫ x, w x ∂(μ : Measure S) := by
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hw x).le) (w.integrable _)).mpr ?_
  have h : Function.support (w : S → ℝ) = univ := eq_univ_of_forall fun x ↦ (hw x).ne'
  rw [h,measure_univ]
  exact zero_lt_one

/-- Normalize a probability law after multiplying its density by a
strictly positive bounded continuous test. -/
@[expose] noncomputable def probabilityTilt (μ : ProbabilityMeasure S) (w : S →ᵇ ℝ)
    (hw : ∀ x, 0 < w x) : ProbabilityMeasure S := by
  let Z := ENNReal.ofReal (∫ x, w x ∂(μ : Measure S))
  refine ⟨Z⁻¹ • (μ : Measure S).withDensity (fun x ↦ ENNReal.ofReal (w x)), ⟨?_⟩⟩
  rw [smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (w.integrable _) (Eventually.of_forall fun x ↦ (hw x).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (integral_boundedWeight_pos μ w hw)).ne'
    ENNReal.ofReal_ne_top

theorem integral_probabilityTilt (μ : ProbabilityMeasure S) (w : S →ᵇ ℝ) (hw : ∀ x, 0 < w x)
    (g : S →ᵇ ℝ) :
    ∫ x, g x ∂(probabilityTilt μ w hw : Measure S) =
      (∫ x, w x*g x ∂(μ : Measure S))/(∫ x, w x ∂(μ : Measure S)) := by
  change ∫ x, g x ∂((ENNReal.ofReal (∫ x, w x ∂(μ : Measure S)))⁻¹ •
    (μ : Measure S).withDensity (fun x ↦ ENNReal.ofReal (w x))) = _
  have hm : Measurable (fun x ↦ ENNReal.ofReal (w x)) := w.measurable.ennreal_ofReal
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (integral_boundedWeight_pos μ w hw).le,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ g x)]
  have he (x : S) : (ENNReal.ofReal (w x)).toReal = w x := ENNReal.toReal_ofReal (hw x).le
  simp only [he,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]

omit [TopologicalSpace S] [OpensMeasurableSpace S] in
/-- Multiplying a density by a fixed positive finite scalar leaves its
normalization unchanged. -/
theorem withDensity_normalized_eq_of_proportional (ν : Measure S) {f g : S → ℝ≥0∞} {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc : c ≠ ∞) (h : ∀ x, f x = c*g x) :
    ν.withDensity (fun x ↦ (∫⁻ y, f y ∂ν)⁻¹*f x) = ν.withDensity (fun x ↦ (∫⁻ y, g y ∂ν)⁻¹*g x) := by
  simp_rw [h]
  rw [lintegral_const_mul' c g hc]
  congr 1
  funext x
  rw [ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc)]
  calc
    _ = (c*c⁻¹)*((∫⁻ y, g y ∂ν)⁻¹*g x) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hc₀ hc,one_mul]

/-- A normalized tilt of a law with a density has that density multiplied
by the tilt and normalized with respect to its original reference measure. -/
theorem coe_probabilityTilt_eq_withDensity_normalized (μ : ProbabilityMeasure S)
    (w : S →ᵇ ℝ) (hw : ∀ x, 0 < w x) (ν : Measure S) {f : S → ℝ≥0∞}
    (mf : Measurable f) (hμ : (μ : Measure S) = ν.withDensity f) :
    let g (x : S) := f x*ENNReal.ofReal (w x)
    (probabilityTilt μ w hw : Measure S) = ν.withDensity (fun x ↦ (∫⁻ y, g y ∂ν)⁻¹*g x) := by
  intro g
  let d (x : S) := ENNReal.ofReal (w x)
  have md : Measurable d := w.measurable.ennreal_ofReal
  change (ENNReal.ofReal (∫ x, w x ∂(μ : Measure S)))⁻¹ • (μ : Measure S).withDensity d = _
  rw [ofReal_integral_eq_lintegral_ofReal (w.integrable _) (Eventually.of_forall fun x ↦ (hw x).le),hμ]
  change (∫⁻ x, d x ∂ν.withDensity f)⁻¹ • (ν.withDensity f).withDensity d = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mf md,← withDensity_mul _ mf md]
  exact (withDensity_smul _ (mf.mul md)).symm

/-- Weak convergence is preserved by a strictly positive bounded
continuous tilt and its normalization. -/
theorem tendsto_probabilityTilt {ι : Type*} {l : Filter ι} {μ : ProbabilityMeasure S}
    {μs : ι → ProbabilityMeasure S} (h : Tendsto μs l (𝓝 μ)) (w : S →ᵇ ℝ) (hw : ∀ x, 0 < w x) :
    Tendsto (fun i ↦ probabilityTilt (μs i) w hw) l (𝓝 (probabilityTilt μ w hw)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
  intro g
  simp_rw [integral_probabilityTilt]
  exact (h (w*g)).div (h w) (integral_boundedWeight_pos μ w hw).ne'

end HalfSpaceKPZ
