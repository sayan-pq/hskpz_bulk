module

public import HalfSpaceKPZ.Polymer.AiryContraction
public import HalfSpaceKPZ.Polymer.AiryKernelTrace
public import HalfSpaceKPZ.Polymer.FredholmFiniteCompression
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # The GUE Tracy–Widom probability measure -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem airyFredholmFunction_bounds {s t : ℝ} (hst : s ≤ t) :
    0 ≤ airyFredholmFunction s ∧
      airyFredholmFunction s ≤ airyFredholmFunction t ∧
      airyFredholmFunction s ≤ exp (-(∫ x in Ioi s, airyKernel x x)) := by
  have hK : airyKernel = fun x y ↦ ⟪airyFeature x,airyFeature y⟫_ℝ :=
    funext fun x ↦ funext (airyKernel_eq_inner x)
  have hdiag (x : ℝ) : ‖airyFeature x‖^2 = airyKernel x x := by
    rw [airyKernel_eq_inner,real_inner_self_eq_norm_sq]
  have hi : Integrable (fun x ↦ ‖airyFeature x‖^2) (volume.restrict (Ioi s)) := by
    simp_rw [hdiag]
    exact integrableOn_airyKernel_diagonal s
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace (Lp ℝ 2 (volume.restrict (Ioi (0:ℝ)))) := borel _
  let : BorelSpace (Lp ℝ 2 (volume.restrict (Ioi (0:ℝ)))) := ⟨rfl⟩
  have h := gramFredholmDet_bounds_of_contraction
    (Measure.restrict_mono_set volume (Ioi_subset_Ioi hst))
    airyFeature continuous_airyFeature.measurable hi (integral_sq_airyFeature_le_norm_sq s)
  simp_rw [hdiag] at h
  rw [← hK] at h
  exact h

/-- The GUE Airy gap probability is nonnegative. -/
theorem airyFredholmFunction_nonneg (s : ℝ) : 0 ≤ airyFredholmFunction s :=
  (airyFredholmFunction_bounds (le_refl s)).1

/-- The Airy gap probability is nondecreasing in the cutoff. -/
theorem monotone_airyFredholmFunction : Monotone airyFredholmFunction :=
  fun _ _ hst ↦ (airyFredholmFunction_bounds hst).2.1

/-- The Airy gap probability is bounded by the exponential of minus the
integrated diagonal. -/
theorem airyFredholmFunction_le_exp_neg_trace (s : ℝ) :
    airyFredholmFunction s ≤ exp (-(∫ x in Ioi s, airyKernel x x)) :=
  (airyFredholmFunction_bounds (le_refl s)).2.2

/-- The Airy gap probability tends to zero at negative infinity. -/
theorem tendsto_airyFredholmFunction_atBot : Tendsto airyFredholmFunction atBot (𝓝 0) :=
  squeeze_zero airyFredholmFunction_nonneg airyFredholmFunction_le_exp_neg_trace
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      tendsto_integral_airyKernel_diagonal_atBot))

/-- The Stieltjes function given by the Airy kernel Fredholm series. -/
@[expose] noncomputable def gueTracyWidomCDF : StieltjesFunction ℝ where
  toFun := airyFredholmFunction
  mono' := monotone_airyFredholmFunction
  right_continuous' _ := continuous_airyFredholmFunction.continuousAt.continuousWithinAt

/-- The GUE Tracy–Widom law, with the standard Airy-kernel normalization. -/
@[expose] noncomputable def gueTracyWidomMeasure : Measure ℝ :=
  gueTracyWidomCDF.measure

instance instIsProbabilityMeasureGUETracyWidom : IsProbabilityMeasure gueTracyWidomMeasure :=
  gueTracyWidomCDF.isProbabilityMeasure tendsto_airyFredholmFunction_atBot
    tendsto_airyFredholmFunction_atTop

/-- The cumulative probability of the GUE Tracy–Widom law equals the
Fredholm determinant of the Airy kernel on the corresponding upper half-line. -/
theorem cdf_gueTracyWidomMeasure (s : ℝ) :
    cdf gueTracyWidomMeasure s = airyFredholmFunction s := by
  have h : cdf gueTracyWidomMeasure = gueTracyWidomCDF :=
    cdf_measure_stieltjesFunction gueTracyWidomCDF
      tendsto_airyFredholmFunction_atBot tendsto_airyFredholmFunction_atTop
  exact congrFun (congrArg DFunLike.coe h) s

theorem gueTracyWidomMeasure_singleton (u : ℝ) : gueTracyWidomMeasure {u} = 0 := by
  unfold gueTracyWidomMeasure
  rw [StieltjesFunction.measure_singleton]
  have hC : Continuous (⇑gueTracyWidomCDF) := continuous_airyFredholmFunction
  rw [(hC.continuousAt.continuousWithinAt).leftLim_eq,sub_self,ENNReal.ofReal_zero]

end HalfSpaceKPZ.Polymer
