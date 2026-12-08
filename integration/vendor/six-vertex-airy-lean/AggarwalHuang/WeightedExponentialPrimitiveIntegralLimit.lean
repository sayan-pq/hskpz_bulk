import AggarwalHuang.CurveWeightedExponentialPoleArmLimit
import AggarwalHuang.WeightedPrimitiveIntegralLimit
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Genuine integral cancellation at a remote reflected primitive boundary -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem measurable_exponentialLogPrimitive : Measurable exponentialLogPrimitive := by
  have hR : Differentiable ℂ exponentialLogRemainder := fun z => (hasDerivAt_exponentialLogRemainder z).differentiableAt
  exact Complex.measurable_log.add hR.continuous.measurable

theorem measurable_scaledExponentialDoublePolePrimitiveDeriv (δ : ℝ) :
    Measurable (scaledExponentialDoublePolePrimitiveDeriv δ) := by
  have hLog : Measurable exponentialLogPrimitive := measurable_exponentialLogPrimitive
  have hE : Measurable exponentialDoublePolePrimitiveDeriv := by
    unfold exponentialDoublePolePrimitiveDeriv
    fun_prop
  unfold scaledExponentialDoublePolePrimitiveDeriv
  exact measurable_const.mul (hE.comp (measurable_const.mul measurable_id))

theorem tendsto_integral_re_scaledFirstPrimitive_weighted_reflection_zero
    {α β : Type*} [MeasurableSpace α] {μ : Measure α} {L : Filter β}
    (Z : α → ℂ) (hZM : Measurable Z) (c : α → ℂ) (hc : Integrable c μ)
    {B δ : ℝ} (hδ : 0 < δ) (hZB : ∀ p,‖Z p‖ ≤ B) (W : β → ℂ)
    (hRe : Tendsto (fun q => (W q).re) L atTop)
    (hHeight : Tendsto (fun q => (W q).im) L (𝓝 0)) :
    let A := fun q p =>
      (c p*scaledExponentialDoublePolePrimitiveDeriv δ (W q-Z p)-
        conj (c p)*scaledExponentialDoublePolePrimitiveDeriv δ (W q-conj (Z p))).re
    (∀ᶠ q in L,Integrable (A q) μ) ∧
      Tendsto (fun q => ∫ p,A q p ∂μ) L (𝓝 0) := by
  exact tendsto_integral_re_weighted_primitive_reflection_zero
    (scaledExponentialDoublePolePrimitiveDeriv δ)
    (fun z => Complex.exp (-(δ:ℂ)*z)/z^2) (measurable_scaledExponentialDoublePolePrimitiveDeriv δ)
    (fun z hz => hasDerivAt_scaledExponentialDoublePolePrimitiveDeriv hδ
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [hz] : 0 < z.re))))
    (fun z hz => norm_exponentialDoublePole_kernel_le_one_on_right hδ hz)
    (fun z hz => scaledExponentialDoublePolePrimitiveDeriv_conj hδ
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [hz] : 0 < z.re))))
    Z hZM c hc hZB W hRe hHeight

end
end AggarwalHuang
