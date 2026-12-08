import AggarwalHuang.WeightedExponentialPrimitiveIntegralLimit

/-! # Remote weighted boundary cancellation with a measure-local core bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem tendsto_integral_re_weighted_primitive_reflection_zero_of_ae_bound
    {α β : Type*} [MeasurableSpace α] {μ : Measure α} {L : Filter β}
    (f f' : ℂ → ℂ) (hf : Measurable f)
    (hD : ∀ z : ℂ,1 ≤ z.re → HasDerivAt f (f' z) z)
    (hBound : ∀ z : ℂ,1 ≤ z.re → ‖f' z‖ ≤ 1)
    (hConj : ∀ z : ℂ,1 ≤ z.re → f (conj z)=conj (f z))
    (Z : α → ℂ) (hZM : Measurable Z) (c : α → ℂ) (hc : Integrable c μ)
    {B : ℝ} (hZB : ∀ᵐ p ∂μ,‖Z p‖ ≤ B) (W : β → ℂ)
    (hRe : Tendsto (fun q => (W q).re) L atTop)
    (hHeight : Tendsto (fun q => (W q).im) L (𝓝 0)) :
    let A := fun q p =>
      (c p*f (W q-Z p)-
        conj (c p)*f (W q-conj (Z p))).re
    (∀ᶠ q in L,Integrable (A q) μ) ∧
      Tendsto (fun q => ∫ p,A q p ∂μ) L (𝓝 0) := by
  intro A
  have hAbs : Tendsto (fun q => |(W q).im|) L (𝓝 (0:ℝ)) := by simpa only [abs_zero] using hHeight.abs
  have hNear : ∀ᶠ q in L,B+1 ≤ (W q).re ∧ |(W q).im| ≤ 1 := by
    filter_upwards [hRe.eventually_ge_atTop (B+1),hAbs.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
      with q hq hI
    exact ⟨hq,hI.le⟩
  have hDom (q : β) (hq : B+1 ≤ (W q).re ∧ |(W q).im| ≤ 1) (p : α) (hZBp : ‖Z p‖ ≤ B) :
      ‖A q p‖ ≤ (2*|(W q).im|)*‖c p‖ := by
    have hPRe : (Z p).re ≤ B := (Complex.re_le_norm _).trans hZBp
    have hPIm : |(Z p).im| ≤ B := (Complex.abs_im_le_norm _).trans hZBp
    have h := abs_re_weighted_primitive_reflection_le (f:=f) (f':=f') (R:=1) (M:=1) (B:=1+B)
      (fun z hz => hD z hz.1) (fun z hz => hBound z hz.1) (fun z hz => hConj z hz.1)
      (c p) (by linarith only [hq.1,hPRe] : 1 ≤ (W q).re-(Z p).re)
      (by linarith only [hq.2,hPIm] : |(W q).im|+|(Z p).im| ≤ 1+B)
    simpa only [A,Real.norm_eq_abs,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h
  have hAM (q : β) : AEStronglyMeasurable (A q) μ := by
    have hC := hc.aestronglyMeasurable.aemeasurable
    have hF := hf
    have hG : AEMeasurable (fun p =>
        c p*f (W q-Z p)-
          conj (c p)*f (W q-conj (Z p))) μ :=
      (hC.mul (hF.comp_aemeasurable (measurable_const.sub hZM).aemeasurable)).sub
        ((Complex.continuous_conj.measurable.comp_aemeasurable hC).mul
          (hF.comp_aemeasurable (measurable_const.sub (Complex.continuous_conj.measurable.comp hZM)).aemeasurable))
    exact (Complex.measurable_re.comp_aemeasurable hG).aestronglyMeasurable
  have hI : ∀ᶠ q in L,Integrable (A q) μ := by
    filter_upwards [hNear] with q hq
    exact (hc.norm.const_mul (2*|(W q).im|)).mono' (hAM q) (hZB.mono (fun p hp => hDom q hq p hp))
  refine ⟨hI,?_⟩
  apply squeeze_zero_norm' (a:=fun q => (2*|(W q).im|)*(∫ p,‖c p‖ ∂μ))
  · filter_upwards [hNear] with q hq
    have h := norm_integral_le_of_norm_le (hc.norm.const_mul (2*|(W q).im|)) (hZB.mono (fun p hp => hDom q hq p hp))
    simpa only [integral_const_mul] using h
  · simpa only [mul_zero,zero_mul] using (hAbs.const_mul 2).mul_const (∫ p,‖c p‖ ∂μ)

theorem tendsto_integral_re_scaledFirstPrimitive_weighted_reflection_zero_of_ae_bound
    {α β : Type*} [MeasurableSpace α] {μ : Measure α} {L : Filter β}
    (Z : α → ℂ) (hZM : Measurable Z) (c : α → ℂ) (hc : Integrable c μ)
    {B δ : ℝ} (hδ : 0 < δ) (hZB : ∀ᵐ p ∂μ,‖Z p‖ ≤ B) (W : β → ℂ)
    (hRe : Tendsto (fun q => (W q).re) L atTop)
    (hHeight : Tendsto (fun q => (W q).im) L (𝓝 0)) :
    let A := fun q p =>
      (c p*scaledExponentialDoublePolePrimitiveDeriv δ (W q-Z p)-
        conj (c p)*scaledExponentialDoublePolePrimitiveDeriv δ (W q-conj (Z p))).re
    (∀ᶠ q in L,Integrable (A q) μ) ∧
      Tendsto (fun q => ∫ p,A q p ∂μ) L (𝓝 0) := by
  exact tendsto_integral_re_weighted_primitive_reflection_zero_of_ae_bound
    (scaledExponentialDoublePolePrimitiveDeriv δ)
    (fun z => Complex.exp (-(δ:ℂ)*z)/z^2) (measurable_scaledExponentialDoublePolePrimitiveDeriv δ)
    (fun z hz => hasDerivAt_scaledExponentialDoublePolePrimitiveDeriv hδ
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [hz] : 0 < z.re))))
    (fun z hz => norm_exponentialDoublePole_kernel_le_one_on_right hδ hz)
    (fun z hz => scaledExponentialDoublePolePrimitiveDeriv_conj hδ
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [hz] : 0 < z.re))))
    Z hZM c hc hZB W hRe hHeight

theorem tendsto_integral_re_inverse_weighted_reflection_zero_of_ae_bound
    {α β : Type*} [MeasurableSpace α] {μ : Measure α} {L : Filter β}
    (Z : α → ℂ) (hZM : Measurable Z) (c : α → ℂ) (hc : Integrable c μ)
    {B : ℝ} (hZB : ∀ᵐ p ∂μ,‖Z p‖ ≤ B) (W : β → ℂ)
    (hRe : Tendsto (fun q => (W q).re) L atTop)
    (hHeight : Tendsto (fun q => (W q).im) L (𝓝 0)) :
    let A := fun q p =>
      (c p*(W q-Z p)⁻¹-
        conj (c p)*(W q-conj (Z p))⁻¹).re
    (∀ᶠ q in L,Integrable (A q) μ) ∧
      Tendsto (fun q => ∫ p,A q p ∂μ) L (𝓝 0) := by
  apply tendsto_integral_re_weighted_primitive_reflection_zero_of_ae_bound
    (fun z : ℂ => z⁻¹) (fun z => -(z^2)⁻¹) measurable_id.inv
    (fun z hz => ?_) (fun z hz => ?_) (fun z _ => ?_) Z hZM c hc hZB W hRe hHeight
  · have hN : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm _)
    exact hasDerivAt_inv (norm_ne_zero_iff.mp (by linarith only [hN] : ‖z‖ ≠ 0))
  · have hN : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm _)
    rw [norm_neg,norm_inv,norm_pow]
    apply (inv_le_one₀ (sq_pos_of_pos (by linarith only [hN] : 0 < ‖z‖))).mpr
    nlinarith only [hN]
  · simp only [map_inv₀]

end
end AggarwalHuang
