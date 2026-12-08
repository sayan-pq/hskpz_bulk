import AggarwalHuang.WeightedPrimitiveIntegralAELimit
import AggarwalHuang.CurveDoublePoleLogCrossratio

/-! # Weighted reflected inverse-pole strip limits -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem tendsto_integral_right_weighted_reflected_plain_strip
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (X : α → ℂ) (hXM : Measurable X) (hXU : ∀ p,0 < (X p).im)
    (c : α → ℂ) (hc : Integrable c μ) {B : ℝ}
    (hXB : ∀ᵐ p ∂μ,‖X p‖ ≤ B)
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun r => (Z r).re) atTop atTop)
    (hHeight : Tendsto (fun r => (Z r).im) atTop (𝓝 0))
    (hUpper : ∀ r,0 < (Z r).im) (a : ℝ)
    (hNo : ∀ p,c p ≠ 0 → ∀ r,a ≤ r → X p ≠ Z r)
    (hEndpoint : Integrable (fun p =>
      (c p*(Z a-X p)⁻¹-conj (c p)*(Z a-conj (X p))⁻¹).re) μ) :
    let A := fun R p =>
      let γ := c1DysonContourArc Z hDiff hVel a R
      (c p*γ.integral (fun z => (X p-z)⁻¹^2)-
        conj (c p)*γ.integral (fun z => (conj (X p)-z)⁻¹^2)).re
    let E := fun p =>
      (c p*(Z a-X p)⁻¹-conj (c p)*(Z a-conj (X p))⁻¹).re
    (∀ᶠ R in atTop,Integrable (A R) μ) ∧
      Tendsto (fun R => ∫ p,A R p ∂μ) atTop (𝓝 (∫ p,E p ∂μ)) := by
  intro A E
  let M := fun R p =>
    (c p*(Z R-X p)⁻¹-conj (c p)*(Z R-conj (X p))⁻¹).re
  have hRemote := tendsto_integral_re_inverse_weighted_reflection_zero_of_ae_bound
    X hXM c hc hXB Z hRe hHeight
  have hEq (R : ℝ) (hR : a ≤ R) (p : α) : A R p=E p-M R p := by
    by_cases hZero : c p=0
    · simp only [A,M,E,hZero,map_zero,zero_mul,Complex.zero_re,sub_self]
    · have hFirst := integral_curve_doublePole_eq_inverse_endpoints hR Z (deriv Z)
        hDiff.continuous.continuousOn hVel.continuousOn
        (fun r _ => (hDiff r).hasDerivAt) (X p) (fun r hr => hNo p hZero r hr.1)
      have hSecond := integral_curve_doublePole_eq_inverse_endpoints hR Z (deriv Z)
        hDiff.continuous.continuousOn hVel.continuousOn
        (fun r _ => (hDiff r).hasDerivAt) (conj (X p)) (by
          intro r _ he
          have h := congrArg Complex.im he
          simp only [Complex.conj_im] at h
          linarith only [h,hUpper r,hXU p])
      have hInv (z w : ℂ) : (w-z)⁻¹=-(z-w)⁻¹ := by rw [show w-z=-(z-w) by ring,inv_neg]
      change (c p*(∫ r in a..R,deriv Z r*((X p-Z r)⁻¹^2))-
        conj (c p)*(∫ r in a..R,deriv Z r*((conj (X p)-Z r)⁻¹^2))).re=_
      simp only [inv_pow,←div_eq_mul_inv]
      rw [hFirst,hSecond,hInv (Z R) (X p),hInv (Z a) (X p),
        hInv (Z R) (conj (X p)),hInv (Z a) (conj (X p))]
      dsimp only [M,E]
      simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
      ring
  have hI : ∀ᶠ R in atTop,Integrable (A R) μ := by
    filter_upwards [hRemote.1,eventually_ge_atTop a] with R hIR hR
    exact (hEndpoint.sub hIR).congr (ae_of_all _ (fun p => (hEq R hR p).symm))
  refine ⟨hI,?_⟩
  have hLimit : Tendsto (fun R => (∫ p,E p ∂μ)-(∫ p,M R p ∂μ)) atTop (𝓝 (∫ p,E p ∂μ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=∫ p,E p ∂μ)).sub hRemote.2
  apply hLimit.congr'
  filter_upwards [hRemote.1,eventually_ge_atTop a] with R hIR hR
  rw [←integral_sub hEndpoint hIR]
  exact integral_congr_ae (ae_of_all _ (fun p => (hEq R hR p).symm))

theorem tendsto_integral_left_weighted_reflected_plain_strip
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (X : α → ℂ) (hXM : Measurable X) (hXU : ∀ p,0 < (X p).im)
    (c : α → ℂ) (hc : Integrable c μ) {B : ℝ}
    (hXB : ∀ᵐ p ∂μ,‖X p‖ ≤ B)
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun r => (Z r).re) atBot atBot)
    (hHeight : Tendsto (fun r => (Z r).im) atBot (𝓝 0))
    (hUpper : ∀ r,0 < (Z r).im) (a : ℝ)
    (hNo : ∀ p,c p ≠ 0 → ∀ r,r ≤ a → X p ≠ Z r)
    (hEndpoint : Integrable (fun p =>
      (c p*(X p-Z a)⁻¹-conj (c p)*(conj (X p)-Z a)⁻¹).re) μ) :
    let A := fun R p =>
      let γ := c1DysonContourArc Z hDiff hVel (-R) a
      (c p*γ.integral (fun z => (X p-z)⁻¹^2)-
        conj (c p)*γ.integral (fun z => (conj (X p)-z)⁻¹^2)).re
    let E := fun p =>
      (c p*(X p-Z a)⁻¹-conj (c p)*(conj (X p)-Z a)⁻¹).re
    (∀ᶠ R in atTop,Integrable (A R) μ) ∧
      Tendsto (fun R => ∫ p,A R p ∂μ) atTop (𝓝 (∫ p,E p ∂μ)) := by
  intro A E
  let M := fun R p =>
    (c p*(X p-Z (-R))⁻¹-conj (c p)*(conj (X p)-Z (-R))⁻¹).re
  have hReNeg : Tendsto (fun R : ℝ => (-Z (-R)).re) atTop atTop := by
    simpa only [Complex.neg_re,Function.comp_def] using tendsto_neg_atBot_atTop.comp (hRe.comp tendsto_neg_atTop_atBot)
  have hHeightNeg : Tendsto (fun R : ℝ => (-Z (-R)).im) atTop (𝓝 0) := by
    simpa only [Complex.neg_im,neg_zero,Function.comp_def] using (hHeight.comp tendsto_neg_atTop_atBot).neg
  have hRemoteRaw := tendsto_integral_re_inverse_weighted_reflection_zero_of_ae_bound
    (fun p => -X p) hXM.neg c hc (hXB.mono (fun p hp => by simpa only [norm_neg] using hp))
    (fun R : ℝ => -Z (-R)) hReNeg hHeightNeg
  have hRemote : (∀ᶠ R in atTop,Integrable (M R) μ) ∧
      Tendsto (fun R => ∫ p,M R p ∂μ) atTop (𝓝 0) := by
    have hArg₁ (R : ℝ) (p : α) : -Z (-R)-(-X p)=X p-Z (-R) := by ring
    have hArg₂ (R : ℝ) (p : α) : -Z (-R)-conj (-X p)=conj (X p)-Z (-R) := by rw [map_neg];ring
    simpa only [hArg₁,hArg₂] using hRemoteRaw
  have hEq (R : ℝ) (hR : -a ≤ R) (p : α) : A R p=E p-M R p := by
    have hOrder : -R ≤ a := by linarith only [hR]
    by_cases hZero : c p=0
    · simp only [A,M,E,hZero,map_zero,zero_mul,Complex.zero_re,sub_self]
    · have hFirst := integral_curve_doublePole_eq_inverse_endpoints hOrder Z (deriv Z)
        hDiff.continuous.continuousOn hVel.continuousOn
        (fun r _ => (hDiff r).hasDerivAt) (X p) (fun r hr => hNo p hZero r hr.2)
      have hSecond := integral_curve_doublePole_eq_inverse_endpoints hOrder Z (deriv Z)
        hDiff.continuous.continuousOn hVel.continuousOn
        (fun r _ => (hDiff r).hasDerivAt) (conj (X p)) (by
          intro r _ he
          have h := congrArg Complex.im he
          simp only [Complex.conj_im] at h
          linarith only [h,hUpper r,hXU p])
      change (c p*(∫ r in (-R)..a,deriv Z r*((X p-Z r)⁻¹^2))-
        conj (c p)*(∫ r in (-R)..a,deriv Z r*((conj (X p)-Z r)⁻¹^2))).re=_
      simp only [inv_pow,←div_eq_mul_inv]
      rw [hFirst,hSecond]
      dsimp only [M,E]
      simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im]
      ring
  have hI : ∀ᶠ R in atTop,Integrable (A R) μ := by
    filter_upwards [hRemote.1,eventually_ge_atTop (-a)] with R hIR hR
    exact (hEndpoint.sub hIR).congr (ae_of_all _ (fun p => (hEq R hR p).symm))
  refine ⟨hI,?_⟩
  have hLimit : Tendsto (fun R => (∫ p,E p ∂μ)-(∫ p,M R p ∂μ)) atTop (𝓝 (∫ p,E p ∂μ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=∫ p,E p ∂μ)).sub hRemote.2
  apply hLimit.congr'
  filter_upwards [hRemote.1,eventually_ge_atTop (-a)] with R hIR hR
  rw [←integral_sub hEndpoint hIR]
  exact integral_congr_ae (ae_of_all _ (fun p => (hEq R hR p).symm))

end
end AggarwalHuang
