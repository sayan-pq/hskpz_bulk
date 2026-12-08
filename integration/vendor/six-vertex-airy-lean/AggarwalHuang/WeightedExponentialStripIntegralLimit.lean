import AggarwalHuang.WeightedPrimitiveIntegralAELimit

/-! # A reflected exponential strip limit after the genuine core integration -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem tendsto_integral_right_weighted_reflected_exponential_strip
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (X : α → ℂ) (hXM : Measurable X) (hXU : ∀ p,0 < (X p).im)
    (c : α → ℂ) (hc : Integrable c μ) {B δ : ℝ} (hδ : 0 < δ)
    (hXB : ∀ᵐ p ∂μ,‖X p‖ ≤ B)
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun r => (Z r).re) atTop atTop)
    (hHeight : Tendsto (fun r => (Z r).im) atTop (𝓝 0))
    (hUpper : ∀ r,0 < (Z r).im) (a : ℝ)
    (hSlit : ∀ p,c p ≠ 0 → ∀ r,a ≤ r → Z r-X p ∈ Complex.slitPlane)
    (hEndpoint : Integrable (fun p =>
      (c p*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-X p)-
        conj (c p)*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-conj (X p))).re) μ) :
    let A := fun R p =>
      let γ := c1DysonContourArc Z hDiff hVel a R
      (c p*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(z-X p))/(z-X p)^2)-
        conj (c p)*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(z-conj (X p)))/(z-conj (X p))^2)).re
    let E := fun p =>
      (c p*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-X p)-
        conj (c p)*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-conj (X p))).re
    (∀ᶠ R in atTop,Integrable (A R) μ) ∧
      Tendsto (fun R => ∫ p,A R p ∂μ) atTop (𝓝 (-(∫ p,E p ∂μ))) := by
  intro A E
  let M := fun R p =>
    (c p*scaledExponentialDoublePolePrimitiveDeriv δ (Z R-X p)-
      conj (c p)*scaledExponentialDoublePolePrimitiveDeriv δ (Z R-conj (X p))).re
  have hRemote := tendsto_integral_re_scaledFirstPrimitive_weighted_reflection_zero_of_ae_bound
    X hXM c hc hδ hXB Z hRe hHeight
  have hEq (R : ℝ) (hR : a ≤ R) (p : α) : A R p=M R p-E p := by
    by_cases hZero : c p=0
    · simp only [A,M,E,hZero,map_zero,zero_mul,Complex.zero_re,sub_self]
    · let γ := c1DysonContourArc Z hDiff hVel a R
      have hFirst := γ.exponential_right_doublePole_integral_eq_deriv_endpoints hR hδ (X p)
        (fun r hr => hSlit p hZero r hr.1)
      have hSecond := γ.exponential_right_doublePole_integral_eq_deriv_endpoints hR hδ (conj (X p)) (by
        intro r hr
        apply Complex.mem_slitPlane_iff.mpr
        right
        have h : 0 < (Z r-conj (X p)).im := by
          simp only [Complex.sub_im,Complex.conj_im]
          linarith only [hUpper r,hXU p]
        exact h.ne')
      change (c p*γ.integral _-conj (c p)*γ.integral _).re=_
      rw [hFirst,hSecond]
      change (c p*(scaledExponentialDoublePolePrimitiveDeriv δ (Z R-X p)-
          scaledExponentialDoublePolePrimitiveDeriv δ (Z a-X p))-
        conj (c p)*(scaledExponentialDoublePolePrimitiveDeriv δ (Z R-conj (X p))-
          scaledExponentialDoublePolePrimitiveDeriv δ (Z a-conj (X p)))).re=M R p-E p
      dsimp only [M,E]
      simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im]
      ring
  have hI : ∀ᶠ R in atTop,Integrable (A R) μ := by
    filter_upwards [hRemote.1,eventually_ge_atTop a] with R hIR hR
    exact (hIR.sub hEndpoint).congr (ae_of_all _ (fun p => (hEq R hR p).symm))
  refine ⟨hI,?_⟩
  have hLimit : Tendsto (fun R => (∫ p,M R p ∂μ)-(∫ p,E p ∂μ)) atTop (𝓝 (-(∫ p,E p ∂μ))) := by
    simpa only [zero_sub] using hRemote.2.sub (tendsto_const_nhds (x:=∫ p,E p ∂μ))
  apply hLimit.congr'
  filter_upwards [hRemote.1,eventually_ge_atTop a] with R hIR hR
  rw [←integral_sub hIR hEndpoint]
  exact integral_congr_ae (ae_of_all _ (fun p => (hEq R hR p).symm))

theorem tendsto_integral_left_weighted_reflected_exponential_strip
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (X : α → ℂ) (hXM : Measurable X) (hXU : ∀ p,0 < (X p).im)
    (c : α → ℂ) (hc : Integrable c μ) {B δ : ℝ} (hδ : 0 < δ)
    (hXB : ∀ᵐ p ∂μ,‖X p‖ ≤ B)
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun r => (Z r).re) atBot atBot)
    (hHeight : Tendsto (fun r => (Z r).im) atBot (𝓝 0))
    (hUpper : ∀ r,0 < (Z r).im) (a : ℝ)
    (hSlit : ∀ p,c p ≠ 0 → ∀ r,r ≤ a → X p-Z r ∈ Complex.slitPlane)
    (hEndpoint : Integrable (fun p =>
      (c p*scaledExponentialDoublePolePrimitiveDeriv δ (X p-Z a)-
        conj (c p)*scaledExponentialDoublePolePrimitiveDeriv δ (conj (X p)-Z a)).re) μ) :
    let A := fun R p =>
      let γ := c1DysonContourArc Z hDiff hVel (-R) a
      (c p*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(X p-z))/(X p-z)^2)-
        conj (c p)*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(conj (X p)-z))/(conj (X p)-z)^2)).re
    let E := fun p =>
      (c p*scaledExponentialDoublePolePrimitiveDeriv δ (X p-Z a)-
        conj (c p)*scaledExponentialDoublePolePrimitiveDeriv δ (conj (X p)-Z a)).re
    (∀ᶠ R in atTop,Integrable (A R) μ) ∧
      Tendsto (fun R => ∫ p,A R p ∂μ) atTop (𝓝 (-(∫ p,E p ∂μ))) := by
  intro A E
  let M := fun R p =>
    (c p*scaledExponentialDoublePolePrimitiveDeriv δ (X p-Z (-R))-
      conj (c p)*scaledExponentialDoublePolePrimitiveDeriv δ (conj (X p)-Z (-R))).re
  have hReNeg : Tendsto (fun R : ℝ => (-Z (-R)).re) atTop atTop := by
    simpa only [Complex.neg_re] using tendsto_neg_atBot_atTop.comp (hRe.comp tendsto_neg_atTop_atBot)
  have hHeightNeg : Tendsto (fun R : ℝ => (-Z (-R)).im) atTop (𝓝 0) := by
    simpa only [Complex.neg_im,neg_zero] using (hHeight.comp tendsto_neg_atTop_atBot).neg
  have hRemoteRaw := tendsto_integral_re_scaledFirstPrimitive_weighted_reflection_zero_of_ae_bound
    (fun p => -X p) hXM.neg c hc hδ (hXB.mono (fun p hp => by simpa only [norm_neg] using hp))
    (fun R : ℝ => -Z (-R)) hReNeg hHeightNeg
  have hRemote : (∀ᶠ R in atTop,Integrable (M R) μ) ∧
      Tendsto (fun R => ∫ p,M R p ∂μ) atTop (𝓝 0) := by
    have hArg₁ (R : ℝ) (p : α) : -Z (-R)-(-X p)=X p-Z (-R) := by ring
    have hArg₂ (R : ℝ) (p : α) : -Z (-R)-conj (-X p)=conj (X p)-Z (-R) := by rw [map_neg];ring
    simpa only [hArg₁,hArg₂] using hRemoteRaw
  have hEq (R : ℝ) (hR : -a ≤ R) (p : α) : A R p=M R p-E p := by
    have hOrder : -R ≤ a := by linarith only [hR]
    by_cases hZero : c p=0
    · simp only [A,M,E,hZero,map_zero,zero_mul,Complex.zero_re,sub_self]
    · let γ := c1DysonContourArc Z hDiff hVel (-R) a
      have hFirst := γ.exponential_doublePole_integral_eq_deriv_endpoints hOrder hδ (X p)
        (fun r hr => hSlit p hZero r hr.2)
      have hSecond := γ.exponential_doublePole_integral_eq_deriv_endpoints hOrder hδ (conj (X p)) (by
        intro r hr
        apply Complex.mem_slitPlane_iff.mpr
        right
        have h : (conj (X p)-Z r).im < 0 := by
          simp only [Complex.sub_im,Complex.conj_im]
          linarith only [hUpper r,hXU p]
        exact h.ne)
      change (c p*γ.integral _-conj (c p)*γ.integral _).re=_
      rw [hFirst,hSecond]
      change (c p*(scaledExponentialDoublePolePrimitiveDeriv δ (X p-Z (-R))-
          scaledExponentialDoublePolePrimitiveDeriv δ (X p-Z a))-
        conj (c p)*(scaledExponentialDoublePolePrimitiveDeriv δ (conj (X p)-Z (-R))-
          scaledExponentialDoublePolePrimitiveDeriv δ (conj (X p)-Z a))).re=M R p-E p
      dsimp only [M,E]
      simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im]
      ring
  have hI : ∀ᶠ R in atTop,Integrable (A R) μ := by
    filter_upwards [hRemote.1,eventually_ge_atTop (-a)] with R hIR hR
    exact (hIR.sub hEndpoint).congr (ae_of_all _ (fun p => (hEq R hR p).symm))
  refine ⟨hI,?_⟩
  have hLimit : Tendsto (fun R => (∫ p,M R p ∂μ)-(∫ p,E p ∂μ)) atTop (𝓝 (-(∫ p,E p ∂μ))) := by
    simpa only [zero_sub] using hRemote.2.sub (tendsto_const_nhds (x:=∫ p,E p ∂μ))
  apply hLimit.congr'
  filter_upwards [hRemote.1,eventually_ge_atTop (-a)] with R hIR hR
  rw [←integral_sub hIR hEndpoint]
  exact integral_congr_ae (ae_of_all _ (fun p => (hEq R hR p).symm))

end
end AggarwalHuang
