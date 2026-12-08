import AggarwalHuang.HalfQuarticEndpointLogPairLargeConstant

/-! # Endpoint-log pair majorants on arbitrary measurable far subdomains -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 900000

theorem halfQuartic_endpointLog_pair_subset_integrable_integral_norm_le {P c C A : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC0 : 0 ≤ C) (hC : C ≤ 10000*Real.log P) (hA : 0 ≤ A)
    {T : Set (ℝ×ℝ)} (hT : MeasurableSet T)
    (hSub : T ⊆ Ioi ((P^2)⁻¹/10000) ×ˢ Ioi ((P^2)⁻¹/10000))
    (F : ℝ×ℝ → ℂ)
    (hF : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T))
    (hBound : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,
      ‖F p‖ ≤ A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
        (C+11*p.2+|Real.log (|p.2-c|)|)) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 100000000000000000*A*(Real.log P)^3 := by
  let ε := (P^2)⁻¹/10000
  let S := Ioi ε ×ˢ Ioi ε
  let G := fun p : ℝ×ℝ => ((A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
    (C+11*p.2+|Real.log (|p.2-c|)|) : ℝ):ℂ)
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hGM : Measurable G := by dsimp only [G,halfExponentialQuarticPoleWeight];fun_prop
  have hGNorm (p : ℝ×ℝ) (hp : p ∈ S) : ‖G p‖=
      A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
        (C+11*p.2+|Real.log (|p.2-c|)|) := by
    have hq : 0 ≤ p.1 := (hε.trans hp.1).le
    have hr : 0 ≤ p.2 := (hε.trans hp.2).le
    have hgq := halfExponentialQuarticPoleWeight_nonneg hq
    have hgr := halfExponentialQuarticPoleWeight_nonneg hr
    dsimp only [G]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  obtain ⟨hGI,hGB⟩ := halfQuartic_endpointLog_pair_integrable_integral_norm_le_large_constant_of_pointwise
    hP hcLower hcUpper hcOne hC hA G hGM.aestronglyMeasurable (fun p hp => (hGNorm p hp).le)
  have hGIT : IntegrableOn G T ((volume : Measure ℝ).prod volume) := hGI.mono_set hSub
  have hDom : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,‖F p‖ ≤ ‖G p‖ := by
    filter_upwards [hBound,ae_restrict_mem hT] with p hp hpT
    rw [hGNorm p (hSub hpT)]
    exact hp
  have hFI : IntegrableOn F T ((volume : Measure ℝ).prod volume) := hGIT.norm.mono' hF hDom
  have hComp := integral_mono_ae hFI.norm hGIT.norm hDom
  have hSubIntegral := setIntegral_mono_set hGI.norm (ae_of_all _ fun p => norm_nonneg (G p)) (ae_of_all _ fun _ hmem => hSub hmem)
  exact ⟨hFI,hComp.trans (hSubIntegral.trans hGB)⟩

theorem halfQuartic_endpointLog_pair_subset_integrable_integral_norm_le_of_pointwise {P c C A : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC0 : 0 ≤ C) (hC : C ≤ 10000*Real.log P) (hA : 0 ≤ A)
    {T : Set (ℝ×ℝ)} (hT : MeasurableSet T)
    (hSub : T ⊆ Ioi ((P^2)⁻¹/10000) ×ˢ Ioi ((P^2)⁻¹/10000))
    (F : ℝ×ℝ → ℂ)
    (hF : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T))
    (hBound : ∀ p ∈ T,‖F p‖ ≤ A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
      (C+11*p.2+|Real.log (|p.2-c|)|)) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 100000000000000000*A*(Real.log P)^3 := by
  exact halfQuartic_endpointLog_pair_subset_integrable_integral_norm_le hP hcLower hcUpper hcOne hC0 hC hA hT hSub F hF
    ((ae_restrict_mem hT).mono hBound)

end
end AggarwalHuang
