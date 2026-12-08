import AggarwalHuang.HalfQuarticShiftedLogFullFar

/-! # A finite Morse interval cancels the inverse-radius endpoint-log envelope -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem halfQuartic_endpointLog_weight_integrable_integral_le {P c C : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC : C ≤ 10000*Real.log P) :
    let ε := (P^2)⁻¹/10000
    let H := fun r : ℝ => halfExponentialQuarticPoleWeight r*(C+11*r+|Real.log (|r-c|)|)
    IntegrableOn H (Ioi ε) volume ∧ (∫ r in Ioi ε,H r) ≤ 200000000000*(Real.log P)^2 := by
  intro ε H
  let μ := (volume : Measure ℝ).restrict (Ioi ε)
  let g := halfExponentialQuarticPoleWeight
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hHalf := (source_phase_annulus_log_cutoff_bound hP).2
  have hHalfSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hHalf 2
  obtain ⟨hGI,hGB⟩ := halfQuartic_phase_cutoff_integrable_integral_le hP
  obtain ⟨hLI,hLB⟩ := halfQuartic_shiftedLog_phase_far_integrable_integral_le hP hcLower hcUpper hcOne
  change Integrable g μ at hGI
  change (∫ r,g r ∂μ) ≤ 6000*Real.log P at hGB
  change Integrable (fun r => g r*|Real.log (|r-c|)|) μ at hLI
  change (∫ r,g r*|Real.log (|r-c|)| ∂μ) ≤ 100000000000*(Real.log P)^2 at hLB
  obtain ⟨hFirstI,hFirstB⟩ := halfQuartic_first_moment_integrable_integral_le
  have hSub : Ioi ε ⊆ Ioi (0:ℝ) := fun r hr => hε.trans hr
  have hFirstCut : Integrable (fun r => g r*r) μ := hFirstI.mono_set hSub
  have hFirstBCut : (∫ r,g r*r ∂μ) ≤ 250000 :=
    (setIntegral_mono_set hFirstI ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hr.le) hr.le) (ae_of_all _ fun _ hmem => hSub hmem)).trans hFirstB
  let M := fun r : ℝ => C*g r+11*(g r*r)+g r*|Real.log (|r-c|)|
  have hMI : Integrable M μ := ((hGI.const_mul C).add (hFirstCut.const_mul 11)).add hLI
  have hEq : H=M := by funext r;dsimp only [H,M,g];ring
  have hHIntegral : (∫ r,M r ∂μ)=C*(∫ r,g r ∂μ)+11*(∫ r,g r*r ∂μ)+
      (∫ r,g r*|Real.log (|r-c|)| ∂μ) := by
    have h01 := integral_add (hGI.const_mul C) (hFirstCut.const_mul 11)
    have h012 := integral_add ((hGI.const_mul C).add (hFirstCut.const_mul 11)) hLI
    simp only [Pi.add_apply] at h01 h012
    dsimp only [M]
    rw [h012,h01]
    simp only [integral_const_mul]
  have hG0 : 0 ≤ ∫ r,g r ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => halfExponentialQuarticPoleWeight_nonneg (hε.trans hr).le)
  have hScale := mul_le_mul hC hGB hG0 (by positivity : 0 ≤ 10000*Real.log P)
  have hMB : (∫ r,M r ∂μ) ≤ 200000000000*(Real.log P)^2 := by
    rw [hHIntegral]
    nlinarith only [hScale,hFirstBCut,hLB,hHalfSq]
  rw [hEq]
  exact ⟨hMI,hMB⟩

theorem finiteMorse_endpointLog_subset_integrable_integral_norm_le {P c C A R : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC0 : 0 ≤ C) (hC : C ≤ 10000*Real.log P) (hA : 0 ≤ A) (hR : 0 < R)
    {T : Set (ℝ×ℝ)} (hT : MeasurableSet T)
    (hSub : T ⊆ Icc (-R) R ×ˢ Ioi ((P^2)⁻¹/10000)) (F : ℝ×ℝ → ℂ)
    (hF : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T))
    (hBound : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,
      ‖F p‖ ≤ (A/R)*halfExponentialQuarticPoleWeight p.2*(C+11*p.2+|Real.log (|p.2-c|)|)) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 10000000000000*A*(Real.log P)^2 := by
  let ε := (P^2)⁻¹/10000
  let S := Icc (-R) R ×ˢ Ioi ε
  let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
  let ν := (volume : Measure ℝ).restrict (Ioi ε)
  let H := fun r : ℝ => halfExponentialQuarticPoleWeight r*(C+11*r+|Real.log (|r-c|)|)
  let M := fun p : ℝ×ℝ => (A/R)*H p.2
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  obtain ⟨hHI,hHB⟩ := halfQuartic_endpointLog_weight_integrable_integral_le hP hcLower hcUpper hcOne hC
  change Integrable H ν at hHI
  change (∫ r,H r ∂ν) ≤ 200000000000*(Real.log P)^2 at hHB
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hMProd : Integrable M (μ.prod ν) := by
    simpa only [M,one_mul] using (hOne.mul_prod hHI).const_mul (A/R)
  have hMS : IntegrableOn M S ((volume : Measure ℝ).prod volume) := by
    simpa only [IntegrableOn, μ, ν, Measure.prod_restrict, S] using hMProd
  have hMT : IntegrableOn M T ((volume : Measure ℝ).prod volume) := hMS.mono_set hSub
  have hDom : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,‖F p‖ ≤ M p := by
    filter_upwards [hBound,ae_restrict_mem hT] with p hp _
    exact hp.trans_eq (by dsimp only [M,H];ring)
  have hFI : IntegrableOn F T ((volume : Measure ℝ).prod volume) := hMT.mono' hF hDom
  have hComp := integral_mono_ae hFI.norm hMT hDom
  have hMNonneg : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict S,0 ≤ M p :=
    (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)).mono fun p hp => by
      have hr0 : 0 ≤ p.2 := (hε.trans hp.2).le
      have hg := halfExponentialQuarticPoleWeight_nonneg hr0
      dsimp only [M,H]
      positivity
  have hSubsetInt := setIntegral_mono_set hMS hMNonneg (ae_of_all _ fun _ hmem => hSub hmem)
  have hMass : (∫ _ : ℝ,(1:ℝ) ∂μ)=2*R := by
    rw [integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by linarith only [hR] : -R ≤ R)]
    ring
  have hMIntegral : (∫ p,M p ∂μ.prod ν)=2*A*(∫ r,H r ∂ν) := by
    have h := integral_prod_mul (μ:=μ) (ν:=ν) (fun _ : ℝ => (1:ℝ)) H
    simp only [one_mul,hMass] at h
    dsimp only [M]
    rw [integral_const_mul,h]
    field_simp [hR.ne']
  have hMSBound : (∫ p in S,M p ∂((volume : Measure ℝ).prod volume)) ≤ 10000000000000*A*(Real.log P)^2 := by
    have hScale := mul_le_mul_of_nonneg_left hHB (by positivity : 0 ≤ 2*A)
    have hPos : 0 ≤ A*(Real.log P)^2 := by positivity
    have hFinal : (∫ p,M p ∂μ.prod ν) ≤ 10000000000000*A*(Real.log P)^2 := by
      rw [hMIntegral]
      nlinarith only [hScale,hPos]
    simpa only [μ,ν,Measure.prod_restrict,S] using hFinal
  exact ⟨hFI,hComp.trans (hSubsetInt.trans hMSBound)⟩

theorem finiteMorse_endpointLog_box_integrable_integral_norm_le {P c C A R : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC0 : 0 ≤ C) (hC : C ≤ 10000*Real.log P) (hA : 0 ≤ A) (hR : 0 < R) (F : ℝ×ℝ → ℂ) :
    let S := Icc (-R) R ×ˢ Ioi ((P^2)⁻¹/10000)
    AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict S) →
    (∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict S,
      ‖F p‖ ≤ (A/R)*halfExponentialQuarticPoleWeight p.2*(C+11*p.2+|Real.log (|p.2-c|)|)) →
    IntegrableOn F S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 10000000000000*A*(Real.log P)^2 := by
  intro S hF hBound
  exact finiteMorse_endpointLog_subset_integrable_integral_norm_le hP hcLower hcUpper hcOne hC0 hC hA hR
    (measurableSet_Icc.prod measurableSet_Ioi) Subset.rfl F hF hBound

theorem finiteMorse_endpointLog_subset_integrable_integral_norm_le_of_pointwise {P c C A R : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC0 : 0 ≤ C) (hC : C ≤ 10000*Real.log P) (hA : 0 ≤ A) (hR : 0 < R)
    {T : Set (ℝ×ℝ)} (hT : MeasurableSet T)
    (hSub : T ⊆ Icc (-R) R ×ˢ Ioi ((P^2)⁻¹/10000)) (F : ℝ×ℝ → ℂ)
    (hF : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T))
    (hBound : ∀ p ∈ T,
      ‖F p‖ ≤ (A/R)*halfExponentialQuarticPoleWeight p.2*(C+11*p.2+|Real.log (|p.2-c|)|)) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 10000000000000*A*(Real.log P)^2 := by
  exact finiteMorse_endpointLog_subset_integrable_integral_norm_le hP hcLower hcUpper hcOne hC0 hC hA hR hT hSub F hF
    ((ae_restrict_mem hT).mono hBound)

end
end AggarwalHuang
