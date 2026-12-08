import AggarwalHuang.HalfQuarticShiftedLogFullFar

/-! # Genuine pair integrability for a full far-domain endpoint logarithm -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem halfQuartic_endpointLog_pair_integrable_integral_norm_le {P c C A : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC : C ≤ 1000*Real.log P) (hA : 0 ≤ A) (F : ℝ×ℝ → ℂ) :
    let ε := (P^2)⁻¹/10000
    let T := Ioi ε ×ˢ Ioi ε
    AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) →
    (∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,
      ‖F p‖ ≤ A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
        (C+11*p.2+|Real.log (|p.2-c|)|)) →
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 10000000000000000*A*(Real.log P)^3 := by
  intro ε T hF hBound
  let μ := (volume : Measure ℝ).restrict (Ioi ε)
  let g := halfExponentialQuarticPoleWeight
  let H := fun r : ℝ => (1000*Real.log P)*g r+11*(g r*r)+g r*|Real.log (|r-c|)|
  let M := fun p : ℝ×ℝ => A*(g p.1*H p.2)
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hHalf : (1/2:ℝ) ≤ Real.log P := (source_phase_annulus_log_cutoff_bound hP).2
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
  have hHI : Integrable H μ := ((hGI.const_mul (1000*Real.log P)).add (hFirstCut.const_mul 11)).add hLI
  have hHIntegral : (∫ r,H r ∂μ)=(1000*Real.log P)*(∫ r,g r ∂μ)+
      11*(∫ r,g r*r ∂μ)+(∫ r,g r*|Real.log (|r-c|)| ∂μ) := by
    have h01 := integral_add (hGI.const_mul (1000*Real.log P)) (hFirstCut.const_mul 11)
    have h012 := integral_add ((hGI.const_mul (1000*Real.log P)).add (hFirstCut.const_mul 11)) hLI
    simp only [Pi.add_apply] at h01 h012
    dsimp only [H]
    rw [h012,h01]
    simp only [integral_const_mul]
  have hHB : (∫ r,H r ∂μ) ≤ 200000000000*(Real.log P)^2 := by
    have hScale := mul_le_mul_of_nonneg_left hGB (by positivity : 0 ≤ 1000*Real.log P)
    rw [hHIntegral]
    nlinarith only [hScale,hFirstBCut,hLB,hHalfSq]
  have hH0 : 0 ≤ ∫ r,H r ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
      have hr0 : 0 ≤ r := (hε.trans hr).le
      have hg : 0 ≤ g r := halfExponentialQuarticPoleWeight_nonneg hr0
      dsimp only [H]
      positivity)
  have hMI : Integrable M (μ.prod μ) := (hGI.mul_prod hHI).const_mul A
  have hDomain : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p ∈ T := by
    simpa only [μ,Measure.prod_restrict,T] using
      (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi) :
        ∀ᵐ p : ℝ×ℝ ∂((volume : Measure ℝ).prod volume).restrict T,p ∈ T)
  have hF' : AEStronglyMeasurable F (μ.prod μ) := by simpa only [μ,Measure.prod_restrict,T] using hF
  have hBound' : ∀ᵐ p ∂μ.prod μ,
      ‖F p‖ ≤ A*g p.1*g p.2*(C+11*p.2+|Real.log (|p.2-c|)|) := by
    simpa only [μ,Measure.prod_restrict,T,g] using hBound
  have hDom : ∀ᵐ p ∂μ.prod μ,‖F p‖ ≤ M p := by
    filter_upwards [hDomain,hBound'] with p hp hfp
    have hq0 : 0 ≤ p.1 := (hε.trans hp.1).le
    have hr0 : 0 ≤ p.2 := (hε.trans hp.2).le
    have hgq : 0 ≤ g p.1 := halfExponentialQuarticPoleWeight_nonneg hq0
    have hgr : 0 ≤ g p.2 := halfExponentialQuarticPoleWeight_nonneg hr0
    apply hfp.trans
    have h := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left hC (11*p.2))
      (|Real.log (|p.2-c|)|)) (mul_nonneg (mul_nonneg hA hgq) hgr)
    exact h.trans_eq (by dsimp only [M,H];ring)
  have hFI : Integrable F (μ.prod μ) := hMI.mono' hF' hDom
  have hCompare := integral_mono_ae hFI.norm hMI hDom
  have hMIntegral : (∫ p,M p ∂μ.prod μ)=A*(∫ q,g q ∂μ)*(∫ r,H r ∂μ) := by
    dsimp only [M]
    rw [integral_const_mul,integral_prod_mul]
    ring
  rw [hMIntegral] at hCompare
  have hProduct := mul_le_mul (mul_le_mul_of_nonneg_left hGB hA) hHB hH0
    (by positivity : 0 ≤ A*(6000*Real.log P))
  have hRate : A*(6000*Real.log P)*(200000000000*(Real.log P)^2) ≤ 10000000000000000*A*(Real.log P)^3 := by
    have hPos : 0 ≤ A*(Real.log P)^3 := by positivity
    nlinarith only [hPos]
  have hFinal := hCompare.trans (hProduct.trans hRate)
  simpa only [IntegrableOn,μ,Measure.prod_restrict,T] using And.intro hFI hFinal

theorem halfQuartic_endpointLog_pair_integrable_integral_norm_le_of_pointwise {P c C A : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC : C ≤ 1000*Real.log P) (hA : 0 ≤ A) (F : ℝ×ℝ → ℂ) :
    let ε := (P^2)⁻¹/10000
    let T := Ioi ε ×ˢ Ioi ε
    AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) →
    (∀ p ∈ T,‖F p‖ ≤ A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
      (C+11*p.2+|Real.log (|p.2-c|)|)) →
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 10000000000000000*A*(Real.log P)^3 := by
  intro ε T hF hBound
  exact halfQuartic_endpointLog_pair_integrable_integral_norm_le hP hcLower hcUpper hcOne hC hA F hF
    ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono hBound)

end
end AggarwalHuang
