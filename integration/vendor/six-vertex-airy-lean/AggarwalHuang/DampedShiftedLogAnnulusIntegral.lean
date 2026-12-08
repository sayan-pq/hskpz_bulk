import AggarwalHuang.HalfQuarticShiftedLogAnnulus

/-! # An endpoint logarithm has a genuine product-integral bound on the reversed strip -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem damped_shiftedLog_annulus_integrable_integral_norm_le {P c C A : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC : 0 ≤ C) (hCup : C ≤ 10000*Real.log P) (hA : 0 ≤ A)
    (F : ℝ×ℝ → ℂ) :
    let R := Ioi (100*(P^2)⁻¹) ×ˢ Ioc ((P^2)⁻¹/10000) (100*(P^2)⁻¹)
    AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict R) →
    (∀ p ∈ R,‖F p‖ ≤ A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
      (C+|Real.log (|p.2-c|)|)) →
    IntegrableOn F R ((volume : Measure ℝ).prod volume) ∧
      (∫ p in R,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 72360000000000*A*(Real.log P)^3 := by
  intro R hFM hPoint
  let Q := Ioi (100*(P^2)⁻¹)
  let T := Ioc ((P^2)⁻¹/10000) (100*(P^2)⁻¹)
  let μ := (volume : Measure ℝ).restrict Q
  let ν := (volume : Measure ℝ).restrict T
  let g := halfExponentialQuarticPoleWeight
  let L := fun r : ℝ => g r*|Real.log (|r-c|)|
  let H := fun r : ℝ => g r*(C+|Real.log (|r-c|)|)
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹/10000 := by positivity
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  obtain ⟨hGI,hGB⟩ := halfQuartic_phase_cutoff_integrable_integral_le hP
  have hQSub : Q ⊆ Ioi ((P^2)⁻¹/10000) := by
    intro q hq
    exact lt_of_le_of_lt (by linarith only [hε] : (P^2)⁻¹/10000 ≤ 100*(P^2)⁻¹) hq
  have hTSub : T ⊆ Ioi ((P^2)⁻¹/10000) := fun _ h => h.1
  have hIQ : Integrable g μ := hGI.mono_set hQSub
  have hIT : Integrable g ν := hGI.mono_set hTSub
  have hNonneg : ∀ᵐ q ∂volume.restrict (Ioi ((P^2)⁻¹/10000)),0 ≤ g q :=
    (ae_restrict_mem measurableSet_Ioi).mono fun q hq => halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le
  have hBQ : (∫ q,g q ∂μ) ≤ 6000*Real.log P :=
    (setIntegral_mono_set hGI hNonneg (ae_of_all _ fun _ hmem => hQSub hmem)).trans hGB
  have hBT : (∫ q,g q ∂ν) ≤ 6000*Real.log P :=
    (setIntegral_mono_set hGI hNonneg (ae_of_all _ fun _ hmem => hTSub hmem)).trans hGB
  obtain ⟨hIL,hBL⟩ := halfQuartic_shiftedLog_phase_annulus_integrable_integral_le hP hcLower hcUpper hcOne
  have hIH : Integrable H ν := by
    have h := (hIT.const_mul C).add hIL
    convert h using 1
    funext r
    dsimp only [H,L,g,Pi.add_apply]
    ring
  have hBH : (∫ r,H r ∂ν) ≤ 12060000000*(Real.log P)^2 := by
    have hEq : H=(fun r => C*g r+L r) := by funext r;dsimp only [H,L];ring
    rw [hEq,integral_add (hIT.const_mul C) hIL,integral_const_mul]
    have hFirst := mul_le_mul_of_nonneg_left hBT hC
    have hSecond := mul_le_mul_of_nonneg_right hCup (by positivity : 0 ≤ 6000*Real.log P)
    nlinarith only [hFirst,hSecond,hBL]
  let M := fun p : ℝ×ℝ => A*g p.1*H p.2
  have hIM : Integrable M (μ.prod ν) := by
    have h := (hIQ.mul_prod hIH).const_mul A
    convert h using 1
    funext p
    dsimp only [M]
    ring
  have hDomain : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p ∈ R := by
    have h₁ : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.1 ∈ Q :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi : ∀ᵐ q ∂μ,q ∈ Q)
    have h₂ : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.2 ∈ T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc : ∀ᵐ q ∂ν,q ∈ T)
    exact h₁.and h₂
  have hDom : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,‖F p‖ ≤ M p := by
    filter_upwards [hDomain] with p hp
    exact (hPoint p hp).trans_eq (by dsimp only [M,H,g];ring)
  have hFM' : AEStronglyMeasurable F (μ.prod ν) := by
    simpa only [μ,ν,Q,T,R,Measure.prod_restrict] using hFM
  have hIF : Integrable F (μ.prod ν) := hIM.mono' hFM' hDom
  have hInt := integral_mono_ae hIF.norm hIM hDom
  have hEq : (∫ p,M p ∂μ.prod ν)=A*(∫ q,g q ∂μ)*(∫ r,H r ∂ν) := by
    dsimp only [M]
    rw [show (fun p : ℝ×ℝ => A*g p.1*H p.2)=(fun p : ℝ×ℝ => A*(g p.1*H p.2)) by funext p;ring,
      integral_const_mul,integral_prod_mul]
    ring
  have hQ0 : 0 ≤ ∫ q,g q ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => halfExponentialQuarticPoleWeight_nonneg
      (hε.trans (hQSub hq)).le)
  have hH0 : 0 ≤ ∫ r,H r ∂ν := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
      dsimp only [H]
      exact mul_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hr.1).le) (by positivity))
  have hProduct := mul_le_mul (mul_le_mul_of_nonneg_left hBQ hA) hBH hH0
    (by positivity : 0 ≤ A*(6000*Real.log P))
  rw [hEq] at hInt
  have hBound : (∫ p,‖F p‖ ∂μ.prod ν) ≤ 72360000000000*A*(Real.log P)^3 := by
    nlinarith only [hInt,hProduct]
  simpa only [IntegrableOn,R,μ,ν,Q,T,Measure.prod_restrict] using And.intro hIF hBound

end
end AggarwalHuang
