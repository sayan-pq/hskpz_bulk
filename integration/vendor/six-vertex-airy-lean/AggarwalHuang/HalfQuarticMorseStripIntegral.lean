import AggarwalHuang.HalfExponentialQuarticPoleMoment

/-! # The actual half-decay envelope on a finite Morse strip -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem halfQuartic_morse_strip_integrable_integral_norm_le {P R A : ℝ}
    (hP : 2 ≤ P) (hR : 0 < R) (hA : 0 ≤ A) :
    let T := Icc (-(10*R)) (10*R) ×ˢ Ioi (100*(P^2)⁻¹)
    let K := fun p : ℝ×ℝ => A*halfExponentialQuarticPoleWeight p.2
    IntegrableOn K T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖K p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 120000*A*R*Real.log P := by
  intro T K
  let μ := (volume : Measure ℝ).restrict (Icc (-(10*R)) (10*R))
  let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hεOne : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hP,sq_nonneg (P-2)])
  have hFull := (halfExponentialQuarticPoleWeight_integrable_integral_le hε hεOne).1
  have hSub : Ioi (100*(P^2)⁻¹) ⊆ Ioi ((P^2)⁻¹) := by
    intro q hq
    exact lt_of_le_of_lt (by linarith only [hε] : (P^2)⁻¹ ≤ 100*(P^2)⁻¹) hq
  have hI : Integrable halfExponentialQuarticPoleWeight ν := hFull.mono_set hSub
  have hInt : (∫ q,halfExponentialQuarticPoleWeight q ∂ν) ≤ 6000*Real.log P := by
    have hMon := setIntegral_mono_set hFull
      ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le)
      (ae_of_all _ fun _ h => hSub h)
    exact hMon.trans (halfExponentialQuarticPoleWeight_integral_le_log hP)
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hK : Integrable K (μ.prod ν) := by
    have h := (hOne.mul_prod hI).const_mul A
    simpa only [K,one_mul] using h
  have hNonneg : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,0 ≤ K p := by
    have hAE : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.2 ∈ Ioi (100*(P^2)⁻¹) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi : ∀ᵐ q ∂ν,q ∈ Ioi (100*(P^2)⁻¹))
    filter_upwards [hAE] with p hp
    have hp' : 100*(P^2)⁻¹ < p.2 := hp
    exact mul_nonneg hA (halfExponentialQuarticPoleWeight_nonneg (by linarith only [hp',hε]))
  have hMass : (∫ _ : ℝ,(1:ℝ) ∂μ)=20*R := by
    rw [integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by linarith only [hR] : -(10*R) ≤ 10*R)]
    ring
  have hEq : (∫ p,K p ∂μ.prod ν)=20*A*R*(∫ q,halfExponentialQuarticPoleWeight q ∂ν) := by
    have h := integral_prod_mul (μ := μ) (ν := ν) (fun _ : ℝ => (1:ℝ)) halfExponentialQuarticPoleWeight
    simp only [one_mul,hMass] at h
    dsimp only [K]
    rw [integral_const_mul,h]
    ring
  have hNorm : (∫ p,‖K p‖ ∂μ.prod ν)=(∫ p,K p ∂μ.prod ν) :=
    integral_congr_ae (hNonneg.mono fun _ h => Real.norm_of_nonneg h)
  have hBound : (∫ p,‖K p‖ ∂μ.prod ν) ≤ 120000*A*R*Real.log P := by
    rw [hNorm,hEq]
    have h := mul_le_mul_of_nonneg_left hInt (by positivity : 0 ≤ 20*A*R)
    nlinarith only [h]
  simpa only [T,μ,ν,IntegrableOn,Measure.prod_restrict] using And.intro hK hBound

end
end AggarwalHuang
