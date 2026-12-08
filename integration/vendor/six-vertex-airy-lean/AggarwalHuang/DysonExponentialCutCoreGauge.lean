import AggarwalHuang.ExponentialArmLogCutCancellation
import AggarwalHuang.DysonSmallPhaseGaugeBound

/-! # The true small phase source gauge cancels the exponential cut prefactor -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 900000

theorem dyson_small_phase_exponential_cut_gauge_le_three {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b P q : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ : ℕ) (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (hShift : |a-b| ≤ (10000*P^10)⁻¹)
    (hq : 0 ≤ q) (hqP : q ≤ (P^2)⁻¹) {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t a x z=
      finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q:ℂ)) :
    let δ := (a-b)/t
    Real.exp ((finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re-
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-δ*(a+b)/2)*
        Real.exp (δ*z.re) ≤ 3 := by
  intro δ
  have hUpper₂ : 0 < (stieltjesSpectralPoint u₂ v₂).im := by
    simpa only [stieltjesSpectralPoint,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,mul_one,Complex.I_re,mul_zero,add_zero,zero_add] using hv₂
  have hRatio := (dyson_small_phase_mixed_gauge_bound x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    k₁ hBand₁ hP hN hT hInv ha hb hShift hq hqP (by norm_num : (0:ℝ) ≤ 0)
    (by positivity : (0:ℝ) ≤ (P^2)⁻¹) hz hUpper₂ hPhase (by simp only [Complex.ofReal_zero,add_zero])).1
  rw [norm_div,norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hz,
    norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hUpper₂,←Real.exp_sub] at hRatio
  have hObs := congrArg Complex.re (finiteDysonPhase_observation_sub x ht b a z)
  simp only [Complex.sub_re,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.ofReal_sub,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,zero_div,zero_mul,sub_zero] at hObs
  have hPRe := congrArg Complex.re hPhase
  simp only [Complex.add_re,Complex.ofReal_re] at hPRe
  have hId : (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re-
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-δ*(a+b)/2+δ*z.re=
      (finiteDysonPhase t b x z).re-(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-q := by
    dsimp only [δ]
    linear_combination -hPRe-hObs
  rw [←Real.exp_add,hId]
  exact (Real.exp_le_exp.mpr (by linarith only [hq])).trans hRatio

theorem norm_exponential_cut_weighted_by_core_gauge_le {R δ C : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) {w v z : ℂ} (hz : 0 ≤ z.im)
    (hW : R ≤ w.re-z.re) (hV : R ≤ v.re-z.re)
    (hGauge : Real.exp C*Real.exp (δ*z.re) ≤ 3) :
    Real.exp C*‖exponentialArmLogCut δ w v z‖ ≤ 3*Real.pi*‖w-v‖/R := by
  have h := mul_le_mul_of_nonneg_left (norm_exponentialArmLogCut_le_of_re_gap hR hδ hz hW hV)
    (Real.exp_nonneg C)
  calc
    _ ≤ Real.exp C*(Real.pi*Real.exp (δ*z.re)*‖w-v‖/R) := h
    _ = (Real.exp C*Real.exp (δ*z.re))*(Real.pi*‖w-v‖/R) := by ring
    _ ≤ 3*(Real.pi*‖w-v‖/R) := mul_le_mul_of_nonneg_right hGauge (by positivity)
    _ = _ := by ring

end
end AggarwalHuang
