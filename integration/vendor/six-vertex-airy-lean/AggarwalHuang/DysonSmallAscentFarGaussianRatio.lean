import AggarwalHuang.DysonSmallPhaseGaugeBound

/-! # Mixed-source Gaussian decay from a small ascent point to an ascent tail -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem dyson_small_ascent_far_gaussian_ratio_le
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b P q r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (hShift : |a-b| ≤ (10000*P^10)⁻¹)
    (hq : 0 ≤ q) (hCore : q ≤ (P^2)⁻¹) {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t a x w=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q:ℂ))
    (hZ : finiteDysonPhase t b x z=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(r:ℂ)) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z‖ ≤ 3*Real.exp (-r) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let s := stieltjesSpectralPoint u₂ v₂
  have hs : 0 < s.im := by simpa only [s,stieltjesSpectralPoint,Complex.add_im,
    Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero] using hv₂
  have hP0 : 0 < P := by linarith only [hP]
  have hGauge := (dyson_small_phase_mixed_gauge_bound x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ k₁
    hBand₁ hP hN hT hInv ha hb hShift hq hCore (le_refl (0:ℝ))
    (by positivity)
    hw hs hW (by simp only [s,Complex.ofReal_zero,add_zero])).1
  have hFs : F s ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b s (by
    intro i he
    have h := congrArg Complex.im he
    simp only [Complex.ofReal_im] at h
    linarith only [hs,h])
  have hRatio : ‖F s/F z‖=Real.exp (-r) := by
    rw [norm_div,norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hs,
      norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hz,←Real.exp_sub,hZ]
    simp only [Complex.add_re,Complex.ofReal_re]
    congr 1
    ring
  have hId : F w/F z=(F w/F s)*(F s/F z) := by field_simp [hFs]
  change ‖F w/F z‖ ≤ _
  rw [hId,norm_mul,hRatio]
  exact mul_le_mul_of_nonneg_right hGauge (Real.exp_nonneg _)

end
end AggarwalHuang
