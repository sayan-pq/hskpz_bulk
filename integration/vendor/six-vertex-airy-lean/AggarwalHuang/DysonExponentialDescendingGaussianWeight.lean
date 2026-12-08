import AggarwalHuang.DysonMixedSteepGaussianRatio
import AggarwalHuang.DysonDescentSheetRealSourceBound
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds
import AggarwalHuang.DysonExponentialCrossThreePoleBound
import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance

/-! # Half-Gaussian decay in the true descent variable of the exponential error -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1500000

theorem DysonDescentGraphPhaseData.exponential_descending_gaussian_weight_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P β : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} (hv₂ : 0 < v₂)
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (l : Bool) (q : Ioi (0:ℝ)) (hq : (P^2)⁻¹ ≤ q.val) (hβ : 0 ≤ β)
    {c z : ℂ} (hCore : c ∈ ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hZU : 0 < z.im)
    (hZP : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(β:ℂ))
    (e f g : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ‖Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*
      Complex.exp ((((a-b)/t:ℝ):ℂ)*dysonConjugateIf g c)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf e (D.sheet l q))/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f z)‖ ≤
        3*Real.exp (-q.val/2) := by
  intro a b
  have hWP : finiteDysonPhase t a x (D.sheet l q)=dysonCriticalPhase x ht a-(q.val:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact D.sheet_phase l q
  have hZP' : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(β:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
  have hRatio := (dyson_mixed_steep_commonCap_reflected_gaussian_ratio_decay x ht hv₁ hv₂
    hMass₁ hMass₂ rfl rfl hP hN hT hInv hA hAP hX ha hb hShift q.prop.le hβ
    (by linarith only [hq,hβ]) (D.sheet_upper l q) hZU hWP hZP' e f).2
  have hCoreNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ rfl k₁
    (hBand₁.trans (by norm_num)) hP hN hT hInv ha hCore).1
  have hTilt := norm_exp_dyson_observation_core_tilt_le_three ht hP hInv hShift
    (show |(dysonConjugateIf g c).re| ≤ 3*P by
      rw [re_dysonConjugateIf]
      exact (Complex.abs_re_le_norm _).trans hCoreNorm)
    (show |(dysonConjugateIf e (D.sheet l q)).re| ≤ 200*P^5 by
      rw [re_dysonConjugateIf]
      exact D.sheet_real_source_bound k₁ hBand₁ hP hN hT hInv hA hAP hX ha l q)
  rw [dyson_exponential_cross_numerator_color_transfer x ht a b]
  rw [mul_div_assoc,norm_mul]
  exact (mul_le_mul hTilt hRatio (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hβ])) (by norm_num))

end
end AggarwalHuang
