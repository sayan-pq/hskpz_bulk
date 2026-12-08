import AggarwalHuang.DysonExponentialCrossThreePoleBound
import AggarwalHuang.DysonMixedSteepGaussianRatio

/-! # The actual exponentially tilted QE numerator has half-Gaussian decay locally -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1500000

theorem norm_dyson_local_exponential_weight_le_half_gaussian {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b A P β q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hβ : 0 ≤ β) (hq : (P^2)⁻¹ ≤ q)
    {w c z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(β:ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(q:ℂ))
    (hWRe : |w.re| ≤ 200*P^5) (hCRe : |c.re| ≤ 3*P) (e f g : Bool) :
    ‖Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*dysonConjugateIf f c)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf e w)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf g z)‖ ≤
      3*Real.exp (-q/2) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hRatio := (dyson_mixed_steep_commonCap_reflected_gaussian_ratio_decay x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift hβ (hε.le.trans hq)
    (by linarith only [hq,hβ]) hw hz hW hZ e g).2
  have hTilt := norm_exp_dyson_observation_core_tilt_le_three ht hP hInv hShift
    (by cases f <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re] using hCRe : |(dysonConjugateIf f c).re| ≤ 3*P)
    (by cases e <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re] using hWRe : |(dysonConjugateIf e w).re| ≤ 200*P^5)
  rw [dyson_exponential_cross_numerator_color_transfer x ht a b (dysonConjugateIf f c) (dysonConjugateIf e w)]
  rw [mul_div_assoc,norm_mul]
  exact (mul_le_mul hTilt hRatio (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hβ])) (by norm_num))

end
end AggarwalHuang
