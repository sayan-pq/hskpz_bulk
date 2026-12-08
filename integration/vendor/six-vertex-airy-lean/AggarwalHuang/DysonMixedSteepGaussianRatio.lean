import AggarwalHuang.DysonMixedSteepRealDecay
import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel

/-! # Actual Gaussian decay with the original observation colors and all reflections -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_mixed_steep_commonCap_reflected_gaussian_ratio_decay {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b A P q r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hCut : (P^2)⁻¹ ≤ q+r) {w z : ℂ}
    (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(q:ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(r:ℂ)) :
    ∀ e f : Bool,
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf e w)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf f z)‖ ≤
          Real.exp (-(q+r)/2) ∧
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e w)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f z)‖ ≤
          Real.exp (-(q+r)/2) := by
  have hDecay := dyson_mixed_steep_commonCap_descent_ascent_real_decay x ht hv₁ hv₂
    hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift hq hr hCut hW hZ
  have hRatio (E : ℝ) (hRe : (finiteDysonPhase t E x w-finiteDysonPhase t E x z).re ≤ -(q+r)/2)
      (e f : Bool) :
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e w)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f z)‖ ≤
          Real.exp (-(q+r)/2) := by
    rw [norm_gaussian_ratio_dysonConjugateIf,norm_div,
      norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E hw,
      norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E hz,←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    simpa only [Complex.sub_re] using hRe
  exact fun e f => ⟨hRatio a hDecay.1 e f,hRatio b hDecay.2 e f⟩

end
end AggarwalHuang
