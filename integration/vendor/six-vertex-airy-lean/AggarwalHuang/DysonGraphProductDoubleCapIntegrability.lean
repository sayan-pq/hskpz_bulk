import AggarwalHuang.DysonGraphProductDoubleCap
import AggarwalHuang.FourPoleNearFarBoxIntegral

/-! # Actual reflected graph-product cap pairs have genuine joint integrability -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

def dysonVerticalCapProductKernel {n : ℕ} (x : Fin n → ℝ) (t a b U₁ U₂ : ℝ)
    (G₁ G₂ : VerticalGraph) (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  dysonConjugateIf e I*dysonConjugateIf f I*dysonGraphTwoPoleOuterKernel x t a b G₁ G₂
    (dysonConjugateIf e (verticalLinePoint U₁ p.1)) (dysonConjugateIf f (verticalLinePoint U₂ p.2))

private theorem measurable_cap_product_pullback (K : ℂ × ℂ → ℂ) (hK : Measurable K)
    (U₁ U₂ : ℝ) (e f : Bool) :
    Measurable (fun p : ℝ×ℝ => dysonConjugateIf e I*dysonConjugateIf f I*
      K (dysonConjugateIf e (verticalLinePoint U₁ p.1),dysonConjugateIf f (verticalLinePoint U₂ p.2))) := by
  have hL₁ : Continuous (fun p : ℝ×ℝ => verticalLinePoint U₁ p.1) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hL₂ : Continuous (fun p : ℝ×ℝ => verticalLinePoint U₂ p.2) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact (hK.comp (((continuous_dysonConjugateIf e).comp hL₁).measurable.prodMk
    ((continuous_dysonConjugateIf f).comp hL₂).measurable)).const_mul _

theorem dyson_vertical_cap_product_integrable_integral_norm_le {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b A U₁ U₂ h₁ h₂ : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hFar₁ : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U₁|) (hFar₂ : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U₂|)
    (hPhase₁ : 0 ≤ (finiteDysonPhase t b x (verticalLinePoint U₁ h₁)).re)
    (hPhase₂ : 0 ≤ (finiteDysonPhase t a x (verticalLinePoint U₂ h₂)).re)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (hExt₁ : max (B₁+1) (B₂+1) ≤ |U₁|) (hExt₂ : max (B₁+1) (B₂+1) ≤ |U₂|) (e f : Bool) :
    let N := (∫ y,‖G₁.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G₁.path y)‖)*
      (∫ y,‖G₂.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (G₂.path y)‖)
    let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) h₁)
    let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) h₂)
    let K := dysonVerticalCapProductKernel x t a b U₁ U₂ G₁ G₂ e f
    Integrable K (μ.prod ν) ∧ (∫ p,‖K p‖ ∂μ.prod ν) ≤ N*h₁*h₂ := by
  intro N μ ν K
  have hK : Measurable K := measurable_cap_product_pullback
    (fun (z : ℂ × ℂ) => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z.1 z.2)
    (measurable_dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) U₁ U₂ e f
  have hMem₁ : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.1 ∈ Ioc (0:ℝ) h₁ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hMem₂ : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.2 ∈ Ioc (0:ℝ) h₂ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hDom : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,‖K p‖ ≤ N*(1:ℝ)*1 := by
    filter_upwards [hMem₁,hMem₂] with p hp₁ hp₂
    have h := norm_dysonGraphTwoPoleOuterKernel_twoExterior_le x ht a b G₁ G₂ hB₁ hVel₁ hM₁ hB₂ hVel₂ hM₂
      (dysonConjugateIf e (verticalLinePoint U₁ p.1)) (dysonConjugateIf f (verticalLinePoint U₂ p.2))
      (by simpa only [re_dysonConjugateIf,verticalLinePoint_re] using hExt₁)
      (by simpa only [re_dysonConjugateIf,verticalLinePoint_re] using hExt₂)
      (norm_inverseGaussian_dyson_reflected_cap_le_one x ht b U₁ A h₁ hSource hFar₁ hh₁ hPhase₁ e ⟨hp₁.1.le,hp₁.2⟩)
      (norm_inverseGaussian_dyson_reflected_cap_le_one x ht a U₂ A h₂ hSource hFar₂ hh₂ hPhase₂ f ⟨hp₂.1.le,hp₂.2⟩)
    simpa only [K,dysonVerticalCapProductKernel,norm_mul,norm_dysonConjugateIf,norm_I,one_mul,mul_one,N] using h
  obtain ⟨hI,hBound⟩ := integrable_and_integral_norm_le_prod_majorant μ ν
    (integrable_const (1:ℝ)) (integrable_const (1:ℝ)) hK.aestronglyMeasurable hDom
  have hOne₁ : (∫ _y,(1:ℝ) ∂μ)=h₁ := by
    change (∫ _y in Ioc (0:ℝ) h₁,(1:ℝ))=h₁
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hh₁.le]
    simp only [sub_zero,smul_eq_mul,mul_one]
  have hOne₂ : (∫ _y,(1:ℝ) ∂ν)=h₂ := by
    change (∫ _y in Ioc (0:ℝ) h₂,(1:ℝ))=h₂
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hh₂.le]
    simp only [sub_zero,smul_eq_mul,mul_one]
  exact ⟨hI,by simpa only [hOne₁,hOne₂] using hBound⟩

end
end AggarwalHuang
