import AggarwalHuang.DysonCovarianceNativeFubini

/-! # Fubini for the four signed pieces of two native enclosing contours -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

set_option maxHeartbeats 1000000

theorem DysonContourArc.integral_sub_of_intervalIntegrable {a b : ℝ} (γ : DysonContourArc a b)
    {f g : ℂ → ℂ}
    (hf : IntervalIntegrable (fun r => γ.velocity r*f (γ.path r)) volume a b)
    (hg : IntervalIntegrable (fun r => γ.velocity r*g (γ.path r)) volume a b) :
    γ.integral (fun z => f z-g z)=γ.integral f-γ.integral g := by
  unfold DysonContourArc.integral
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub hf hg

theorem DysonEnclosingContour.integral_integral_expand {a b c d : ℝ}
    (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour c d) (K : ℂ → ℂ → ℂ)
    (hLL : IntervalIntegrable (fun r => Γ.lower.velocity r*Δ.lower.integral (fun w => K (Γ.lower.path r) w)) volume a b)
    (hLU : IntervalIntegrable (fun r => Γ.lower.velocity r*Δ.upper.integral (fun w => K (Γ.lower.path r) w)) volume a b)
    (hUL : IntervalIntegrable (fun r => Γ.upper.velocity r*Δ.lower.integral (fun w => K (Γ.upper.path r) w)) volume a b)
    (hUU : IntervalIntegrable (fun r => Γ.upper.velocity r*Δ.upper.integral (fun w => K (Γ.upper.path r) w)) volume a b) :
    Γ.integral (fun z => Δ.integral (fun w => K z w))=
      (Γ.lower.integral (fun z => Δ.lower.integral (fun w => K z w))-
        Γ.lower.integral (fun z => Δ.upper.integral (fun w => K z w)))-
      (Γ.upper.integral (fun z => Δ.lower.integral (fun w => K z w))-
        Γ.upper.integral (fun z => Δ.upper.integral (fun w => K z w))) := by
  change (∫ r in a..b,Γ.lower.velocity r*(Δ.lower.integral (fun w => K (Γ.lower.path r) w)-
      Δ.upper.integral (fun w => K (Γ.lower.path r) w)))-
    (∫ r in a..b,Γ.upper.velocity r*(Δ.lower.integral (fun w => K (Γ.upper.path r) w)-
      Δ.upper.integral (fun w => K (Γ.upper.path r) w)))=_
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hLL hLU,intervalIntegral.integral_sub hUL hUU]
  rfl

theorem DysonEnclosingContour.integrable_and_integral_product_measure_swap
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour c d)
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν] (K : α → ℂ → ℂ → ℂ)
    (hLL : Integrable (fun p : (ℝ × ℝ) × α => Γ.lower.velocity p.1.1*Δ.lower.velocity p.1.2*
      K p.2 (Γ.lower.path p.1.1) (Δ.lower.path p.1.2))
      ((((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d))).prod ν))
    (hLU : Integrable (fun p : (ℝ × ℝ) × α => Γ.lower.velocity p.1.1*Δ.upper.velocity p.1.2*
      K p.2 (Γ.lower.path p.1.1) (Δ.upper.path p.1.2))
      ((((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d))).prod ν))
    (hUL : Integrable (fun p : (ℝ × ℝ) × α => Γ.upper.velocity p.1.1*Δ.lower.velocity p.1.2*
      K p.2 (Γ.upper.path p.1.1) (Δ.lower.path p.1.2))
      ((((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d))).prod ν))
    (hUU : Integrable (fun p : (ℝ × ℝ) × α => Γ.upper.velocity p.1.1*Δ.upper.velocity p.1.2*
      K p.2 (Γ.upper.path p.1.1) (Δ.upper.path p.1.2))
      ((((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d))).prod ν)) :
    Integrable (fun q => Γ.integral (fun z => Δ.integral (fun w => K q z w))) ν ∧
    Γ.integral (fun z => Δ.integral (fun w => ∫ q,K q z w ∂ν))=
      ∫ q,Γ.integral (fun z => Δ.integral (fun w => K q z w)) ∂ν := by
  obtain ⟨hI₁₁,hS₁₁⟩ := Γ.lower.integrable_and_integral_product_measure_swap hab hcd Δ.lower ν K hLL
  obtain ⟨hI₁₂,hS₁₂⟩ := Γ.lower.integrable_and_integral_product_measure_swap hab hcd Δ.upper ν K hLU
  obtain ⟨hI₂₁,hS₂₁⟩ := Γ.upper.integrable_and_integral_product_measure_swap hab hcd Δ.lower ν K hUL
  obtain ⟨hI₂₂,hS₂₂⟩ := Γ.upper.integrable_and_integral_product_measure_swap hab hcd Δ.upper ν K hUU
  have hExpansion := Γ.integral_integral_expand Δ (fun z w => ∫ q,K q z w ∂ν)
    (Γ.lower.intervalIntegrable_outer_product_measure_sections hab hcd Δ.lower ν K hLL)
    (Γ.lower.intervalIntegrable_outer_product_measure_sections hab hcd Δ.upper ν K hLU)
    (Γ.upper.intervalIntegrable_outer_product_measure_sections hab hcd Δ.lower ν K hUL)
    (Γ.upper.intervalIntegrable_outer_product_measure_sections hab hcd Δ.upper ν K hUU)
  rw [hS₁₁,hS₁₂,hS₂₁,hS₂₂] at hExpansion
  have hAE : (fun q => Γ.integral (fun z => Δ.integral (fun w => K q z w)))=ᵐ[ν]
      (fun q => (Γ.lower.integral (fun z => Δ.lower.integral (fun w => K q z w))-
        Γ.lower.integral (fun z => Δ.upper.integral (fun w => K q z w)))-
        (Γ.upper.integral (fun z => Δ.lower.integral (fun w => K q z w))-
          Γ.upper.integral (fun z => Δ.upper.integral (fun w => K q z w)))) := by
    filter_upwards [hLL.prod_left_ae,hLU.prod_left_ae,hUL.prod_left_ae,hUU.prod_left_ae] with q h₁₁ h₁₂ h₂₁ h₂₂
    exact Γ.integral_integral_expand Δ (K q)
      (Γ.lower.intervalIntegrable_outer_of_product_integrable hab hcd Δ.lower (K q) h₁₁)
      (Γ.lower.intervalIntegrable_outer_of_product_integrable hab hcd Δ.upper (K q) h₁₂)
      (Γ.upper.intervalIntegrable_outer_of_product_integrable hab hcd Δ.lower (K q) h₂₁)
      (Γ.upper.intervalIntegrable_outer_of_product_integrable hab hcd Δ.upper (K q) h₂₂)
  have hInt := (hI₁₁.sub hI₁₂).sub (hI₂₁.sub hI₂₂)
  refine ⟨hInt.congr hAE.symm,?_⟩
  have hRecombine := integral_sub (hI₁₁.sub hI₁₂) (hI₂₁.sub hI₂₂)
  simp only [Pi.sub_apply] at hRecombine
  rw [integral_sub hI₁₁ hI₁₂,integral_sub hI₂₁ hI₂₂] at hRecombine
  exact hExpansion.trans (hRecombine.symm.trans (integral_congr_ae hAE).symm)

end
end AggarwalHuang
