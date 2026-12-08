import AggarwalHuang.DysonFullRadialGraphProductBound
import AggarwalHuang.DoubleIntervalIntegralNormBound

/-! # Actual finite radial double-contour graph products have the global bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem norm_radial_product_double_intervalIntegral_le
    (S₁ S₂ : ℝ → ℂ) (f₁ f₂ : Bool) (F : ℂ → ℂ → ℂ)
    (hK : Integrable (dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F) (volume.prod volume))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ‖∫ r in a..b,dysonConjugateIf f₁ (deriv S₁ r)*
      (∫ s in c..d,dysonConjugateIf f₂ (deriv S₂ s)*
        F (dysonConjugateIf f₁ (S₁ r)) (dysonConjugateIf f₂ (S₂ s)))‖ ≤
      ∫ p,‖dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F p‖ ∂volume.prod volume := by
  have hEq : (fun r => dysonConjugateIf f₁ (deriv S₁ r)*
      (∫ s in c..d,dysonConjugateIf f₂ (deriv S₂ s)*
        F (dysonConjugateIf f₁ (S₁ r)) (dysonConjugateIf f₂ (S₂ s))))=
      (fun r => ∫ s in c..d,dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F (r,s)) := by
    funext r
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [dysonPositiveRadialProductKernel]
    ring
  rw [hEq]
  exact norm_double_intervalIntegral_le_integral_norm hK hab hcd

theorem exists_dyson_graphs_with_radial_rectangles_log_eight_bound
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (haAbs : |a| ≤ P) (hbAbs : |b| ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    : ∃ D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁,
      ∃ D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂,
    ∀ (S₁ S₂ : ℝ → ℂ) (_hDiff₁ : Differentiable ℝ S₁) (_hDiff₂ : Differentiable ℝ S₂)
      (_hUpper₁ : ∀ r,0 < (S₁ r).im) (_hUpper₂ : ∀ r,0 < (S₂ r).im)
      (_hZero₁ : S₁ 0=stieltjesSpectralPoint u₂ v₂) (_hZero₂ : S₂ 0=stieltjesSpectralPoint u₁ v₁)
      (_hPhase₁ : ∀ r,finiteDysonPhase t b x (S₁ r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
      (_hPhase₂ : ∀ r,finiteDysonPhase t a x (S₂ r)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ)) (f₁ f₂ : Bool), ∀ a₁ b₁ a₂ b₂ : ℝ,a₁ ≤ b₁ → a₂ ≤ b₂ →
    let F := dysonGraphTwoPoleOuterKernel x t a b D₁.graph D₂.graph
    ‖∫ r in a₁..b₁,dysonConjugateIf f₁ (deriv S₁ r)*
      (∫ s in a₂..b₂,dysonConjugateIf f₂ (deriv S₂ s)*
        F (dysonConjugateIf f₁ (S₁ r)) (dysonConjugateIf f₂ (S₂ s)))‖ ≤
      (1024*(10:ℝ)^36)*(Real.log P)^8 := by
  obtain ⟨D₁,D₂,hUniform⟩ := exists_dyson_graphs_with_full_radial_product_log_eight_bound
    (x := x)    (ht := ht)    (hv := hv)    (hMass := hMass)
    (k := k)    (hHalf := hHalf)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (hGraph₁ := hGraph₁)    (hGraph₂ := hGraph₂)
    (hP := hP)    (hN := hN)    (hT := hT)    (hInv := hInv)
    (hA := hA)    (hAP := hAP)    (hX := hX)    (haAbs := haAbs)
    (hbAbs := hbAbs)    (hab := hab)    (ha := ha)    (hb := hb)
    (hShift := hShift)
  refine ⟨D₁,D₂,?_⟩
  intro S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₁ hZero₂ hPhase₁ hPhase₂ f₁ f₂ a₁ b₁ a₂ b₂ h₁ h₂ F
  have h := hUniform S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₁ hZero₂ hPhase₁ hPhase₂ f₁ f₂
  exact (norm_radial_product_double_intervalIntegral_le S₁ S₂ f₁ f₂ F h.1 h₁ h₂).trans h.2.1


end
end AggarwalHuang
