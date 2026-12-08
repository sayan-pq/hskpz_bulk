import AggarwalHuang.DysonPositiveRadialGraphProductBound
import AggarwalHuang.RadialProductQuadrantAssembly

/-! # The actual whole ascent graph product is integrable on both full radial curves -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem exists_dyson_graphs_with_full_radial_product_log_eight_bound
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
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ)) (f₁ f₂ : Bool),
    let K := dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ (dysonGraphTwoPoleOuterKernel x t a b D₁.graph D₂.graph)
    Integrable K (volume.prod volume) ∧
      (∫ p,‖K p‖ ∂volume.prod volume) ≤ (1024*(10:ℝ)^36)*(Real.log P)^8 ∧
      ‖∫ p,K p ∂volume.prod volume‖ ≤ (1024*(10:ℝ)^36)*(Real.log P)^8 := by
  obtain ⟨D₁,D₂,hUniform⟩ := exists_dyson_graphs_with_positive_radial_product_log_eight_bound
    (x := x)    (ht := ht)    (hv := hv)    (hMass := hMass)
    (k := k)    (hHalf := hHalf)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (hGraph₁ := hGraph₁)    (hGraph₂ := hGraph₂)
    (hP := hP)    (hN := hN)    (hT := hT)    (hInv := hInv)
    (hA := hA)    (hAP := hAP)    (hX := hX)    (haAbs := haAbs)
    (hbAbs := hbAbs)    (hab := hab)    (ha := ha)    (hb := hb)
    (hShift := hShift)
  refine ⟨D₁,D₂,?_⟩
  intro S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₁ hZero₂ hPhase₁ hPhase₂ f₁ f₂
  let F := dysonGraphTwoPoleOuterKernel x t a b D₁.graph D₂.graph
  let K := dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F
  let B := (256000000000000000000000000000000000000:ℝ)*(Real.log P)^8
  have hSquare (e : Bool) (r : ℝ) : (signedPositiveParameter e r)^2=r^2 := by
    cases e <;> simp [signedPositiveParameter]
  have hDiff (S : ℝ → ℂ) (hD : Differentiable ℝ S) (e : Bool) :
      Differentiable ℝ (fun r => S (signedPositiveParameter e r)) :=
    hD.comp ((differentiable_id).const_mul (if e then (1:ℝ) else -1))
  have hPositive (e₁ e₂ : Bool) :
      let T₁ := fun r => S₁ (signedPositiveParameter e₁ r)
      let T₂ := fun r => S₂ (signedPositiveParameter e₂ r)
      IntegrableOn (dysonPositiveRadialProductKernel T₁ T₂ f₁ f₂ F) (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) ∧
      (∫ p in Ioi 0 ×ˢ Ioi 0,‖dysonPositiveRadialProductKernel T₁ T₂ f₁ f₂ F p‖ ∂volume.prod volume) ≤ B := by
    intro T₁ T₂
    have h := hUniform T₁ T₂ (hDiff S₁ hDiff₁ e₁) (hDiff S₂ hDiff₂ e₂)
      (fun r => hUpper₁ _) (fun r => hUpper₂ _)
      (by simpa only [T₁,signedPositiveParameter,mul_zero] using hZero₁)
      (by simpa only [T₂,signedPositiveParameter,mul_zero] using hZero₂)
      (fun r => by simpa only [T₁,hSquare] using hPhase₁ (signedPositiveParameter e₁ r))
      (fun r => by simpa only [T₂,hSquare] using hPhase₂ (signedPositiveParameter e₂ r)) f₁ f₂
    exact ⟨h.1,h.2.1⟩
  have h := radialProduct_integrable_integral_norm_le_of_positive_arm_bounds S₁ S₂ hDiff₁ hDiff₂ f₁ f₂ F hPositive
  have hConstant : 4*B=(1024*(10:ℝ)^36)*(Real.log P)^8 := by dsimp only [B];ring
  change Integrable K (volume.prod volume) ∧ (∫ p,‖K p‖ ∂volume.prod volume) ≤ 4*B at h
  rw [hConstant] at h
  exact ⟨h.1,h.2,(norm_integral_le_integral_norm _).trans h.2⟩

end
end AggarwalHuang
