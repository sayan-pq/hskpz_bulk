import AggarwalHuang.DysonPhysicalNoncoreLimit
import AggarwalHuang.FiniteContourRemainderLimit
import AggarwalHuang.DysonRadialGraphProductRectangle

/-! # The genuine capped graph-product remainder vanishes while its core stays uniformly bounded -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem tendsto_canonical_dyson_physical_cap_remainder_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hab : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (Z₁ Z₂ : Fin 2 → C(Ioi (0:ℝ),ℂ))
    (hZ₁ : ∀ i q,0 < (Z₁ i q).im) (hZ₂ : ∀ i q,0 < (Z₂ i q).im)
    (hPhase₁ : ∀ i q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ i q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hPhase₂ : ∀ i q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ i q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hSPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hSPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ)) (e f : Bool) {α : Type*} (𝓕 : Filter α)
    (Q₁ Q₂ : Fin 2 → α → Ioi (0:ℝ)) (hQ₁ : ∀ i,Tendsto (Q₁ i) 𝓕 atTop) (hQ₂ : ∀ i,Tendsto (Q₂ i) 𝓕 atTop)
    (l₁ r₁ l₂ r₂ : α → ℝ) (hlr₁ : ∀ q,l₁ q ≤ r₁ q) (hlr₂ : ∀ q,l₂ q ≤ r₂ q)
 :
    let F := dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph
    let K := fun (i : Fin 3×Fin 3) q => dysonPhysicalContourProductTerm S₁ S₂ hS₁ hSD₁ hS₂ hSD₂
      (l₁ q) (r₁ q) (l₂ q) (r₂ q) (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f F i.1 i.2
    Tendsto (fun q => (∑ i : Fin 3×Fin 3,K i q)-K (1,1) q) 𝓕 (𝓝 0) := by
  intro F K
  apply tendsto_finite_sum_sub_core_zero K (1,1)
  intro i hi
  exact tendsto_canonical_dyson_noncore_physical_piece_zero x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ hab A hSource
    Z₁ Z₂ hZ₁ hZ₂ hPhase₁ hPhase₂ S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂ hSPhase₁ hSPhase₂ e f
    𝓕 Q₁ Q₂ hQ₁ hQ₂ l₁ r₁ l₂ r₂ hlr₁ hlr₂ i.1 i.2 hi

theorem norm_dysonPhysicalContourProductTerm_core_le
    (S T : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T))
    {l₁ r₁ l₂ r₂ : ℝ} (hlr₁ : l₁ ≤ r₁) (hlr₂ : l₂ ≤ r₂)
    (z₁₀ z₁₁ z₂₀ z₂₁ : ℂ) (e f : Bool) (F : ℂ → ℂ → ℂ)
    (hI : Integrable (dysonPositiveRadialProductKernel S T e f F) (volume.prod volume)) :
    ‖dysonPhysicalContourProductTerm S T hS hSD hT hTD l₁ r₁ l₂ r₂ z₁₀ z₁₁ z₂₀ z₂₁ e f F 1 1‖ ≤
      ∫ p,‖dysonPositiveRadialProductKernel S T e f F p‖ ∂volume.prod volume := by
  have h := norm_radial_product_double_intervalIntegral_le S T e f F hI hlr₁ hlr₂
  change ‖(if e then (c1DysonContourArc S hS hSD l₁ r₁).conjugate else c1DysonContourArc S hS hSD l₁ r₁).integral
    (fun z => (if f then (c1DysonContourArc T hT hTD l₂ r₂).conjugate else c1DysonContourArc T hT hTD l₂ r₂).integral (F z))‖ ≤ _
  cases e <;> cases f <;> exact h

end
end AggarwalHuang
