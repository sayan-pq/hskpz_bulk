import AggarwalHuang.DysonCappedFarRectangleBounds
import AggarwalHuang.DysonNativeDoublePoleProductIntegrability
import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # Genuine joint integrability of every reflected capped far rectangle -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

def dysonCappedFarRectangleProductsIntegrable
    {S₁ S₂ : ℝ → ℂ} {GA GB : VerticalGraph} {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) (δ : ℝ) : Prop :=
  (∀ e : Bool,IntegrableOn
    (dysonNativeProductKernel C₂.leftArc (if e then C₁.rightArc.conjugate else C₁.rightArc)
      (fun z w => 1/(z-w)^2))
    (Icc (-T-1) (-r₂) ×ˢ Icc r₁ (T+1)) ((volume : Measure ℝ).prod volume)) ∧
  ∀ e : Bool,IntegrableOn
    (dysonNativeProductKernel C₂.rightArc (if e then C₁.leftArc.conjugate else C₁.leftArc)
      (fun z w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))
    (Icc r₂ (T+1) ×ˢ Icc (-T-1) (-r₁)) ((volume : Measure ℝ).prod volume)

theorem dyson_capped_far_rectangles_joint_integrable
    {S₁ S₂ : ℝ → ℂ} {GA GB : VerticalGraph} {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) (δ : ℝ) :
    dysonCappedFarRectangleProductsIntegrable C₁ C₂ δ := by
  have hL₁ : -T-1 ≤ -r₁ := by linarith only [C₁.order]
  have hL₂ : -T-1 ≤ -r₂ := by linarith only [C₂.order]
  have hR₁ : r₁ ≤ T+1 := by linarith only [C₁.order]
  have hR₂ : r₂ ≤ T+1 := by linarith only [C₂.order]
  have hPlainAvoid : ∀ r ∈ Icc (-T-1) (-r₂),∀ s ∈ Icc r₁ (T+1),C₂.leftArc.path r ≠ C₁.rightArc.path s := by
    intro r hr s hs
    have h := sub_mem_slitPlane_of_graph_strict_right_weak_left GA
      (C₁.right_data s hs).2.2 (C₂.left_data r hr).2.1.le
    exact (sub_ne_zero.mp (Complex.slitPlane_ne_zero h)).symm
  have hPlainStar : ∀ r ∈ Icc (-T-1) (-r₂),∀ s ∈ Icc r₁ (T+1),C₂.leftArc.path r ≠ conj (C₁.rightArc.path s) := by
    intro r hr s hs
    have h := conj_sub_mem_slitPlane_of_nonnegative_graph_straddling GA
      (C₁.right_data s hs).1 (C₂.left_data r hr).1
      (C₁.right_data s hs).2.2 (C₂.left_data r hr).2.1.le
    exact (sub_ne_zero.mp (Complex.slitPlane_ne_zero h)).symm
  have hExpAvoid : ∀ r ∈ Icc r₂ (T+1),∀ s ∈ Icc (-T-1) (-r₁),C₂.rightArc.path r ≠ C₁.leftArc.path s := by
    intro r hr s hs
    have h := sub_mem_slitPlane_of_graph_strict_right_weak_left GA
      (C₂.right_data r hr).2.1 (C₁.left_data s hs).2.2.le
    exact sub_ne_zero.mp (Complex.slitPlane_ne_zero h)
  have hExpStar : ∀ r ∈ Icc r₂ (T+1),∀ s ∈ Icc (-T-1) (-r₁),C₂.rightArc.path r ≠ conj (C₁.leftArc.path s) := by
    intro r hr s hs
    have h := sub_conj_mem_slitPlane_of_nonnegative_graph_straddling GA
      (C₂.right_data r hr).1 (C₁.left_data s hs).1
      (C₂.right_data r hr).2.1 (C₁.left_data s hs).2.2.le
    exact sub_ne_zero.mp (Complex.slitPlane_ne_zero h)
  constructor
  · intro e
    cases e
    · exact C₂.leftArc.integrable_doublePole_product_of_avoiding hL₂ hR₁ C₁.rightArc hPlainAvoid
    · exact C₂.leftArc.integrable_reflected_doublePole_product_of_avoiding hL₂ hR₁ C₁.rightArc hPlainStar
  · intro e
    cases e
    · exact C₂.rightArc.integrable_exponential_doublePole_product_of_avoiding hR₂ hL₁ C₁.leftArc δ hExpAvoid
    · exact C₂.rightArc.integrable_reflected_exponential_doublePole_product_of_avoiding hR₂ hL₁ C₁.leftArc δ hExpStar

end
end AggarwalHuang
