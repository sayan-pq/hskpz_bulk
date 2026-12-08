import AggarwalHuang.SelectedNativePoleProductFubini
import AggarwalHuang.DysonNormalizedResidueExpansion

/-! # Orientation and signed finite rectangle bounds for the actual native pole kernels -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem selected_cut_weight_weak_opposite_side (G : VerticalGraph) (X V : ℝ → ℂ)
    (left : Bool) (r : ℝ)
    (hc : (if left then verticalGraphCutValue G (X r) else
      1-verticalGraphCutValue G (X r))*V r ≠ 0) :
    if left then (G.path (X r).im).re ≤ (X r).re else
      (X r).re ≤ (G.path (X r).im).re := by
  have hτ := left_ne_zero_of_mul hc
  cases left
  · apply not_lt.mp
    intro h
    apply hτ
    simp only [Bool.false_eq_true,↓reduceIte,verticalGraphCutValue,if_pos h,sub_self]
  · apply le_of_lt
    by_contra h
    apply hτ
    simp only [↓reduceIte,verticalGraphCutValue,if_neg h]

theorem selected_exponential_pole_orientation (δ : ℝ) (left : Bool) (w z : ℂ) :
    Complex.exp (-((δ*(if left then -1 else 1):ℝ):ℂ)*(z-w))/(z-w)^2=
      if left then Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2
      else Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2 := by
  cases left
  · simp only [Bool.false_eq_true,↓reduceIte,mul_one]
  · simp only [↓reduceIte,mul_neg_one,Complex.ofReal_neg,neg_neg]
    rw [show (δ:ℂ)*(z-w)=-(δ:ℂ)*(w-z) by ring,show (z-w)^2=(w-z)^2 by ring]

theorem selected_plain_pole_orientation (w z : ℂ) :
    Complex.exp (-((0*(1:ℝ):ℝ):ℂ)*(z-w))/(z-w)^2=(w-z)⁻¹^2 := by
  simp only [zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero,one_div,inv_pow]
  congr 1
  ring

theorem selectedNativePoleProductKernel_real_integral_bound
    {a b d e δ σ B : ℝ} (hde : d ≤ e) (γ : DysonContourArc d e) (X c : ℝ → ℂ)
    (hI₀ : IntegrableOn (selectedPoleProductKernel δ σ X γ.path γ.velocity c false)
      (Icc a b ×ˢ Icc d e) ((volume : Measure ℝ).prod volume))
    (hI₁ : IntegrableOn (selectedPoleProductKernel δ σ X γ.path γ.velocity c true)
      (Icc a b ×ˢ Icc d e) ((volume : Measure ℝ).prod volume))
    (hB : (∫ r in Icc a b,‖(c r*γ.integral (fun z =>
        Complex.exp (-((δ*σ:ℝ):ℂ)*(z-X r))/(z-X r)^2)-
      conj (c r)*γ.integral (fun z =>
        Complex.exp (-((δ*σ:ℝ):ℂ)*(z-conj (X r)))/(z-conj (X r))^2)).re‖) ≤ B) :
    IntegrableOn (fun p => selectedPoleProductKernel δ σ X γ.path γ.velocity c false p-
      selectedPoleProductKernel δ σ X γ.path γ.velocity c true p)
      (Icc a b ×ˢ Icc d e) ((volume : Measure ℝ).prod volume) ∧
    |(∫ p in Icc a b ×ˢ Icc d e,
      selectedPoleProductKernel δ σ X γ.path γ.velocity c false p-
        selectedPoleProductKernel δ σ X γ.path γ.velocity c true p ∂((volume : Measure ℝ).prod volume)).re| ≤ B := by
  refine ⟨hI₀.sub hI₁,?_⟩
  rw [(selectedNativePoleProductKernel_real_product_integral_eq_native_core_arc hde γ X c hI₀ hI₁).2]
  let A : ℝ → ℝ := fun r => (c r*γ.integral (fun z =>
      Complex.exp (-((δ*σ:ℝ):ℂ)*(z-X r))/(z-X r)^2)-
    conj (c r)*γ.integral (fun z =>
      Complex.exp (-((δ*σ:ℝ):ℂ)*(z-conj (X r)))/(z-conj (X r))^2)).re
  have hAbs : |∫ r in Icc a b,A r| ≤ ∫ r in Icc a b,‖A r‖ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm A
  exact hAbs.trans hB

end
end AggarwalHuang
