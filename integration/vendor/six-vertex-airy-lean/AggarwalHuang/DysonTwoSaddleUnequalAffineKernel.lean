import AggarwalHuang.SmallSupportDysonUnequalLocalKernel
import AggarwalHuang.DysonTwoSaddleLocalAffineIntegral

/-!
# Weighted local contour bounds at arbitrary positive saddle heights
-/

namespace AggarwalHuang

open Set MeasureTheory Complex
open scoped Interval

noncomputable section

theorem norm_integral_smallSupport_twoSaddleLocal_weighted_affine_unequal_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let N := criticalCount m
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    N*‖∫ q in (u₂-1/16+v₂/2)..(u₂+v₂/2), ∫ a in (0:ℝ)..(1/8:ℝ),
      (((1:ℂ)-2*I)*((1/2:ℂ)+I))*
        dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (a-v₁,2*(u₂-q))‖≤
      4200*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro N y₁ y₂
  obtain ⟨hI,_hU,_hS⟩ := norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  have hB := norm_integral_smallSupport_twoSaddleLocal_scaled_unequal_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hY
  have hAff := integral_dysonPairTwoSaddleLocal_affine_eq (u:=u₂) (v₁:=v₁) (v₂:=v₂)
    (by norm_num : (0:ℝ)≤1/8) (dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x) hI
  norm_num only [show (1/8:ℝ)/2=1/16 by norm_num] at hAff
  simp_rw [intervalIntegral.integral_const_mul]
  rw [hAff,norm_mul,norm_dysonPair_upper_velocity_product,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤5/4)
  dsimp only [N,y₁,y₂]
  convert h using 1 <;> ring

theorem norm_integral_smallSupport_twoSaddleCross_weighted_affine_unequal_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let N := criticalCount m
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    N*‖∫ q in (u₂-1/16+v₂/2)..(u₂+v₂/2), ∫ a in (0:ℝ)..(1/8:ℝ),
      (((1:ℂ)+2*I)*((1/2:ℂ)+I))*
        dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (a-v₁,2*(u₂-q))‖≤
      900*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro N y₁ y₂
  obtain ⟨hI,_hU⟩ := norm_integral_smallSupport_dysonPairTwoSaddleCrossKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  have hB := norm_integral_smallSupport_twoSaddleCross_scaled_unequal_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hY
  have hAff := integral_dysonPairTwoSaddleLocal_affine_eq (u:=u₂) (v₁:=v₁) (v₂:=v₂)
    (by norm_num : (0:ℝ)≤1/8) (dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x) hI
  norm_num only [show (1/8:ℝ)/2=1/16 by norm_num] at hAff
  simp_rw [intervalIntegral.integral_const_mul]
  rw [hAff,norm_mul,norm_dysonPair_lower_velocity_product,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤5/4)
  dsimp only [N,y₁,y₂]
  convert h using 1 <;> ring

end
end AggarwalHuang
