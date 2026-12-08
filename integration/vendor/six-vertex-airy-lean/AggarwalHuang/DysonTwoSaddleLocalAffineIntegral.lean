import AggarwalHuang.SmallSupportDysonComparableSaddles
import AggarwalHuang.DysonPairLocalContourVelocity

/-!
# Exact local contour coordinates at two different saddle heights
-/

namespace AggarwalHuang

open Set MeasureTheory Complex
open scoped Interval

noncomputable section

theorem integral_indicator_rectangle_eq_iterated_interval_symm {a b c d : ℝ}
    (hab : a≤b) (hcd : c≤d) (f : ℝ×ℝ → ℂ)
    (hf : Integrable ((Icc a b ×ˢ Icc c d).indicator f) ((volume : Measure ℝ).prod volume)) :
    (∫ p : ℝ×ℝ, ((Icc a b ×ˢ Icc c d).indicator f) p ∂((volume : Measure ℝ).prod volume))=
      ∫ r in c..d, ∫ q in a..b, f (q,r) := by
  have hJ : MeasurableSet (Icc a b ×ˢ Icc c d) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hf
  rw [integral_indicator hJ,← Measure.prod_restrict,integral_prod_symm f hFI]
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,← integral_Icc_eq_integral_Ioc]

theorem integral_dysonPairTwoSaddleLocal_affine_eq {u v₁ v₂ h : ℝ}
    (hh : 0≤h) (f : ℝ×ℝ → ℂ)
    (hf : Integrable ((Icc (-v₁) (h-v₁) ×ˢ Icc (-v₂) (h-v₂)).indicator f)
      ((volume : Measure ℝ).prod volume)) :
    (∫ q in (u-h/2+v₂/2)..(u+v₂/2), ∫ a in (0:ℝ)..h, f (a-v₁,2*(u-q)))=
      (1/2:ℝ) • ∫ p : ℝ×ℝ, ((Icc (-v₁) (h-v₁) ×ˢ Icc (-v₂) (h-v₂)).indicator f) p
        ∂((volume : Measure ℝ).prod volume) := by
  have hInner (q : ℝ) : (∫ a in (0:ℝ)..h, f (a-v₁,2*(u-q)))=
      ∫ Q in (-v₁)..(h-v₁), f (Q,2*(u-q)) := by
    simpa only [zero_sub] using intervalIntegral.integral_comp_sub_right
      (a:=0) (b:=h) (fun Q : ℝ => f (Q,2*(u-q))) v₁
  simp_rw [hInner]
  let G (R : ℝ) := ∫ Q in (-v₁)..(h-v₁), f (Q,R)
  change (∫ q in (u-h/2+v₂/2)..(u+v₂/2), G (2*(u-q)))=_
  simp_rw [show ∀ q : ℝ, 2*(u-q)=2*u-2*q from fun q => by ring]
  rw [intervalIntegral.integral_comp_sub_mul G (by norm_num : (2:ℝ)≠0) (2*u)]
  rw [show 2*u-2*(u+v₂/2)= -v₂ by ring,
    show 2*u-2*(u-h/2+v₂/2)=h-v₂ by ring]
  rw [integral_indicator_rectangle_eq_iterated_interval_symm
    (by linarith only [hh]) (by linarith only [hh]) f hf]
  norm_num [G]

theorem norm_integral_smallSupport_twoSaddleLocal_weighted_affine_scaled_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hComp : max v₁ v₂≤2*min v₁ v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let N := criticalCount m
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    N*‖∫ q in (u₂-1/16+v₂/2)..(u₂+v₂/2), ∫ a in (0:ℝ)..(1/8:ℝ),
      (((1:ℂ)-2*I)*((1/2:ℂ)+I))*
        dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (a-v₁,2*(u₂-q))‖≤
      12600*Real.pi/|y₂-y₁| := by
  intro N y₁ y₂
  obtain ⟨hI,hB⟩ := norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_scaled_comparable_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hComp hMass₁ hMass₂ hY
  have hAff := integral_dysonPairTwoSaddleLocal_affine_eq (u:=u₂) (v₁:=v₁) (v₂:=v₂)
    (by norm_num : (0:ℝ)≤1/8) (dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x) hI
  norm_num only [show (1/8:ℝ)/2=1/16 by norm_num] at hAff
  simp_rw [intervalIntegral.integral_const_mul]
  rw [hAff,norm_mul,norm_dysonPair_upper_velocity_product,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤5/4)
  dsimp only [N,y₁,y₂]
  convert h using 1 <;> ring

theorem norm_integral_smallSupport_twoSaddleCross_weighted_affine_scaled_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hComp : max v₁ v₂≤2*min v₁ v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let N := criticalCount m
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    N*‖∫ q in (u₂-1/16+v₂/2)..(u₂+v₂/2), ∫ a in (0:ℝ)..(1/8:ℝ),
      (((1:ℂ)+2*I)*((1/2:ℂ)+I))*
        dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (a-v₁,2*(u₂-q))‖≤
      2700*Real.pi/|y₂-y₁| := by
  intro N y₁ y₂
  obtain ⟨hI,hB⟩ := norm_integral_smallSupport_dysonPairTwoSaddleCrossKernel_scaled_separated_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hComp hMass₁ hMass₂ hY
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
