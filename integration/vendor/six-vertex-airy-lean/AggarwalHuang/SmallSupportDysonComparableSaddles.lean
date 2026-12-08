import AggarwalHuang.SmallSupportDysonTwoSaddleCrossKernel
import AggarwalHuang.SmallSupportDysonTwoSaddleKernelBounds

/-!
# Kernel bounds at comparable saddles in either observation order
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem smallSupport_dysonGraphEdge_sub_abs_le_abs_height_sub
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    |dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|≤
      3*(v₁+v₂)*|v₁-v₂| := by
  by_cases hu : u₁≤u₂
  · have h := smallSupport_dysonGraphEdge_sub_abs_le_height_drop hx hu₁ hu₂ hu hv₁ hv₂ hMass₁ hMass₂
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · have h := smallSupport_dysonGraphEdge_sub_abs_le_height_drop hx hu₂ hu₁ (lt_of_not_ge hu).le hv₂ hv₁ hMass₂ hMass₁
    have h' := h.trans (mul_le_mul_of_nonneg_left (le_abs_self (v₂-v₁)) (show 0≤3*(v₂+v₁) by positivity))
    simpa only [add_comm,abs_sub_comm] using h'

theorem smallSupport_dysonGraphEdge_sub_abs_le_comparable_height_product
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hComp : max v₁ v₂≤2*min v₁ v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    |dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|≤
      9*min v₁ v₂*(v₁+v₂) := by
  have h := smallSupport_dysonGraphEdge_sub_abs_le_abs_height_sub hx hu₁ hu₂ hv₁ hv₂ hMass₁ hMass₂
  have hAbs : |v₁-v₂|≤v₁+v₂ := by rw [abs_sub_le_iff]; constructor <;> linarith only [hv₁,hv₂]
  have hS : v₁+v₂≤3*min v₁ v₂ := by
    have hEq := min_add_max v₁ v₂
    linarith only [hEq,hComp]
  calc
    _ ≤ 3*(v₁+v₂)*(v₁+v₂) := h.trans (mul_le_mul_of_nonneg_left hAbs (by positivity))
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right hS (show 0≤3*(v₁+v₂) by positivity)
      nlinarith only [h']

/-- The transverse local sector has inverse observation-distance decay
without fixing an order for the real saddle coordinates. -/
theorem norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_scaled_comparable_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hComp : max v₁ v₂≤2*min v₁ v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let N := criticalCount m
    let μ := (volume : Measure ℝ).prod volume
    let J := Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    let f := J.indicator (dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x)
    Integrable f μ ∧ N*‖∫ p : ℝ×ℝ, f p ∂μ‖≤10080*Real.pi/|y₂-y₁| := by
  intro N μ J y₁ y₂ f
  let c := (((u₂-u₁:ℝ):ℂ)+((v₂-v₁:ℝ):ℂ)*I)
  have hN : 0<N := criticalCount_pos m
  have hV : 0<min v₁ v₂ := lt_min hv₁ hv₂
  have hYP : 0 < |y₂-y₁| := abs_pos.mpr (sub_ne_zero.mpr hY.symm)
  have hObs := smallSupport_dysonGraphEdge_sub_abs_le_abs_height_sub hx hu₁ hu₂ hv₁ hv₂ hMass₁ hMass₂
  have hS : v₁+v₂≤3*min v₁ v₂ := by have h := min_add_max v₁ v₂; linarith only [h,hComp]
  have hD : |v₁-v₂|≤‖c‖ := by
    have h := Complex.abs_im_le_norm c
    simp only [c,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add] at h
    rwa [abs_sub_comm] at h
  have hSep : |y₂-y₁|≤9*min v₁ v₂*‖c‖ := by
    have h1 := mul_le_mul_of_nonneg_left hD (show 0≤3*(v₁+v₂) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hS (show 0≤3*‖c‖ by positivity)
    nlinarith only [hObs,h1,h2]
  have hc : c≠0 := by intro he; rw [he,norm_zero,mul_zero] at hSep; exact (not_le_of_gt hYP) hSep
  have hC : 0<‖c‖ := norm_pos_iff.mpr hc
  have hInv : 1/(min v₁ v₂*‖c‖)≤9/|y₂-y₁| :=
    (div_le_div_iff₀ (mul_pos hV hC) hYP).mpr (by nlinarith only [hSep])
  obtain ⟨hI,_hU,hSBound⟩ := norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  refine ⟨hI,?_⟩
  calc
    N*‖∫ p : ℝ×ℝ, f p ∂μ‖≤N*(1120*Real.pi/(N*min v₁ v₂*‖c‖)) :=
      mul_le_mul_of_nonneg_left (hSBound hc) hN.le
    _ = (1120*Real.pi)*(1/(min v₁ v₂*‖c‖)) := by field_simp [hN.ne',hV.ne',hC.ne']
    _ ≤ (1120*Real.pi)*(9/|y₂-y₁|) := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring

/-- The opposite-conjugate local sector has inverse observation-distance
decay for comparable heights, in either order of the observations. -/
theorem norm_integral_smallSupport_dysonPairTwoSaddleCrossKernel_scaled_separated_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hComp : max v₁ v₂≤2*min v₁ v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let N := criticalCount m
    let μ := (volume : Measure ℝ).prod volume
    let J := Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    let f := J.indicator (dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x)
    Integrable f μ ∧ N*‖∫ p : ℝ×ℝ, f p ∂μ‖≤2160*Real.pi/|y₂-y₁| := by
  intro N μ J y₁ y₂ f
  have hN : 0<N := criticalCount_pos m
  have hV : 0<min v₁ v₂ := lt_min hv₁ hv₂
  have hS : 0<v₁+v₂ := add_pos hv₁ hv₂
  have hYP : 0 < |y₂-y₁| := abs_pos.mpr (sub_ne_zero.mpr hY.symm)
  have hObs := smallSupport_dysonGraphEdge_sub_abs_le_comparable_height_product
    hx hu₁ hu₂ hv₁ hv₂ hComp hMass₁ hMass₂
  have hInv : 1/(min v₁ v₂*(v₁+v₂))≤9/|y₂-y₁| :=
    (div_le_div_iff₀ (mul_pos hV hS) hYP).mpr (by nlinarith only [hObs])
  obtain ⟨hI,hB⟩ := norm_integral_smallSupport_dysonPairTwoSaddleCrossKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  refine ⟨hI,?_⟩
  calc
    N*‖∫ p : ℝ×ℝ, f p ∂μ‖≤N*(240*Real.pi/(N*min v₁ v₂*(v₁+v₂))) := mul_le_mul_of_nonneg_left hB hN.le
    _ = (240*Real.pi)*(1/(min v₁ v₂*(v₁+v₂))) := by field_simp [hN.ne',hV.ne',hS.ne']
    _ ≤ (240*Real.pi)*(9/|y₂-y₁|) := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring

end
end AggarwalHuang
