import AggarwalHuang.SmallSupportDysonComparableSaddles

/-!
# Inverse-distance local kernel bounds for arbitrary positive saddle heights
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem norm_integral_smallSupport_twoSaddleLocal_scaled_unequal_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let N := criticalCount m
    let J := Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    N*‖∫ p : ℝ×ℝ, J.indicator (dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x) p
      ∂((volume : Measure ℝ).prod volume)‖≤3360*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro N J y₁ y₂
  let c := (((u₂-u₁:ℝ):ℂ)+((v₂-v₁:ℝ):ℂ)*I)
  have hN : 0<N := criticalCount_pos m
  have hV : 0<min v₁ v₂ := lt_min hv₁ hv₂
  have hS : 0<v₁+v₂ := add_pos hv₁ hv₂
  have hD : 0 < |y₂-y₁| := abs_pos.mpr (sub_ne_zero.mpr hY.symm)
  have hObs := smallSupport_dysonGraphEdge_sub_abs_le_abs_height_sub hx hu₁ hu₂ hv₁ hv₂ hMass₁ hMass₂
  have hHeight : |v₁-v₂|≤‖c‖ := by
    have h := Complex.abs_im_le_norm c
    simp only [c,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add] at h
    rwa [abs_sub_comm] at h
  have hSep : |y₂-y₁|≤3*(v₁+v₂)*‖c‖ := hObs.trans
    (mul_le_mul_of_nonneg_left hHeight (by positivity))
  have hc : c≠0 := by
    intro he
    rw [he,norm_zero,mul_zero] at hSep
    exact (not_le_of_gt hD) hSep
  have hC : 0<‖c‖ := norm_pos_iff.mpr hc
  have hInv : 1/(min v₁ v₂*‖c‖)≤3*(v₁+v₂)/(min v₁ v₂*|y₂-y₁|) := by
    apply (div_le_div_iff₀ (mul_pos hV hC) (mul_pos hV hD)).2
    have h := mul_le_mul_of_nonneg_left hSep hV.le
    nlinarith only [h]
  obtain ⟨_hI,_hU,hB⟩ := norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  calc
    _ ≤ N*(1120*Real.pi/(N*min v₁ v₂*‖c‖)) := mul_le_mul_of_nonneg_left (hB hc) hN.le
    _ = 1120*Real.pi*(1/(min v₁ v₂*‖c‖)) := by field_simp [hN.ne']
    _ ≤ 1120*Real.pi*(3*(v₁+v₂)/(min v₁ v₂*|y₂-y₁|)) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring

theorem norm_integral_smallSupport_twoSaddleCross_scaled_unequal_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let N := criticalCount m
    let J := Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    N*‖∫ p : ℝ×ℝ, J.indicator (dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x) p
      ∂((volume : Measure ℝ).prod volume)‖≤720*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro N J y₁ y₂
  have hN : 0<N := criticalCount_pos m
  have hV : 0<min v₁ v₂ := lt_min hv₁ hv₂
  have hS : 0<v₁+v₂ := add_pos hv₁ hv₂
  have hD : 0 < |y₂-y₁| := abs_pos.mpr (sub_ne_zero.mpr hY.symm)
  have hObs := smallSupport_dysonGraphEdge_sub_abs_le_abs_height_sub hx hu₁ hu₂ hv₁ hv₂ hMass₁ hMass₂
  have hHeight : |v₁-v₂|≤v₁+v₂ := by rw [abs_sub_le_iff]; constructor <;> linarith only [hv₁,hv₂]
  have hSep : |y₂-y₁|≤3*(v₁+v₂)^2 := by
    have h := mul_le_mul_of_nonneg_left hHeight (show 0≤3*(v₁+v₂) by positivity)
    nlinarith only [hObs,h]
  have hInv : 1/(min v₁ v₂*(v₁+v₂))≤3*(v₁+v₂)/(min v₁ v₂*|y₂-y₁|) := by
    apply (div_le_div_iff₀ (mul_pos hV hS) (mul_pos hV hD)).2
    have h := mul_le_mul_of_nonneg_left hSep hV.le
    nlinarith only [h]
  obtain ⟨_hI,hB⟩ := norm_integral_smallSupport_dysonPairTwoSaddleCrossKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  calc
    _ ≤ N*(240*Real.pi/(N*min v₁ v₂*(v₁+v₂))) := mul_le_mul_of_nonneg_left hB hN.le
    _ = 240*Real.pi*(1/(min v₁ v₂*(v₁+v₂))) := by field_simp [hN.ne']
    _ ≤ 240*Real.pi*(3*(v₁+v₂)/(min v₁ v₂*|y₂-y₁|)) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring

end
end AggarwalHuang
