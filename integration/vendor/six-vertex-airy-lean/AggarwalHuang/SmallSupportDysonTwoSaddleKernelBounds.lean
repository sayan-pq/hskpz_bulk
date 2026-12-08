import AggarwalHuang.SmallSupportDysonTwoSaddleLocalKernel

/-!
# The inverse observation-distance bound for the local saddle kernel
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

/-- At comparable saddle heights the local kernel, including its
inverse-time prefactor, is bounded by inverse observation separation. -/
theorem norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_scaled_separated_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hu : u₁≤u₂) (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hComp : v₁≤2*v₂)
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
  have hYPos : 0 < |y₂-y₁| := abs_pos.mpr (sub_ne_zero.mpr hY.symm)
  have hDrop := (dysonHeight_sq_drop_bounds_of_equal_mass hx hu hv₁ hv₂ (hMass₁.trans hMass₂.symm)).1
  have hCoeff : 1≤u₁+u₂-2*(1/100:ℝ) := by linarith only [hu₁.1,hu₂.1]
  have hP := mul_le_mul_of_nonneg_left hCoeff (sub_nonneg.mpr hu)
  have hVOrder : v₂≤v₁ := by nlinarith only [hDrop,hP,hu,hv₁,hv₂]
  have hObs := smallSupport_dysonGraphEdge_sub_abs_le_height_drop hx hu₁ hu₂ hu hv₁ hv₂ hMass₁ hMass₂
  have hD : v₁-v₂≤‖c‖ := by
    have h := Complex.abs_im_le_norm c
    simp only [c,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add] at h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hVOrder)] at h
    exact h
  have hSep : |y₂-y₁|≤9*v₂*‖c‖ := by
    have h1 := mul_le_mul_of_nonneg_left hD (show 0≤3*(v₁+v₂) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 3*(v₁+v₂)≤9*v₂ by linarith only [hComp]) (norm_nonneg c)
    exact hObs.trans (h1.trans h2)
  have hc : c≠0 := by
    intro hZero
    rw [hZero,norm_zero,mul_zero] at hSep
    exact (not_le_of_gt hYPos) hSep
  have hC : 0<‖c‖ := norm_pos_iff.mpr hc
  have hInv : 1/(v₂*‖c‖)≤9/|y₂-y₁| :=
    (div_le_div_iff₀ (mul_pos hv₂ hC) hYPos).mpr (by nlinarith only [hSep])
  obtain ⟨hI,_hU,hS⟩ := norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  have hB := hS hc
  rw [min_eq_right hVOrder] at hB
  refine ⟨hI,?_⟩
  calc
    N*‖∫ p : ℝ×ℝ, f p ∂μ‖≤N*(1120*Real.pi/(N*v₂*‖c‖)) := mul_le_mul_of_nonneg_left hB hN.le
    _ = (1120*Real.pi)*(1/(v₂*‖c‖)) := by field_simp [hN.ne',hv₂.ne',hC.ne']
    _ ≤ (1120*Real.pi)*(9/|y₂-y₁|) := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring

end
end AggarwalHuang
