import AggarwalHuang.SmallSupportDysonActualUniformKernelBound
import AggarwalHuang.SmallSupportDysonKernelProductBound

/-!
# The regularized inverse-distance majorant for the actual finite Dyson kernel
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

attribute [local irreducible] dysonTwoSaddleKernelGauge

theorem le_regularized_inverse_of_uniform_and_inverse {N C d f : ℝ}
    (hN : 0<N) (hC : 0≤C) (hd : 0≤d) (hU : f≤C*N)
    (hI : 0<d → f≤C/d) : f≤2*C/(N⁻¹+d) := by
  have hDen : 0<N⁻¹+d := add_pos_of_pos_of_nonneg (inv_pos.mpr hN) hd
  apply (le_div_iff₀ hDen).2
  by_cases hD : d≤N⁻¹
  · have hSum : N*(N⁻¹+d)≤2 := by
      have h := mul_le_mul_of_nonneg_left hD hN.le
      rw [mul_inv_cancel₀ hN.ne'] at h
      nlinarith only [h,mul_inv_cancel₀ hN.ne']
    calc
      _ ≤ (C*N)*(N⁻¹+d) := mul_le_mul_of_nonneg_right hU hDen.le
      _ = C*(N*(N⁻¹+d)) := by ring
      _ ≤ C*2 := mul_le_mul_of_nonneg_left hSum hC
      _ = _ := by ring
  · have hdP : 0<d := (inv_pos.mpr hN).trans (lt_of_not_ge hD)
    have hSum : (N⁻¹+d)/d≤2 := (div_le_iff₀ hdP).2 (by linarith only [lt_of_not_ge hD])
    calc
      _ ≤ (C/d)*(N⁻¹+d) := mul_le_mul_of_nonneg_right (hI hdP) hDen.le
      _ = C*((N⁻¹+d)/d) := by ring
      _ ≤ C*2 := mul_le_mul_of_nonneg_left hSum hC
      _ = _ := by ring

/-- This bound is valid at coincident observations and has integrable
logarithmic mass across two adjacent finite windows. -/
theorem norm_smallSupport_dysonDeformedKernel_regularized_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0≤u₁) (hu₂ : 0≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hComp : max v₁ v₂≤2*min v₁ v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hNv : 1≤criticalCount m*(min v₁ v₂)^3) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Q := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
    ‖Q*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤8000000000/(t+|y₂-y₁|) := by
  intro t y₁ y₂ Q
  have hU := norm_smallSupport_dysonDeformedKernel_twoSaddle_uniform_le hxStrict hx hu₁ hu₂
    hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hNv
  have hI : 0 < |y₂-y₁| → ‖Q*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤4000000000/|y₂-y₁| := by
    intro hD
    have hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂ :=
      (sub_ne_zero.mp (abs_pos.mp hD)).symm
    exact norm_smallSupport_dysonDeformedKernel_twoSaddle_le hxStrict hx hu₁ hu₂
      hv₁ hv₂ hv₁' hv₂' hComp hMass₁ hMass₂ hY
  have h := le_regularized_inverse_of_uniform_and_inverse (criticalCount_pos m)
    (by norm_num : (0:ℝ)≤4000000000) (abs_nonneg (y₂-y₁)) hU hI
  simpa only [show (2*4000000000:ℝ)=8000000000 by norm_num] using h

theorem norm_smallSupport_dysonDeformedKernel_reverseProduct_regularized_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0≤u₁) (hu₂ : 0≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hComp : max v₁ v₂≤2*min v₁ v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hNv : 1≤criticalCount m*(min v₁ v₂)^3) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖(dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤
      64000000000000000000/(t+|y₂-y₁|)^2 := by
  intro t y₁ y₂
  let Q₁ := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
  let Q₂ := dysonTwoSaddleKernelGauge t u₂ v₂ u₁ v₁ x
  have hQ : Q₁*Q₂=1 := dysonTwoSaddleKernelGauge_mul_reverse _ _ _ _ _ _
  have h₁ := norm_smallSupport_dysonDeformedKernel_regularized_le hxStrict hx hu₁ hu₂
    hv₁ hv₂ hv₁' hv₂' hComp hMass₁ hMass₂ hNv
  have h₂ := norm_smallSupport_dysonDeformedKernel_regularized_le hxStrict hx hu₂ hu₁
    hv₂ hv₁ hv₂' hv₁' (by simpa only [min_comm,max_comm] using hComp) hMass₂ hMass₁
    (by simpa only [min_comm] using hNv)
  dsimp only at h₁ h₂
  have hIdent : (dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)=
      (Q₁*(dysonDeformedKernel t x y₁ y₂:ℂ))*(Q₂*(dysonDeformedKernel t x y₂ y₁:ℂ)) := by
    calc
      _ = (Q₁*Q₂)*((dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)) := by rw [hQ,one_mul]
      _ = _ := by ring
  rw [hIdent,norm_mul]
  have h₂' : ‖Q₂*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤8000000000/(t+|y₂-y₁|) := by
    simpa only [abs_sub_comm] using h₂
  have h₁' : ‖Q₁*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤8000000000/(t+|y₂-y₁|) := h₁
  have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
  exact (mul_le_mul h₁' h₂' (norm_nonneg _) (by positivity)).trans_eq (by
    field_simp [(add_pos_of_pos_of_nonneg ht (abs_nonneg (y₂-y₁))).ne'] <;> ring)

end
end AggarwalHuang
