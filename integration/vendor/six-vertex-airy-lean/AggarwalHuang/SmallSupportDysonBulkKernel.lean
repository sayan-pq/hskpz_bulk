import AggarwalHuang.DysonBulkCircularKernelBound
import AggarwalHuang.PositiveSaddleCircle
import AggarwalHuang.SmallSupportDysonRegularizedKernel

/-!
# A regularized bulk estimate for the actual small-source Dyson kernel
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] dysonTwoSaddleKernelGauge

theorem smallSupport_dysonSaddle_real_abs_le_two {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hv : 0<v)
    (hM : dysonHeightMass x u v=criticalCount m) : |u|≤2 := by
  have hRad := (smallSupport_dysonSaddle_norm_bounds hx hv hM).2
  have h := Complex.abs_re_le_norm ((u:ℂ)+(v:ℂ)*I)
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] at h
  linarith only [h,hRad]

theorem smallSupport_dysonSaddle_real_sub_abs_le_observation_sub_abs
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hM₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hM₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    |u₂-u₁|≤|dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁| := by
  have hOrdered {a b p q : ℝ} (hp : 0<p) (hq : 0<q) (hab : a≤b)
      (hA : dysonHeightMass x a p=criticalCount m) (hB : dysonHeightMass x b q=criticalCount m) :
      |b-a|≤|dysonGraphEdge (criticalCount m)⁻¹ x b q-dysonGraphEdge (criticalCount m)⁻¹ x a p| := by
    have h := (smallSupport_dysonGraphEdge_sub_bounds hx
      (smallSupport_dysonSaddle_real_abs_le_two hx hp hA) (smallSupport_dysonSaddle_real_abs_le_two hx hq hB)
      hab (fun _ => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp))
      (fun _ => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hq)) hA hB).1
    have hDiff : 0≤dysonGraphEdge (criticalCount m)⁻¹ x b q-dysonGraphEdge (criticalCount m)⁻¹ x a p := by
      linarith only [h,hab]
    rw [abs_of_nonneg (sub_nonneg.mpr hab),abs_of_nonneg hDiff]
    linarith only [h,hab]
  rcases le_total u₁ u₂ with hU | hU
  · exact hOrdered hv₁ hv₂ hU hM₁ hM₂
  · simpa only [abs_sub_comm] using hOrdered hv₂ hv₁ hU hM₂ hM₁

theorem norm_smallSupport_dysonDeformedKernel_bulk_regularized_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ h : ℝ} (hN : 2≤criticalCount m) (hh : 0<h) (hv₁ : h≤v₁) (hv₂ : h≤v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hc : |u₁-u₂|≤h^2/32) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤
      2*bulkDysonKernelConstant h/(t+|y₂-y₁|) := by
  intro t y₁ y₂
  obtain ⟨r,α,hrEq,hα,hu₂Eq,hv₂Eq⟩ := exists_positiveSaddle_circle_coordinates u₂ v₂ (hh.trans_le hv₂)
  have hRad := smallSupport_dysonSaddle_norm_bounds hx (hh.trans_le hv₂) hMass₂
  rw [←hrEq] at hRad
  have hr : (1/2:ℝ)≤r := by linarith only [hRad.1]
  have hrHi : r≤(3/2:ℝ) := by linarith only [hRad.2]
  have hU := norm_smallSupport_dysonDeformedKernel_bulk_circular_uniform_le hx hxStrict hh hv₁ hv₂
    hMass₁ hMass₂ hr hrHi hα hu₂Eq hv₂Eq hc
  have hI : 0 < |y₂-y₁| → ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      (dysonDeformedKernel t x y₁ y₂:ℂ)‖≤bulkDysonKernelConstant h/|y₂-y₁| := by
    intro hDist
    exact norm_smallSupport_dysonDeformedKernel_bulk_circular_inverse_le hx hxStrict hN hh hv₁ hv₂
      hMass₁ hMass₂ hr hrHi hα hu₂Eq hv₂Eq hc (sub_ne_zero.mp (abs_pos.mp hDist)).symm
  exact le_regularized_inverse_of_uniform_and_inverse (criticalCount_pos m)
    (bulkDysonKernelConstant_pos hh).le (abs_nonneg _) hU hI

theorem norm_smallSupport_dysonDeformedKernel_reverseProduct_bulk_regularized_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ h : ℝ} (hN : 2≤criticalCount m) (hh : 0<h) (hv₁ : h≤v₁) (hv₂ : h≤v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hc : |u₁-u₂|≤h^2/32) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖(dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤
      (4*(bulkDysonKernelConstant h)^2)/(t+|y₂-y₁|)^2 := by
  intro t y₁ y₂
  let Q₁ := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
  let Q₂ := dysonTwoSaddleKernelGauge t u₂ v₂ u₁ v₁ x
  have hQ : Q₁*Q₂=1 := dysonTwoSaddleKernelGauge_mul_reverse _ _ _ _ _ _
  have h₁ := norm_smallSupport_dysonDeformedKernel_bulk_regularized_le hx hxStrict hN hh hv₁ hv₂ hMass₁ hMass₂ hc
  have h₂ := norm_smallSupport_dysonDeformedKernel_bulk_regularized_le hx hxStrict hN hh hv₂ hv₁ hMass₂ hMass₁
    (by simpa only [abs_sub_comm] using hc)
  dsimp only at h₁ h₂
  have hIdent : (dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)=
      (Q₁*(dysonDeformedKernel t x y₁ y₂:ℂ))*(Q₂*(dysonDeformedKernel t x y₂ y₁:ℂ)) := by
    calc
      _ = (Q₁*Q₂)*((dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)) := by rw [hQ,one_mul]
      _ = _ := by ring
  rw [hIdent,norm_mul]
  have h₂' : ‖Q₂*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤2*bulkDysonKernelConstant h/(t+|y₂-y₁|) := by
    simpa only [abs_sub_comm] using h₂
  have h₁' : ‖Q₁*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤2*bulkDysonKernelConstant h/(t+|y₂-y₁|) := h₁
  exact (mul_le_mul h₁' h₂' (norm_nonneg _) (div_nonneg
    (by have h := bulkDysonKernelConstant_pos hh; positivity) (by have ht := inv_pos.mpr (criticalCount_pos m); positivity))).trans_eq (by
      have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
      field_simp [(add_pos_of_pos_of_nonneg ht (abs_nonneg (y₂-y₁))).ne']; ring)

end
end AggarwalHuang
