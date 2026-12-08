import AggarwalHuang.DysonBulkGaussianRemainder
import AggarwalHuang.DysonVerticalCircleKernel
import AggarwalHuang.DysonCircularKernelResidueUniform
import AggarwalHuang.SmallSupportDysonGlobalCoordinates

/-!
# Uniform and inverse-distance bounds for the actual bulk Dyson kernel
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] dysonTwoSaddleKernelGauge
attribute [local irreducible] dysonVerticalGaussianKernelRemainder

def bulkDysonKernelConstant (h : ℝ) : ℝ :=
  3+bulkCircleGaussianConstant h+3*bulkCircleSeparatedConstant h

theorem bulkDysonKernelConstant_pos {h : ℝ} (hh : 0<h) : 0<bulkDysonKernelConstant h := by
  unfold bulkDysonKernelConstant
  have h₁ := bulkCircleGaussianConstant_pos hh
  have h₂ := bulkCircleSeparatedConstant_pos hh
  positivity

private theorem norm_fourPiSq_inv_le_one : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹‖≤1 := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<4*Real.pi^2)]
  apply inv_le_one_of_one_le₀
  nlinarith only [Real.pi_gt_three]

theorem norm_smallSupport_dysonDeformedKernel_bulk_circular_uniform_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ r α h : ℝ} (hh : 0<h) (hv₁ : h≤v₁) (hv₂ : h≤v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hα : α∈Ioo 0 Real.pi)
    (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α) (hc : |u₁-u₂|≤h^2/32) :
    let N := criticalCount m
    let t := N⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤
      bulkDysonKernelConstant h*N := by
  intro N t y₁ y₂
  have hN : 0<N := criticalCount_pos m
  have hNOne : 1≤N := by unfold N criticalCount; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have ht : 0<t := inv_pos.mpr hN
  have hrP : 0<r := by linarith only [hr]
  have hX : ∀ i, |x i|<r := fun i => (hx i).trans_lt (by linarith only [hr])
  have hM₁ : dysonHeightMass x u₁ v₁=t⁻¹ := by simpa only [t,inv_inv] using hMass₁
  have hM₂ : dysonHeightMass x u₂ v₂=t⁻¹ := by simpa only [t,inv_inv] using hMass₂
  have hResidue := (norm_dysonCircular_twoSaddle_kernelResidue_uniform_le_global x ht hrP hX
    (hh.trans_le hv₁) (hh.trans_le hv₂) hM₁ hM₂).2
  have hR := norm_smallSupport_dysonCircular_verticalGaussianRemainder_bulk_le hx hh hv₁ hv₂
    hMass₁ hMass₂ hr hrHi hα hu₂ hv₂Eq hc
  have hK := dysonDeformedKernel_eq_vertical_circle_twoSaddle hxStrict ht hrP hX
    (u₁:=u₁) (v₁:=v₁) (u₂:=u₂) (v₂:=v₂)
  dsimp only at hK hResidue hR
  rw [hK]
  have hRBound : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹*
      (dysonCircularEnclosingContour hrP).integral
        (dysonVerticalGaussianKernelRemainder t u₁ v₁ u₂ v₂ x)‖≤bulkCircleGaussianConstant h*Real.sqrt N := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right norm_fourPiSq_inv_le_one (norm_nonneg _)).trans
      (by simpa only [one_mul] using hR)
  apply (norm_sub_le _ _).trans ((add_le_add hResidue hRBound).trans ?_)
  have hrN : r/t≤2*N := by
    rw [div_eq_mul_inv,show t⁻¹=N by unfold t; rw [inv_inv]]
    exact mul_le_mul_of_nonneg_right (by linarith only [hrHi] : r≤2) hN.le
  have hs : Real.sqrt N≤N := (Real.sqrt_le_iff).2 ⟨hN.le,by nlinarith only [hNOne]⟩
  have hG := bulkCircleGaussianConstant_pos hh
  have hS := bulkCircleSeparatedConstant_pos hh
  unfold bulkDysonKernelConstant
  have hMul := mul_le_mul_of_nonneg_left hs hG.le
  nlinarith only [hrN,hMul,mul_nonneg hS.le hN.le,hN.le]

theorem norm_smallSupport_dysonDeformedKernel_bulk_circular_inverse_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ r α h : ℝ} (hN : 2≤criticalCount m) (hh : 0<h) (hv₁ : h≤v₁) (hv₂ : h≤v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hα : α∈Ioo 0 Real.pi)
    (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α) (hc : |u₁-u₂|≤h^2/32)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤
      bulkDysonKernelConstant h/|y₂-y₁| := by
  intro t y₁ y₂
  have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
  have hrP : 0<r := by linarith only [hr]
  have hX : ∀ i, |x i|<r := fun i => (hx i).trans_lt (by linarith only [hr])
  have hM₁ : dysonHeightMass x u₁ v₁=t⁻¹ := by simpa only [t,inv_inv] using hMass₁
  have hM₂ : dysonHeightMass x u₂ v₂=t⁻¹ := by simpa only [t,inv_inv] using hMass₂
  have hd : 0 < |y₂-y₁| := abs_pos.mpr (sub_ne_zero.mpr hY.symm)
  have hDist := smallSupport_dysonGraphEdge_sub_abs_le_three_re_sub_abs hx
    (hh.trans_le hv₁) (hh.trans_le hv₂) hMass₁ hMass₂
  have hGap : |y₂-y₁|/3≤|u₁-u₂| := by
    rw [abs_sub_comm u₁ u₂]
    change |y₂-y₁|≤3*|u₂-u₁| at hDist
    linarith only [hDist]
  have hResidue := (norm_dysonCircular_twoSaddle_kernelResidue_le_global x ht hrP hX
    (hh.trans_le hv₁) (hh.trans_le hv₂) hM₁ hM₂ hY).2
  have hR := norm_smallSupport_dysonCircular_verticalGaussianRemainder_bulk_separated_le hx hN hh hv₁ hv₂
    hMass₁ hMass₂ hr hrHi hα hu₂ hv₂Eq hc (show 0 < |y₂-y₁|/3 by positivity) hGap
  have hK := dysonDeformedKernel_eq_vertical_circle_twoSaddle hxStrict ht hrP hX
    (u₁:=u₁) (v₁:=v₁) (u₂:=u₂) (v₂:=v₂)
  dsimp only at hK hResidue hR
  rw [hK]
  have hRBound : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹*
      (dysonCircularEnclosingContour hrP).integral
        (dysonVerticalGaussianKernelRemainder t u₁ v₁ u₂ v₂ x)‖≤bulkCircleSeparatedConstant h/(|y₂-y₁|/3) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right norm_fourPiSq_inv_le_one (norm_nonneg _)).trans
      (by simpa only [one_mul] using hR)
  apply (norm_sub_le _ _).trans ((add_le_add hResidue hRBound).trans ?_)
  have hG := bulkCircleGaussianConstant_pos hh
  have hS := bulkCircleSeparatedConstant_pos hh
  apply (le_div_iff₀ hd).2
  have hEq : (1/|y₂-y₁|+bulkCircleSeparatedConstant h/(|y₂-y₁|/3))*|y₂-y₁|=
      1+3*bulkCircleSeparatedConstant h := by field_simp [hd.ne']
  rw [hEq]
  unfold bulkDysonKernelConstant
  linarith only [hG]

end
end AggarwalHuang
