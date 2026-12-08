import AggarwalHuang.DysonVerticalCircleGaussianRemainder
import AggarwalHuang.DysonOffDiagonalGraphKernel
import AggarwalHuang.DysonCircularCrossings
import AggarwalHuang.DysonCircularKernelResidueGlobal
import AggarwalHuang.SmallSupportDysonSaddleRadius

/-!
# The actual finite Dyson kernel on a vertical line and a circle
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] dysonVerticalGaussianKernelRemainder
attribute [local irreducible] dysonTwoSaddleKernelGauge

theorem dysonDeformedKernel_eq_vertical_circle_twoSaddle {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hxStrict : StrictMono x) {t r u₁ v₁ u₂ v₂ : ℝ}
    (ht : 0<t) (hr : 0<r) (hX : ∀ i, |x i|<r) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    let Q := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
    let Γ := dysonCircularEnclosingContour hr
    Q*(dysonDeformedKernel t x y₁ y₂:ℂ)=
      (((2*Real.pi*t:ℝ):ℂ)*I)⁻¹*
        (Q*Γ.integral (fun w => if u₁<w.re then Fy w/Fz w else 0))-
      ((4*Real.pi^2:ℝ):ℂ)⁻¹*
        Γ.integral (dysonVerticalGaussianKernelRemainder t u₁ v₁ u₂ v₂ x) := by
  intro y₁ y₂ Fy Fz Q Γ
  let γ := VerticalGraph.vertical u₁
  let H (z : ℂ) := (Fz z)⁻¹*∫ a : ℝ, I*(Fy (verticalLinePoint u₁ a)/(verticalLinePoint u₁ a-z))
  let C := Γ.integral (fun w => if u₁<w.re then Fy w/Fz w else 0)
  have hInside (i : Fin n) : x i∈Ioo (-r) r := abs_lt.mp (hX i)
  have hCrossU : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) r)),
      (γ.path (Γ.upper.path q).im).re≠(Γ.upper.path q).re := by
    simpa only [γ,Γ,VerticalGraph.vertical,verticalLinePoint_re,dysonCircularEnclosingContour] using
      ae_verticalLine_ne_dysonCircularUpperArc_re hr u₁
  have hCrossL : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) r)),
      (γ.path (Γ.lower.path q).im).re≠(Γ.lower.path q).re := by
    simpa only [γ,Γ,VerticalGraph.vertical,verticalLinePoint_re,
      dysonCircularEnclosingContour,DysonContourArc.conjugate,Complex.conj_re] using
      ae_verticalLine_ne_dysonCircularUpperArc_re hr u₁
  have hK := dysonDeformedKernel_eq_verticalGraph_contour (by linarith only [hr]) Γ γ
    (B:=|u₁|) (M:=1) (fun _ => by simp only [γ,VerticalGraph.vertical,verticalLinePoint_re,le_refl])
    (aestronglyMeasurable_const) (fun _ => by simp only [γ,VerticalGraph.vertical,Complex.norm_I,le_refl])
    ht hxStrict hInside y₁ y₂ hCrossL hCrossU
  dsimp only at hK
  simp only [γ,VerticalGraph.vertical,verticalLinePoint_re] at hK
  change (dysonDeformedKernel t x y₁ y₂:ℂ)=
    ((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹*((2*Real.pi:ℂ)*C-I*Γ.integral H) at hK
  have hR : Γ.integral (dysonVerticalGaussianKernelRemainder t u₁ v₁ u₂ v₂ x)=
      ((t:ℂ)⁻¹*Q)*Γ.integral H := by
    unfold dysonVerticalGaussianKernelRemainder
    exact Γ.integral_const_mul ((t:ℂ)⁻¹*Q) H
  rw [hK,hR]
  change Q*(((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹*
    ((2*Real.pi:ℂ)*C-I*Γ.integral H))=
      (((2*Real.pi*t:ℝ):ℂ)*I)⁻¹*(Q*C)-
        ((4*Real.pi^2:ℝ):ℂ)⁻¹*(((t:ℂ)⁻¹*Q)*Γ.integral H)
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]
  ring

theorem norm_smallSupport_dysonDeformedKernel_vertical_circle_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ r α g : ℝ} (hv₁ : 0<v₁) (hv₁Hi : v₁≤2) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hu₁ : |u₁|≤2)
    (hα : α∈Ioo 0 Real.pi) (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α)
    (hg : 0<g) (hGap : g≤|u₁-u₂|)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤
      1/|y₂-y₁|+(4096/g+30208/g^2)/(v₁*v₂) := by
  intro t y₁ y₂
  have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
  have hrP : 0<r := by linarith only [hr]
  have hX : ∀ i, |x i|<r := fun i => (hx i).trans_lt (by linarith only [hr])
  have hM₁ : dysonHeightMass x u₁ v₁=t⁻¹ := by simpa only [t,inv_inv] using hMass₁
  have hM₂ : dysonHeightMass x u₂ v₂=t⁻¹ := by simpa only [t,inv_inv] using hMass₂
  have hResidue := (norm_dysonCircular_twoSaddle_kernelResidue_le_global x ht hrP hX hv₁ hv₂ hM₁ hM₂ hY).2
  have hR := norm_smallSupport_dysonCircular_verticalGaussianRemainder_le hx hv₁ hv₁Hi hv₂
    hMass₁ hMass₂ hr hrHi hu₁ hα hu₂ hv₂Eq hg hGap
  have hK := dysonDeformedKernel_eq_vertical_circle_twoSaddle hxStrict ht hrP hX
    (u₁:=u₁) (v₁:=v₁) (u₂:=u₂) (v₂:=v₂)
  dsimp only at hK hResidue hR
  rw [hK]
  refine (norm_sub_le _ _).trans (add_le_add hResidue ?_)
  have hC : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<4*Real.pi^2)]
    apply inv_le_one_of_one_le₀
    nlinarith only [Real.pi_gt_three]
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans (by simpa only [one_mul] using hR)

end
end AggarwalHuang
