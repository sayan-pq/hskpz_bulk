import AggarwalHuang.DysonTwoSaddleGaussianFactor
import AggarwalHuang.DysonTwoSaddleContourCrossings
import AggarwalHuang.DysonOffDiagonalGraphKernel

/-!
# The actual off-diagonal Dyson kernel in normalized two-saddle form
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand
attribute [local irreducible] dysonTwoSaddleGraphKernelRemainder
attribute [local irreducible] dysonTwoSaddleKernelGauge

theorem smallSupport_dysonDeformedKernel_eq_twoSaddle_contour
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {a u₁ v₁ u₂ v₂ t : ℝ} (ht : 0<t) (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂)
    (ha : a<u₂+v₂/2) (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hInside : ∀ i, x i∈Ioo a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    let Q := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
    Q*(dysonDeformedKernel t x y₁ y₂:ℂ)=
      (((2*Real.pi*t:ℝ):ℂ)*I)⁻¹*
        (Q*Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then Fy w/Fz w else 0))-
      ((4*Real.pi^2:ℝ):ℂ)⁻¹*
        Γ.integral (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume) := by
  intro y₁ y₂ Fy Fz Q
  let γ := dysonPairDescentGraph u₁ v₁
  let H (z : ℂ) := (Fz z)⁻¹*∫ a : ℝ, γ.velocity a*(Fy (γ.path a)/(γ.path a-z))
  let C := Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then Fy w/Fz w else 0)
  have hVel : AEStronglyMeasurable γ.velocity volume :=
    ((Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I).aestronglyMeasurable
  have hCross := smallSupport_twoSaddle_contour_crossings_ae_ne hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass
    Γ hLeft hRight hConj
  have hK := dysonDeformedKernel_eq_verticalGraph_contour ha Γ γ
    (abs_re_dysonPairDescentGraph_path_le u₁ v₁) hVel
    (norm_dysonPairDescentGraph_velocity_le u₁ v₁) ht hxStrict hInside y₁ y₂ hCross.1 hCross.2
  dsimp only at hK
  have hCut (w : ℂ) : (γ.path w.im).re=dysonPairDescentReal u₁ v₁ w.im := by
    simp only [γ,dysonPairDescentGraph,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
  simp_rw [hCut] at hK
  change (dysonDeformedKernel t x y₁ y₂:ℂ)=
    ((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹*((2*Real.pi:ℂ)*C-I*Γ.integral H) at hK
  have hNoL (i : Fin (m+1)) : (x i:ℂ)∉Γ.lower.path '' Icc a (u₂+v₂/2) :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hNoU (i : Fin (m+1)) : (x i:ℂ)∉Γ.upper.path '' Icc a (u₂+v₂/2) :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hEq {S : Set ℂ} (hNo : ∀ i, (x i:ℂ)∉S) (z : ℂ) (hz : z∈S) :
      dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume z=((t:ℂ)⁻¹*Q)*H z := by
    exact smallSupport_twoSaddleGraphKernelRemainder_eq_gauged_gaussian hx t u₁ v₁ u₂ v₂
      hu₁ (hv₁'.le.trans (by norm_num : (1/16:ℝ)≤1/8)) volume z
      (fun i he => hNo i (he ▸ hz))
  have hR : Γ.integral (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume)=
      ((t:ℂ)⁻¹*Q)*Γ.integral H := by
    rw [←Γ.integral_const_mul]
    exact Γ.integral_congr ha.le (hEq hNoL) (hEq hNoU)
  rw [hK,hR]
  change Q*(((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹*
    ((2*Real.pi:ℂ)*C-I*Γ.integral H))=
      (((2*Real.pi*t:ℝ):ℂ)*I)⁻¹*(Q*C)-
        ((4*Real.pi^2:ℝ):ℂ)⁻¹*(((t:ℂ)⁻¹*Q)*Γ.integral H)
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]
  ring

end
end AggarwalHuang
