import AggarwalHuang.DysonCircularCrossings
import AggarwalHuang.DeformedDysonGraphCountContour
import AggarwalHuang.DysonFreeConvolutionPhase

/-!
# The true count mean split into its circular residue and remainder
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

theorem deformedDysonCountMean_eq_circular_phase_contour {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : StrictMono x) {t r α : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hα : α ∈ Ioo 0 Real.pi) (hX : ∀ i, |x i| < r) (y : ℝ) :
    let u := r*Real.cos α
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := VerticalGraph.vertical u
    let Γ := dysonCircularEnclosingContour hr
    (deformedDysonCountMean t x y:ℂ) =
      (2*Real.pi*I:ℂ)⁻¹*(((2*(finiteDysonPhase t y x (circleMap 0 r α)).im:ℝ):ℂ)*I)-
        ((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (fun z =>
          (F z)⁻¹*∫ q : ℝ, γ.velocity q*(deriv F (γ.path q)/(γ.path q-z))) := by
  intro u F γ Γ
  have hCrossU := ae_verticalLine_ne_dysonCircularUpperArc_re hr u
  have hGraphRe (z : ℂ) : (γ.path z.im).re = u := by
    simp only [γ,VerticalGraph.vertical,verticalLinePoint_re]
  have hCrossL : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) r)),
      (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re := by
    filter_upwards [hCrossU] with q hq
    simpa only [hGraphRe,Γ,dysonCircularEnclosingContour,DysonContourArc.conjugate,Complex.conj_re] using hq
  have hCrossU' : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) r)),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re := by
    simpa only [hGraphRe,Γ,dysonCircularEnclosingContour] using hCrossU
  have hEq := deformedDysonCountMean_eq_verticalGraph_contour (by linarith only [hr] : -r < r) Γ γ
    (B := |u|) (by intro q; simp [γ,VerticalGraph.vertical])
    (show AEStronglyMeasurable γ.velocity volume from aestronglyMeasurable_const)
    (M := 1) (by intro q; simp [γ,VerticalGraph.vertical]) ht
    (r := r+1) (by linarith only [hr] : 0 < r+1)
    (c := r+2) (max_lt (by linarith : r<r+2) (by linarith : r+1<r+2)) hx
    (fun i => ⟨by linarith only [(abs_lt.mp (hX i)).1],(abs_lt.mp (hX i)).2⟩)
    (fun i => (hX i).trans (by linarith : r<r+1)) y hCrossL hCrossU'
  dsimp only at hEq
  simp only [hGraphRe] at hEq
  rw [dysonCircular_count_residue x ht hr hα hX y] at hEq
  exact hEq

theorem deformedDysonCountMean_eq_circular_freeMass_contour {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : StrictMono x) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (hBound : ∀ i, |x i| ≤ R)
    (hInside : ∀ i, |x i| < ‖(u:ℂ)+(v:ℂ)*I‖) :
    let s := (u:ℂ)+(v:ℂ)*I
    let r := ‖s‖
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := VerticalGraph.vertical u
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))
    ∃ hr : 0 < r, ((deformedDysonCountMean t x y-criticalCount m*ν.real (Ioi y):ℝ):ℂ) =
      -((4*Real.pi^2:ℝ):ℂ)⁻¹*(dysonCircularEnclosingContour hr).integral (fun z =>
        (F z)⁻¹*∫ q : ℝ, γ.velocity q*(deriv F (γ.path q)/(γ.path q-z))) := by
  intro s r y F γ ν
  have hIm : 0 < s.im := by simpa only [s,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add] using hv
  have hr : 0 < r := norm_pos_iff.mpr (fun h => hIm.ne' (by rw [h]; rfl))
  let α := Complex.arg s
  have hα : α ∈ Ioo 0 Real.pi := by
    constructor
    · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hIm.le)
        (Ne.symm (fun h => hIm.ne' (Complex.arg_eq_zero_iff.mp h).2))
    · exact Complex.arg_lt_pi_iff.mpr (Or.inr hIm.ne')
  have hCircle : circleMap 0 r α = s := by
    rw [circleMap_zero]
    exact Complex.norm_mul_exp_arg_mul_I s
  have hu : r*Real.cos α = u := by
    have h := congrArg Complex.re hCircle
    simpa only [re_circleMap_zero,s,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] using h
  have hEq := deformedDysonCountMean_eq_circular_phase_contour hx ht hr hα hInside y
  dsimp only at hEq
  rw [hu,hCircle] at hEq
  have hPhase := im_finiteDysonPhase_at_saddle_eq_freeConvolution_tail x ht hv hBound hMass
  change (finiteDysonPhase t y x s).im = Real.pi*criticalCount m*ν.real (Ioi y) at hPhase
  rw [hPhase] at hEq
  have hCoeff : (2*Real.pi*I:ℂ)⁻¹*
      (((2*(Real.pi*criticalCount m*ν.real (Ioi y)):ℝ):ℂ)*I) =
        ((criticalCount m*ν.real (Ioi y):ℝ):ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]
  rw [hCoeff] at hEq
  refine ⟨hr,?_⟩
  rw [Complex.ofReal_sub,hEq]
  ring

end

end AggarwalHuang
