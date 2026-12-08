import AggarwalHuang.GaussianNativeArcTransfer
import AggarwalHuang.ProductIntervalTwoPieces
import AggarwalHuang.DysonCappedFarRectangleBounds

/-! # Native capped Gaussian products split into their actual radial and vertical masses -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem gaussianPoleStripKernel_right_capped_far_transfer
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T a b : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T)
    (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hUpper : ∀ q,0 < (S q).im)
    (F : ℂ → ℂ) (X V τ : ℝ → ℂ) (e : Bool)
    (hRadial : IntegrableOn (gaussianPoleStripKernel F X V S (deriv S) (fun p => τ p.1) e)
      (Icc a b ×ˢ Icc r T) (volume.prod volume))
    (hCap : IntegrableOn (gaussianPoleStripKernel F X V (verticalLinePoint (S T).re) (fun _ => I) (fun p => τ p.1) e)
      (Icc a b ×ˢ Icc (0:ℝ) (S T).im) (volume.prod volume)) :
    let K := gaussianPoleStripKernel F X V C.rightArc.path C.rightArc.velocity (fun p => τ p.1) e
    IntegrableOn K (Icc a b ×ˢ Icc r (T+1)) (volume.prod volume) ∧
      (∫ p in Icc a b ×ˢ Icc r (T+1),‖K p‖ ∂volume.prod volume)=
      (∫ p in Icc a b ×ˢ Icc r T,‖gaussianPoleStripKernel F X V S (deriv S) (fun p => τ p.1) e p‖ ∂volume.prod volume)+
      (∫ p in Icc a b ×ˢ Icc (0:ℝ) (S T).im,
        ‖gaussianPoleStripKernel F X V (verticalLinePoint (S T).re) (fun _ => I) (fun p => τ p.1) e p‖ ∂volume.prod volume) := by
  intro K
  have hT : T < T+1 := by linarith
  let L := c1DysonContourArc S hDiff hVel r T
  let M := affineVerticalDysonContourArc (S T).re (S T).im 0 T (T+1) hT
  let γL := C.rightArc.subarc le_rfl C.order hT.le
  let γM := C.rightArc.subarc C.order hT.le le_rfl
  obtain ⟨hLeft,hLeftEq⟩ := gaussianPoleStripKernel_native_path_transfer γL L
    (fun q hq => (C.right_radial q hq).symm) F X V (fun p => τ p.1) e hRadial
  have hCap' : IntegrableOn (gaussianPoleStripKernel F X V (verticalLinePoint (S T).re) (fun _ => I) (fun p => τ p.1) e)
      (Icc a b ×ˢ uIcc (S T).im 0) (volume.prod volume) := by
    simpa only [uIcc_of_ge (hUpper T).le] using hCap
  obtain ⟨hAffine,hAffineEq⟩ := gaussianPoleStripKernel_affine_vertical_transfer (hUpper T).ne' hT (S T).re F X V τ e hCap'
  obtain ⟨hRight,hRightEq⟩ := gaussianPoleStripKernel_native_path_transfer γM M
    (fun q hq => (C.right_cap q hq).symm) F X V (fun p => τ p.1) e hAffine
  obtain ⟨hI,hEq⟩ := integrableOn_prod_Icc_two_pieces_norm_integral C.order hT.le K hLeft hRight
  refine ⟨hI,?_⟩
  have hSum := congrArg₂ (·+·) hLeftEq (hRightEq.trans hAffineEq)
  have hResult := hEq.trans hSum
  simpa only [L, c1DysonContourArc, uIcc_of_ge (hUpper T).le] using hResult

theorem gaussianPoleStripKernel_left_capped_far_transfer
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T a b : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T)
    (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hUpper : ∀ q,0 < (S q).im)
    (F : ℂ → ℂ) (X V τ : ℝ → ℂ) (e : Bool)
    (hRadial : IntegrableOn (gaussianPoleStripKernel F X V S (deriv S) (fun p => τ p.1) e)
      (Icc a b ×ˢ Icc (-T) (-r)) (volume.prod volume))
    (hCap : IntegrableOn (gaussianPoleStripKernel F X V (verticalLinePoint (S (-T)).re) (fun _ => I) (fun p => τ p.1) e)
      (Icc a b ×ˢ Icc (0:ℝ) (S (-T)).im) (volume.prod volume)) :
    let K := gaussianPoleStripKernel F X V C.leftArc.path C.leftArc.velocity (fun p => τ p.1) e
    IntegrableOn K (Icc a b ×ˢ Icc (-T-1) (-r)) (volume.prod volume) ∧
      (∫ p in Icc a b ×ˢ Icc (-T-1) (-r),‖K p‖ ∂volume.prod volume)=
      (∫ p in Icc a b ×ˢ Icc (-T) (-r),‖gaussianPoleStripKernel F X V S (deriv S) (fun p => τ p.1) e p‖ ∂volume.prod volume)+
      (∫ p in Icc a b ×ˢ Icc (0:ℝ) (S (-T)).im,
        ‖gaussianPoleStripKernel F X V (verticalLinePoint (S (-T)).re) (fun _ => I) (fun p => τ p.1) e p‖ ∂volume.prod volume) := by
  intro K
  have hT : -T-1 < -T := by linarith
  have hOrder : -T ≤ -r := neg_le_neg C.order
  let L := affineVerticalDysonContourArc (S (-T)).re 0 (S (-T)).im (-T-1) (-T) hT
  let M := c1DysonContourArc S hDiff hVel (-T) (-r)
  let γL := C.leftArc.subarc le_rfl hT.le hOrder
  let γM := C.leftArc.subarc hT.le hOrder le_rfl
  have hCap' : IntegrableOn (gaussianPoleStripKernel F X V (verticalLinePoint (S (-T)).re) (fun _ => I) (fun p => τ p.1) e)
      (Icc a b ×ˢ uIcc 0 (S (-T)).im) (volume.prod volume) := by
    simpa only [uIcc_of_le (hUpper (-T)).le] using hCap
  obtain ⟨hAffine,hAffineEq⟩ := gaussianPoleStripKernel_affine_vertical_transfer (hUpper (-T)).ne hT (S (-T)).re F X V τ e hCap'
  obtain ⟨hLeft,hLeftEq⟩ := gaussianPoleStripKernel_native_path_transfer γL L
    (fun q hq => (C.left_cap q hq).symm) F X V (fun p => τ p.1) e hAffine
  obtain ⟨hRight,hRightEq⟩ := gaussianPoleStripKernel_native_path_transfer γM M
    (fun q hq => (C.left_radial q hq).symm) F X V (fun p => τ p.1) e hRadial
  obtain ⟨hI,hEq⟩ := integrableOn_prod_Icc_two_pieces_norm_integral hT.le hOrder K hLeft hRight
  refine ⟨hI,?_⟩
  have hSum := congrArg₂ (·+·) (hLeftEq.trans hAffineEq) hRightEq
  have hResult := hEq.trans hSum
  simpa only [M, c1DysonContourArc, uIcc_of_le (hUpper (-T)).le,add_comm] using hResult

end
end AggarwalHuang
