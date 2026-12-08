import AggarwalHuang.DysonArcPiecewiseVelocityBound
import AggarwalHuang.DysonCappedFarRectangleBounds
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The actual radial arcs and vertical caps have essentially bounded native velocity -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonRealCappedFarArcPair.exists_ae_velocity_bounds
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T)
    (hS : Differentiable ℝ S) (hSD : Continuous (deriv S)) :
    (∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc (-T-1) (-r)),‖C.leftArc.velocity q‖ ≤ B) ∧
    (∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc r (T+1)),‖C.rightArc.velocity q‖ ≤ B) := by
  let gL := fun q : ℝ => verticalLinePoint (S (-T)).re
    (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)
  let gR := fun q : ℝ => verticalLinePoint (S T).re
    (affineIntervalParameter (S T).im 0 T (T+1) q)
  have hAffL : ContDiff ℝ 1 (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T)) := by
    unfold affineIntervalParameter
    fun_prop
  have hAffR : ContDiff ℝ 1 (affineIntervalParameter (S T).im 0 T (T+1)) := by
    unfold affineIntervalParameter
    fun_prop
  have hGL : ContDiff ℝ 1 gL :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hAffL).mul contDiff_const)
  have hGR : ContDiff ℝ 1 gR :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hAffR).mul contDiff_const)
  constructor
  · apply C.leftArc.exists_ae_velocity_bound_of_two_C1_pieces (c := -T) gL S
      hGL.differentiable_one hS hGL.continuous_deriv_one hSD
    · exact fun q hq => (C.left_cap q hq).symm
    · exact fun q hq => (C.left_radial q hq).symm
  · apply C.rightArc.exists_ae_velocity_bound_of_two_C1_pieces (c := T) S gR
      hS hGR.differentiable_one hSD hGR.continuous_deriv_one
    · exact fun q hq => (C.right_radial q hq).symm
    · exact fun q hq => (C.right_cap q hq).symm

end
end AggarwalHuang
