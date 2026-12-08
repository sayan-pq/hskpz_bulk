import AggarwalHuang.VerticalGraphGaussianDerivativeIntegrability
import AggarwalHuang.DysonVerticalCapLogNorm
import AggarwalHuang.VerticalGraphDoublePole

/-!
# A quantitative vertical-cap bound for the full graph count integrand
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1200000

theorem norm_dyson_native_vertical_cap_graph_count_le {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|) (γ : VerticalGraph) {B M h : ℝ}
    (hBound : ∀ y,|(γ.path y).re| ≤ B) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) (hSeparate : B < |U|) (hh : 0 < h) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖((VerticalGraph.vertical U).arc 0 h).integral (dysonGraphCountIntegrand x t E γ)‖ ≤
      Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)*
        ((∫ y : ℝ,‖γ.velocity y*deriv F (γ.path y)‖)/(|U|-B))*h := by
  intro F
  let G (y : ℝ) := γ.velocity y*deriv F (γ.path y)
  let C := ∫ y : ℝ,‖G y‖
  let δ := |U|-B
  have hδ : 0 < δ := sub_pos.mpr hSeparate
  have hG : Integrable G := integrable_verticalGraph_deriv_gaussianInverseHeat
    (dysonStartingPolynomial x) ht E γ hBound hVel hVelocity
  have hPoint (b : ℝ) (hb : b ∈ uIoc (0:ℝ) h) :
      ‖I*dysonGraphCountIntegrand x t E γ (verticalLinePoint U b)‖ ≤
        Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)*(C/δ) := by
    rw [uIoc_of_le hh.le] at hb
    have hSep (y : ℝ) : δ ≤ ‖γ.path y-verticalLinePoint U b‖ := by
      have hTri : |U| ≤ |U-(γ.path y).re|+|(γ.path y).re| := by
        simpa only [sub_add_cancel] using abs_add_le (U-(γ.path y).re) (γ.path y).re
      have hAbs : δ ≤ |U-(γ.path y).re| := by
        dsimp only [δ]
        linarith only [hTri,hBound y]
      apply hAbs.trans
      simpa only [Complex.sub_re,verticalLinePoint_re,abs_sub_comm] using
        Complex.abs_re_le_norm (γ.path y-verticalLinePoint U b)
    have hInnerBound := (integrable_and_norm_integral_curvePole_le hG γ.continuous_path hδ hSep).2
    have hInv := norm_inv_gaussian_dyson_vertical_cap_far_le x ht E U A hSource hFar hb.1.le hb.2 hh
    have hInnerEq : (fun y : ℝ => γ.velocity y*(deriv F (γ.path y)/(γ.path y-verticalLinePoint U b)))=
        (fun y : ℝ => G y/(γ.path y-verticalLinePoint U b)) := by
      funext y
      dsimp only [G]
      ring
    rw [norm_mul,Complex.norm_I,one_mul]
    change ‖(F (verticalLinePoint U b))⁻¹*(∫ y : ℝ,
      γ.velocity y*(deriv F (γ.path y)/(γ.path y-verticalLinePoint U b)))‖ ≤ _
    rw [hInnerEq,norm_mul]
    exact mul_le_mul hInv hInnerBound (norm_nonneg _) (Real.exp_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
  simpa only [DysonContourArc.integral,VerticalGraph.arc,VerticalGraph.vertical,
    sub_zero,abs_of_pos hh] using h

end

end AggarwalHuang
