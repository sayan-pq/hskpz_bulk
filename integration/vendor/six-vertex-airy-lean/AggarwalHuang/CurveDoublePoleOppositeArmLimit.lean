import AggarwalHuang.CurveLogDistanceRatioLimit
import AggarwalHuang.DysonGlobalRadialAscent

/-!
# Signed reflected double-pole limits on opposite real ends

The three remote logarithmic corners vanish. The resulting improper
signed real integral is the log-distance ratio of the two finite arm
endpoints. Absolute integrability on the infinite rectangle is not an
input or a conclusion.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

theorem curveLogDistanceRatio_comm (w z : ℂ) :
    curveLogDistanceRatio w z = curveLogDistanceRatio z w := by
  have hDen : ‖w-conj z‖ = ‖z-conj w‖ := by
    calc
      _ = ‖conj (w-conj z)‖ := (Complex.norm_conj _).symm
      _ = _ := by simp only [map_sub,Complex.conj_conj]; rw [norm_sub_rev]
  dsimp only [curveLogDistanceRatio]
  rw [hDen,norm_sub_rev w z]

theorem tendsto_opposite_arm_reflected_doublePole_integral
    (X Z : ℝ → ℂ) (hDiffX : Differentiable ℝ X) (hDiffZ : Differentiable ℝ Z)
    (hVX : Continuous (deriv X)) (hVZ : Continuous (deriv Z))
    (hUpperX : ∀ r, 0 < (X r).im) (hUpperZ : ∀ s, 0 < (Z s).im)
    (hLeft : Tendsto (fun r => (X r).re) atBot atBot)
    (hRight : Tendsto (fun s => (Z s).re) atTop atTop)
    (hLeftHeight : Tendsto (fun r => (X r).im) atBot (𝓝 0))
    (hRightHeight : Tendsto (fun s => (Z s).im) atTop (𝓝 0))
    (a b : ℝ) (hNo : ∀ r, r ≤ a → ∀ s, b ≤ s → X r ≠ Z s) :
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc X hDiffX hVX (-R) a
      let δ := c1DysonContourArc Z hDiffZ hVZ b R
      (γ.integral (fun z => δ.integral (fun w => (z-w)⁻¹^2))-
        γ.integral (fun z => δ.conjugate.integral (fun w => (z-w)⁻¹^2))).re)
      atTop (𝓝 (-curveLogDistanceRatio (X a) (Z b))) := by
  have hXL : Tendsto (fun R : ℝ => (X (-R)).re) atTop atBot :=
    hLeft.comp tendsto_neg_atTop_atBot
  have hXHeight : Tendsto (fun R : ℝ => (X (-R)).im) atTop (𝓝 0) :=
    hLeftHeight.comp tendsto_neg_atTop_atBot
  have hNormRight : Tendsto (fun R : ℝ => ‖X a-Z R‖) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [hRight.eventually_ge_atTop (C+(X a).re)] with R hR
    have h := (neg_le_abs (X a-Z R).re).trans (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re] at h
    linarith only [h,hR]
  have hNormLeft : Tendsto (fun R : ℝ => ‖Z b-X (-R)‖) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [(tendsto_atBot.mp hXL) ((Z b).re-C)] with R hR
    have h := Complex.re_le_norm (Z b-X (-R))
    simp only [Complex.sub_re] at h
    linarith only [h,hR]
  have hNormBoth : Tendsto (fun R : ℝ => ‖X (-R)-Z R‖) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [hRight.eventually_ge_atTop C,(tendsto_atBot.mp hXL) 0] with R hR hL
    have h := (neg_le_abs (X (-R)-Z R).re).trans (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re] at h
    linarith only [h,hR,hL]
  have hCorner₁ := tendsto_curveLogDistanceRatio_zero_of_height_zero_of_norm_atTop
    (fun _ : ℝ => X a) Z hRightHeight hNormRight
  have hCorner₂ := tendsto_curveLogDistanceRatio_zero_of_height_zero_of_norm_atTop
    (fun R : ℝ => X (-R)) Z hRightHeight hNormBoth
  have hCorner₄ : Tendsto (fun R : ℝ => curveLogDistanceRatio (X (-R)) (Z b)) atTop (𝓝 0) := by
    have h := tendsto_curveLogDistanceRatio_zero_of_height_zero_of_norm_atTop
      (fun _ : ℝ => Z b) (fun R : ℝ => X (-R)) hXHeight hNormLeft
    simpa only [curveLogDistanceRatio_comm (Z b)] using h
  have hCorners : Tendsto (fun R : ℝ =>
      curveLogDistanceRatio (X a) (Z R)-curveLogDistanceRatio (X (-R)) (Z R)-
        curveLogDistanceRatio (X a) (Z b)+curveLogDistanceRatio (X (-R)) (Z b))
      atTop (𝓝 (-curveLogDistanceRatio (X a) (Z b))) := by
    simpa only [sub_zero,zero_sub,add_zero] using
      ((hCorner₁.sub hCorner₂).sub tendsto_const_nhds).add hCorner₄
  apply hCorners.congr'
  filter_upwards [eventually_ge_atTop (-a),eventually_ge_atTop b] with R hRA hRB
  have hOrder : -R ≤ a := by linarith only [hRA]
  let γ := c1DysonContourArc X hDiffX hVX (-R) a
  let δ := c1DysonContourArc Z hDiffZ hVZ b R
  have hAvoid (r : ℝ) (hr : r ∈ Icc (-R) a) (s : ℝ) (hs : s ∈ Icc b R) : γ.path r ≠ δ.path s :=
    hNo r hr.2 s hs.1
  have hAvoidStar (r : ℝ) (hr : r ∈ Icc (-R) a) (s : ℝ) (hs : s ∈ Icc b R) :
      γ.path r ≠ conj (δ.path s) := by
    intro he
    have h := congrArg Complex.im he
    change (X r).im = -(Z s).im at h
    linarith only [h,hUpperX r,hUpperZ s]
  exact (γ.re_reflected_doublePole_difference_eq_log_ratios hOrder hRB δ
    hVX.continuousOn hVZ.continuousOn (fun r _ => (hDiffX r).hasDerivAt)
    (fun s _ => (hDiffZ s).hasDerivAt) hAvoid hAvoidStar).symm

end
end AggarwalHuang
