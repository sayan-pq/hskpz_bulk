import AggarwalHuang.ExponentialDoublePoleReflectionLimit
import AggarwalHuang.DysonGlobalRadialAscent

/-!
# The signed exponential opposite-arm residue has one finite corner

All three remote real corner terms vanish by the actual primitive's
proved derivative bounds. The entire infinite-arm integral is obtained
as the limit of finite native contours; no absolute convergence of the
individual reflected terms is asserted.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

theorem tendsto_opposite_arm_reflected_exponential_doublePole_integral
    (X Z : ℝ → ℂ) (hDiffX : Differentiable ℝ X) (hDiffZ : Differentiable ℝ Z)
    (hVX : Continuous (deriv X)) (hVZ : Continuous (deriv Z))
    (hUpperX : ∀ r, 0 < (X r).im) (hUpperZ : ∀ s, 0 < (Z s).im)
    (hRight : Tendsto (fun r => (X r).re) atTop atTop)
    (hLeft : Tendsto (fun s => (Z s).re) atBot atBot)
    (hRightHeight : Tendsto (fun r => (X r).im) atTop (𝓝 0))
    (hLeftHeight : Tendsto (fun s => (Z s).im) atBot (𝓝 0))
    (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) (G : VerticalGraph)
    (hRightCut : ∀ r, a ≤ r → (G.path (X r).im).re < (X r).re)
    (hLeftCut : ∀ s, s ≤ b → (Z s).re ≤ (G.path (Z s).im).re) :
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc X hDiffX hVX a R
      let η := c1DysonContourArc Z hDiffZ hVZ (-R) b
      (γ.integral (fun z => η.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))-
        γ.integral (fun z => η.conjugate.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))).re)
      atTop (𝓝 ((curveExponentialPrimitiveReflectionDifference δ (X a) (Z b)).re)) := by
  have hZLeft : Tendsto (fun R : ℝ => (Z (-R)).re) atTop atBot := hLeft.comp tendsto_neg_atTop_atBot
  have hZHeight : Tendsto (fun R : ℝ => (Z (-R)).im) atTop (𝓝 0) :=
    hLeftHeight.comp tendsto_neg_atTop_atBot
  have hImX : ∀ᶠ R : ℝ in atTop, |(X R).im| ≤ 1 :=
    (hRightHeight.abs.eventually (Iio_mem_nhds (by norm_num : |(0:ℝ)| < 1))).mono (fun _ h => h.le)
  have hImZ : ∀ᶠ R : ℝ in atTop, |(Z (-R)).im| ≤ 1 :=
    (hZHeight.abs.eventually (Iio_mem_nhds (by norm_num : |(0:ℝ)| < 1))).mono (fun _ h => h.le)
  have hRealBoth : Tendsto (fun R : ℝ => (X R).re-(Z (-R)).re) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [hRight.eventually_ge_atTop C,(tendsto_atBot.mp hZLeft) 0] with R hR hL
    linarith
  have hRealOuter : Tendsto (fun R : ℝ => (X R).re-(Z b).re) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [hRight.eventually_ge_atTop (C+(Z b).re)] with R hR
    linarith
  have hRealInner : Tendsto (fun R : ℝ => (X a).re-(Z (-R)).re) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [(tendsto_atBot.mp hZLeft) ((X a).re-C)] with R hR
    linarith
  have hCorner₁ := tendsto_re_curveExponentialPrimitiveReflectionDifference_zero_of_outer_height
    X (fun R : ℝ => Z (-R)) hδ (by norm_num : (0:ℝ) ≤ 2) hRightHeight
    (by filter_upwards [hImX,hImZ] with R hX hZ; linarith) hRealBoth
  have hCorner₂ := tendsto_re_curveExponentialPrimitiveReflectionDifference_zero_of_outer_height
    X (fun _ : ℝ => Z b) hδ (by positivity : 0 ≤ 1+|(Z b).im|) hRightHeight
    (by filter_upwards [hImX] with R hX; linarith) hRealOuter
  have hCorner₃Complex := tendsto_curveExponentialPrimitiveReflectionDifference_zero_of_inner_height
    (fun _ : ℝ => X a) (fun R : ℝ => Z (-R)) hδ (by positivity : 0 ≤ |(X a).im|+1) hZHeight
    (by filter_upwards [hImZ] with R hZ; linarith) hRealInner
  have hCorner₃ : Tendsto (fun R : ℝ =>
      (curveExponentialPrimitiveReflectionDifference δ (X a) (Z (-R))).re) atTop (𝓝 0) := by
    simpa only [Complex.zero_re] using Complex.continuous_re.continuousAt.tendsto.comp hCorner₃Complex
  have hCorners : Tendsto (fun R : ℝ =>
      (curveExponentialPrimitiveReflectionDifference δ (X R) (Z (-R))-
        curveExponentialPrimitiveReflectionDifference δ (X R) (Z b)-
        curveExponentialPrimitiveReflectionDifference δ (X a) (Z (-R))+
        curveExponentialPrimitiveReflectionDifference δ (X a) (Z b)).re)
      atTop (𝓝 (curveExponentialPrimitiveReflectionDifference δ (X a) (Z b)).re) := by
    simpa only [Complex.sub_re,Complex.add_re,sub_zero,add_zero,zero_add] using
      ((hCorner₁.sub hCorner₂).sub hCorner₃).add
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (curveExponentialPrimitiveReflectionDifference δ (X a) (Z b)).re) atTop _)
  apply hCorners.congr'
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (-b)] with R hRA hRB
  have hLeftOrder : -R ≤ b := by linarith
  exact congrArg Complex.re
    ((c1DysonContourArc X hDiffX hVX a R).reflected_exponential_doublePole_difference_of_graph_cuts
      hRA hLeftOrder (c1DysonContourArc Z hDiffZ hVZ (-R) b) hδ G
      (fun r _ => hUpperX r) (fun s _ => hUpperZ s)
      (fun r hr => hRightCut r hr.1) (fun s hs => hLeftCut s hs.2)).symm

end
end AggarwalHuang
