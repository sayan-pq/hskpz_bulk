import AggarwalHuang.DysonCountSourcePoleDecomposition
import AggarwalHuang.DysonLeftGraphCountDividedDifferencePathIndependence

/-! # Actual count divided differences retain the analytic and source-pole terms separately -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem dslope_eq_add_of_eventuallyEq {f g h : ℂ → ℂ} {z w : ℂ}
    (hz : f =ᶠ[𝓝 z] fun v => g v+h v) (hw : f =ᶠ[𝓝 w] fun v => g v+h v)
    (hg : DifferentiableAt ℂ g z) (hh : DifferentiableAt ℂ h z) :
    dslope f z w=dslope g z w+dslope h z w := by
  by_cases he : z=w
  · subst w
    rw [dslope_same,dslope_same,dslope_same,hz.deriv_eq]
    exact deriv_add hg hh
  · rw [dslope_of_ne _ (Ne.symm he),dslope_of_ne _ (Ne.symm he),dslope_of_ne _ (Ne.symm he),
      slope_def_field,slope_def_field,slope_def_field,hz.eq_of_nhds,hw.eq_of_nhds]
    ring

theorem dysonVerticalCountKernel_eventuallyEq_sourceNewton {n : ℕ} (x : Fin n → ℝ)
    (t E c : ℝ) {z : ℂ} (hNonreal : z.im ≠ 0) :
    (fun w => I*dysonVerticalCountKernel x t E c w) =ᶠ[𝓝 z]
      (fun w => finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) w+
        finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) w) := by
  have hNear : ∀ᶠ w in 𝓝 z,w.im ≠ 0 :=
    (isOpen_ne.preimage Complex.continuous_im).mem_nhds hNonreal
  filter_upwards [hNear] with w hw
  rw [dysonVerticalCountKernel_eq_holomorphicNumerator_div_sourcePolynomial,
    ←finiteNodeDenominator_dysonCountSourceNodes]
  apply finiteNode_newton_pole_decomposition
  intro a ha he
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
  have h := congrArg Complex.im (he.trans hi.symm)
  exact hw (by simpa only [Complex.ofReal_im] using h)

theorem dyson_left_graphCount_dslope_eq_sourceNewton_add_poles {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hSource : ∀ i,x i < c)
    {z w : ℂ} (hzLeft : z.re < (G.path z.im).re) (hwLeft : w.re < (G.path w.im).re)
    (hzC : z.re < c) (hwC : w.re < c) (hzNonreal : z.im ≠ 0) (hwNonreal : w.im ≠ 0) :
    dslope (dysonGraphCountIntegrand x t E G) z w=
      dslope (finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c)) z w+
      dslope (finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c)) z w := by
  have hzEq := (dyson_left_graph_count_eventuallyEq_verticalKernel x ht E c G hBound hVel hVelocity hzLeft hzC).trans
    (dysonVerticalCountKernel_eventuallyEq_sourceNewton x t E c hzNonreal)
  have hwEq := (dyson_left_graph_count_eventuallyEq_verticalKernel x ht E c G hBound hVel hVelocity hwLeft hwC).trans
    (dysonVerticalCountKernel_eventuallyEq_sourceNewton x t E c hwNonreal)
  have hR := (differentiableOn_dysonCountSourceNewtonRemainder x ht E c hSource) z hzC
  have hRA := hR.differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hzC)
  have hPP := differentiableAt_finiteNodeNewtonPolePart (dysonCountSourceNodes x)
    (dysonCountHolomorphicNumerator x t E c) (z:=z) (by
      intro a ha he
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
      have h := congrArg Complex.im (he.trans hi.symm)
      exact hzNonreal (by simpa only [Complex.ofReal_im] using h))
  exact dslope_eq_add_of_eventuallyEq hzEq hwEq hRA hPP

end
end AggarwalHuang
