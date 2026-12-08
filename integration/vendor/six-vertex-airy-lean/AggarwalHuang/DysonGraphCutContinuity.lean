import AggarwalHuang.DysonGraphCutLogDerivative
import AggarwalHuang.VerticalGraphEntire

/-!
# The cut residue integrand is continuous on the actual capped ascent
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 900000

theorem continuousAt_dysonGraphCutLogDerivative_radial_ascent {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (γ : VerticalGraph)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (r : ℝ) :
    ContinuousAt (dysonGraphCutLogDerivative x t (dysonGraphEdge t x u v) γ) (S r) := by
  apply continuousAt_dysonGraphCutLogDerivative_of_boundary_zero
  · apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    have h := congrArg Complex.im he
    exact (hUpper r).ne' (by simpa only [Complex.ofReal_im] using h)
  · intro hEq
    have hr := (dyson_radial_ascent_graph_re_collision_iff_zero x hv γ hGraphSaddle
      hGraphPhase S hZero hUpper hPhase r).mp hEq
    subst r
    rw [hZero]
    exact deriv_gaussianInverseHeat_dyson_saddle_zero x ht hv hMass

theorem continuousAt_dysonGraphCutLogDerivative_vertical_away {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (γ : VerticalGraph) (U y : ℝ)
    (hAway : ∀ i,U ≠ x i) (hSeparate : (γ.path y).re ≠ U) :
    ContinuousAt (dysonGraphCutLogDerivative x t E γ) (verticalLinePoint U y) := by
  apply continuousAt_dysonGraphCutLogDerivative_of_boundary_zero
  · apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    apply hAway i
    simpa only [verticalLinePoint_re,Complex.ofReal_re] using congrArg Complex.re he
  · intro hEq
    exact False.elim (hSeparate (by simpa only [verticalLinePoint_im,verticalLinePoint_re] using hEq))

theorem continuousOn_dysonGraphCutLogDerivative_capped_footprint {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A B L : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (γ : VerticalGraph)
    (hGraphBound : ∀ y,|(γ.path y).re| ≤ L) (hA : A < -L) (hB : L < B)
    (hSource : ∀ i,x i ∈ Ioo A B)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (a b pA pB : ℝ) :
    ContinuousOn (dysonGraphCutLogDerivative x t (dysonGraphEdge t x u v) γ)
      (verticalLinePoint A '' Icc 0 pA ∪ S '' Icc a b ∪ verticalLinePoint B '' Icc 0 pB) := by
  intro z hz
  rcases hz with (⟨y,hy,rfl⟩|⟨r,hr,rfl⟩)|⟨y,hy,rfl⟩
  · apply ContinuousAt.continuousWithinAt
    apply continuousAt_dysonGraphCutLogDerivative_vertical_away x t _ γ A y
      (fun i => (hSource i).1.ne)
    have hLower := (abs_le.mp (hGraphBound y)).1
    exact ne_of_gt (lt_of_lt_of_le hA hLower)
  · exact (continuousAt_dysonGraphCutLogDerivative_radial_ascent x ht hv hMass γ hGraphSaddle
      hGraphPhase S hZero hUpper hPhase r).continuousWithinAt
  · apply ContinuousAt.continuousWithinAt
    apply continuousAt_dysonGraphCutLogDerivative_vertical_away x t _ γ B y
      (fun i => (hSource i).2.ne')
    have hUpper := (abs_le.mp (hGraphBound y)).2
    exact ne_of_lt (lt_of_le_of_lt hUpper hB)

end

end AggarwalHuang
