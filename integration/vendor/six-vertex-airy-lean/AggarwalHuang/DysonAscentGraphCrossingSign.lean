import AggarwalHuang.DysonOrientedRadialAscent
import AggarwalHuang.ContinuousSingleZeroSign
import AggarwalHuang.VerticalGraphPole

/-!
# The exact side of the descent graph along the full ascent
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 900000

theorem dyson_radial_ascent_graph_re_collision_iff_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (hv : 0 < v) (γ : VerticalGraph)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (r : ℝ) :
    (γ.path (S r).im).re=(S r).re ↔ r=0 := by
  constructor
  · intro hEq
    by_contra hr
    have hSame : γ.path (S r).im=S r := Complex.ext hEq (γ.im_path _)
    have hGP := hGraphPhase (S r).im (hUpper r)
    rw [hSame] at hGP
    have hRP := congrArg Complex.re (hPhase r)
    simp only [Complex.add_re,Complex.ofReal_re] at hRP
    have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
      (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
    have hPositive := dysonRadialPhaseParameter_pos hH hr
    change 0 < ‖dysonSaddleHessian x u v‖*r^2/2 at hPositive
    linarith only [hGP,hRP,hPositive]
  · intro he
    subst r
    rw [hZero,stieltjesSpectralPoint_im,hGraphSaddle]

theorem dyson_radial_ascent_graph_rightCut_iff_pos {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v B : ℝ} (hv : 0 < v)
    (γ : VerticalGraph) (hBound : ∀ y,|(γ.path y).re| ≤ B)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hCont : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) (r : ℝ) :
    (γ.path (S r).im).re < (S r).re ↔ 0 < r := by
  let g (r : ℝ) := (S r).re-(γ.path (S r).im).re
  have hGCont : Continuous g :=
    (Complex.continuous_re.comp hCont).sub
      (Complex.continuous_re.comp (γ.continuous_path.comp (Complex.continuous_im.comp hCont)))
  have hGZero : g 0=0 := by
    dsimp only [g]
    rw [hZero,stieltjesSpectralPoint_im,hGraphSaddle,sub_self]
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hGNo (r : ℝ) (hr : r ≠ 0) : g r ≠ 0 := by
    intro hEq
    have hSame : γ.path (S r).im=S r := by
      apply Complex.ext
      · exact (sub_eq_zero.mp hEq).symm
      · exact γ.im_path _
    have hGP := hGraphPhase (S r).im (hUpper r)
    rw [hSame] at hGP
    have hRP := congrArg Complex.re (hPhase r)
    simp only [Complex.add_re,Complex.ofReal_re] at hRP
    have hPositive := dysonRadialPhaseParameter_pos hH hr
    change 0 < ‖dysonSaddleHessian x u v‖*r^2/2 at hPositive
    linarith only [hGP,hRP,hPositive]
  have hGRight : ∀ᶠ r in atTop,0 < g r := by
    filter_upwards [hRight.eventually_ge_atTop (B+1)] with r hr
    have hGBound := (abs_le.mp (hBound (S r).im)).2
    dsimp only [g]
    linarith only [hr,hGBound]
  have hGLeft : ∀ᶠ r in atBot,g r < 0 := by
    filter_upwards [(tendsto_atBot.mp hLeft) (-B-1)] with r hr
    have hGBound := (abs_le.mp (hBound (S r).im)).1
    dsimp only [g]
    linarith only [hr,hGBound]
  simpa only [g,sub_pos] using pos_iff_pos_of_continuous_single_zero hGCont hGZero hGNo hGRight hGLeft r

end

end AggarwalHuang
