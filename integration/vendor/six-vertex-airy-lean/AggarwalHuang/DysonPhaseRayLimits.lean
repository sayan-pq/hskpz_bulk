import AggarwalHuang.DysonBoundaryGlobalPhaseStrip
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Actual endpoint limits of affine real-phase rays

On a genuine upper-half-plane phase ray the entire inverse-heat
integrand has norm exactly the exponential of the real parameter.
Continuity of that entire function on compact balls then forces
ascending rays to escape to infinity. Descending rays send the actual
integrand to zero. No endpoint or limiting behavior is assumed.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- A continuous complex function is bounded on every closed ball.
Consequently an image norm tending to infinity forces the argument
norm to tend to infinity as well. -/
theorem tendsto_norm_atTop_of_continuous_image_norm_atTop
    {α : Type*} {l : Filter α} (F : ℂ → ℂ) (hF : Continuous F) (W : α → ℂ)
    (hImage : Tendsto (fun q => ‖F (W q)‖) l atTop) :
    Tendsto (fun q => ‖W q‖) l atTop := by
  apply tendsto_atTop.mpr
  intro R
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) R).image hF).isBounded.exists_norm_le
  filter_upwards [(tendsto_atTop.mp hImage) (C+1)] with q hq
  by_contra hW
  have hMem : W q ∈ Metric.closedBall (0:ℂ) R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_of_not_ge hW)
  have hBound := hC (F (W q)) (mem_image_of_mem F hMem)
  linarith

theorem norm_gaussianInverseHeatIntegrand_of_affineRealPhase {n : ℕ}
    (x : Fin n → ℝ) (t E r θ : ℝ) {w : ℂ} (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t E x w=(r:ℂ)+(θ:ℂ)*Complex.I) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w‖=Real.exp r := by
  rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E hw,hPhase]
  simp

theorem tendsto_norm_gaussianInverseHeatIntegrand_phaseRay_atTop {n : ℕ}
    (x : Fin n → ℝ) (t E θ : ℝ) {A : ℝ} (W : Ioi A → ℂ)
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=(q.val:ℂ)+(θ:ℂ)*Complex.I) :
    Tendsto (fun q => ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q)‖)
      atTop atTop := by
  have hExp : Tendsto (fun q : Ioi A => Real.exp (q:ℝ)) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr Real.tendsto_exp_atTop
  simpa only [norm_gaussianInverseHeatIntegrand_of_affineRealPhase x t E _ θ (hUpper _) (hPhase _)] using hExp

/-- Every actual ascending real-phase ray escapes complex infinity.
Even continuity of the chosen ray is unnecessary for this conclusion. -/
theorem tendsto_norm_phaseRay_atTop {n : ℕ}
    (x : Fin n → ℝ) (t E θ : ℝ) {A : ℝ} (W : Ioi A → ℂ)
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=(q.val:ℂ)+(θ:ℂ)*Complex.I) :
    Tendsto (fun q => ‖W q‖) atTop atTop :=
  tendsto_norm_atTop_of_continuous_image_norm_atTop
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E)
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous W
    (tendsto_norm_gaussianInverseHeatIntegrand_phaseRay_atTop x t E θ W hUpper hPhase)

/-- The actual inverse-heat integrand tends to zero along every
descending real-phase ray. -/
theorem tendsto_gaussianInverseHeatIntegrand_phaseRay_atBot {n : ℕ}
    (x : Fin n → ℝ) (t E θ : ℝ) {A : ℝ} (W : Iio A → ℂ)
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=(q.val:ℂ)+(θ:ℂ)*Complex.I) :
    Tendsto (fun q => gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q))
      atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hExp : Tendsto (fun q : Iio A => Real.exp (q:ℝ)) atBot (𝓝 0) :=
    tendsto_comp_val_Iio_atBot.mpr Real.tendsto_exp_atBot
  simpa only [norm_gaussianInverseHeatIntegrand_of_affineRealPhase x t E _ θ (hUpper _) (hPhase _)] using hExp

end
end AggarwalHuang
