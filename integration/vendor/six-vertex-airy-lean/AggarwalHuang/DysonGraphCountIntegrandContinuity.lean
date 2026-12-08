import AggarwalHuang.DysonGraphCountExtension

/-!
# Continuity of the actual graph count integrand away from the graph
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 800000

theorem continuousAt_dysonGraphCountIntegrand_of_separated {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (γ : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(γ.path y).re| ≤ B) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) {z : ℂ}
    (hF : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z ≠ 0)
    (hSeparate : (γ.path z.im).re ≠ z.re) :
    ContinuousAt (dysonGraphCountIntegrand x t E γ) z := by
  let c := z.re+1
  have hzc : z.re < c := by dsimp only [c];linarith
  have hCut : ContinuousAt (dysonGraphCutLogDerivative x t E γ) z :=
    continuousAt_dysonGraphCutLogDerivative_of_boundary_zero x t E γ z hF
      (fun he => False.elim (hSeparate he))
  have hExtension := continuousAt_dysonGraphCountExtension x ht E c γ hzc hF hCut
  let D (w : ℂ) := (γ.path w.im).re-w.re
  have hD : Continuous D :=
    (Complex.continuous_re.comp (γ.continuous_path.comp Complex.continuous_im)).sub Complex.continuous_re
  have hDz : D z ≠ 0 := sub_ne_zero.mpr hSeparate
  have hNearD : ∀ᶠ w in 𝓝 z,D w ≠ 0 := hD.continuousAt.eventually (isOpen_ne.mem_nhds hDz)
  have hNearRe : ∀ᶠ w : ℂ in 𝓝 z,w.re < c :=
    Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds hzc)
  apply hExtension.congr_of_eventuallyEq
  filter_upwards [hNearD,hNearRe] with w hw hRe
  exact dysonGraphCountIntegrand_eq_extension_of_separated x ht E c γ hBound hVel hVelocity
    (sub_ne_zero.mp hw) hRe

theorem continuousAt_dysonGraphCountIntegrand_upper_of_separated {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (γ : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(γ.path y).re| ≤ B) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) {z : ℂ} (hz : 0 < z.im)
    (hSeparate : (γ.path z.im).re ≠ z.re) :
    ContinuousAt (dysonGraphCountIntegrand x t E γ) z := by
  apply continuousAt_dysonGraphCountIntegrand_of_separated x ht E γ hBound hVel hVelocity _ hSeparate
  apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
  intro i he
  exact hz.ne' (by rw [he];simp only [Complex.ofReal_im])

end

end AggarwalHuang
