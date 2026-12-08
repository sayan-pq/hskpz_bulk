import AggarwalHuang.DysonMorseLeftTubeDescentPole
import AggarwalHuang.DysonMorseTubeFarGaussian
import AggarwalHuang.DysonCountConjugation

/-! # The normalized derivative-count phase integrand has a uniform exponential bound -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem dysonMorse_left_tube_descent_singlePole_bound {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v P r q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1000000 ≤ P) (hr : 0 < r)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹) (hSmall : 8*r ≤ v/400)
    {c z w : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (hw : 0 < w.im) (hq : 0 ≤ q)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    (r*‖F w/(F z*(w-z))‖ ≤ 48*Real.exp (-q)) ∧
      r*‖F w/(F (star z)*(w-star z))‖ ≤ 48*Real.exp (-q) := by
  intro F
  have hIm : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im := by
    rw [hPhase]
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
  have hRe : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re := by
    rw [hPhase]
    simpa only [Complex.sub_re,Complex.ofReal_re,sub_le_self_iff] using hq
  have hPole := dysonMorse_left_tube_global_descent_pole_lower_bound x ht hv hMass hr hSmall
    hc hDirection hz hLeft hNorm hIm hRe
  have hStarPole := dysonMorse_left_tube_reflected_descent_pole_lower_bound x ht hv hMass hr hSmall
    hc hDirection hz hLeft hNorm hw.le hIm hRe
  have hGauge := norm_dysonMorse_tube_descent_gaussian_ratio_le x ht hv hMass hP hr hScale hz hNorm hw hPhase
  have hStarF : ‖F (star z)‖=‖F z‖ := by
    rw [show F (star z)=star (F z) from gaussianInverseHeatIntegrand_dyson_conj x t
      (dysonGraphEdge t x u v) z,norm_star]
  have hStarDist : ‖w-star z‖=‖star w-z‖ := by
    rw [←norm_star (w-star z),star_sub,star_star]
  constructor
  · calc
      _ = (r/‖w-z‖)*‖F w/F z‖ := by rw [norm_div,norm_div,norm_mul];ring
      _ ≤ 16*(3*Real.exp (-q)) := mul_le_mul hPole.2.2 hGauge (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · calc
      _ = (r/‖star w-z‖)*‖F w/F z‖ := by rw [norm_div,norm_div,norm_mul,hStarF,hStarDist];ring
      _ ≤ 16*(3*Real.exp (-q)) := mul_le_mul hStarPole.2.2 hGauge (norm_nonneg _) (by norm_num)
      _ = _ := by ring

end
end AggarwalHuang
