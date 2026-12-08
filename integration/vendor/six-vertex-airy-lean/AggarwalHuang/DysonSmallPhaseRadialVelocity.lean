import AggarwalHuang.DysonRadialMorseVelocity
import AggarwalHuang.DysonRadialMorseCoordinateNorm

/-! # Source data bound the actual radial ascent velocity, including at zero -/

namespace AggarwalHuang
open Set Complex Filter
open scoped Topology
noncomputable section

theorem norm_deriv_dyson_small_radial_ascent_le_two {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    {r : ℝ} (hR : ‖dysonSaddleHessian x u v‖*r^2/2 ≤ (P^2)⁻¹) :
    ‖deriv S r‖ ≤ 2 := by
  have hNonzero (q : ℝ) (hq : ‖dysonSaddleHessian x u v‖*q^2/2 ≤ (P^2)⁻¹)
      (hqNe : q ≠ 0) : ‖deriv S q‖ ≤ 2 := by
    obtain ⟨hNorm,hSmall⟩ := norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv hMass k hBand
      hP S hUpper hPhase hq
    have hBall : S q ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm];linarith only [hSmall,hv])
    exact norm_deriv_dyson_radial_curve_le_two_in_morse_chart x ht hv hMass S (hDiff q) hqNe
      hBall hNorm hPhase
  by_cases hr : r=0
  · subst r
    have hP0 : 0 < P := by linarith only [hP]
    have hEps : 0 < (P^2)⁻¹ := by positivity
    have hNear : ∀ᶠ q : ℝ in 𝓝 0, ‖dysonSaddleHessian x u v‖*q^2/2 < (P^2)⁻¹ := by
      change ((fun q : ℝ => ‖dysonSaddleHessian x u v‖*q^2/2) ⁻¹' Iio ((P^2)⁻¹)) ∈ 𝓝 (0:ℝ)
      apply (show Continuous (fun q : ℝ => ‖dysonSaddleHessian x u v‖*q^2/2) by fun_prop).continuousAt.preimage_mem_nhds
      exact isOpen_Iio.mem_nhds (by simpa using hEps)
    have hBound : ∀ᶠ q : ℝ in 𝓝[>] 0, ‖deriv S q‖ ≤ 2 := by
      filter_upwards [hNear.filter_mono inf_le_left,self_mem_nhdsWithin] with q hq hPos
      exact hNonzero q hq.le (ne_of_gt hPos)
    have hT : Tendsto (fun q : ℝ => ‖deriv S q‖) (𝓝[>] (0:ℝ)) (𝓝 ‖deriv S 0‖) :=
      hDeriv.norm.continuousAt.tendsto.mono_left inf_le_left
    exact le_of_tendsto hT hBound
  · exact hNonzero r hR hr

end
end AggarwalHuang
