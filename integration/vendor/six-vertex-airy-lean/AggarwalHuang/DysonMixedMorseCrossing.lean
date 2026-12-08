import AggarwalHuang.DysonMixedMorseCurveDerivative
import AggarwalHuang.NearVerticalCurveCrossing

/-! # Actual local mixed Morse curves have at most one crossing -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem subsingleton_dyson_mixed_morse_crossings {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget : Metric.closedBall 0 (v₂/1600) ⊆ G.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ) :
    Set.Subsingleton {q : ℝ | q ∈ Icc (-ρ) ρ ∧ ∃ p : ℝ,
      dysonSaddleMorseCoordinate x t u₁ v₁ (G.symm ((q:ℂ)*(I*e)))=(p:ℂ)*d} := by
  let F := dysonMixedMorseCurve x t u₁ v₁ G d e
  have hD (q : ℝ) (hq : q ∈ Icc (-ρ) ρ) :
      ∃ V : ℂ,HasDerivAt F V q ∧ ‖V-I‖ ≤ (3/4:ℝ) :=
    dyson_mixed_morse_curve_derivative x ht hv₁ hv₂ hMass₁ hMass₂ G hG hSrc hTarget
      hd hNear he hρ hρ₁ hρ₂ hCenters (abs_le.mpr hq)
  have hSubset : {q : ℝ | q ∈ Icc (-ρ) ρ ∧ ∃ p : ℝ,
      dysonSaddleMorseCoordinate x t u₁ v₁ (G.symm ((q:ℂ)*(I*e)))=(p:ℂ)*d} ⊆
      {q | q ∈ Icc (-ρ) ρ ∧ (F q).im=0} := by
    intro q hq
    obtain ⟨p,hp⟩ := hq.2
    refine ⟨hq.1,?_⟩
    have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
    have hF : F q=(p:ℂ) := by
      dsimp only [F,dysonMixedMorseCurve]
      rw [hp,mul_div_cancel_right₀ _ hd0]
    rw [hF]
    simp
  intro q hq r hr
  exact subsingleton_real_axis_crossings_of_deriv_near_I F hD (hSubset hq) (hSubset hr)

theorem countable_dyson_mixed_morse_crossings {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget : Metric.closedBall 0 (v₂/1600) ⊆ G.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ) :
    Set.Countable {q : ℝ | q ∈ Icc (-ρ) ρ ∧ ∃ p : ℝ,
      dysonSaddleMorseCoordinate x t u₁ v₁ (G.symm ((q:ℂ)*(I*e)))=(p:ℂ)*d} :=
  (subsingleton_dyson_mixed_morse_crossings x ht hv₁ hv₂ hMass₁ hMass₂ G hG hSrc hTarget
    hd hNear he hρ hρ₁ hρ₂ hCenters).countable

end
end AggarwalHuang
