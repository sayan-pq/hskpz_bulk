import AggarwalHuang.DysonMixedMorseCrossing
import AggarwalHuang.DysonArcGraphAvoidance

/-! # Pulling local mixed crossings back to native parameters -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem subsingleton_dyson_mixed_morse_crossing_parameters {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc : G.source = Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget : Metric.closedBall 0 (v₂/1600) ⊆ G.target)
    {d e : ℂ} (hd : ‖d‖ = 1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    {S : Set ℝ} (Q : ℝ → ℝ) (Z : ℝ → ℂ) (hQ : InjOn Q S)
    (hRange : MapsTo Q S (Icc (-ρ) ρ))
    (hZ : ∀ r ∈ S, Z r = G.symm ((Q r:ℂ)*(I*e))) :
    Set.Subsingleton {r : ℝ | r ∈ S ∧ ∃ p : ℝ,
      dysonSaddleMorseCoordinate x t u₁ v₁ (Z r) = (p:ℂ)*d} := by
  have hCross := subsingleton_dyson_mixed_morse_crossings x ht hv₁ hv₂ hMass₁ hMass₂
    G hG hSrc hTarget hd hNear he hρ hρ₁ hρ₂ hCenters
  intro r hr s hs
  apply hQ hr.1 hs.1
  apply hCross
  · refine ⟨hRange hr.1,?_⟩
    obtain ⟨p,hp⟩ := hr.2
    exact ⟨p,by rw [←hZ r hr.1]; exact hp⟩
  · refine ⟨hRange hs.1,?_⟩
    obtain ⟨p,hp⟩ := hs.2
    exact ⟨p,by rw [←hZ s hs.1]; exact hp⟩

theorem countable_dyson_mixed_morse_crossing_parameters {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc : G.source = Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget : Metric.closedBall 0 (v₂/1600) ⊆ G.target)
    {d e : ℂ} (hd : ‖d‖ = 1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    {S : Set ℝ} (Q : ℝ → ℝ) (Z : ℝ → ℂ) (hQ : InjOn Q S)
    (hRange : MapsTo Q S (Icc (-ρ) ρ))
    (hZ : ∀ r ∈ S, Z r = G.symm ((Q r:ℂ)*(I*e))) :
    Set.Countable {r : ℝ | r ∈ S ∧ ∃ p : ℝ,
      dysonSaddleMorseCoordinate x t u₁ v₁ (Z r) = (p:ℂ)*d} :=
  (subsingleton_dyson_mixed_morse_crossing_parameters x ht hv₁ hv₂ hMass₁ hMass₂
    G hG hSrc hTarget hd hNear he hρ hρ₁ hρ₂ hCenters Q Z hQ hRange hZ).countable

end
end AggarwalHuang
