import AggarwalHuang.DysonSingleGraphCutProjection
import AggarwalHuang.DysonMixedMorseProjection
import AggarwalHuang.SingleCutPoleIntegral
import AggarwalHuang.DysonMorseRayUpperAndAvoidance

/-! # A single actual graph cut gives the mixed native/Morse unsquared-pole integral -/

namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section

theorem dysonMorseRay_mem_nearby_saddle_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹) (G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {e : ℂ} (he : ‖e‖ ≤ (8/7:ℝ)) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hq : |q| ≤ ρ) :
    dysonMorseRay G₂ e q ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
  have hD := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ hq
  change ‖dysonMorseRay G₂ e q-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*ρ at hD
  have hTri := norm_sub_le_norm_sub_add_norm_sub (dysonMorseRay G₂ e q)
    (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
  apply Metric.mem_ball.mpr
  rw [dist_eq_norm]
  linarith only [hD,hTri,hCenters,hρ₁,hv₁]

theorem dyson_single_cut_mixed_morse_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P ρ A : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (G : VerticalGraph)
    (hG : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S₁ : ℝ → ℂ) (hUpper : ∀ r,0 < (S₁ r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hA : 0 ≤ A) {T : Set (ℝ×ℝ)} (hT : MeasurableSet T)
    (hSub : T ⊆ Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)
    (hCore : ∀ p ∈ T,‖dysonSaddleHessian x u₁ v₁‖*p.1^2/2 ≤ (P^2)⁻¹)
    (hJump : ∀ p ∈ T, ((G.path (S₁ p.1).im).re < (S₁ p.1).re) ≠
      ((G.path (dysonMorseRay G₂ e p.2).im).re < (dysonMorseRay G₂ e p.2).re))
    {F : ℝ×ℝ → ℂ}
    (hM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T))
    (hDom : ∀ p ∈ T,‖F p‖ ≤ A/‖S₁ p.1-dysonMorseRay G₂ e p.2‖) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 1250*A*ρ := by
  let X := dysonMixedMorseRealProjection x t u₁ v₁ G₂ d e
  have hX (q : ℝ) (hq : q ∈ Icc (-ρ) ρ) :
      DifferentiableAt ℝ X q ∧ (1/4:ℝ) ≤ deriv X q ∧ deriv X q ≤ 2 :=
    dysonMixedMorseRealProjection_deriv_bounds x ht hv₁ hv₂ hMass₁ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hd hNear he hρ₁ hρ₂ hCenters (abs_le.mpr hq)
  obtain ⟨β,hβ,hShift⟩ := exists_shift_le_four_abs_of_deriv_quarter hρ.le X
    (fun q hq => (hX q hq).1) (fun q hq => (hX q hq).2.1)
  let D := fun p : ℝ×ℝ => ‖S₁ p.1-dysonMorseRay G₂ e p.2‖
  have hGeom (p : ℝ×ℝ) (hp : p ∈ T) : Real.sqrt (p.1^2+(p.2-β)^2) ≤ 25*D p := by
    have hq := abs_le.mpr (hSub hp).2
    have hW := dysonMorseRay_mem_nearby_saddle_source x ht hv₁ hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      he hρ₁ hρ₂ hCenters hq
    have hUpperW := im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ hq
    obtain ⟨hParam,hProjection⟩ := dyson_single_graph_cut_radial_projection_bounds x ht hv₁ hMass₁ k hBand hP
      G hG S₁ hUpper hPhase (hCore p hp) hd hUpperW hW (hJump p hp)
    change |X p.2| ≤ 6*D p at hProjection
    exact single_cut_coordinates_sqrt_le_twentyfive (norm_nonneg _) hParam hProjection
      (hShift p.2 (hSub hp).2)
  obtain ⟨hI,hB⟩ := single_cut_pole_integrable_integral_norm_le hρ hA (by norm_num : (0:ℝ) ≤ 25)
    hT hSub D hM hGeom hDom
  exact ⟨hI,hB.trans_eq (by ring)⟩

end
end AggarwalHuang
