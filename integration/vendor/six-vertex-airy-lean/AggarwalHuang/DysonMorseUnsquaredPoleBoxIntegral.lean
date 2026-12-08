import AggarwalHuang.CurvedUnsquaredPoleBoxIntegral
import AggarwalHuang.DysonMorseFourPoleGeometry
import AggarwalHuang.DysonMorseRayRegularityBounds

/-!
# Actual unsquared local Morse poles

The genuine compatible-chart construction supplies the shifted planar
geometry. The resulting one-pole and shared-two-pole bounds apply to
the adjacent-two-local and three-local contour pieces.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem dysonMorse_local_unsquared_poles_integrable_integral_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-ρ) ρ)
    let W₁ := dysonMorseRay G₁ d
    let W₂ := dysonMorseRay G₂ e
    let Z₁ := dysonMorseRay G₂ (I*e)
    (Integrable (curvedPoleBoxKernel W₁ Z₁) (μ.prod μ) ∧
      (∫ p,curvedPoleBoxKernel W₁ Z₁ p ∂μ.prod μ) ≤ 750*ρ) ∧
    (Integrable (curvedSharedPoleBoxKernel Z₁ W₁ W₂) (μ.prod (μ.prod μ)) ∧
      (∫ p,curvedSharedPoleBoxKernel Z₁ W₁ W₂ p ∂μ.prod (μ.prod μ)) ≤ 135000*ρ) := by
  intro μ W₁ W₂ Z₁
  obtain ⟨a,b,c,f,h11,_,h21,_⟩ := exists_dysonMorse_fourPole_planar_majorants x ht hv₁ hv₂
    hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  have hdUpper : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIeUpper : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW₁ : ContinuousOn W₁ (Icc (-ρ) ρ) :=
    continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdUpper hρ₁
      id continuous_id (fun _ hp => abs_le.mpr hp)
  have hW₂ : ContinuousOn W₂ (Icc (-ρ) ρ) :=
    continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂
      id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₁ : ContinuousOn Z₁ (Icc (-ρ) ρ) :=
    continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeUpper hρ₂
      id continuous_id (fun _ hp => abs_le.mpr hp)
  refine ⟨integrable_curvedPoleBoxKernel_and_integral_le hρ W₁ Z₁ hW₁ hZ₁ a b h11,?_⟩
  apply integrable_curvedSharedPoleBoxKernel_and_integral_le hρ Z₁ W₁ W₂ hZ₁ hW₁ hW₂ b a 0 0
  · intro p hp q hq
    have h := h11 q hq p hp
    rw [norm_sub_rev] at h
    simpa only [add_comm] using h
  · intro p hp q hq
    have h := h21 q hq p hp
    rw [norm_sub_rev] at h
    simpa only [sub_zero,add_comm] using h

end
end AggarwalHuang
