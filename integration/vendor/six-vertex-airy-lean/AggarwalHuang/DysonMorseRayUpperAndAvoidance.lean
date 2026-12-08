import AggarwalHuang.DysonMorseCoreLogIntegral

/-! # The actual local rays are upper and avoid their four poles almost everywhere -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem im_dysonMorseRay_pos {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v ρ p : ℝ} (hv : 0 < v)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ) :
    0 < (dysonMorseRay G d p).im := by
  have hw := (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ hp).2.1
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have hIm := Complex.abs_im_le_norm (dysonMorseRay G d p-((u:ℂ)+(v:ℂ)*I))
  simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] at hIm
  linarith only [(abs_le.mp hIm).1,hw,hv]

section
variable {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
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
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)

include ht hv₁ hv₂ hMass₁ hMass₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
  hd hNear he hρ hρ₁ hρ₂ hCenters

set_option maxHeartbeats 1000000 in
theorem ae_dysonMorse_fourPole_ne :
    ∀ᵐ p : FourPoleBoxPoint ∂fourPoleRealVolume.restrict (fourPoleRealBox ρ),
      dysonMorseRay G₁ d p.1.1 ≠ dysonMorseRay G₂ (I*e) p.1.2 ∧
      dysonMorseRay G₁ d p.1.1 ≠ dysonMorseRay G₁ (I*d) p.2.2 ∧
      dysonMorseRay G₂ e p.2.1 ≠ dysonMorseRay G₂ (I*e) p.1.2 ∧
      dysonMorseRay G₂ e p.2.1 ≠ dysonMorseRay G₁ (I*d) p.2.2 := by
  obtain ⟨a,b,c,f,h11,h12,h21,h22⟩ := exists_dysonMorse_fourPole_planar_majorants x ht hv₁ hv₂
    hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  filter_upwards [ae_restrict_mem (measurableSet_fourPoleRealBox ρ),
    ae_restrict_of_ae (ae_fourPole_first_coordinates_ne a 0 0 c)] with p hp hNe
  have hN (w z : ℂ) (P Q A B : ℝ) (hPA : P ≠ A)
      (hBound : Real.sqrt ((P-A)^2+(Q-B)^2) ≤ 15*‖w-z‖) : w ≠ z := by
    intro hEq
    rw [hEq,sub_self,norm_zero,mul_zero] at hBound
    have hPos : 0 < Real.sqrt ((P-A)^2+(Q-B)^2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hPA)) (sq_nonneg _))
    linarith only [hBound,hPos]
  refine ⟨?_,?_,?_,?_⟩
  · exact hN _ _ p.1.1 p.1.2 a b hNe.1 (h11 _ hp.1.1 _ hp.1.2)
  · exact hN _ _ p.1.1 p.2.2 0 0 hNe.2.1 (by simpa only [sub_zero] using h12 _ hp.1.1 _ hp.2.2)
  · exact hN _ _ p.2.1 p.1.2 0 0 hNe.2.2.1 (by simpa only [sub_zero] using h21 _ hp.2.1 _ hp.1.2)
  · exact hN _ _ p.2.1 p.2.2 c f hNe.2.2.2 (h22 _ hp.2.1 _ hp.2.2)

end
end
end AggarwalHuang
