import AggarwalHuang.DysonMorseRayBounds
import AggarwalHuang.DysonMixedMorsePoleMajorant
import AggarwalHuang.FourPoleBoxIntegralPermutation

/-! # Four actual Morse rays have uniform shifted planar pole bounds -/

namespace AggarwalHuang
open Complex Set
noncomputable section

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

theorem exists_dysonMorse_fourPole_planar_majorants :
    ∃ a₁₁ b₁₁ a₂₂ b₂₂ : ℝ,
      (∀ p ∈ Icc (-ρ) ρ,∀ q ∈ Icc (-ρ) ρ,
        Real.sqrt ((p-a₁₁)^2+(q-b₁₁)^2) ≤
          15*‖dysonMorseRay G₁ d p-dysonMorseRay G₂ (I*e) q‖) ∧
      (∀ p ∈ Icc (-ρ) ρ,∀ q ∈ Icc (-ρ) ρ,
        Real.sqrt (p^2+q^2) ≤
          15*‖dysonMorseRay G₁ d p-dysonMorseRay G₁ (I*d) q‖) ∧
      (∀ p ∈ Icc (-ρ) ρ,∀ q ∈ Icc (-ρ) ρ,
        Real.sqrt (p^2+q^2) ≤
          15*‖dysonMorseRay G₂ e p-dysonMorseRay G₂ (I*e) q‖) ∧
      (∀ p ∈ Icc (-ρ) ρ,∀ q ∈ Icc (-ρ) ρ,
        Real.sqrt ((p-a₂₂)^2+(q-b₂₂)^2) ≤
          15*‖dysonMorseRay G₂ e p-dysonMorseRay G₁ (I*d) q‖) := by
  obtain ⟨a,b,hMixed⟩ := exists_dyson_mixed_morse_pole_majorant x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  have hdRot : ‖-I*d‖=1 := by rw [norm_mul,norm_neg,norm_I,hd,mul_one]
  have hNearRot : ‖-I*e-(-I*d)‖ ≤ (1/7:ℝ) := by
    rw [←mul_sub,norm_mul,norm_neg,norm_I,one_mul]
    exact hNear
  have heRot : ‖-I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_neg,norm_I,one_mul] using he
  obtain ⟨c,f,hRot⟩ := exists_dyson_mixed_morse_pole_majorant x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hdRot hNearRot heRot hρ hρ₁ hρ₂ hCenters
  refine ⟨a,b,f,-c,hMixed,?_,?_,?_⟩
  · intro p hp q hq
    have h := dysonMorseRay_perpendicular_pole_majorant x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      (by rw [hd];norm_num) (by rw [hd];norm_num) hρ₁ (abs_le.mpr hp) (abs_le.mpr hq)
    nlinarith only [h,norm_nonneg (dysonMorseRay G₁ d p-dysonMorseRay G₁ (I*d) q)]
  · intro p hp q hq
    have h := dysonMorseRay_perpendicular_pole_majorant x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      (norm_direction_lower_of_near_unit hd hNear) he hρ₂ (abs_le.mpr hp) (abs_le.mpr hq)
    nlinarith only [h,norm_nonneg (dysonMorseRay G₂ e p-dysonMorseRay G₂ (I*e) q)]
  · intro p hp q hq
    have hNeg : -q ∈ Icc (-ρ) ρ := ⟨by linarith only [hq.2],by linarith only [hq.1]⟩
    have h := hRot (-q) hNeg p hp
    have h₁ : ((-q:ℝ):ℂ)*(-I*d)=(q:ℂ)*(I*d) := by push_cast;ring
    have h₂ : (p:ℂ)*(I*(-I*e))=(p:ℂ)*e := by ring_nf;simp
    rw [h₁,h₂,norm_sub_rev] at h
    have hSq : (-q-c)^2+(p-f)^2=(p-f)^2+(q-(-c))^2 := by ring
    simpa only [hSq,dysonMorseRay] using h

omit hCenters hρ in
theorem dysonMorse_fourPole_coordinates_le_scale (p : FourPoleBoxPoint)
    (hp₁ : |p.1.1| ≤ ρ) (hq₁ : |p.1.2| ≤ ρ)
    (hp₂ : |p.2.1| ≤ ρ) (hq₂ : |p.2.2| ≤ ρ) :
    let R := fourCyclePoleScale (dysonMorseRay G₁ d p.1.1) (dysonMorseRay G₂ e p.2.1)
      (dysonMorseRay G₂ (I*e) p.1.2) (dysonMorseRay G₁ (I*d) p.2.2)
    |p.1.1| ≤ 2*R ∧ |p.1.2| ≤ 2*R ∧ |p.2.1| ≤ 2*R ∧ |p.2.2| ≤ 2*R := by
  intro R
  obtain ⟨hP,hQ,-,-⟩ := dysonMorseRay_perpendicular_points_control x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
    (by rw [hd];norm_num) (by rw [hd];norm_num) hρ₁ hp₁ hq₂
  obtain ⟨hP',hQ',-,-⟩ := dysonMorseRay_perpendicular_points_control x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
    (norm_direction_lower_of_near_unit hd hNear) he hρ₂ hp₂ hq₁
  have hA : ‖dysonMorseRay G₁ d p.1.1-dysonMorseRay G₁ (I*d) p.2.2‖ ≤ R :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hB : ‖dysonMorseRay G₂ e p.2.1-dysonMorseRay G₂ (I*e) p.1.2‖ ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact ⟨hP.trans (by linarith only [hA]),hQ'.trans (by linarith only [hB]),
    hP'.trans (by linarith only [hB]),hQ.trans (by linarith only [hA])⟩

end
end
end AggarwalHuang
