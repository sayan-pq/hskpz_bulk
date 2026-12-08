import AggarwalHuang.DysonMixedMorseCurveDerivative

/-! # A shifted Euclidean pole bounds the two actual local Morse rays -/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem exists_dyson_mixed_morse_pole_majorant {m : ℕ} (x : Fin (m+1) → ℝ)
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
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ) :
    ∃ α β : ℝ,∀ p ∈ Icc (-ρ) ρ,∀ q ∈ Icc (-ρ) ρ,
      Real.sqrt ((p-α)^2+(q-β)^2) ≤
        15*‖G₁.symm ((p:ℂ)*d)-G₂.symm ((q:ℂ)*(I*e))‖ := by
  classical
  let C := dysonSaddleMorseCoordinate x t u₁ v₁
  let F := dysonMixedMorseCurve x t u₁ v₁ G₂ d e
  have hDerivative (q : ℝ) (hq : |q| ≤ ρ) : ∃ V : ℂ,HasDerivAt F V q ∧ ‖V-I‖ ≤ (3/4:ℝ) :=
    dyson_mixed_morse_curve_derivative x ht hv₁ hv₂ hMass₁ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hd hNear he hρ hρ₁ hρ₂ hCenters hq
  let V (q : ℝ) := if hq : |q| ≤ ρ then (hDerivative q hq).choose else I
  have hData (q : ℝ) (hq : q ∈ Icc (-ρ) ρ) : HasDerivAt F (V q) q ∧ ‖V q-I‖ ≤ (3/4:ℝ) := by
    dsimp only [V]
    rw [dif_pos (abs_le.mpr hq)]
    exact (hDerivative q (abs_le.mpr hq)).choose_spec
  obtain ⟨α,β,hPole⟩ := exists_planar_pole_majorant_of_deriv_near_I
    (neg_le_self hρ.le) F V (fun q hq => (hData q hq).1) (fun q hq => (hData q hq).2)
  refine ⟨α,β,fun p hp q hq => ?_⟩
  let w := G₁.symm ((p:ℂ)*d)
  let z := G₂.symm ((q:ℂ)*(I*e))
  have hpAbs : |p| ≤ ρ := abs_le.mpr hp
  have hqAbs : |q| ≤ ρ := abs_le.mpr hq
  have hpTarget : (p:ℂ)*d ∈ G₁.target := hTarget₁ (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one]
    linarith only [hpAbs,hρ₁,hv₁])
  have hw : w ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
    rw [← hSrc₁]
    exact G₁.map_target hpTarget
  have hz := (dyson_mixed_morse_curve_point_data x ht hv₁ hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
    he hρ hρ₁ hρ₂ hCenters hqAbs).2.2
  have hCW : C w=(p:ℂ)*d := by
    dsimp only [C,w]
    rw [← hG₁]
    exact G₁.right_inv hpTarget
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
  have hCZ : C z=d*F q := by
    dsimp only [C,z,F,dysonMixedMorseCurve]
    field_simp
  have hNorm : ‖(p:ℂ)-F q‖=‖C w-C z‖ := by
    rw [hCW,hCZ,show (p:ℂ)*d-d*F q=d*((p:ℂ)-F q) by ring,norm_mul,hd,one_mul]
  have hMetric := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₁ hMass₁ hz hw).1
  change ‖C w-C z‖ ≤ (9/8:ℝ)*‖w-z‖ at hMetric
  have h := hPole p q hq
  rw [hNorm] at h
  change Real.sqrt ((p-α)^2+(q-β)^2) ≤ 15*‖w-z‖
  nlinarith only [h,hMetric,norm_nonneg (w-z)]

end
end AggarwalHuang
