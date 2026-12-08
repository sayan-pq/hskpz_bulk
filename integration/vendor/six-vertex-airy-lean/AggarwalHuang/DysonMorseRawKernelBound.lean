import AggarwalHuang.DysonMorseCountSections

/-!
# Boundedness of the actual unweighted count kernel at the shared saddle

The inverse-coordinate velocities are bounded below as well as above. Thus
the Gaussian bound for the weighted local kernel gives a bounded actual
`F′/F` quotient, including the shared saddle where Lean assigns the quotient
its zero value.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem norm_le_four_mul_norm_weighted {a b K : ℂ}
    (ha : (1/2:ℝ) ≤ ‖a‖) (hb : (1/2:ℝ) ≤ ‖b‖) :
    ‖K‖ ≤ 4*‖a*b*K‖ := by
  have hProd : (1/4:ℝ) ≤ ‖a‖*‖b‖ := by
    nlinarith only [ha,hb,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have h := mul_le_mul_of_nonneg_right hProd (norm_nonneg K)
  rw [norm_mul,norm_mul]
  nlinarith only [h]

theorem dysonMorse_inverse_ray_velocity_norm_lower {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) {q : ℝ} (hq : q ∈ Icc (-v/1600) (v/1600)) :
    (1/2:ℝ) ≤ ‖d*(deriv (dysonSaddleMorseCoordinate x t u v) (G.symm ((q:ℂ)*d)))⁻¹‖ := by
  let C := dysonSaddleMorseCoordinate x t u v
  let W := G.symm ((q:ℂ)*d)
  have hTar : (q:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one]
    exact abs_le.mpr ⟨by simpa only [neg_div] using hq.1,hq.2⟩)
  have hW : W ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) := by
    rw [←hSrc]
    exact G.map_target hTar
  have hError := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hW
  have hUpper : ‖deriv C W‖ ≤ 2 := by
    have h := norm_add_le (deriv C W-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h
    change ‖deriv C W-1‖ ≤ (1/8:ℝ) at hError
    linarith only [h,hError]
  have hLower : 0 < ‖deriv C W‖ := by
    have h := norm_add_le (deriv C W) (1-deriv C W)
    rw [add_sub_cancel,norm_one,norm_sub_rev] at h
    change ‖deriv C W-1‖ ≤ (1/8:ℝ) at hError
    linarith only [h,hError]
  rw [norm_mul,hd,one_mul,norm_inv,inv_eq_one_div]
  apply (le_div_iff₀ hLower).mpr
  linarith only [hUpper]

theorem norm_dysonMorse_actual_raw_count_kernel_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {p : ℝ × ℝ} (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
    let W := G.symm ((p.1:ℂ)*b)
    let Z := G.symm ((p.2:ℂ)*c)
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ‖(F Z)⁻¹*deriv F W/(W-Z)‖ ≤ 16*‖dysonSaddleHessian x u v‖ := by
  intro W Z F
  have h := norm_le_four_mul_norm_weighted
    (dysonMorse_inverse_ray_velocity_norm_lower x ht hv hMass G hSrc hTarget b hb hp.1)
    (dysonMorse_inverse_ray_velocity_norm_lower x ht hv hMass G hSrc hTarget c hc hp.2)
    (K := (F Z)⁻¹*deriv F W/(W-Z))
  rw [←dysonMorseLocalCountIntegrand_eq_actual x ht hv G hSrc hTarget b c hb hc hp] at h
  have hBound := norm_dysonMorseLocalCountIntegrand_le_four_norm_hessian x ht hv hMass G hG hSrc hTarget
    b c hb hc hOrth hDes hAsc hp
  linarith only [h,hBound]

theorem norm_dysonMorse_actual_cross_raw_count_kernel_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {p : ℝ × ℝ} (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
    let W := G.symm ((p.1:ℂ)*b)
    let Z := G.symm ((p.2:ℂ)*c)
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ‖(F (conj Z))⁻¹*deriv F W/(W-conj Z)‖ ≤ 16*‖dysonSaddleHessian x u v‖ := by
  intro W Z F
  have hZ : (1/2:ℝ) ≤ ‖conj (c*(deriv (dysonSaddleMorseCoordinate x t u v) Z)⁻¹)‖ := by
    simpa only [norm_conj] using
      dysonMorse_inverse_ray_velocity_norm_lower x ht hv hMass G hSrc hTarget c hc hp.2
  have h := norm_le_four_mul_norm_weighted
    (dysonMorse_inverse_ray_velocity_norm_lower x ht hv hMass G hSrc hTarget b hb hp.1) hZ
    (K := (F (conj Z))⁻¹*deriv F W/(W-conj Z))
  rw [←dysonMorseCrossLocalCountIntegrand_eq_actual x ht hv G hSrc hTarget b c hb hc hp] at h
  have hBound := norm_dysonMorseCrossLocalCountIntegrand_le_four_norm_hessian x ht hv hMass G hG hSrc hTarget
    b c hb hc hDes hAsc hp
  linarith only [h,hBound]

end
end AggarwalHuang
