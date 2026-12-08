import AggarwalHuang.DysonMorseRayUpperAndAvoidance

/-! # Actual velocity, regularity and height data for the nonunit local rays -/
namespace AggarwalHuang
open Complex Set
noncomputable section

section
variable {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v ρ : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : ρ ≤ v/6400)
include ht hv hMass hG hSrc hTarget hd hρ

theorem dysonMorseRay_deriv_eq {p : ℝ} (hp : |p| ≤ ρ) :
    deriv (dysonMorseRay G d) p=
      d*(deriv (dysonSaddleMorseCoordinate x t u v) (dysonMorseRay G d p))⁻¹ := by
  have hζ := (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ hp).1
  have hInv := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hζ).1
  have hDζ := (hasDerivAt_id p).ofReal_comp.mul_const d
  have hD : HasDerivAt (dysonMorseRay G d)
      (d*(deriv (dysonSaddleMorseCoordinate x t u v) (dysonMorseRay G d p))⁻¹) p := by
    unfold dysonMorseRay
    simpa only [Function.comp_def,id_eq,smul_eq_mul,Complex.ofReal_one,one_mul] using hInv.scomp p hDζ
  exact hD.deriv

theorem dysonMorseRay_real_deriv_eq_complex {p : ℝ} (hp : |p| ≤ ρ) :
    deriv (dysonMorseRay G d) p=deriv (fun ζ : ℂ => G.symm (ζ*d)) (p:ℂ) := by
  have hζ := (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ hp).1
  have hInv := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hζ).1
  have hD := hInv.comp (p:ℂ) ((hasDerivAt_id (p:ℂ)).mul_const d)
  have hD' : HasDerivAt (fun ζ : ℂ => G.symm (ζ*d))
      ((deriv (dysonSaddleMorseCoordinate x t u v) (G.symm ((p:ℂ)*d)))⁻¹*d) (p:ℂ) := by
    simpa only [Function.comp_def,id_eq,one_mul] using hD
  rw [dysonMorseRay_deriv_eq x ht hv hMass G hG hSrc hTarget hd hρ hp,hD'.deriv]
  simp only [dysonMorseRay]
  ring

theorem continuousOn_deriv_dysonMorseRay :
    ContinuousOn (deriv (dysonMorseRay G d)) (Icc (-ρ) ρ) := by
  let C := dysonSaddleMorseCoordinate x t u v
  let s := (u:ℂ)+(v:ℂ)*I
  let J := Icc (-ρ) ρ
  have hPath : ContinuousOn (dysonMorseRay G d) J :=
    continuousOn_dysonMorseRay_comp (S := J) x ht hv hMass G hG hSrc hTarget hd hρ
      id continuous_id (fun _ hp => abs_le.mpr hp)
  have hW (p : ℝ) (hp : p ∈ J) : dysonMorseRay G d p ∈ Metric.ball s (v/400) :=
    (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ (abs_le.mpr hp)).2.1
  have hW' (p : ℝ) (hp : p ∈ J) : dysonMorseRay G d p ∈ Metric.ball s (v/100) := by
    have h := hW p hp
    rw [Metric.mem_ball,dist_eq_norm] at h ⊢
    linarith only [h,hv]
  have hDeriv : ContinuousOn (deriv C) (Metric.ball s (v/100)) :=
    ((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.deriv Metric.isOpen_ball).continuousOn
  have hComp : ContinuousOn (fun p => deriv C (dysonMorseRay G d p)) J := hDeriv.comp hPath hW'
  have hNZ (p : ℝ) (hp : p ∈ J) : deriv C (dysonMorseRay G d p) ≠ 0 := by
    have h := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass (hW p hp)
    intro he
    rw [he,zero_sub,norm_neg,norm_one] at h
    norm_num at h
  have hV : ContinuousOn (fun p => d*(deriv C (dysonMorseRay G d p))⁻¹) J :=
    continuousOn_const.mul (hComp.inv₀ hNZ)
  apply hV.congr
  intro p hp
  exact dysonMorseRay_deriv_eq x ht hv hMass G hG hSrc hTarget hd hρ (abs_le.mpr hp)

omit ht hMass in
theorem sqrt_time_div_eight_le_im_dysonMorseRay {p : ℝ} (hp : |p| ≤ ρ)
    (hHeight : Real.sqrt t/4 ≤ v) : Real.sqrt t/8 ≤ (dysonMorseRay G d p).im := by
  have hw := (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ hp).2.1
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have hIm := Complex.abs_im_le_norm (dysonMorseRay G d p-((u:ℂ)+(v:ℂ)*I))
  simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] at hIm
  linarith only [(abs_le.mp hIm).1,hw,hHeight,hv]

end

theorem local_quadratic_phase_mem_Icc {κ r ε p : ℝ} (hκ : 0 ≤ κ)
    (hr : 0 ≤ r) (hScale : κ*r^2=ε) (hp : |p| ≤ 10*r) :
    κ*p^2 ∈ Icc 0 (100*ε) := by
  refine ⟨by positivity,?_⟩
  have hSq := (sq_le_sq₀ (abs_nonneg p) (by positivity : 0 ≤ 10*r)).mpr hp
  rw [sq_abs] at hSq
  have h := mul_le_mul_of_nonneg_left hSq hκ
  nlinarith only [h,hScale]

end
end AggarwalHuang
