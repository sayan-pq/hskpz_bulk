import AggarwalHuang.DysonSaddlePhaseLimit
import AggarwalHuang.DysonSteepContour

/-!
# Cubic domination of the rescaled inner contours
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem dysonHeightPhase_neg_height {n : ℕ} (x : Fin n → ℝ) (T E s h : ℝ) :
    dysonHeightPhase T E x s (-h) = dysonHeightPhase T E x s h := by
  simp [dysonHeightPhase,dysonDistanceSq]

theorem dysonInnerPhase_lower {m : ℕ} {x : Fin (m+1) → ℝ}
    {a b d t r : ℝ} (ht : 0 < t) (hd : 0 < d) (hx : ∀ i, x i ∈ Ioo a b)
    (hDist : ∀ i, d ≤ b-x i) (hMass : finiteDysonReciprocalMoment x b 2 = criticalCount m/t)
    (hr : 0 < r) (hSmall : 24*r ≤ d) (hAB : a < b-2*r)
    {v : ℝ → ℝ} (hv : Continuous v) (hvb : v b = 0)
    (hV : ∀ s ∈ Ioo a b, 0 < v s ∧ dysonHeightMass x s (v s) = (t/criticalCount m)⁻¹)
    {s : ℝ} (hs : s ∈ Icc a b) (u : ℝ) (sgn : ℝ) (hSign : sgn = 1 ∨ sgn = -1) :
    let N := criticalCount m
    let T := t/N
    let h := dysonSaddleStep m
    let ξ := (b-s)/h
    let E := b+T*finiteDysonReciprocalMoment x b 1
    let E' := E+t*h^2*u
    let H := dysonSteepHeight b r v s
    2*(finiteDysonReciprocalMoment x b 3/N)*(min (r/h) ξ)^3+u*ξ ≤
      (finiteDysonPhase T E' x ((s:ℂ)+I*((sgn*H:ℝ):ℂ))-finiteDysonPhase T E' x b).re := by
  intro N T h ξ E E' H
  have hT : 0 < T := div_pos ht (criticalCount_pos m)
  have hh : 0 < h := dysonSaddleStep_pos m
  have hN : 0 < N := criticalCount_pos m
  have hCube : h^3 = N⁻¹ := dysonSaddleStep_cube m
  have hMass' : finiteDysonReciprocalMoment x b 2 = T⁻¹ := by rwa [show T⁻¹ = N/t by dsimp [T]; rw [inv_div]]
  have hBound := dysonSteepHeight_phase_lower hT hd hx hDist hMass' hr hSmall hAB hv hvb hV hs
  change dysonHeightPhase T E x b 0+2*(min r (b-s))^3*finiteDysonReciprocalMoment x b 3 ≤
    dysonHeightPhase T E x s H at hBound
  have hC : min r (b-s) = h*min (r/h) ξ := by
    rw [mul_min_of_nonneg _ _ hh.le]
    dsimp only [ξ]
    rw [mul_comm h (r/h),div_mul_cancel₀ _ hh.ne',
      mul_comm h ((b-s)/h),div_mul_cancel₀ _ hh.ne']
  have hTerm : 2*(min r (b-s))^3*finiteDysonReciprocalMoment x b 3 =
      2*(finiteDysonReciprocalMoment x b 3/N)*(min (r/h) ξ)^3 := by
    rw [hC,mul_pow,hCube]
    ring
  rw [hTerm] at hBound
  let w : ℂ := ((s-b:ℝ):ℂ)+I*((sgn*H:ℝ):ℂ)
  have hw : (b:ℂ)+w = (s:ℂ)+I*((sgn*H:ℝ):ℂ) := by
    dsimp [w]
    push_cast
    ring
  have hWre : w.re = s-b := by simp [w,Complex.mul_re,Complex.add_re]
  have hDrift : ((((t*h^2*u:ℝ):ℂ)*w)/(T:ℂ)).re = -u*ξ := by
    rw [Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,hWre]
    dsimp only [T,ξ]
    have hInv : h^3*N=1 := by rw [hCube,inv_mul_cancel₀ hN.ne']
    field_simp [ht.ne',hN.ne',hh.ne']
    linear_combination (u*(s-b))*hInv
  have hRe : (finiteDysonPhase T E x ((b:ℂ)+w)).re = dysonHeightPhase T E x s H := by
    rw [hw,← dysonHeightPhase_eq_phase_re]
    rcases hSign with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul,dysonHeightPhase_neg_height]
  have hBase : (finiteDysonPhase T E x b).re = dysonHeightPhase T E x b 0 := by
    rw [dysonHeightPhase_eq_phase_re]
    simp
  rw [← hw]
  change _ ≤ (finiteDysonPhase T (E+t*h^2*u) x ((b:ℂ)+w)-
    finiteDysonPhase T (E+t*h^2*u) x b).re
  rw [finiteDysonPhase_sub_at_shifted_observation hT,Complex.sub_re,Complex.sub_re,
    hDrift,hRe,hBase]
  linarith only [hBound]

end

end AggarwalHuang
