import AggarwalHuang.SmallSupportDysonHeightGraph

/-!
# Gaussian decay of the exterior phase on the vertical contour
-/

namespace AggarwalHuang

open Set

noncomputable section

private theorem reciprocal_sq_sub_bound {p h : ℝ} (hp : 0 < p)
    (hh : 0 ≤ h) (hTop : p+h ≤ 2) :
    (1-h/2)*(p^2)⁻¹ ≥ ((p+h)^2)⁻¹ := by
  let q := p+h
  have hq : 0 < q := add_pos_of_pos_of_nonneg hp hh
  have hq₂ : q ≤ 2 := hTop
  have hDQ : p ≤ q := le_add_of_nonneg_right hh
  have hS : (p/q)^2 ≤ p/q := by
    have hR := (div_le_one hq).2 hDQ
    nlinarith only [mul_nonneg (div_nonneg hp.le hq.le) (sub_nonneg.mpr hR)]
  have hR : p/q ≤ 1-h/2 := by
    apply (div_le_iff₀ hq).2
    have hh' := mul_le_mul_of_nonneg_left hq₂ hh
    change p ≤ (1-h/2)*(p+h)
    change h*(p+h) ≤ h*2 at hh'
    nlinarith only [hh']
  have hP := hS.trans hR
  rw [div_pow,div_eq_mul_inv] at hP
  have hP' := mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ (p^2)⁻¹)
  rw [mul_assoc,mul_comm ((q^2)⁻¹),← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),one_mul] at hP'
  exact hP'

/-- To the right of the right saddle, the real part of the phase
decreases at least quadratically along the vertical line. -/
theorem smallSupport_dysonExteriorPhase_vertical {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {b h : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : finiteDysonReciprocalMoment x b 2=criticalCount m)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (y v : ℝ) :
    let t := (criticalCount m)⁻¹
    dysonHeightPhase t y x (b+h) v-dysonHeightPhase t y x (b+h) 0 ≤
      -criticalCount m*h*v^2/4 := by
  intro t
  let c := b+h
  let N := criticalCount m
  let D (i : Fin (m+1)) := (c-x i)^2
  have hP (i : Fin (m+1)) : 0 < b-x i := by linarith [hb.1,(abs_le.mp (hx i)).2]
  have hD (i : Fin (m+1)) : 0 < D i := by
    unfold D c
    exact sq_pos_of_pos (by linarith [hP i])
  have hRec : (∑ i, (D i)⁻¹) ≤ (1-h/2)*N := by
    rw [← show finiteDysonReciprocalMoment x b 2=N from hMass]
    unfold finiteDysonReciprocalMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have ht : b-x i+h ≤ 2 := by linarith [hb.2,(abs_le.mp (hx i)).1]
    unfold D
    rw [show c-x i=b-x i+h by unfold c; ring]
    exact reciprocal_sq_sub_bound (hP i) hh ht
  have hLog (i : Fin (m+1)) :
      Real.log (D i+v^2)-Real.log (D i) ≤ v^2*(D i)⁻¹ := by
    have hPos : 0 < 1+v^2*(D i)⁻¹ := by positivity
    have hEq : D i+v^2 = D i*(1+v^2*(D i)⁻¹) := by
      have he := mul_inv_cancel₀ (hD i).ne'
      linear_combination -v^2*he
    have hLog := Real.log_le_sub_one_of_pos hPos
    rw [hEq,Real.log_mul (hD i).ne' hPos.ne']
    linarith only [hLog]
  have hS : (∑ i, (Real.log (D i+v^2)-Real.log (D i))) ≤ v^2*((1-h/2)*N) := by
    calc
      _ ≤ ∑ i, v^2*(D i)⁻¹ := Finset.sum_le_sum fun i _ => hLog i
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hRec (sq_nonneg _)
  have hE : dysonHeightPhase t y x c v-dysonHeightPhase t y x c 0 =
      -(v^2)*N/2+(∑ i, (Real.log (D i+v^2)-Real.log (D i)))/2 := by
    unfold dysonHeightPhase dysonDistanceSq
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,add_zero,Finset.sum_sub_distrib]
    change (((c-y)^2-v^2)/(2*N⁻¹)+(∑ i, Real.log (D i+v^2))/2)-
      ((c-y)^2/(2*N⁻¹)+(∑ i, Real.log (D i))/2) = _
    rw [show (2*N⁻¹:ℝ) = 2/N by rw [div_eq_mul_inv]]
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  change dysonHeightPhase t y x c v-dysonHeightPhase t y x c 0 ≤ _
  rw [hE]
  linarith only [hS]

end
end AggarwalHuang
