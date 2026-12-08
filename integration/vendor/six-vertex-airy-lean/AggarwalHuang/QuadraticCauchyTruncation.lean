import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Complex.Basic

/-! # The diagonal term for a quadratic phase in its native parameter -/

namespace AggarwalHuang

open Complex Set MeasureTheory
noncomputable section

theorem quadratic_phase_velocity_div_difference {κ p q : ℝ}
    (hκ : 0 < κ) (hp : 0 < p) (hq : 0 < q) (hNe : p ≠ q) :
    ((κ*p:ℝ):ℂ)/(((κ*p^2/2:ℝ):ℂ)-((κ*q^2/2:ℝ):ℂ)) =
      ((p:ℂ)-(q:ℂ))⁻¹+((p:ℂ)+(q:ℂ))⁻¹ := by
  have h₁ : (p:ℂ)-(q:ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hNe)
  have h₂ : (p:ℂ)+(q:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos hp hq).ne'
  have h₃ : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  push_cast
  rw [show (κ:ℂ)*(p:ℂ)^2/2-(κ:ℂ)*(q:ℂ)^2/2=
      (κ:ℂ)*((p:ℂ)-(q:ℂ))*((p:ℂ)+(q:ℂ))/2 by ring]
  field_simp [h₁,h₂,h₃]
  ring

private theorem integral_shifted_inv_of_one_side {a b q : ℝ}
    (h : b < q ∨ q < a) (hab : a ≤ b) :
    (∫ p in a..b, (p-q)⁻¹) = Real.log (b-q)-Real.log (a-q) := by
  have hNe (p : ℝ) (hp : p ∈ Icc a b) : p-q ≠ 0 := by
    rcases h with h | h
    · exact sub_ne_zero.mpr (hp.2.trans_lt h).ne
    · exact sub_ne_zero.mpr (h.trans_le hp.1).ne'
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun p => Real.log (p-q))
  · rw [uIcc_of_le hab]
    intro p hp
    simpa only [Function.comp_def, id_eq, mul_one] using (Real.hasDerivAt_log (hNe p hp)).comp p ((hasDerivAt_id p).sub_const q)
  · exact ((continuousOn_id.sub continuousOn_const).inv₀ hNe).intervalIntegrable_of_Icc hab

/-- Symmetric truncation of the simple diagonal pole. A cut close to an
endpoint only clamps that endpoint's distance in the resulting logarithm. -/
theorem integral_symmetric_truncated_inv_eq_clamped_log
    {a q b η : ℝ} (ha : a < q) (hb : q < b) (hη : 0 < η) :
    (∫ p in a..q-min η (q-a), (p-q)⁻¹) +
      (∫ p in q+min η (b-q)..b, (p-q)⁻¹) =
        Real.log (max η (b-q))-Real.log (max η (q-a)) := by
  have h₁ : 0 < min η (q-a) := lt_min hη (sub_pos.mpr ha)
  have h₂ : 0 < min η (b-q) := lt_min hη (sub_pos.mpr hb)
  have hLeft : a ≤ q-min η (q-a) := by linarith only [min_le_right η (q-a)]
  have hRight : q+min η (b-q) ≤ b := by linarith only [min_le_right η (b-q)]
  rw [integral_shifted_inv_of_one_side (Or.inl (sub_lt_self _ h₁)) hLeft,
    integral_shifted_inv_of_one_side (Or.inr (lt_add_of_pos_right _ h₂)) hRight]
  rw [show q-min η (q-a)-q=-(min η (q-a)) by ring,Real.log_neg_eq_log,
    show a-q=-(q-a) by ring,Real.log_neg_eq_log,add_sub_cancel_left]
  have hFactor (d : ℝ) (hd : 0 < d) : Real.log d-Real.log (min η d) =
      Real.log (max η d)-Real.log η := by
    rcases le_total d η with h | h
    · rw [min_eq_right h,max_eq_left h,sub_self,sub_self]
    · rw [min_eq_left h,max_eq_right h]
  linarith only [hFactor (q-a) (sub_pos.mpr ha),hFactor (b-q) (sub_pos.mpr hb)]

theorem abs_clamped_log_difference_le {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) :
    |Real.log (max η x)-Real.log (max η y)| ≤ |Real.log x-Real.log y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.log (max η x)),abs_sub_comm (Real.log x)]
    apply this hy hx (le_of_not_ge h)
  have hxy := Real.log_le_log hy h
  have hcl := Real.log_le_log (hη.trans_le (le_max_left η y)) (max_le_max_left η h)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg (sub_nonneg.mpr hcl)]
  rcases le_total x η with hX | hX
  · rw [max_eq_left hX,max_eq_left (h.trans hX),sub_self]
    exact sub_nonneg.mpr hxy
  · rw [max_eq_right hX]
    exact sub_le_sub_left (Real.log_le_log hy (le_max_right η y)) _

end

end AggarwalHuang
