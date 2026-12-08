import AggarwalHuang.DysonGraphResidueLogCut

/-! # Cancellation in the signed logarithmic arm cut -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 700000

theorem rationalArmLogCut_self (v z : ℂ) : rationalArmLogCut v v z=0 := by
  simp only [rationalArmLogCut,sub_self,zero_sub,neg_add_cancel]

theorem norm_rationalArmLogCut_le_of_re_gap {R : ℝ} (hR : 0 < R) {w v z : ℂ}
    (hW : R ≤ w.re-z.re) (hV : R ≤ v.re-z.re) :
    ‖rationalArmLogCut w v z‖ ≤ 2*‖w-v‖/R := by
  have h₁ := norm_complex_log_difference_le_of_re_ge hR
    (by simpa only [Complex.sub_re] using hW : R ≤ (w-z).re)
    (by simpa only [Complex.sub_re] using hV : R ≤ (v-z).re)
  have h₂ := norm_complex_log_difference_le_of_re_ge hR
    (by simpa only [Complex.sub_re,Complex.conj_re] using hW : R ≤ (w-conj z).re)
    (by simpa only [Complex.sub_re,Complex.conj_re] using hV : R ≤ (v-conj z).re)
  rw [sub_sub_sub_cancel_right] at h₁ h₂
  have h := norm_sub_le (Complex.log (w-z)-Complex.log (v-z))
    (Complex.log (w-conj z)-Complex.log (v-conj z))
  have hCut : rationalArmLogCut w v z=
      (Complex.log (w-z)-Complex.log (v-z))-(Complex.log (w-conj z)-Complex.log (v-conj z)) := by
    dsimp only [rationalArmLogCut];ring
  rw [hCut]
  exact h.trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem norm_velocity_rationalArmLogCut_div_sq_le {R : ℝ} (hR : 0 < R) {w v z a b : ℂ}
    (hW : R ≤ w.re-z.re) (hV : R ≤ v.re-z.re) :
    ‖a*b*rationalArmLogCut w v z/(w-v)^2‖ ≤ 2*‖a‖*‖b‖/(R*‖w-v‖) := by
  by_cases h : w=v
  · simp only [h,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),div_zero,norm_zero,mul_zero,le_refl]
  · have hD : 0 < ‖w-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [norm_div,norm_pow,norm_mul,norm_mul]
    have hNum := mul_le_mul_of_nonneg_left (norm_rationalArmLogCut_le_of_re_gap hR hW hV)
      (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    calc
      _ ≤ (‖a‖*‖b‖*(2*‖w-v‖/R))/‖w-v‖^2 :=
        div_le_div_of_nonneg_right hNum (sq_nonneg _)
      _ = _ := by field_simp

theorem hasDerivAt_rationalArmLogCut_self {v z : ℂ}
    (hRe : z.re < v.re) :
    HasDerivAt (fun w => rationalArmLogCut w v z)
      ((v-z)⁻¹-(v-conj z)⁻¹) v := by
  have hSlit : v-z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (by simpa only [Complex.sub_re] using sub_pos.mpr hRe))
  have hSlitStar : v-conj z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (by simpa only [Complex.sub_re,Complex.conj_re] using sub_pos.mpr hRe))
  have h₁ := (Complex.hasDerivAt_log hSlit).comp v ((hasDerivAt_id v).sub_const z)
  have h₂ := (Complex.hasDerivAt_log hSlitStar).comp v ((hasDerivAt_id v).sub_const (conj z))
  simpa only [rationalArmLogCut,Function.comp_def,Pi.sub_def,id_eq,mul_one,sub_zero] using
    ((h₁.sub_const (Complex.log (v-z))).sub h₂).add_const (Complex.log (v-conj z))

end
end AggarwalHuang
