import AggarwalHuang.DysonPhaseLiftArc
import AggarwalHuang.DysonObservationPhaseEnergy

/-!
# Exact phase-coordinate integrals of genuine Dyson lift arcs

The native lift velocity is the affine phase direction divided by
the actual phase derivative.  Multiplication by that derivative
cancels exactly, both in complex contour integrals and in absolute
exponentially weighted energy integrals.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

section Lift

variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u v a b : ℝ}
  (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
  (hab : a ≤ b) (W : ℝ → ℂ) (hCont : ContinuousOn W (Icc a b))
  (hUpper : ∀ r ∈ Icc a b,0 < (W r).im)
  (hOff : ∀ r ∈ Icc a b,W r ≠ stieltjesSpectralPoint u v) (offset d : ℂ)
  (hPhase : ∀ r ∈ Icc a b,
    finiteDysonPhase t (dysonGraphEdge t x u v) x (W r)=offset+(r:ℂ)*d)

local notation "Φ" => finiteDysonPhase t (dysonGraphEdge t x u v) x
local notation "γ" => dysonPhaseLiftArc x ht hv hMass hab W hCont hUpper hOff offset d hPhase

theorem dysonPhaseLiftArc_velocity_mul_phaseDeriv (r : ℝ) (hr : r ∈ Icc a b) :
    (γ).velocity r * deriv Φ ((γ).path r)=d := by
  have hD : deriv Φ (W r) ≠ 0 :=
    deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass (hUpper r hr) (hOff r hr)
  change (d*(deriv Φ (W r))⁻¹)*deriv Φ (W r)=d
  rw [mul_assoc,inv_mul_cancel₀ hD,mul_one]

theorem dysonPhaseLiftArc_norm_velocity_mul_norm_phaseDeriv (r : ℝ) (hr : r ∈ Icc a b) :
    ‖(γ).velocity r‖ * ‖deriv Φ ((γ).path r)‖=‖d‖ := by
  rw [←norm_mul,dysonPhaseLiftArc_velocity_mul_phaseDeriv x ht hv hMass hab W hCont hUpper hOff
    offset d hPhase r hr]

/-- An exact change to affine phase coordinates.  The test function
is arbitrary because the native integrands agree pointwise. -/
theorem dysonPhaseLiftArc_integral_phase_comp (f : ℂ → ℂ) :
    (γ).integral (fun z => deriv Φ z * f (Φ z))=
      ∫ r in a..b,d*f (offset+(r:ℂ)*d) := by
  unfold DysonContourArc.integral
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hab] at hr
  change (γ).velocity r * (deriv Φ ((γ).path r) * f (Φ ((γ).path r)))=d*f (offset+(r:ℂ)*d)
  rw [←mul_assoc,dysonPhaseLiftArc_velocity_mul_phaseDeriv x ht hv hMass hab W hCont hUpper hOff
    offset d hPhase r hr]
  change d*f (Φ (W r))=d*f (offset+(r:ℂ)*d)
  rw [hPhase r hr]

/-- Exact absolute energy, with the true reciprocal-derivative
velocity of the constructed native arc. -/
theorem dysonPhaseLiftArc_integral_norm_energy :
    (∫ r in a..b,‖(γ).velocity r‖ * ‖deriv Φ ((γ).path r)‖ * Real.exp (-r))=
      ‖d‖*(Real.exp (-a)-Real.exp (-b)) := by
  have hExp : (∫ r in a..b,Real.exp (-r))=Real.exp (-a)-Real.exp (-b) := by
    simpa only [one_mul] using integral_derivative_mul_exp_neg_eq_sub hab
      (P := fun r => r) (D := fun _ => 1) continuous_id.continuousOn continuous_const.continuousOn
      (fun r _ => hasDerivAt_id r)
  calc
    (∫ r in a..b,‖(γ).velocity r‖ * ‖deriv Φ ((γ).path r)‖ * Real.exp (-r))=
        ∫ r in a..b,‖d‖*Real.exp (-r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hab] at hr
      change ‖(γ).velocity r‖ * ‖deriv Φ ((γ).path r)‖ * Real.exp (-r)=‖d‖*Real.exp (-r)
      rw [dysonPhaseLiftArc_norm_velocity_mul_norm_phaseDeriv x ht hv hMass hab W hCont hUpper hOff
        offset d hPhase r hr]
    _=‖d‖*(Real.exp (-a)-Real.exp (-b)) := by
      rw [intervalIntegral.integral_const_mul,hExp]

theorem dysonPhaseLiftArc_integral_norm_energy_mem_Icc (ha : 0 ≤ a) :
    (∫ r in a..b,‖(γ).velocity r‖ * ‖deriv Φ ((γ).path r)‖ * Real.exp (-r)) ∈ Icc 0 ‖d‖ := by
  rw [dysonPhaseLiftArc_integral_norm_energy x ht hv hMass hab W hCont hUpper hOff offset d hPhase]
  have hExp : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
  have hOne : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  constructor
  · exact mul_nonneg (norm_nonneg d) (sub_nonneg.mpr hExp)
  · calc
      _ ≤ ‖d‖*1 := mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-b)]) (norm_nonneg d)
      _ = _ := mul_one _

theorem dysonPhaseLiftArc_integral_norm_energy_le_one (ha : 0 ≤ a) (hd : ‖d‖=1) :
    (∫ r in a..b,‖(γ).velocity r‖ * ‖deriv Φ ((γ).path r)‖ * Real.exp (-r)) ≤ 1 := by
  have h := (dysonPhaseLiftArc_integral_norm_energy_mem_Icc x ht hv hMass hab W hCont hUpper hOff
    offset d hPhase ha).2
  rwa [hd] at h

end Lift
end
end AggarwalHuang
