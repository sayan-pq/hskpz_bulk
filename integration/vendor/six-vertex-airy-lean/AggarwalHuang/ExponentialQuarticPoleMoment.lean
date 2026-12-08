import AggarwalHuang.ExponentialCutoffInverseMoment
import AggarwalHuang.DysonLogarithmicCountScale

/-!
# Quartic moments of the actual cutoff exponential pole weight

The far-contour factors have one reciprocal phase singularity and four
polynomial powers. Their integral has a single logarithm, with the
explicit bound `90 - log ε`.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem integrable_positive_exp_nat_power (n : ℕ) :
    Integrable (fun q : ℝ => Real.exp (-q)*q^n) positiveExponentialMeasure := by
  unfold positiveExponentialMeasure
  simpa only [IntegrableOn, show (n:ℝ)+1-1=(n:ℝ) by ring, Real.rpow_natCast] using
    (Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity))

theorem integral_positive_exp_nat_power (n : ℕ) :
    (∫ q : ℝ,Real.exp (-q)*q^n ∂positiveExponentialMeasure)=(n.factorial:ℝ) := by
  have h := Real.Gamma_eq_integral (s := (n:ℝ)+1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  unfold positiveExponentialMeasure
  simpa only [show (n:ℝ)+1-1=(n:ℝ) by ring, Real.rpow_natCast] using h.symm

def exponentialQuarticPoleWeight (q : ℝ) : ℝ := Real.exp (-q)*(1+q⁻¹)*(1+q)^4

def exponentialQuarticRegularPart (q : ℝ) : ℝ :=
  5*Real.exp (-q)+10*(Real.exp (-q)*q)+10*(Real.exp (-q)*q^2)+
    5*(Real.exp (-q)*q^3)+Real.exp (-q)*q^4

theorem exponentialQuarticPoleWeight_decomposition {q : ℝ} (hq : q ≠ 0) :
    exponentialQuarticPoleWeight q=Real.exp (-q)*q⁻¹+exponentialQuarticRegularPart q := by
  unfold exponentialQuarticPoleWeight exponentialQuarticRegularPart
  field_simp [hq]
  ring

theorem integrable_exponentialQuarticRegularPart :
    Integrable exponentialQuarticRegularPart positiveExponentialMeasure := by
  have h0 := (integrable_positive_exp_nat_power 0).const_mul 5
  have h1 := (integrable_positive_exp_nat_power 1).const_mul 10
  have h2 := (integrable_positive_exp_nat_power 2).const_mul 10
  have h3 := (integrable_positive_exp_nat_power 3).const_mul 5
  have h4 := integrable_positive_exp_nat_power 4
  unfold exponentialQuarticRegularPart
  have h := (((h0.add h1).add h2).add h3).add h4
  exact h.congr (ae_of_all _ fun q => by
    simp only [Pi.add_apply, pow_zero, pow_one, mul_one])

theorem integral_exponentialQuarticRegularPart :
    (∫ q : ℝ,exponentialQuarticRegularPart q ∂positiveExponentialMeasure)=89 := by
  have h0 := (integrable_positive_exp_nat_power 0).const_mul 5
  have h1 := (integrable_positive_exp_nat_power 1).const_mul 10
  have h2 := (integrable_positive_exp_nat_power 2).const_mul 10
  have h3 := (integrable_positive_exp_nat_power 3).const_mul 5
  have h4 := integrable_positive_exp_nat_power 4
  have hEq : exponentialQuarticRegularPart=(fun q : ℝ =>
      5*(Real.exp (-q)*q^0)+10*(Real.exp (-q)*q^1)+10*(Real.exp (-q)*q^2)+
        5*(Real.exp (-q)*q^3)+Real.exp (-q)*q^4) := by
    funext q
    simp only [exponentialQuarticRegularPart,pow_zero,pow_one,mul_one]
  have h01 := integral_add h0 h1
  have h012 := integral_add (h0.add h1) h2
  have h0123 := integral_add ((h0.add h1).add h2) h3
  have h01234 := integral_add (((h0.add h1).add h2).add h3) h4
  simp only [Pi.add_apply] at h01 h012 h0123 h01234
  rw [hEq,h01234,h0123,h012,h01]
  simp only [integral_const_mul,integral_positive_exp_nat_power]
  norm_num [Nat.factorial]

theorem integrableOn_exponentialQuarticPoleWeight {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn exponentialQuarticPoleWeight (Ioi ε) volume := by
  have hFull : IntegrableOn exponentialQuarticRegularPart (Ioi (0:ℝ)) volume :=
    integrable_exponentialQuarticRegularPart
  have hR : IntegrableOn exponentialQuarticRegularPart (Ioi ε) volume :=
    hFull.mono_set (fun q hq => hε.trans hq)
  have hI := (integrableOn_exp_neg_mul_inv_Ioi hε).add hR
  apply hI.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  exact (exponentialQuarticPoleWeight_decomposition (hε.trans hq).ne').symm

theorem integral_exponentialQuarticPoleWeight_le {ε : ℝ} (hε : 0 < ε) (hεOne : ε ≤ 1) :
    (∫ q in Ioi ε,exponentialQuarticPoleWeight q) ≤ 90-Real.log ε := by
  have hInv := integrableOn_exp_neg_mul_inv_Ioi hε
  have hFull : IntegrableOn exponentialQuarticRegularPart (Ioi (0:ℝ)) volume :=
    integrable_exponentialQuarticRegularPart
  have hR : IntegrableOn exponentialQuarticRegularPart (Ioi ε) volume :=
    hFull.mono_set (fun q hq => hε.trans hq)
  have hEq : (∫ q in Ioi ε,exponentialQuarticPoleWeight q)=
      (∫ q in Ioi ε,Real.exp (-q)*q⁻¹)+(∫ q in Ioi ε,exponentialQuarticRegularPart q) := by
    rw [←integral_add hInv hR]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact exponentialQuarticPoleWeight_decomposition (hε.trans hq).ne'
  have hNonneg : ∀ᵐ q ∂positiveExponentialMeasure,0 ≤ exponentialQuarticRegularPart q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq0 : 0 ≤ q := hq.le
    dsimp only [exponentialQuarticRegularPart]
    positivity
  have hRBound := setIntegral_mono_set hFull hNonneg
    (Filter.Eventually.of_forall fun q (hq : q ∈ Ioi ε) => hε.trans hq)
  have hRB : (∫ q in Ioi ε,exponentialQuarticRegularPart q) ≤ 89 := by
    exact hRBound.trans_eq integral_exponentialQuarticRegularPart
  rw [hEq]
  linarith only [integral_exp_neg_mul_inv_Ioi_le hε hεOne,hRB]

theorem exponentialQuarticPoleWeight_nonneg {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ exponentialQuarticPoleWeight q := by
  unfold exponentialQuarticPoleWeight
  positivity

theorem integral_exponentialQuarticPoleWeight_le_log {P : ℝ} (hP : 2 ≤ P) :
    (∫ q in Ioi ((P^2)⁻¹),exponentialQuarticPoleWeight q) ≤ 182*Real.log P := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hε : 0 < (P^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hP0)
  have hεOne : (P^2)⁻¹ ≤ 1 := (inv_le_one₀ (sq_pos_of_pos hP0)).mpr (by nlinarith only [hP])
  have h := integral_exponentialQuarticPoleWeight_le hε hεOne
  rw [Real.log_inv,Real.log_pow] at h
  have hL := dyson_log_two_le_log_count hP
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hL]

end
end AggarwalHuang
