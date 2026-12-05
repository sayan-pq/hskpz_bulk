module

public import HalfSpaceKPZ.Polymer.InverseGamma
import Mathlib.Probability.Independence.Integration

/-! # Gamma power moments for the stationary boundary walk -/

public section

open MeasureTheory ProbabilityTheory Real

namespace HalfSpaceKPZ.Polymer

/-- A finite real power moment of a unit-rate gamma variable. -/
theorem integral_gamma_rpow {a r : ℝ} (ha : 0 < a) (hr : 0 < a + r) :
    (∫ x : ℝ, x ^ r ∂gammaMeasure a 1) = Gamma (a+r) / Gamma a := by
  have h := integral_inverseGamma_rpow (k := -r) ha (by linarith : -r < a)
  have hm : Measurable (fun x : ℝ ↦ x ^ (-r)) := by fun_prop
  rw [inverseGammaMeasure, integral_map measurable_inv.aemeasurable hm.aestronglyMeasurable] at h
  simpa only [← rpow_neg_eq_inv_rpow, neg_neg, sub_neg_eq_add] using h

theorem integrable_gamma_rpow {a r : ℝ} (ha : 0 < a) (hr : 0 < a + r) :
    Integrable (fun x : ℝ ↦ x ^ r) (gammaMeasure a 1) := by
  have h := integrable_inverseGamma_rpow (k := -r) ha (by linarith : -r < a)
  have hm : Measurable (fun x : ℝ ↦ x ^ (-r)) := by fun_prop
  rw [inverseGammaMeasure,
    integrable_map_measure hm.aestronglyMeasurable measurable_inv.aemeasurable] at h
  change Integrable (fun x : ℝ ↦ x⁻¹ ^ (-r)) (gammaMeasure a 1) at h
  simpa only [← rpow_neg_eq_inv_rpow, neg_neg] using h

/-- Integer positive moments are the rising factorial of the shape. -/
theorem integral_gamma_natPow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ x : ℝ, x^n ∂gammaMeasure a 1) = ∏ k ∈ Finset.range n, (a+k) := by
  have hg (m : ℕ) : Gamma (a+m) / Gamma a = ∏ k ∈ Finset.range m, (a+k) := by
    induction m with
    | zero => simp [(Gamma_pos_of_pos ha).ne']
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity : a+(m:ℝ) ≠ 0),
        mul_div_assoc, ih, Finset.prod_range_succ, mul_comm]
  have hi : (∫ x : ℝ, x^n ∂gammaMeasure a 1) = Gamma (a+n) / Gamma a := by
    simpa only [rpow_natCast] using integral_gamma_rpow (r := (n : ℝ)) ha (by positivity)
  exact hi.trans (hg n)

theorem integral_gamma_id {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ∂gammaMeasure a 1) = a := by
  have h := integral_gamma_rpow (r := 1) ha (by linarith)
  rw [Gamma_add_one ha.ne', mul_div_cancel_right₀ _ (Gamma_pos_of_pos ha).ne'] at h
  simpa only [rpow_one] using h

theorem integral_gamma_sq {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ^ 2 ∂gammaMeasure a 1) = a * (a+1) := by
  have h := integral_gamma_rpow (r := 2) ha (by linarith)
  rw [show a + (2 : ℝ) = (a+1)+1 by ring, Gamma_add_one (by linarith : a+1 ≠ 0),
    Gamma_add_one ha.ne'] at h
  have hn := (Gamma_pos_of_pos ha).ne'
  rw [← mul_assoc, mul_div_cancel_right₀ _ hn, mul_comm] at h
  simpa only [rpow_ofNat] using h

theorem integral_gamma_inv {a : ℝ} (ha : 1 < a) :
    (∫ x : ℝ, x⁻¹ ∂gammaMeasure a 1) = 1 / (a-1) := by
  have h : (∫ x : ℝ, x⁻¹ ∂gammaMeasure a 1) = Gamma (a-1) / Gamma a := by
    simpa only [rpow_neg_eq_inv_rpow, rpow_one, sub_eq_add_neg] using
      integral_gamma_rpow (r := -(1 : ℝ)) (by linarith : 0 < a) (by linarith)
  have hs := Gamma_add_one (by linarith : a-1 ≠ 0)
  rw [sub_add_cancel] at hs
  have hp := (Gamma_pos_of_pos (by linarith : 0 < a-1)).ne'
  rw [h,hs]
  field_simp [hp]

theorem integral_gamma_inv_sq {a : ℝ} (ha : 2 < a) :
    (∫ x : ℝ, (x⁻¹)^2 ∂gammaMeasure a 1) = 1 / ((a-1)*(a-2)) := by
  have h : (∫ x : ℝ, (x⁻¹)^2 ∂gammaMeasure a 1) = Gamma (a-2) / Gamma a := by
    simpa only [rpow_neg_eq_inv_rpow, rpow_ofNat, sub_eq_add_neg] using
      integral_gamma_rpow (r := -(2 : ℝ)) (by linarith : 0 < a) (by linarith)
  have h₁ := Gamma_add_one (by linarith : a-1 ≠ 0)
  rw [sub_add_cancel] at h₁
  have h₂ := Gamma_add_one (by linarith : a-2 ≠ 0)
  rw [show a-2+1 = a-1 by ring] at h₂
  rw [h,h₁,h₂]
  field_simp [(Gamma_pos_of_pos (by linarith : 0 < a-2)).ne']

/-- Integer inverse moments have the reciprocal shifted factorial formula. -/
theorem integral_gamma_inv_natPow {a : ℝ} (n : ℕ) (ha : (n : ℝ) < a) :
    (∫ x : ℝ, (x⁻¹)^n ∂gammaMeasure a 1) =
      1 / ∏ k ∈ Finset.range n, (a-(↑k+1)) := by
  have ha₀ : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg n) ha
  have hg (m : ℕ) (hm : (m : ℝ) < a) :
      Gamma a = Gamma (a-m) * ∏ k ∈ Finset.range m, (a-(↑k+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : (m : ℝ) < a := by push_cast at hm; linarith
      have hstep := Gamma_add_one (show a-(↑(m+1):ℝ) ≠ 0 by linarith)
      rw [show a-(↑(m+1):ℝ)+1 = a-m by push_cast; ring] at hstep
      rw [ih hm',hstep,Finset.prod_range_succ,Nat.cast_succ]
      ring
  have h : (∫ x : ℝ, (x⁻¹)^n ∂gammaMeasure a 1) = Gamma (a-n) / Gamma a := by
    simpa only [rpow_neg_eq_inv_rpow, rpow_natCast, ← sub_eq_add_neg] using
      integral_gamma_rpow (r := -(n : ℝ)) ha₀ (by linarith)
  rw [h,hg n ha]
  have hg0 := (Gamma_pos_of_pos (sub_pos.mpr ha)).ne'
  field_simp [hg0]

private theorem ae_gammaPair_pos {a b : ℝ} (hb : 0 < b) :
    ∀ᵐ x : ℝ × ℝ ∂(gammaMeasure a 1).prod (gammaMeasure b 1), 0 < x.1 ∧ 0 < x.2 := by
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  have hm : MeasurableSet {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2} :=
    (measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi)
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((gammaMeasure_ae_pos a).mono
    fun _ hx ↦ (gammaMeasure_ae_pos b).mono fun _ hy ↦ ⟨hx,hy⟩)

/-- The ratio is numerator gamma shape `b` over independent denominator
gamma shape `a`, as in the stationary log-height increment. -/
theorem integral_gammaRatio_rpow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (har : 0 < a-r) (hbr : 0 < b+r) :
    (∫ x : ℝ × ℝ, (x.2 / x.1) ^ r ∂(gammaMeasure a 1).prod (gammaMeasure b 1)) =
      (Gamma (a-r) / Gamma a) * (Gamma (b+r) / Gamma b) := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  have hpos := ae_gammaPair_pos (a := a) hb
  calc
    _ = ∫ x : ℝ × ℝ, x.1 ^ (-r) * x.2 ^ r ∂(gammaMeasure a 1).prod (gammaMeasure b 1) := by
      apply integral_congr_ae
      filter_upwards [hpos] with x hx
      change 0 < x.1 ∧ 0 < x.2 at hx
      rw [div_rpow hx.2.le hx.1.le, rpow_neg hx.1.le, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [integral_prod_mul (fun x : ℝ ↦ x ^ (-r)) (fun x : ℝ ↦ x ^ r), integral_gamma_rpow ha (by linarith : 0 < a + -r),
        integral_gamma_rpow hb hbr, ← sub_eq_add_neg]

theorem integrable_gammaRatio_rpow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (har : 0 < a-r) (hbr : 0 < b+r) :
    Integrable (fun x : ℝ × ℝ ↦ (x.2 / x.1) ^ r) ((gammaMeasure a 1).prod (gammaMeasure b 1)) := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  have hpos := ae_gammaPair_pos (a := a) hb
  refine ((integrable_gamma_rpow ha (by linarith : 0 < a + -r)).mul_prod
    (integrable_gamma_rpow hb hbr)).congr ?_
  filter_upwards [hpos] with x hx
  change 0 < x.1 ∧ 0 < x.2 at hx
  change x.1 ^ (-r) * x.2 ^ r = (x.2 / x.1) ^ r
  rw [div_rpow hx.2.le hx.1.le, rpow_neg hx.1.le, div_eq_mul_inv, mul_comm]

end HalfSpaceKPZ.Polymer
