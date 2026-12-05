module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inverse-gamma laws for the log-gamma polymer -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The unit-rate inverse-gamma law, using the reciprocal of a gamma random variable. -/
@[expose] noncomputable def inverseGammaMeasure (shape : ℝ) : Measure ℝ :=
  (gammaMeasure shape 1).map (fun x : ℝ ↦ x⁻¹)

theorem isProbabilityMeasure_inverseGammaMeasure {shape : ℝ} (hshape : 0 < shape) :
    IsProbabilityMeasure (inverseGammaMeasure shape) := by
  let _ := isProbabilityMeasure_gammaMeasure hshape zero_lt_one
  unfold inverseGammaMeasure
  infer_instance

private theorem gammaPDF_measurable (a : ℝ) : Measurable (gammaPDF a 1) :=
  (measurable_gammaPDFReal _ _).ennreal_ofReal

private theorem gammaPDF_ae_lt_top (a : ℝ) : ∀ᵐ x : ℝ ∂volume, gammaPDF a 1 x < ∞ :=
  ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top

private theorem ae_gammaPDF_mul_inv_rpow {a k : ℝ} (ha : 0 < a) (hk : k < a) :
    (fun x : ℝ ↦ (gammaPDF a 1 x).toReal * x⁻¹ ^ k) =ᵐ[volume]
      (fun x ↦ (Real.Gamma (a - k) / Real.Gamma a) * gammaPDFReal (a - k) 1 x) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  have hb : 0 < a - k := sub_pos.mpr hk
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one x)]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [gammaPDFReal, not_le.mpr hneg]
  · simp only [gammaPDFReal, ite_eq_left hpos.le, Real.one_rpow, one_mul,
      ← Real.rpow_neg_eq_inv_rpow]
    have hexp : -k + (a - 1) = a - k - 1 := by ring
    rw [← hexp, Real.rpow_add hpos]
    field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne']

/-- The inverse-gamma moment of order `k` is finite for `k < a`. -/
theorem integrable_inverseGamma_rpow {a k : ℝ} (ha : 0 < a) (hk : k < a) :
    Integrable (fun x : ℝ ↦ x ^ k) (inverseGammaMeasure a) := by
  have hb : 0 < a - k := sub_pos.mpr hk
  have hpdf : Integrable (gammaPDFReal (a - k) 1) := by
    refine ⟨(measurable_gammaPDFReal _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg hb zero_lt_one))]
    exact (lintegral_gammaPDF_eq_one hb zero_lt_one).trans_lt ENNReal.one_lt_top
  unfold inverseGammaMeasure
  rw [integrable_map_measure (by fun_prop) measurable_inv.aemeasurable, gammaMeasure,
    integrable_withDensity_iff_integrable_smul' (gammaPDF_measurable a) (gammaPDF_ae_lt_top a)]
  simpa only [smul_eq_mul, Function.comp_apply] using
    (hpdf.const_mul (Real.Gamma (a - k) / Real.Gamma a)).congr (ae_gammaPDF_mul_inv_rpow ha hk).symm

/-- All finite inverse-gamma moments have the gamma-ratio formula. -/
theorem integral_inverseGamma_rpow {a k : ℝ} (ha : 0 < a) (hk : k < a) :
    ∫ x : ℝ, x ^ k ∂inverseGammaMeasure a = Real.Gamma (a - k) / Real.Gamma a := by
  have hb : 0 < a - k := sub_pos.mpr hk
  have hpdf : ∫ x, gammaPDFReal (a - k) 1 x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg hb zero_lt_one))
      (measurable_gammaPDFReal _ _).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_gammaPDF_eq_one hb zero_lt_one)
  unfold inverseGammaMeasure
  rw [integral_map measurable_inv.aemeasurable (by fun_prop), gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (gammaPDF_measurable a) (gammaPDF_ae_lt_top a)]
  simp only [smul_eq_mul]
  rw [integral_congr_ae (ae_gammaPDF_mul_inv_rpow ha hk), integral_const_mul, hpdf, mul_one]

theorem integral_inverseGamma_natPow {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : (n : ℝ) < a) :
    ∫ x : ℝ, x ^ n ∂inverseGammaMeasure a = Real.Gamma (a - n) / Real.Gamma a := by
  simpa only [Real.rpow_natCast] using integral_inverseGamma_rpow ha hn

theorem integrable_inverseGamma_natPow {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : (n : ℝ) < a) :
    Integrable (fun x : ℝ ↦ x ^ n) (inverseGammaMeasure a) := by
  simpa only [Real.rpow_natCast] using integrable_inverseGamma_rpow ha hn

theorem integral_inverseGamma_natPow_succ {a : ℝ} {n : ℕ} (h : (↑(n + 1) : ℝ) < a) :
    (∫ x : ℝ, x ^ (n + 1) ∂inverseGammaMeasure a) =
      (∫ x : ℝ, x ^ n ∂inverseGammaMeasure a) / (a - ↑(n + 1)) := by
  have hn : (n : ℝ) < a := by push_cast at h; linarith
  have ha : 0 < a := (Nat.cast_nonneg n).trans_lt hn
  have hpos : 0 < a - (↑(n + 1) : ℝ) := sub_pos.mpr h
  have hshift := Real.Gamma_add_one hpos.ne'
  have hs : a - (↑(n + 1) : ℝ) + 1 = a - n := by push_cast; ring
  rw [hs] at hshift
  rw [integral_inverseGamma_natPow ha h, integral_inverseGamma_natPow ha hn, hshift]
  field_simp [hpos.ne', (Real.Gamma_pos_of_pos ha).ne']

theorem integral_inverseGamma_id {a : ℝ} (ha : 1 < a) :
    ∫ x : ℝ, x ∂inverseGammaMeasure a = 1 / (a - 1) := by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hstep := Real.Gamma_add_one ha1.ne'
  rw [sub_add_cancel] at hstep
  calc
    (∫ x : ℝ, x ∂inverseGammaMeasure a) = Real.Gamma (a - 1) / Real.Gamma a := by
      simpa only [pow_one, Nat.cast_one] using
        integral_inverseGamma_natPow (n := 1) (by linarith) (by simpa using ha)
    _ = 1 / (a - 1) := by
      rw [hstep]
      field_simp [(Real.Gamma_pos_of_pos ha1).ne', ha1.ne']

theorem integral_inverseGamma_sq {a : ℝ} (ha : 2 < a) :
    ∫ x : ℝ, x ^ 2 ∂inverseGammaMeasure a = 1 / ((a - 1) * (a - 2)) := by
  have ha1 : 0 < a - 1 := by linarith
  have ha2 : 0 < a - 2 := sub_pos.mpr ha
  have hstep₁ := Real.Gamma_add_one ha1.ne'
  have hstep₂ := Real.Gamma_add_one ha2.ne'
  rw [sub_add_cancel] at hstep₁
  have h : a - 2 + 1 = a - 1 := by ring
  rw [h] at hstep₂
  calc
    (∫ x : ℝ, x ^ 2 ∂inverseGammaMeasure a) = Real.Gamma (a - 2) / Real.Gamma a := by
      simpa only [Nat.cast_ofNat] using
        integral_inverseGamma_natPow (n := 2) (by linarith) (by simpa using ha)
    _ = 1 / ((a - 1) * (a - 2)) := by
      rw [hstep₁, hstep₂]
      field_simp [(Real.Gamma_pos_of_pos ha2).ne', ha1.ne', ha2.ne']

theorem variance_inverseGamma_id {a : ℝ} (ha : 2 < a) :
    variance id (inverseGammaMeasure a) = 1 / ((a - 1) ^ 2 * (a - 2)) := by
  have ha1 : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  let _ := isProbabilityMeasure_inverseGammaMeasure ha0
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (inverseGammaMeasure a) := by
    simpa only [Real.rpow_natCast] using
      integrable_inverseGamma_rpow (k := (2 : ℕ)) ha0 (by simpa using ha)
  have hLp : MemLp (id : ℝ → ℝ) 2 (inverseGammaMeasure a) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hsq
  rw [variance_eq_sub hLp]
  change (∫ x : ℝ, x ^ 2 ∂inverseGammaMeasure a) -
    (∫ x : ℝ, x ∂inverseGammaMeasure a) ^ 2 = _
  rw [integral_inverseGamma_sq ha, integral_inverseGamma_id ha1]
  field_simp [(sub_pos.mpr ha1).ne', (sub_pos.mpr ha).ne']
  ring

section ShapeOrder

open Real Set

private theorem density_factors {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    ∃ K : ℝ, 0 < K ∧
      gammaPDFReal a 1 y = K * (Gamma b / Gamma a) ∧
      gammaPDFReal b 1 y = K * y ^ (b - a) := by
  refine ⟨y ^ (a - 1) * exp (-y) / Gamma b, by positivity, ?_, ?_⟩
  · simp only [gammaPDFReal, ite_eq_left hy.le, one_rpow, one_mul]
    field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hb).ne']
  · have hp : y ^ (b - 1) = y ^ (a - 1) * y ^ (b - a) := by
      rw [← rpow_add hy]
      congr 1
      ring
    simp only [gammaPDFReal, ite_eq_left hy.le, one_rpow, one_mul, hp]
    field_simp [(Gamma_pos_of_pos hb).ne']

theorem gammaMeasure_Iic_zero (a : ℝ) : gammaMeasure a 1 (Iic 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic]
  have h0 : ∫⁻ y in Iio (0 : ℝ), gammaPDF a 1 y = 0 :=
    lintegral_gammaPDF_of_nonpos le_rfl
  exact (setLIntegral_congr Iio_ae_eq_Iic).symm.trans h0

theorem gammaMeasure_ae_pos (a : ℝ) : ∀ᵐ y ∂gammaMeasure a 1, 0 < y := by
  simpa only [ae_iff, not_lt, Iic_def] using gammaMeasure_Iic_zero a

theorem inverseGammaMeasure_ae_pos (a : ℝ) : ∀ᵐ x ∂inverseGammaMeasure a, 0 < x := by
  rw [inverseGammaMeasure, ae_map_iff measurable_inv.aemeasurable measurableSet_Ioi]
  filter_upwards [gammaMeasure_ae_pos a] with x hx
  exact inv_pos.mpr hx

private theorem gammaMeasure_real_le_of_pdf_ae {a b : ℝ} (hb : 0 < b)
    {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ s → gammaPDF a 1 y ≤ gammaPDF b 1 y) :
    (gammaMeasure a 1).real s ≤ (gammaMeasure b 1).real s := by
  let _ : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb zero_lt_one
  apply ENNReal.toReal_mono (measure_ne_top (gammaMeasure b 1) s)
  simp only [gammaMeasure, withDensity_apply _ hs]
  exact setLIntegral_mono_ae' hs h

private theorem gammaMeasure_real_Ioi {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (gammaMeasure a 1).real (Ioi x) = 1 - cdf (gammaMeasure a 1) x := by
  let _ : IsProbabilityMeasure (gammaMeasure a 1) :=
    isProbabilityMeasure_gammaMeasure ha zero_lt_one
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

theorem gamma_cdf_antitone_shape {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    cdf (gammaMeasure b 1) x ≤ cdf (gammaMeasure a 1) x := by
  have hb := ha.trans_le hab
  let _ : IsProbabilityMeasure (gammaMeasure a 1) :=
    isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb zero_lt_one
  by_cases hx : x ≤ 0
  · rw [cdf_eq_real, cdf_eq_real]
    have hz (s : ℝ) : (gammaMeasure s 1).real (Iic x) = 0 := by
      rw [measureReal_def, measure_mono_null (Iic_subset_Iic.mpr hx) (gammaMeasure_Iic_zero s),
        ENNReal.toReal_zero]
    simp only [hz a, hz b, le_rfl]
  · have hx' : 0 < x := lt_of_not_ge hx
    by_cases hcross : x ^ (b - a) ≤ Gamma b / Gamma a
    · rw [cdf_eq_real, cdf_eq_real]
      apply gammaMeasure_real_le_of_pdf_ae ha measurableSet_Iic
      filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with y hy0 hyx
      by_cases hy : 0 < y
      · obtain ⟨K, hK, hfa, hfb⟩ := density_factors ha hb hy
        have hyx' : y ≤ x := hyx
        have hpow : y ^ (b - a) ≤ Gamma b / Gamma a :=
          (rpow_le_rpow hy.le hyx' (sub_nonneg.mpr hab)).trans hcross
        unfold gammaPDF
        rw [hfa, hfb]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hK.le)
      · have hneg : y < 0 := lt_of_le_of_ne (le_of_not_gt hy) hy0
        simp only [gammaPDF_of_neg hneg, le_rfl]
    · have htail : (gammaMeasure a 1).real (Ioi x) ≤ (gammaMeasure b 1).real (Ioi x) := by
        apply gammaMeasure_real_le_of_pdf_ae hb measurableSet_Ioi
        refine ae_of_all _ fun y hxy ↦ ?_
        have hxy' : x < y := hxy
        have hy := hx'.trans hxy'
        obtain ⟨K, hK, hfa, hfb⟩ := density_factors ha hb hy
        have hpow : Gamma b / Gamma a ≤ y ^ (b - a) :=
          (le_of_not_ge hcross).trans (rpow_le_rpow hx'.le hxy'.le (sub_nonneg.mpr hab))
        unfold gammaPDF
        rw [hfa, hfb]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hK.le)
      rw [gammaMeasure_real_Ioi ha, gammaMeasure_real_Ioi hb] at htail
      linarith

theorem inverseGammaMeasure_cdf_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    cdf (inverseGammaMeasure a) x = 1 - cdf (gammaMeasure a 1) x⁻¹ := by
  let _ := isProbabilityMeasure_inverseGammaMeasure ha
  rw [cdf_eq_real, inverseGammaMeasure, map_measureReal_apply measurable_inv measurableSet_Iic]
  have hset : (Inv.inv : ℝ → ℝ) ⁻¹' Iic x =ᵐ[gammaMeasure a 1] Ici x⁻¹ := by
    filter_upwards [gammaMeasure_ae_pos a] with y hy
    exact inv_le_comm₀ hy hx
  rw [measureReal_congr hset]
  have htail : (gammaMeasure a 1).real (Ici x⁻¹) = (gammaMeasure a 1).real (Ioi x⁻¹) := by
    have _ : NullSingletonClass (gammaMeasure a 1) := by
      unfold gammaMeasure
      infer_instance
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  rw [htail, gammaMeasure_real_Ioi ha]

theorem inverseGammaMeasure_cdf_of_nonpos {a x : ℝ} (ha : 0 < a) (hx : x ≤ 0) :
    cdf (inverseGammaMeasure a) x = 0 := by
  let _ := isProbabilityMeasure_inverseGammaMeasure ha
  rw [cdf_eq_real, inverseGammaMeasure, map_measureReal_apply measurable_inv measurableSet_Iic]
  have hset : (Inv.inv : ℝ → ℝ) ⁻¹' Iic x =ᵐ[gammaMeasure a 1] ∅ := by
    filter_upwards [gammaMeasure_ae_pos a] with y hy
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
    exact not_le.mpr (hx.trans_lt (inv_pos.mpr hy))
  rw [measureReal_congr hset, measureReal_empty]

theorem inverseGamma_cdf_monotone_shape {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    cdf (inverseGammaMeasure a) x ≤ cdf (inverseGammaMeasure b) x := by
  have hb := ha.trans_le hab
  by_cases hx : 0 < x
  · rw [inverseGammaMeasure_cdf_eq ha hx, inverseGammaMeasure_cdf_eq hb hx]
    exact sub_le_sub_left (gamma_cdf_antitone_shape ha hab x⁻¹) 1
  · simp only [inverseGammaMeasure_cdf_of_nonpos ha (le_of_not_gt hx),
      inverseGammaMeasure_cdf_of_nonpos hb (le_of_not_gt hx), le_rfl]

end ShapeOrder

end HalfSpaceKPZ.Polymer
