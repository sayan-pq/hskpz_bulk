module

public import HalfSpaceKPZ.Polymer.InverseGamma
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Densities in the logarithmic coordinates of the log-gamma model -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The Lebesgue density of the logarithm of a scaled inverse-gamma
variable. The bulk uses scale one and the reflected diagonal uses one half. -/
@[expose] noncomputable def logInverseGammaDensity (a c y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c ^ a / Real.Gamma a * Real.exp (-a * y - c * Real.exp (-y)))

theorem measurable_logInverseGammaDensity (a c : ℝ) : Measurable (logInverseGammaDensity a c) := by
  unfold logInverseGammaDensity
  fun_prop

theorem logInverseGammaDensity_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (y : ℝ) :
    0 < logInverseGammaDensity a c y :=
  ENNReal.ofReal_pos.mpr (mul_pos
    (div_pos (Real.rpow_pos_of_pos hc _) (Real.Gamma_pos_of_pos ha)) (Real.exp_pos _))

private theorem logInverseGammaDensity_substitution {a c : ℝ} (hc : 0 < c) (y : ℝ) :
    ENNReal.ofReal (c * Real.exp (-y)) * gammaPDF a 1 (c * Real.exp (-y)) =
      logInverseGammaDensity a c y := by
  let x := c * Real.exp (-y)
  have hx : 0 < x := mul_pos hc (Real.exp_pos _)
  change ENNReal.ofReal x * gammaPDF a 1 x = _
  rw [gammaPDF_of_nonneg hx.le, ← ENNReal.ofReal_mul hx.le, logInverseGammaDensity]
  congr 1
  simp only [Real.one_rpow, one_mul]
  have hpow : x * x ^ (a - 1) = x ^ a := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx, show (1 : ℝ) + (a - 1) = a by ring]
  rw [show x * (1 / Real.Gamma a * x ^ (a - 1) * Real.exp (-x)) =
    (x * x ^ (a - 1)) / Real.Gamma a * Real.exp (-x) by ring, hpow]
  unfold x
  rw [Real.mul_rpow hc.le (Real.exp_pos (-y)).le, ← Real.exp_mul, Real.exp_sub,
    show -y * a = -a * y by ring, Real.exp_neg (c * Real.exp (-y))]
  ring

/-- The exact log-coordinate pushforward of the unit-rate inverse-gamma
measure, with the normalization by the scale included. -/
theorem map_log_scale_inverseGammaMeasure {a c : ℝ} (hc : 0 < c) :
    (inverseGammaMeasure a).map (fun x ↦ Real.log (c * x)) =
      volume.withDensity (logInverseGammaDensity a c) := by
  let g := fun x : ℝ ↦ Real.log (c * x⁻¹)
  let e := fun y : ℝ ↦ c * Real.exp (-y)
  have hg : Measurable g := by unfold g; fun_prop
  have he (y : ℝ) : g (e y) = y := by
    change Real.log (c * (c * Real.exp (-y))⁻¹) = _
    have hx : c * (c * Real.exp (-y))⁻¹ = Real.exp y := by
      rw [Real.exp_neg]
      field_simp [hc.ne', (Real.exp_pos y).ne']
    rw [hx, Real.log_exp]
  have hrange : e '' (univ : Set ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact mul_pos hc (Real.exp_pos _)
    · intro hx
      have hx' : 0 < x := hx
      refine ⟨-Real.log (x / c), mem_univ _, ?_⟩
      change c * Real.exp (- -Real.log (x / c)) = x
      rw [neg_neg, Real.exp_log (div_pos hx' hc)]
      field_simp [hc.ne']
  have hanti : Antitone e := by
    intro x y hxy
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hderiv (y : ℝ) : HasDerivAt e (-e y) y := by
    have hn : HasDerivAt (fun y : ℝ ↦ -y) (-1) y := (hasDerivAt_id y).neg
    simpa only [e, mul_neg, mul_one, mul_neg_one, Function.comp_def] using
      (((Real.hasDerivAt_exp (-y)).comp y hn).const_mul c)
  have hγ : (gammaMeasure a 1).restrict (Ioi 0) = gammaMeasure a 1 :=
    Measure.restrict_eq_self_of_ae_mem (gammaMeasure_ae_pos a)
  have hΓ : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hmap : (inverseGammaMeasure a).map (fun x ↦ Real.log (c * x)) = (gammaMeasure a 1).map g := by
    unfold inverseGammaMeasure
    rw [Measure.map_map (by fun_prop) measurable_inv]
    rfl
  rw [hmap]
  apply Measure.ext
  intro s hs
  let f : ℝ → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, lintegral_map hf hg]
  change (∫⁻ x, (f ∘ g) x ∂gammaMeasure a 1) = _
  rw [← hγ, gammaMeasure, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ hΓ (hf.comp hg)]
  change (∫⁻ x in Ioi 0, gammaPDF a 1 x * f (g x)) = _
  have hsubst := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
    (fun y _ ↦ (hderiv y).hasDerivWithinAt) (hanti.antitoneOn _) (fun x ↦ gammaPDF a 1 x * f (g x))
  rw [hrange, Measure.restrict_univ] at hsubst
  rw [hsubst, ← lintegral_indicator_one hs,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_logInverseGammaDensity _ _) hf]
  apply lintegral_congr
  intro y
  rw [he, neg_neg, ← mul_assoc, logInverseGammaDensity_substitution hc]
  rfl

end HalfSpaceKPZ.Polymer
