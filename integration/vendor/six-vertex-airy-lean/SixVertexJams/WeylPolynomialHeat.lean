import SixVertexJams.WeylHeatIntegral
import SixVertexJams.VandermondeHarmonic
import SixVertexJams.GaussianHeatDensity
import SixVertexJams.DysonMotionMeasure

namespace SixVertexJams.Dyson

open Set MeasureTheory Brownian MvPolynomial Matrix
open scoped BigOperators ENNReal

noncomputable section

/-- Polynomial Gaussian evolution conjugated by the Vandermonde gives
the normalized chamber heat integral. -/
theorem integral_normalizedHeatKernel_mul_polynomial {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (hx : Function.Injective x) (p : MvPolynomial (Fin n) ℝ)
    (hSym : ∀ (σ : Equiv.Perm (Fin n)) z, eval (z ∘ σ) p = eval z p) :
    (∫ z in strictChamber n, normalizedHeatKernel t x z * (Matrix.vandermonde z).det ^ 2 * eval z p) =
      gaussianPolynomialShift (vandermondePolynomial n * p) x (Real.sqrt t) / (Matrix.vandermonde x).det := by
  have hV := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hI := integrable_heatDensity_mul_eval (vandermondePolynomial n * p) x ht
  have h₀ : Integrable (fun z : Fin n → ℝ =>
      (∏ i, heatDensity t (z i - x i)) * (Matrix.vandermonde z).det * eval z p) volume := by
    simpa only [independentHeatDensity, map_mul, eval_vandermondePolynomial, ← mul_assoc] using hI
  have hC := integral_strictChamber_heatDet_mul_vandermonde t x (fun z => eval z p) hSym h₀
  have hR := (gaussianPolynomialShift_eq_integral_heatDensity (vandermondePolynomial n * p) x ht).symm
  simp only [independentHeatDensity, map_mul, eval_vandermondePolynomial, ← mul_assoc] at hR
  apply (eq_div_iff hV).2
  rw [mul_comm _ (Matrix.vandermonde x).det, ← integral_const_mul]
  calc
    _ = ∫ z in strictChamber n, (heatMatrix t x z).det * (Matrix.vandermonde z).det * eval z p := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      dsimp only
      rw [det_heatMatrix_eq_vandermonde ht.ne']
      ring
    _ = _ := hC.trans hR

/-- The harmonic Vandermonde is fixed by the independent heat semigroup. -/
theorem gaussianPolynomialShift_vandermondePolynomial {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    gaussianPolynomialShift (vandermondePolynomial n) x r = (Matrix.vandermonde x).det := by
  have hD (s : ℝ) : HasDerivAt (gaussianPolynomialShift (vandermondePolynomial n) x) 0 s := by
    simpa only [polynomialLaplacian_vandermondePolynomial, gaussianPolynomialShift_zero, mul_zero]
      using hasDerivAt_gaussianPolynomialShift (vandermondePolynomial n) x s
  have hEq := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) r 0
  simpa only [gaussianPolynomialShift_zero_scale, eval_vandermondePolynomial] using hEq

theorem integral_chamberHeatDensity_eq_one {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∫ z, chamberHeatDensity t x z ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))) = 1 := by
  have h := integral_normalizedHeatKernel_mul_polynomial ht x hx (1 : MvPolynomial (Fin n) ℝ)
    (fun _ _ => by simp)
  simpa only [chamberHeatDensity, map_one, mul_one,
    gaussianPolynomialShift_vandermondePolynomial, div_self (Matrix.det_vandermonde_ne_zero_iff.mpr hx)] using h

theorem integrable_chamberHeatDensity {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    Integrable (chamberHeatDensity t x) (((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_chamberHeatDensity_eq_one ht x hx] at hz
  exact one_ne_zero hz

theorem dysonMotionMeasure_isProbability_of_strict {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (hx : StrictMono x) : IsProbabilityMeasure (dysonMotionMeasure t ⟨x, hx.monotone⟩) := by
  constructor
  rw [dysonMotionMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ z, ENNReal.ofReal (chamberHeatDensity t x z) ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_chamberHeatDensity ht x hx.injective)
    (ae_chamberHeatDensity_nonneg ht x hx.monotone), integral_chamberHeatDensity_eq_one ht x hx.injective,
    ENNReal.ofReal_one]

theorem integrable_eval_dysonMotionMeasure {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (hx : StrictMono x) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun z => eval z p) (dysonMotionMeasure t ⟨x, hx.monotone⟩) := by
  have hxV := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  have hDet := integrable_heatDet_mul_vandermonde t x (fun z => eval z p) (fun σ => by
    have h := integrable_heatDensity_mul_eval (vandermondePolynomial n * p) (x ∘ σ) ht
    simpa only [independentHeatDensity, Function.comp_apply, map_mul, eval_vandermondePolynomial, ← mul_assoc]
      using h)
  have hW : Integrable (fun z => chamberHeatDensity t x z * eval z p)
      ((volume : Measure (Fin n → ℝ)).restrict (strictChamber n)) := by
    refine (hDet.restrict.div_const (Matrix.vandermonde x).det).congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [det_heatMatrix_eq_vandermonde ht.ne']
    unfold chamberHeatDensity
    field_simp
  unfold dysonMotionMeasure
  apply (integrable_withDensity_iff_integrable_smul'
    (ENNReal.continuous_ofReal.measurable.comp (measurable_chamberHeatDensity ht x))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  apply hW.congr
  filter_upwards [ae_chamberHeatDensity_nonneg ht x hx.monotone] with z hz
  change chamberHeatDensity t x z * eval z p = (ENNReal.ofReal (chamberHeatDensity t x z)).toReal • eval z p
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]

theorem integral_eval_dysonMotionMeasure {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (hx : StrictMono x.val) (p : MvPolynomial (Fin n) ℝ)
    (hSym : ∀ (σ : Equiv.Perm (Fin n)) z, eval (z ∘ σ) p = eval z p) :
    (∫ z, eval z p ∂dysonMotionMeasure t x) =
      gaussianPolynomialShift (vandermondePolynomial n * p) x.val (Real.sqrt t) /
        (Matrix.vandermonde x.val).det := by
  rw [integral_dysonMotionMeasure ht x]
  exact integral_normalizedHeatKernel_mul_polynomial ht x.val hx.injective p hSym

end

end SixVertexJams.Dyson
