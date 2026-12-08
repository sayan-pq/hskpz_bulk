import SixVertexJams.ReferenceMeasure
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Reference measure Laplace transform in the continuous regimes

The logistic coordinate sends Lebesgue's whole real line to the interval
in Euler's beta integral. This gives the reference transform on the full
open complex strip in the disordered and critical regimes.
-/

open MeasureTheory Set

namespace SixVertexJams.Spectral.Reference

noncomputable section

/-- The reciprocal reference scale. -/
def kappa (P : Parameters) : ℝ :=
  Real.pi / (2 * gamma P)

/-- The reference density multiplied by a complex Laplace tilt. -/
def tiltedReferenceDensity (P : Parameters) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z * x) * (referenceDensity P x : ℂ)

/-- The elementary reference kernel in the continuous regimes, where the
Jacobi nome in (3.3) is zero. -/
def continuousKernel (P : Parameters) (z : ℂ) : ℂ :=
  (kappa P : ℂ) / Complex.sin ((kappa P : ℂ) * ((P.gammaPlus : ℂ) + z))

theorem kappa_pos (P : Parameters) : 0 < kappa P :=
  div_pos Real.pi_pos (mul_pos (by norm_num) (gamma_pos P))

theorem referenceDensity_eq_logistic (P : Parameters) (x : ℝ) :
    referenceDensity P x = Real.exp (P.gammaPlus * x) / (1 + Real.exp (2 * gamma P * x)) := by
  have hsum : alpha P + gamma P = P.gammaPlus := by unfold alpha gamma; ring
  have hcosh : 2 * Real.cosh (gamma P * x) * Real.exp (gamma P * x) =
      1 + Real.exp (2 * gamma P * x) := by
    rw [Real.cosh_eq]
    have hp : Real.exp (gamma P * x) * Real.exp (gamma P * x) =
        Real.exp (2 * gamma P * x) := by rw [← Real.exp_add]; congr 1; ring
    have hm : Real.exp (-(gamma P * x)) * Real.exp (gamma P * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show 2 * ((Real.exp (gamma P * x) + Real.exp (-(gamma P * x))) / 2) =
      Real.exp (gamma P * x) + Real.exp (-(gamma P * x)) by ring, add_mul, hp, hm, add_comm]
  have hexp : Real.exp (alpha P * x) * Real.exp (gamma P * x) = Real.exp (P.gammaPlus * x) := by
    rw [← Real.exp_add, ← add_mul, hsum]
  rw [referenceDensity, ← hexp, ← hcosh, mul_div_mul_right _ _ (Real.exp_pos _).ne']

private def logistic (r x : ℝ) : ℝ :=
  Real.exp (r * x) / (1 + Real.exp (r * x))

private def logisticDeriv (r x : ℝ) : ℝ :=
  r * Real.exp (r * x) / (1 + Real.exp (r * x)) ^ 2

private theorem one_sub_logistic (r x : ℝ) :
    1 - logistic r x = (1 + Real.exp (r * x))⁻¹ := by
  unfold logistic
  field_simp
  ring

private theorem logistic_mem_Ioo (r x : ℝ) : logistic r x ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · unfold logistic
    positivity
  · unfold logistic
    apply (div_lt_one (by positivity)).2
    linarith

private theorem logistic_hasDerivAt (r x : ℝ) :
    HasDerivAt (logistic r) (logisticDeriv r x) x := by
  have hinner : HasDerivAt (fun t : ℝ => r * t) r x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul r
  have hexp := hinner.exp
  have hd := hexp.div (hexp.const_add 1) (by positivity)
  convert hd using 1
  · rfl
  · unfold logisticDeriv
    ring

private theorem logistic_image {r : ℝ} (hr : 0 < r) :
    logistic r '' univ = Ioo (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨x, -, rfl⟩
    exact logistic_mem_Ioo r x
  · intro ht
    have ht' : 0 < 1 - t := sub_pos.mpr ht.2
    refine ⟨Real.log (t / (1 - t)) / r, trivial, ?_⟩
    unfold logistic
    rw [show r * (Real.log (t / (1 - t)) / r) = Real.log (t / (1 - t)) by
      field_simp [hr.ne'], Real.exp_log (div_pos ht.1 ht')]
    have hD : 1 + t / (1 - t) = 1 / (1 - t) := by
      field_simp [ht'.ne']
      ring
    rw [hD]
    field_simp [ht'.ne']

private def betaIntegrand (p : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (p - 1) * (1 - (t : ℂ)) ^ ((1 - p) - 1)

private theorem logistic_jacobian (r x : ℝ) (p : ℂ) :
    logisticDeriv r x • betaIntegrand p (logistic r x) =
      (r : ℂ) * (Complex.exp (p * (r : ℂ) * x) / (1 + Complex.exp ((r : ℂ) * x))) := by
  let D := 1 + Real.exp (r * x)
  have hD : 0 < D := by dsimp [D]; positivity
  have ht := logistic_mem_Ioo r x
  have h1 : 0 < 1 - logistic r x := sub_pos.mpr ht.2
  have htLog : Real.log (logistic r x) = r * x - Real.log D := by
    unfold logistic
    rw [Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_exp]
  have h1Log : Real.log (1 - logistic r x) = -Real.log D := by
    rw [one_sub_logistic, Real.log_inv]
  have hLog :
      Complex.log (logistic r x : ℂ) * (p - 1) +
        Complex.log (1 - (logistic r x : ℂ)) * ((1 - p) - 1) =
        (p - 1) * (r : ℂ) * x + (Real.log D : ℂ) := by
    rw [← Complex.ofReal_log ht.1.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log h1.le, htLog, h1Log]
    push_cast
    ring
  have hDen : (D : ℂ) = 1 + Complex.exp ((r : ℂ) * x) := by
    dsimp [D]
    push_cast
    rfl
  have h1ne : (1 - (logistic r x : ℂ)) ≠ 0 := by
    exact_mod_cast h1.ne'
  have he : Complex.exp ((r : ℂ) * x) * Complex.exp ((p - 1) * (r : ℂ) * x) =
      Complex.exp (p * (r : ℂ) * x) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.real_smul, betaIntegrand,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne'),
    Complex.cpow_def_of_ne_zero h1ne, ← Complex.exp_add, hLog, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log hD, ← hDen]
  have hDeriv : logisticDeriv r x = r * Real.exp (r * x) / D ^ 2 := rfl
  rw [hDeriv]
  push_cast
  rw [show (r : ℂ) * Complex.exp ((r : ℂ) * x) / (D : ℂ) ^ 2 *
    (Complex.exp ((p - 1) * (r : ℂ) * x) * D) =
      (r : ℂ) * (Complex.exp ((r : ℂ) * x) * Complex.exp ((p - 1) * (r : ℂ) * x)) /
        (D : ℂ) by field_simp [Complex.ofReal_ne_zero.mpr hD.ne'], he, mul_div_assoc]

private theorem Ioc_zero_one_ae_eq_Ioo :
    Ioc (0 : ℝ) 1 =ᵐ[(volume : Measure ℝ)] Ioo 0 1 := by
  have hOne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [hOne] with x hx
  change (0 < x ∧ x ≤ 1) ↔ (0 < x ∧ x < 1)
  rw [show x < 1 ↔ x ≤ 1 from ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩]

private theorem betaIntegral_eq_logistic {r : ℝ} (hr : 0 < r) {p : ℂ}
    (hp : p.re ∈ Ioo (0 : ℝ) 1) :
    let f := fun x : ℝ => Complex.exp (p * (r : ℂ) * x) /
      (1 + Complex.exp ((r : ℂ) * x))
    Integrable f ∧ (∫ x : ℝ, f x) = Complex.betaIntegral p (1 - p) / (r : ℂ) := by
  dsimp only
  let f := fun x : ℝ => Complex.exp (p * (r : ℂ) * x) /
    (1 + Complex.exp ((r : ℂ) * x))
  let b := betaIntegrand p
  have hp' : 0 < (1 - p).re := by simpa only [Complex.sub_re, Complex.one_re, sub_pos] using hp.2
  have hIntBeta : IntegrableOn b (Ioo 0 1) :=
    (Complex.betaIntegral_convergent hp.1 hp').1.mono_set Ioo_subset_Ioc_self
  have hIntBetaEq : (∫ t in Ioo (0 : ℝ) 1, b t) = Complex.betaIntegral p (1 - p) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_set Ioc_zero_one_ae_eq_Ioo.symm
  have hDeriv (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (logistic r) (logisticDeriv r x) univ x :=
    (logistic_hasDerivAt r x).hasDerivWithinAt
  have hInj : InjOn (logistic r) univ := by
    apply (strictMono_of_hasDerivAt_pos (logistic_hasDerivAt r) ?_).injective.injOn
    intro x
    unfold logisticDeriv
    positivity
  have hPoint (x : ℝ) : |logisticDeriv r x| • b (logistic r x) = (r : ℂ) * f x := by
    rw [abs_of_pos (show 0 < logisticDeriv r x by unfold logisticDeriv; positivity)]
    exact logistic_jacobian r x p
  have hJ := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hDeriv hInj b
  rw [logistic_image hr, integrableOn_univ] at hJ
  have hIntScaled : Integrable (fun x => (r : ℂ) * f x) :=
    (hJ.mp hIntBeta).congr (Filter.Eventually.of_forall hPoint)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨?_, ?_⟩
  · have hCancel (x : ℝ) : (r : ℂ)⁻¹ * ((r : ℂ) * f x) = f x := by
      rw [← mul_assoc, inv_mul_cancel₀ hrC, one_mul]
    exact (hIntScaled.const_mul (r : ℂ)⁻¹).congr (Filter.Eventually.of_forall hCancel)
  · have hI := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hDeriv hInj b
    rw [logistic_image hr, hIntBetaEq, setIntegral_univ, integral_congr_ae
      (Filter.Eventually.of_forall hPoint), integral_const_mul] at hI
    exact (eq_div_iff hrC).2 (by rw [mul_comm]; exact hI.symm)

/-- Lemma 3.2 in regimes D and C, continuously on the entire defining strip.
The logistic substitution also proves integrability of the tilted density. -/
theorem continuous_reference_laplace (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (tiltedReferenceDensity P z) ∧
      (∫ x : ℝ, tiltedReferenceDensity P z x) = continuousKernel P z := by
  let r := 2 * gamma P
  have hr : 0 < r := by dsimp [r]; linarith [gamma_pos P]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrCast : (r : ℂ) = 2 * (gamma P : ℂ) := by dsimp [r]; push_cast; rfl
  have hrEq : r = P.gammaMinus + P.gammaPlus := by dsimp [r, gamma]; ring
  let p := ((P.gammaPlus : ℂ) + z) / (r : ℂ)
  have hp : p.re ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [p]
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]
    constructor
    · exact div_pos (by linarith [hz.1]) hr
    · exact (div_lt_one hr).2 (by rw [hrEq]; linarith [hz.2])
  have hPoint (x : ℝ) : tiltedReferenceDensity P z x =
      Complex.exp (p * (r : ℂ) * x) / (1 + Complex.exp ((r : ℂ) * x)) := by
    rw [tiltedReferenceDensity, referenceDensity_eq_logistic]
    push_cast
    rw [← mul_div_assoc, ← Complex.exp_add, ← hrCast]
    dsimp only [p]
    rw [div_mul_cancel₀ _ hrC]
    congr 2
    ring
  have hL := betaIntegral_eq_logistic hr hp
  dsimp only at hL
  constructor
  · exact hL.1.congr (Filter.Eventually.of_forall fun x => (hPoint x).symm)
  · rw [integral_congr_ae (Filter.Eventually.of_forall hPoint), hL.2]
    have hp' : 0 < (1 - p).re := by simpa only [Complex.sub_re, Complex.one_re, sub_pos] using hp.2
    have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral hp.1 hp'
    rw [show p + (1 - p) = 1 by ring, Complex.Gamma_one, one_mul,
      Complex.Gamma_mul_Gamma_one_sub] at hB
    rw [← hB]
    have hκ : (kappa P : ℂ) = (Real.pi : ℂ) / (r : ℂ) := by
      unfold kappa
      push_cast
      rw [hrCast]
    rw [continuousKernel, hκ]
    have hArg : (Real.pi : ℂ) * p = ((Real.pi : ℂ) / (r : ℂ)) * ((P.gammaPlus : ℂ) + z) := by
      dsimp [p]
      ring
    rw [hArg, div_right_comm]

end

end SixVertexJams.Spectral.Reference
