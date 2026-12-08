import AHMeasureCompat
import SixVertexJams.ReferenceThetaBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Parseval on the even lattice

Absolute summability justifies expansion of the squared transform and
integration of the resulting double series. The measure on the lattice
assigns mass two to each site, as in the antiferroelectric base measure.
-/

namespace SixVertexJams.Spectral.Reference

open Complex Set MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

def afFourierInterval : Set ℝ := Icc (-Real.pi / 2) (Real.pi / 2)

theorem afFourierInterval_real_volume : (volume : Measure ℝ).real afFourierInterval = Real.pi := by
  rw [afFourierInterval, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

def latticeFourierTerm (a : ℤ → ℂ) (j : ℤ) (y : ℝ) : ℂ :=
  a j * Complex.exp (-(2 * (j : ℂ) * (y : ℂ) * I))

def latticeFourier (a : ℤ → ℂ) (y : ℝ) : ℂ := ∑' j : ℤ, latticeFourierTerm a j y

private theorem norm_latticeFourierTerm (a : ℤ → ℂ) (j : ℤ) (y : ℝ) :
    ‖latticeFourierTerm a j y‖ = ‖a j‖ := by
  simp [latticeFourierTerm, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem integral_exp_int_frequency (j : ℤ) :
    (∫ y in afFourierInterval, Complex.exp (2 * (j : ℂ) * (y : ℂ) * I)) =
      if j = 0 then (Real.pi : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst j
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, if_true]
    rw [setIntegral_const, afFourierInterval_real_volume, Complex.real_smul, mul_one]
  have hTwo : (2 : ℂ) ≠ 0 := by norm_num
  let c : ℂ := 2 * (j : ℂ) * I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hTwo (Int.cast_ne_zero.mpr hj)) Complex.I_ne_zero
  have hArg (y : ℝ) : 2 * (j : ℂ) * (y : ℂ) * I = c * y := by dsimp [c]; ring
  simp_rw [hArg]
  rw [if_neg hj, afFourierInterval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hD (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c) (Complex.exp (c * x)) x := by
    have h := ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).const_mul c)).div_const c
    simpa only [Function.comp_def, mul_one, mul_div_cancel_right₀ _ hc] using! h.comp_ofReal
  have hCont : Continuous (fun x : ℝ => Complex.exp (c * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) (hCont.intervalIntegrable ..)]
  have hEnd : Complex.exp (c * ((Real.pi / 2 : ℝ) : ℂ)) =
      Complex.exp (c * ((-Real.pi / 2 : ℝ) : ℂ)) := by
    rw [show c * ((Real.pi / 2 : ℝ) : ℂ) =
      c * ((-Real.pi / 2 : ℝ) : ℂ) + (j : ℂ) * (2 * (Real.pi : ℂ) * I) by
        dsimp [c]
        push_cast
        ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hEnd, sub_self]

private theorem integral_latticeFourier_pair (a : ℤ → ℂ) (j k : ℤ) :
    (∫ y in afFourierInterval, latticeFourierTerm a j y * conj (latticeFourierTerm a k y)) =
      if j = k then (Real.pi : ℂ) * (‖a j‖ ^ 2 : ℝ) else 0 := by
  have hPoint (y : ℝ) : latticeFourierTerm a j y * conj (latticeFourierTerm a k y) =
      (a j * conj (a k)) * Complex.exp (2 * ((k - j : ℤ) : ℂ) * (y : ℂ) * I) := by
    unfold latticeFourierTerm
    simp only [map_mul, ← Complex.exp_conj, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Int.cast_sub, map_intCast]
    rw [show a j * cexp (-(2 * (j : ℂ) * (y : ℂ) * I)) *
        (conj (a k) * cexp (-(2 * (k : ℂ) * (y : ℂ) * -I))) =
        (a j * conj (a k)) * (cexp (-(2 * (j : ℂ) * (y : ℂ) * I)) *
          cexp (-(2 * (k : ℂ) * (y : ℂ) * -I))) by ring, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hPoint]
  rw [integral_const_mul, integral_exp_int_frequency]
  by_cases h : j = k
  · subst k
    rw [if_pos rfl, sub_self, if_pos rfl, Complex.mul_conj', Complex.ofReal_pow, mul_comm]
  · rw [if_neg h, if_neg (sub_ne_zero.mpr (Ne.symm h)), mul_zero]

/-- Parseval for absolutely summable even-lattice Fourier coefficients. -/
theorem af_lattice_parseval (a : ℤ → ℂ) (ha : Summable fun j => ‖a j‖) :
    (∫ y in afFourierInterval, ‖latticeFourier a y‖ ^ 2) = Real.pi * ∑' j : ℤ, ‖a j‖ ^ 2 := by
  let T := afFourierInterval
  let f := fun (p : ℤ × ℤ) (y : ℝ) =>
    latticeFourierTerm a p.1 y * conj (latticeFourierTerm a p.2 y)
  have hF (p : ℤ × ℤ) : Continuous (f p) := by
    unfold f latticeFourierTerm
    fun_prop
  have hFI (p : ℤ × ℤ) : IntegrableOn (f p) T :=
    (hF p).continuousOn.integrableOn_compact isCompact_Icc
  have hPM : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * ‖a p.2‖) :=
    ha.mul_of_nonneg ha (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hFNorm (p : ℤ × ℤ) (y : ℝ) : ‖f p y‖ = ‖a p.1‖ * ‖a p.2‖ := by
    simp only [f, norm_mul, Complex.norm_conj, norm_latticeFourierTerm]
  have hSI : Summable (fun p : ℤ × ℤ => ∫ y in T, ‖f p y‖) := by
    simp_rw [hFNorm, setIntegral_const, smul_eq_mul]
    exact hPM.mul_left _
  have hPoint (y : ℝ) : ((‖latticeFourier a y‖ ^ 2 : ℝ) : ℂ) =
      (∑' p : ℤ × ℤ, f p y) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', latticeFourier, conj_tsum]
    apply tsum_mul_tsum_of_summable_norm
    · simpa only [norm_latticeFourierTerm] using ha
    · simpa only [Complex.norm_conj, norm_latticeFourierTerm] using ha
  have hSdiag : Summable (fun p : ℤ × ℤ => ∫ y in T, f p y) :=
    (hasSum_integral_of_summable_integral_norm hFI hSI).summable
  have hDiag : ∑' p : ℤ × ℤ, ∫ y in T, f p y =
      ∑' j : ℤ, (Real.pi : ℂ) * (‖a j‖ ^ 2 : ℝ) := by
    rw [hSdiag.tsum_prod]
    apply tsum_congr
    intro j
    have hPair (k : ℤ) : (∫ y in T, f (j, k) y) =
        if j = k then (Real.pi : ℂ) * (‖a j‖ ^ 2 : ℝ) else 0 :=
      integral_latticeFourier_pair a j k
    simp_rw [hPair]
    simp_rw [eq_comm (a := j)]
    exact tsum_ite_eq j _
  apply Complex.ofReal_injective
  calc
    _ = ∫ y in T, ∑' p : ℤ × ℤ, f p y := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall hPoint)
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hFI hSI, hDiag, tsum_mul_left,
        Complex.ofReal_mul, ← Complex.ofReal_tsum]

private theorem integrable_evenSite_count {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (P : Parameters)
    (h : P.regime = .antiferroelectric) {f : ℝ → E}
    (hm : Measurable f) (hf : Integrable f (baseMeasure P)) :
    Integrable (fun j => f (evenSite j)) (Measure.count : Measure ℤ) := by
  rw [baseMeasure, if_pos h, integrable_smul_measure (by norm_num) (by simp)] at hf
  exact (integrable_map_measure hm.aestronglyMeasurable measurable_evenSite.aemeasurable).mp hf

private theorem integrable_count_sum_sq {a : ℤ → ℝ} (ha : Integrable a Measure.count) :
    Integrable (fun j => a j ^ 2) Measure.count := by
  have hs := integrable_count_iff.mp ha
  have hp := hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let d : ℤ → ℤ × ℤ := fun j => (j, j)
  have hd : Function.Injective d := fun _ _ h => congrArg Prod.fst h
  apply integrable_count_iff.mpr
  have hS := hp.comp_injective hd
  change Summable (fun j => ‖a j‖ * ‖a j‖) at hS
  simpa only [norm_pow, pow_two, norm_mul] using hS

theorem af_integrable_sq_baseMeasure (P : Parameters) (h : P.regime = .antiferroelectric)
    (f : ℝ → ℝ) (hm : Measurable f) (hf : Integrable f (baseMeasure P)) :
    Integrable (fun x => f x ^ 2) (baseMeasure P) := by
  rw [baseMeasure, if_pos h, integrable_smul_measure (by norm_num) (by simp)]
  exact (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable measurable_evenSite.aemeasurable).mpr
    (integrable_count_sum_sq (integrable_evenSite_count P h hm hf))

/-- The Fourier transform relative to the paper's common base measure. -/
def baseFourier (P : Parameters) (f : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp (-(y : ℂ) * (x : ℂ) * I) ∂baseMeasure P

theorem af_baseFourier_eq_latticeFourier (P : Parameters) (h : P.regime = .antiferroelectric)
    (f : ℝ → ℝ) (hm : Measurable f) (hf : Integrable f (baseMeasure P)) (y : ℝ) :
    baseFourier P f y = latticeFourier (fun j => 2 * (f (evenSite j) : ℂ)) y := by
  let g := fun x : ℝ => (f x : ℂ) * Complex.exp (-(y : ℂ) * (x : ℂ) * I)
  have hgM : Measurable g := (Complex.continuous_ofReal.measurable.comp hm).mul (by fun_prop)
  have hg : Integrable g (baseMeasure P) := hf.norm.mono' hgM.aestronglyMeasurable
    (.of_forall fun x => by
      dsimp [g]
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])
  have hIc := integrable_evenSite_count P h hgM hg
  change (∫ x, g x ∂baseMeasure P) = _
  rw [baseMeasure, if_pos h, integral_smul_measure,
    integral_map measurable_evenSite.aemeasurable hgM.aestronglyMeasurable, integral_countable hIc]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, ENNReal.toReal_ofNat, one_smul,
    Complex.real_smul, Complex.ofReal_ofNat, latticeFourier, ← tsum_mul_left]
  apply tsum_congr
  intro j
  unfold latticeFourierTerm g
  have hE : -(y : ℂ) * ((evenSite j : ℝ) : ℂ) * I = -(2 * (j : ℂ) * (y : ℂ) * I) := by
    unfold evenSite
    push_cast
    ring
  rw [hE]
  ring

/-- Parseval with the exact mass-two normalization of (dm) in regime AF. -/
theorem af_baseFourier_parseval (P : Parameters) (h : P.regime = .antiferroelectric)
    (f : ℝ → ℝ) (hm : Measurable f) (hf : Integrable f (baseMeasure P)) :
    (∫ x, f x ^ 2 ∂baseMeasure P) =
      (∫ y in afFourierInterval, ‖baseFourier P f y‖ ^ 2) / (2 * Real.pi) := by
  let a := fun j : ℤ => (2 : ℂ) * (f (evenSite j) : ℂ)
  have hIc := integrable_evenSite_count P h hm hf
  have ha : Summable (fun j => ‖a j‖) := by
    have hs := (integrable_count_iff.mp hIc).mul_left 2
    simpa only [a, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real] using hs
  have hIc₂ := integrable_count_sum_sq hIc
  simp_rw [af_baseFourier_eq_latticeFourier P h f hm hf]
  rw [af_lattice_parseval a ha, baseMeasure, if_pos h, integral_smul_measure,
    integral_map measurable_evenSite.aemeasurable (hm.pow_const 2).aestronglyMeasurable, integral_countable hIc₂]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    smul_eq_mul]
  have h : ∀ j : ℤ, ‖a j‖ ^ 2 = 4 * f (evenSite j) ^ 2 := by
    intro j
    simp only [a, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    norm_num
  simp_rw [h, tsum_mul_left]
  field_simp [Real.pi_ne_zero]
  ring

end

end SixVertexJams.Spectral.Reference
