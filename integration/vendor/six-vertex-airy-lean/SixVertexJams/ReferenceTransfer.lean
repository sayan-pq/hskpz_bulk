import Mathlib.MeasureTheory.Order.Group.Lattice
import SixVertexJams.ReferenceBounds
import SixVertexJams.ContinuousPlancherel

/-!
# Continuous reference discrepancy estimates

The two exact Fourier transforms used in (3.10), and their transfer
to the weighted discrepancy energies of Lemma 3.6.
-/

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators Polynomial

namespace SixVertexJams.Spectral.Reference

noncomputable section

/-- The real Laplace transform of a polynomial on the reference measure. -/
def realPolynomialLaplace (P : Parameters) (q : ℝ[X]) (ξ : ℝ) : ℝ :=
  ∫ x : ℝ, q.eval x * Real.exp (ξ * x) ∂referenceMeasure P

theorem realPolynomialLaplace_cast (P : Parameters) (q : ℝ[X]) (ξ : ℝ) :
    (realPolynomialLaplace P q ξ : ℂ) = polynomialLaplace P q (ξ : ℂ) := by
  unfold realPolynomialLaplace polynomialLaplace
  rw [← integral_complex_ofReal]
  push_cast
  rfl

/-- Squared norm of the monic continuous reference polynomial. -/
def realContinuousNorm (P : Parameters) (n : ℕ) : ℝ :=
  ∫ x : ℝ, (continuousOrthogonalPolynomial P n).eval x ^ 2 ∂referenceMeasure P

theorem realContinuousNorm_cast (P : Parameters) (h : P.regime ≠ .antiferroelectric) (n : ℕ) :
    (realContinuousNorm P n : ℂ) = continuousNorm P n :=
  continuousOrthogonalPolynomial_sqNorm P h n

theorem realContinuousNorm_pos (P : Parameters) (h : P.regime ≠ .antiferroelectric) (n : ℕ) :
    0 < realContinuousNorm P n := by
  have hp : 0 ≤ realContinuousNorm P n := integral_nonneg (fun x => sq_nonneg _)
  have hn : realContinuousNorm P n ≠ 0 := by
    intro hz
    have hn := realContinuousNorm_cast P h n
    rw [hz, Complex.ofReal_zero] at hn
    exact continuousNorm_ne_zero P n hn.symm
  exact lt_of_le_of_ne hp hn.symm

/-- The real exponential remainder (before multiplication by the reference density). -/
def referenceExponentialRemainder (P : Parameters) (n : ℕ) (ξ x : ℝ) : ℝ :=
  Real.exp (ξ * x) -
    ∑ j ∈ Finset.range n, (realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ /
      realContinuousNorm P j) * (continuousOrthogonalPolynomial P j).eval x

/-- Reference-weighted real functions embedded in the complex Fourier space. -/
def referenceWeighted (P : Parameters) (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((referenceDensity P x * f x : ℝ) : ℂ)

theorem continuous_referenceDensity (P : Parameters) : Continuous (referenceDensity P) := by
  unfold referenceDensity
  have hNum : Continuous (fun x : ℝ => Real.exp (alpha P * x)) := by fun_prop
  have hDen : Continuous (fun x : ℝ => 2 * Real.cosh (gamma P * x)) := by fun_prop
  exact hNum.div hDen (fun x =>
    (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.cosh_pos (gamma P * x))).ne')

theorem continuous_polynomial_eval (q : ℝ[X]) : Continuous (fun x : ℝ => q.eval x) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply continuous_finsetSum
  intro i hi
  fun_prop

theorem continuous_referenceExponentialRemainder (P : Parameters) (n : ℕ) (ξ : ℝ) :
    Continuous (referenceExponentialRemainder P n ξ) := by
  unfold referenceExponentialRemainder
  have hExp : Continuous (fun x : ℝ => Real.exp (ξ * x)) := by fun_prop
  have hTerm (j : ℕ) : Continuous (fun x : ℝ =>
      (realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ / realContinuousNorm P j) *
        (continuousOrthogonalPolynomial P j).eval x) :=
    continuous_const.mul (continuous_polynomial_eval _)
  exact hExp.sub (continuous_finsetSum (Finset.range n) fun j _ => hTerm j)

private theorem continuous_referenceWeighted (P : Parameters) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (referenceWeighted P f) :=
  Complex.continuous_ofReal.comp ((continuous_referenceDensity P).mul hf)

private theorem imag_mem_strip (P : Parameters) (y : ℝ) :
    (-(y : ℂ) * Complex.I).re ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
  simpa [Complex.mul_re] using
    (show (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus from
      ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩)

private theorem vert_mem_strip (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (y : ℝ) :
    ((ξ : ℂ) - (y : ℂ) * Complex.I).re ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
  simpa [Complex.mul_re] using hξ

theorem angularFourier_weightedPolynomial (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (q : ℝ[X]) (y : ℝ) :
    angularFourier (referenceWeighted P fun x => q.eval x) y =
      polynomialLaplace P q (-(y : ℂ) * Complex.I) := by
  unfold angularFourier polynomialLaplace
  rw [integral_referenceMeasure, baseMeasure, if_neg h]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [referenceWeighted, Complex.ofReal_mul, Complex.real_smul]
  ring

theorem integrable_weightedPolynomial (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (q : ℝ[X]) :
    Integrable (referenceWeighted P fun x => q.eval x) := by
  have h0 : (0 : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
    simpa using imag_mem_strip P 0
  have hI : Integrable (fun x : ℝ => ((q.eval x : ℝ) : ℂ)) (referenceMeasure P) := by
    simpa only [pow_zero, one_mul, zero_mul, Complex.exp_zero, mul_one] using
      integrable_polynomialReferenceMoment P q h0 0
  have hI' := (integrable_referenceMeasure_iff P _).mp hI
  rw [baseMeasure, if_neg h] at hI'
  change Integrable (fun x : ℝ => ((referenceDensity P x * q.eval x : ℝ) : ℂ))
  simpa only [Complex.ofReal_mul, Complex.real_smul] using hI'

private theorem integrable_weightedTilt (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (referenceWeighted P fun x => Real.exp (ξ * x)) := by
  have hI := (integrable_referenceMeasure_iff P _).mp (integrable_exp_referenceMeasure P hξ)
  rw [baseMeasure, if_neg h] at hI
  exact hI.ofReal

theorem angularFourier_weightedTilt (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (y : ℝ) :
    angularFourier (referenceWeighted P fun x => Real.exp (ξ * x)) y =
      continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I) := by
  rw [← complexMGF_referenceMeasure_eq_continuousKernel P h (vert_mem_strip P hξ y),
    complexMGF, integral_referenceMeasure, baseMeasure, if_neg h]
  unfold angularFourier
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [referenceWeighted, Complex.ofReal_mul, Complex.ofReal_exp, Complex.real_smul, id_eq]
  rw [sub_mul, sub_eq_add_neg, Complex.exp_add]
  ring

private theorem angularFourier_sub_finset_sum {ι : Type*} (s : Finset ι)
    {f : ℝ → ℂ} {g : ι → ℝ → ℂ} (hf : Integrable f)
    (hg : ∀ i ∈ s, Integrable (g i)) (y : ℝ) :
    angularFourier (fun x => f x - ∑ i ∈ s, g i x) y =
      angularFourier f y - ∑ i ∈ s, angularFourier (g i) y := by
  let E := fun x : ℝ => Complex.exp (-(y : ℂ) * Complex.I * x)
  have hInt {u : ℝ → ℂ} (hu : Integrable u) : Integrable (fun x => E x * u x) := by
    have hE : Continuous E := by unfold E; fun_prop
    refine hu.norm.mono' (hE.aestronglyMeasurable.mul hu.1) (.of_forall fun x => ?_)
    simp [E, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  unfold angularFourier
  simp_rw [mul_sub, Finset.mul_sum]
  rw [integral_sub (hInt hf) (integrable_finsetSum s fun i hi => hInt (hg i hi)),
    integral_finsetSum s fun i hi => hInt (hg i hi)]

private theorem angularFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    angularFourier (fun x => c * f x) y = c * angularFourier f y := by
  unfold angularFourier
  rw [← integral_const_mul]
  congr 1 with x
  ring

private theorem referenceWeighted_expRemainder_expand (P : Parameters) (n : ℕ) (ξ x : ℝ) :
    referenceWeighted P (referenceExponentialRemainder P n ξ) x =
      referenceWeighted P (fun x => Real.exp (ξ * x)) x -
        ∑ j ∈ Finset.range n,
          (realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ / realContinuousNorm P j : ℂ) *
            referenceWeighted P (fun x => (continuousOrthogonalPolynomial P j).eval x) x := by
  unfold referenceWeighted referenceExponentialRemainder
  push_cast
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem integrable_weightedReferenceExpRemainder (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (referenceWeighted P (referenceExponentialRemainder P n ξ)) := by
  rw [funext (referenceWeighted_expRemainder_expand P n ξ)]
  refine (integrable_weightedTilt P h hξ).sub (integrable_finsetSum _ fun j hj => ?_)
  exact (integrable_weightedPolynomial P h _).const_mul _

/-- Fourier transform of the weighted monic polynomial, as used in (3.10). -/
theorem angularFourier_weightedReferencePolynomial (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) (y : ℝ) :
    angularFourier (referenceWeighted P fun x => (continuousOrthogonalPolynomial P n).eval x) y =
      continuousLaplace P n (-(y : ℂ) * Complex.I) := by
  rw [angularFourier_weightedPolynomial P h,
    polynomialLaplace_continuousOrthogonalPolynomial P h n (imag_mem_strip P y)]

set_option maxHeartbeats 1000000 in
/-- Fourier transform of the weighted exponential projection remainder, as used in (3.10). -/
theorem angularFourier_weightedReferenceExpRemainder (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (y : ℝ) :
    angularFourier (referenceWeighted P (referenceExponentialRemainder P n ξ)) y =
      (continuousPhi P (ξ : ℂ) * continuousPhi P (-(y : ℂ) * Complex.I)) ^ n *
        continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I) := by
  have hξC : (ξ : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus := hξ
  have hVert : ((ξ : ℂ) + (-(y : ℂ) * Complex.I)).re ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
    simpa only [neg_mul, ← sub_eq_add_neg] using vert_mem_strip P hξ y
  let f := referenceWeighted P (fun x => Real.exp (ξ * x))
  let g (j : ℕ) (x : ℝ) : ℂ :=
    (realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ / realContinuousNorm P j : ℂ) *
      referenceWeighted P (fun x => (continuousOrthogonalPolynomial P j).eval x) x
  have hExpand : referenceWeighted P (referenceExponentialRemainder P n ξ) =
      fun x => f x - ∑ j ∈ Finset.range n, g j x :=
    funext (referenceWeighted_expRemainder_expand P n ξ)
  have hInt (j : ℕ) : Integrable (g j) :=
    (integrable_weightedPolynomial P h (continuousOrthogonalPolynomial P j)).const_mul _
  rw [hExpand, angularFourier_sub_finset_sum (Finset.range n) (f := f) (g := g)
    (integrable_weightedTilt P h hξ) (fun j _ => hInt j) y]
  have hTerm (j : ℕ) : angularFourier (g j) y =
      continuousLaplace P j (ξ : ℂ) * continuousLaplace P j (-(y : ℂ) * Complex.I) /
        continuousNorm P j := by
    dsimp only [g]
    rw [angularFourier_const_mul, angularFourier_weightedReferencePolynomial P h,
      realPolynomialLaplace_cast, realContinuousNorm_cast P h,
      polynomialLaplace_continuousOrthogonalPolynomial P h j hξC]
    ring
  simp_rw [hTerm]
  change angularFourier (referenceWeighted P (fun x => Real.exp (ξ * x))) y - _ = _
  rw [angularFourier_weightedTilt P h hξ]
  simpa only [neg_mul, ← sub_eq_add_neg] using!
    continuousKernel_residual P n hξC (imag_mem_strip P y) hVert

private theorem integrable_referenceVerticalProduct (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) (a : ℂ) :
    Integrable (fun y : ℝ => a * continuousPhi P (-(y : ℂ) * Complex.I) ^ n *
      continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)) := by
  let B := Real.sqrt (4 * kappa P ^ 2 / Real.sin (kappa P * (P.gammaPlus + ξ)) ^ 2)
  let f := fun y : ℝ => a * continuousPhi P (-(y : ℂ) * Complex.I) ^ n *
    continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)
  have hm : Measurable f := by unfold f continuousPhi continuousH continuousKernel; fun_prop
  refine ((integrable_exp_neg_abs (kappa_pos P)).const_mul (‖a‖ * B)).mono'
    hm.aestronglyMeasurable (.of_forall fun y => ?_)
  change ‖f y‖ ≤ ‖a‖ * B * Real.exp (-kappa P * |y|)
  unfold f
  simp only [norm_mul, norm_pow]
  have hPhi := pow_le_one₀ (norm_nonneg _) (continuousPhi_imag_norm_le_one P y) (n := n)
  calc
    _ ≤ (‖a‖ * 1) * (B * Real.exp (-kappa P * |y|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPhi (norm_nonneg _))
        (continuousKernel_vert_norm_le P hξ y) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem integrable_transform_weightedReferencePolynomial (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) :
    Integrable (angularFourier
      (referenceWeighted P fun x => (continuousOrthogonalPolynomial P n).eval x)) := by
  rw [funext (angularFourier_weightedReferencePolynomial P h n)]
  have h0 : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩
  simpa only [continuousLaplace, Complex.ofReal_zero, zero_sub, neg_mul] using
    integrable_referenceVerticalProduct P h0 n (continuousScale P n)

private theorem integrable_transform_weightedReferenceExpRemainder (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (angularFourier (referenceWeighted P (referenceExponentialRemainder P n ξ))) := by
  rw [funext (angularFourier_weightedReferenceExpRemainder P h n hξ)]
  simpa only [mul_pow] using
    integrable_referenceVerticalProduct P hξ n (continuousPhi P (ξ : ℂ) ^ n)

open ProjectionComparison in
theorem errorEnergy_le_angularFourier (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    {f : ℝ → ℝ} (hf : Continuous f) (hI : Integrable (referenceWeighted P f))
    (hF : Integrable (angularFourier (referenceWeighted P f))) :
    PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) f f ∧
      errorEnergy (baseMeasure P) (density P) (referenceDensity P) f ≤
        (2 * (2 * Real.pi)⁻¹) * ∫ y : ℝ, ‖angularFourier (referenceWeighted P f) y‖ ^ 2 := by
  obtain ⟨hL2, hParseval⟩ := angularFourier_plancherel hI (continuous_referenceWeighted P hf) hF
  have hPoint (x : ℝ) :
      f x * f x * |density P x - referenceDensity P x| ≤ 2 * ‖referenceWeighted P f x‖ ^ 2 := by
    calc
      _ ≤ f x * f x * (2 * referenceDensity P x ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_density_sub_reference_le_sq P x) (mul_self_nonneg _)
      _ = _ := by
        simp only [referenceWeighted, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        ring
  have hw : Measurable (fun x => |density P x - referenceDensity P x|) :=
    ((measurable_density P).sub (measurable_referenceDensity P)).abs
  rw [baseMeasure, if_neg h]
  have hi : PairIntegrable (volume : Measure ℝ) (fun x => |density P x - referenceDensity P x|) f f := by
    refine (hL2.const_mul 2).mono' ((hf.measurable.mul hf.measurable).mul
      hw).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_self_nonneg _) (abs_nonneg _))]
    exact hPoint x
  refine ⟨hi, ?_⟩
  unfold errorEnergy weightedPair
  calc
    _ ≤ ∫ x : ℝ, 2 * ‖referenceWeighted P f x‖ ^ 2 :=
      integral_mono hi (hL2.const_mul 2) hPoint
    _ = _ := by rw [integral_const_mul, hParseval, mul_assoc]

private theorem continuousScale_cast_re (P : Parameters) (n : ℕ) :
    ((continuousScale P n).re : ℂ) = continuousScale P n := by
  have h : continuousScale P n = (((n.factorial : ℝ) /
      (Real.sin (kappa P * P.gammaPlus) / kappa P) ^ n : ℝ) : ℂ) := by
    unfold continuousScale continuousH
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

theorem realContinuousNorm_eq_scale_sq (P : Parameters) (h : P.regime ≠ .antiferroelectric) (n : ℕ) :
    realContinuousNorm P n = ‖continuousScale P n‖ ^ 2 * (continuousKernel P 0).re := by
  have hs := congrArg Complex.re (realContinuousNorm_cast P h n)
  rw [Complex.ofReal_re] at hs
  rw [hs, continuousNorm, ← continuousScale_cast_re P n]
  simp only [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem squared_transform_polynomial (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) (y : ℝ) :
    ‖angularFourier (referenceWeighted P fun x => (continuousOrthogonalPolynomial P n).eval x) y‖ ^ 2 =
      ‖continuousScale P n‖ ^ 2 *
        (‖continuousPhi P (-(y : ℂ) * Complex.I)‖ ^ (2 * n) *
          ‖continuousKernel P ((0 : ℝ) - (y : ℂ) * Complex.I)‖ ^ 2) := by
  rw [angularFourier_weightedReferencePolynomial P h]
  simp only [continuousLaplace, norm_mul, norm_pow, mul_pow, ← pow_mul, Complex.ofReal_zero,
    zero_sub, neg_mul]
  rw [Nat.mul_comm n 2]
  ring

private theorem squared_transform_exponential (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (y : ℝ) :
    ‖angularFourier (referenceWeighted P (referenceExponentialRemainder P n ξ)) y‖ ^ 2 =
      ‖continuousPhi P (ξ : ℂ)‖ ^ (2 * n) *
        (‖continuousPhi P (-(y : ℂ) * Complex.I)‖ ^ (2 * n) *
          ‖continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)‖ ^ 2) := by
  rw [angularFourier_weightedReferenceExpRemainder P h n hξ]
  simp only [norm_mul, norm_pow, mul_pow, ← pow_mul]
  rw [Nat.mul_comm n 2]
  ring

open ProjectionComparison in
/-- Both weighted discrepancy bounds in (3.10) for regimes D and C. -/
theorem continuous_referenceEnergy_bounds (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (S : Set ℝ) (hS : IsCompact S) (hSub : S ⊆ Ioo (-P.gammaPlus) P.gammaMinus) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → (
      let p := fun x : ℝ => (continuousOrthogonalPolynomial P n).eval x
      PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) p p ∧
        errorEnergy (baseMeasure P) (density P) (referenceDensity P) p ≤
          (C / (n : ℝ)) * realContinuousNorm P n) ∧
      ∀ ξ ∈ insert 0 S, (
        let e := referenceExponentialRemainder P n ξ
        PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) e e ∧
          errorEnergy (baseMeasure P) (density P) (referenceDensity P) e ≤
            (C / (n : ℝ)) * ‖continuousPhi P (ξ : ℂ)‖ ^ (2 * n)) := by
  obtain ⟨L, hL, hL2⟩ := continuousKernel_L2_bound P S hS hSub
  obtain ⟨B, hB, hK⟩ := continuousKernel_uniform_real P S hS hSub
  let A := 2 * (2 * Real.pi)⁻¹
  have hA : 0 < A := by unfold A; positivity
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let C := A * L * B
  have hC : 0 < C := mul_pos (mul_pos hA hL) hB'
  have h0 : 0 ∈ insert (0 : ℝ) S := mem_insert _ _
  have hK0 : B⁻¹ ≤ (continuousKernel P 0).re := by simpa only [Complex.ofReal_zero] using (hK 0 h0).1
  refine ⟨C, hC, fun n hn => ⟨?_, fun ξ hξ => ?_⟩⟩
  · dsimp only
    let p := fun x : ℝ => (continuousOrthogonalPolynomial P n).eval x
    obtain ⟨hInt, hBound⟩ := errorEnergy_le_angularFourier P h (continuous_polynomial_eval _)
      (integrable_weightedPolynomial P h _) (integrable_transform_weightedReferencePolynomial P h n)
    refine ⟨hInt, ?_⟩
    have hScale : ‖continuousScale P n‖ ^ 2 ≤ B * realContinuousNorm P n := by
      rw [mul_comm]
      apply (div_le_iff₀ hB').mp
      rw [div_eq_mul_inv, realContinuousNorm_eq_scale_sq P h]
      exact mul_le_mul_of_nonneg_left hK0 (sq_nonneg _)
    have hBound' := hBound
    simp_rw [squared_transform_polynomial P h n, integral_const_mul] at hBound'
    change errorEnergy (baseMeasure P) (density P) (referenceDensity P) p ≤ _
    calc
      _ ≤ A * (‖continuousScale P n‖ ^ 2 * (L / (n : ℝ))) := by
        apply hBound'.trans
        apply mul_le_mul_of_nonneg_left _ hA.le
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (hL2 0 h0 n hn).2
      _ ≤ A * ((B * realContinuousNorm P n) * (L / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScale (by positivity)) hA.le
      _ = _ := by unfold C; ring
  · dsimp only
    have hZero : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
      ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩
    have hξ' : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
      insert_subset hZero hSub hξ
    obtain ⟨hInt, hBound⟩ := errorEnergy_le_angularFourier P h (continuous_referenceExponentialRemainder P n ξ)
      (integrable_weightedReferenceExpRemainder P h n hξ')
      (integrable_transform_weightedReferenceExpRemainder P h n hξ')
    refine ⟨hInt, ?_⟩
    simp_rw [squared_transform_exponential P h n hξ', integral_const_mul] at hBound
    calc
      _ ≤ A * (‖continuousPhi P (ξ : ℂ)‖ ^ (2 * n) * (L / (n : ℝ))) := by
        apply hBound.trans
        apply mul_le_mul_of_nonneg_left _ hA.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hL2 ξ hξ n hn).2
      _ = (A * L / (n : ℝ)) * ‖continuousPhi P (ξ : ℂ)‖ ^ (2 * n) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact le_mul_of_one_le_right (mul_nonneg hA.le hL.le) hB

end

end SixVertexJams.Spectral.Reference
