import SixVertexJams.AFParseval
import SixVertexJams.ReferenceAFOrthogonal
import SixVertexJams.ReferenceSystemProjections

/-!
# The antiferroelectric comparison energies

Parseval converts the weighted square bound of Lemma 3.1 into an integral
of the reference transforms. Proposition 3.4 and Lemma 3.5 then give the
two exponentially small discrepancy bounds in (3.10).
-/

namespace SixVertexJams.Spectral.Reference

open Complex Filter Set MeasureTheory Polynomial ProjectionComparison ProbabilityTheory
open scoped BigOperators Topology

noncomputable section

private theorem af_discrepancy_le_fourier (P : Parameters) (h : P.regime = .antiferroelectric)
    {C : ℝ}
    (hBound : ∀ x, |density P x - referenceDensity P x| ≤ C * referenceDensity P x ^ 2)
    (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun x => referenceDensity P x * f x) (baseMeasure P)) :
    PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) f f ∧
      errorEnergy (baseMeasure P) (density P) (referenceDensity P) f ≤
        C / (2 * Real.pi) *
          (∫ y in afFourierInterval, ‖baseFourier P (fun x => referenceDensity P x * f x) y‖ ^ 2) := by
  let g := fun x => referenceDensity P x * f x
  have hg : Measurable g := (measurable_referenceDensity P).mul hf
  have hSq := af_integrable_sq_baseMeasure P h g hg hi
  have hLe (x : ℝ) : f x * f x * |density P x - referenceDensity P x| ≤ C * g x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (hBound x) (mul_self_nonneg (f x))
    convert h using 1
    dsimp [g]
    ring
  have hM : Measurable (fun x => f x * f x * |density P x - referenceDensity P x|) :=
    (hf.mul hf).mul ((measurable_density P).sub (measurable_referenceDensity P)).abs
  have hI : PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) f f := by
    apply (hSq.const_mul C).mono' hM.aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_self_nonneg _) (abs_nonneg _))]
    exact hLe x
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ x, C * g x ^ 2 ∂baseMeasure P := integral_mono hI (hSq.const_mul C) hLe
    _ = _ := by
      rw [integral_const_mul, af_baseFourier_parseval P h g hg hi]
      ring

private theorem baseFourier_referenceDensity_mul (P : Parameters) (f : ℝ → ℝ) (y : ℝ) :
    baseFourier P (fun x => referenceDensity P x * f x) y =
      ∫ x, (f x : ℂ) * Complex.exp ((-(y : ℂ) * I) * (x : ℂ)) ∂referenceMeasure P := by
  rw [baseFourier, integral_referenceMeasure]
  apply integral_congr_ae (.of_forall fun x => ?_)
  simp only [Complex.ofReal_mul, Complex.real_smul, mul_assoc]
  congr 3
  ring

private theorem baseFourier_referencePolynomial (P : Parameters) (p : ℝ[X]) (y : ℝ) :
    baseFourier P (fun x => referenceDensity P x * p.eval x) y =
      polynomialLaplace P p (-(y : ℂ) * I) :=
  baseFourier_referenceDensity_mul P p.eval y

private theorem integrable_polynomial_eval_reference (P : Parameters) (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (referenceMeasure P) := by
  have h0 : (0 : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩
  simpa only [pow_zero, one_mul, zero_mul, Complex.exp_zero, mul_one, RCLike.ofReal_re, Complex.ofReal_re] using!
    (integrable_polynomialReferenceMoment P p h0 0).re

private theorem integrable_exponentialRemainder_reference {P : Parameters} (K : KernelSystem P)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (K.exponentialRemainder n ξ) (referenceMeasure P) := by
  unfold KernelSystem.exponentialRemainder
  exact (integrable_exp_referenceMeasure P hξ).sub
    (integrable_finsetSum _ fun j _ => (integrable_polynomial_eval_reference P _).const_mul _)

private theorem baseFourier_exponentialRemainder (P : Parameters) (h : P.regime = .antiferroelectric)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (y : ℝ) :
    baseFourier P (fun x => referenceDensity P x * (afKernelSystem P h).exponentialRemainder n ξ x) y =
      (afPhi P (ξ : ℂ) * afPhi P (-(y : ℂ) * I)) ^ n * afK P n ((ξ : ℂ) - (y : ℂ) * I) := by
  let K := afKernelSystem P h
  let v := -(y : ℂ) * I
  have hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
    have : v.re = 0 := by simp [v, Complex.mul_re]
    exact this.symm ▸ ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩
  have huv : ((ξ : ℂ) + v).re ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
    simpa [v, Complex.mul_re] using hξ
  have hTilt : Integrable (fun x : ℝ => Complex.exp (((ξ : ℂ) + v) * x)) (referenceMeasure P) := by
    simpa only [pow_zero, one_mul] using integrable_complexReferenceMoment P huv 0
  rw [baseFourier_referenceDensity_mul]
  change (∫ x : ℝ, ((K.exponentialRemainder n ξ x : ℝ) : ℂ) * Complex.exp (v * x) ∂referenceMeasure P) = _
  have hPoint (x : ℝ) : ((K.exponentialRemainder n ξ x : ℝ) : ℂ) * Complex.exp (v * x) =
      Complex.exp (((ξ : ℂ) + v) * x) - ∑ j ∈ Finset.range n,
        ((K.realLaplace j ξ : ℝ) : ℂ) / (K.realNorm j : ℂ) *
          ((((K.polynomial j).eval x : ℝ) : ℂ) * Complex.exp (v * x)) := by
    simp only [KernelSystem.exponentialRemainder, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_exp, sub_mul, Finset.sum_mul, mul_assoc, ← Complex.exp_add,
      add_mul]
  simp_rw [hPoint]
  have hS (j : ℕ) : Integrable (fun x : ℝ =>
      ((K.realLaplace j ξ : ℝ) : ℂ) / (K.realNorm j : ℂ) *
        ((((K.polynomial j).eval x : ℝ) : ℂ) * Complex.exp (v * x))) (referenceMeasure P) := by
    simpa only [pow_zero, one_mul] using
      (integrable_polynomialReferenceMoment P (K.polynomial j) hv 0).const_mul
        ((K.realLaplace j ξ : ℂ) / (K.realNorm j : ℂ))
  rw [integral_sub hTilt (integrable_finsetSum _ fun j _ => hS j),
    integral_finsetSum _ (fun j _ => hS j)]
  simp_rw [integral_const_mul, K.realLaplace_cast _ hξ, K.realNorm_cast]
  change complexMGF id (referenceMeasure P) ((ξ : ℂ) + v) -
      ∑ j ∈ Finset.range n, K.laplace j (ξ : ℂ) / K.norm j * polynomialLaplace P (K.polynomial j) v = _
  rw [complexMGF_referenceMeasure_eq_afK_zero P h huv]
  simp_rw [← K.polynomialLaplace_eq _ (v := (ξ : ℂ)) hξ, div_mul_eq_mul_div]
  have hE := K.polynomial_residual n
    (u := (ξ : ℂ)) (v := v) hξ hv (K.strip_proper huv)
  simp_rw [K.polynomial_sqNorm] at hE
  change _ = (afPhi P (ξ : ℂ) * afPhi P v) ^ n * afK P n ((ξ : ℂ) - (y : ℂ) * I)
  rw [show (ξ : ℂ) - (y : ℂ) * I = (ξ : ℂ) + v by dsimp [v]; ring]
  exact hE

private theorem referenceDensity_mul_integrable (P : Parameters) {f : ℝ → ℝ}
    (h : Integrable f (referenceMeasure P)) :
    Integrable (fun x => referenceDensity P x * f x) (baseMeasure P) := by
  simpa only [smul_eq_mul] using (integrable_referenceMeasure_iff P f).mp h

set_option maxHeartbeats 750000 in
/-- The two bounds of (3.10), with one uniform exponential rate in regime AF. -/
theorem af_energy_bounds (P : Parameters) (h : P.regime = .antiferroelectric)
    {S : Set ℝ} (hS : IsCompact S) (hRange : S ⊆ Ioo 0 P.gammaMinus) :
    ∃ C : ℝ, 0 < C ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
      (afKernelSystem P h).EnergyBounds S (fun n => C * r ^ (2 * n)) := by
  let K := afKernelSystem P h
  have h₀ : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩
  have hJ : IsCompact (insert 0 S) := hS.insert 0
  have hj : insert 0 S ⊆ Ioo (-P.gammaPlus) P.gammaMinus := by
    intro x hx
    rcases mem_insert_iff.mp hx with (rfl | hx)
    · exact h₀
    have h := hRange hx
    exact ⟨by linarith [h.1, P.gammaPlus_pos], h.2⟩
  obtain ⟨A, hA, hD⟩ := exists_density_comparison P
  obtain ⟨B, r, hB, hr₀, hr, hI⟩ := exists_af_imaginary_integral_bound P hJ hj
  obtain ⟨M, hM, hUM⟩ := exists_afK_real_uniform_bounds P hJ hj
  let r' := max r (1 / 2)
  let C₀ := A / (2 * Real.pi)
  let C := C₀ * B * M
  have hC : 0 < C := by dsimp [C, C₀]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hr' : r' ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _), max_lt hr (by norm_num)⟩
  refine ⟨C, hC, r', hr', ?_⟩
  intro n _hn
  have hrn : r ^ (2 * n) ≤ r' ^ (2 * n) := pow_le_pow_left₀ hr₀ (le_max_left _ _) _
  have hDensity (x : ℝ) := (hD x).2.2.1
  have hScale : ‖K.scale n‖ ^ 2 ≤ M * K.realNorm n := by
    have hLower := (hUM n 0 (mem_insert 0 S)).1
    have hOne : 1 ≤ M * (afK P n 0).re := by
      have hPos : 0 < M := zero_lt_one.trans_le hM
      have h := mul_le_mul_of_nonneg_left hLower hPos.le
      rwa [mul_inv_cancel₀ hPos.ne'] at h
    rw [K.realNorm_eq_scale_sq]
    change ‖K.scale n‖ ^ 2 ≤ M * (‖K.scale n‖ ^ 2 * (afK P n 0).re)
    calc
      _ = ‖K.scale n‖ ^ 2 * 1 := by ring
      _ ≤ ‖K.scale n‖ ^ 2 * (M * (afK P n 0).re) := mul_le_mul_of_nonneg_left hOne (sq_nonneg _)
      _ = _ := by ring
  constructor
  · let p := fun x : ℝ => (K.polynomial n).eval x
    have hm : Measurable p := by dsimp [p]; fun_prop
    have hp := referenceDensity_mul_integrable P (integrable_polynomial_eval_reference P (K.polynomial n))
    obtain ⟨hPint, hPE⟩ := af_discrepancy_le_fourier P h hDensity p hm hp
    refine ⟨hPint, hPE.trans ?_⟩
    have hPoint (y : ℝ) : ‖baseFourier P (fun x => referenceDensity P x * p x) y‖ ^ 2 =
        ‖K.scale n‖ ^ 2 *
          (‖afPhi P (-(y : ℂ) * I)‖ ^ (2 * n) * ‖afK P n (-(y : ℂ) * I)‖ ^ 2) := by
      have hz : (-(y : ℂ) * I).re ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
        simpa [Complex.mul_re] using h₀
      rw [baseFourier_referencePolynomial P (K.polynomial n), K.polynomialLaplace_eq n hz]
      change ‖K.scale n * afPhi P (-(y : ℂ) * I) ^ n * afK P n (-(y : ℂ) * I)‖ ^ 2 = _
      simp only [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm n 2]
      ring
    simp_rw [hPoint, integral_const_mul]
    have hJ0 := hI n 0 (mem_insert 0 S)
    simp only [Complex.ofReal_zero, zero_sub, ← neg_mul] at hJ0
    change C₀ * (‖K.scale n‖ ^ 2 * ∫ y in Icc (-Real.pi / 2) (Real.pi / 2),
      ‖afPhi P (-(y : ℂ) * I)‖ ^ (2 * n) * ‖afK P n (-(y : ℂ) * I)‖ ^ 2) ≤
      C * r' ^ (2 * n) * K.realNorm n
    calc
      _ ≤ C₀ * (‖K.scale n‖ ^ 2 * (B * r ^ (2 * n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ0 (sq_nonneg _)) hC₀.le
      _ ≤ C₀ * ((M * K.realNorm n) * (B * r' ^ (2 * n))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hScale (mul_le_mul_of_nonneg_left hrn hB.le) (by positivity)
            (mul_nonneg (zero_le_one.trans hM) (K.realNorm_pos n).le)) hC₀.le
      _ = _ := by dsimp only [C]; ring
  · intro ξ hξ
    let e := K.exponentialRemainder n ξ
    have heM : Measurable e := by
      unfold e KernelSystem.exponentialRemainder
      fun_prop
    have heI := referenceDensity_mul_integrable P (integrable_exponentialRemainder_reference K n (hj hξ))
    obtain ⟨hEint, hE⟩ := af_discrepancy_le_fourier P h hDensity e heM heI
    refine ⟨hEint, hE.trans ?_⟩
    have hPoint (y : ℝ) : ‖baseFourier P (fun x => referenceDensity P x * e x) y‖ ^ 2 =
        ‖afPhi P (ξ : ℂ)‖ ^ (2 * n) *
          (‖afPhi P (-(y : ℂ) * I)‖ ^ (2 * n) * ‖afK P n ((ξ : ℂ) - (y : ℂ) * I)‖ ^ 2) := by
      rw [baseFourier_exponentialRemainder P h n (hj hξ) y]
      simp only [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm n 2]
      ring
    simp_rw [hPoint, integral_const_mul]
    unfold afFourierInterval
    change C₀ * _ ≤ C * r' ^ (2 * n) * ‖afPhi P (ξ : ℂ)‖ ^ (2 * n)
    have hPow := pow_nonneg (norm_nonneg (afPhi P (ξ : ℂ))) (2 * n)
    calc
      _ ≤ C₀ * (‖afPhi P (ξ : ℂ)‖ ^ (2 * n) * (B * r ^ (2 * n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hI n ξ hξ) hPow) hC₀.le
      _ ≤ C₀ * (‖afPhi P (ξ : ℂ)‖ ^ (2 * n) * (B * (M * r' ^ (2 * n)))) := by
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        apply mul_le_mul_of_nonneg_left _ hPow
        apply mul_le_mul_of_nonneg_left _ hB.le
        exact hrn.trans (le_mul_of_one_le_left (pow_nonneg hr'.1.le _) hM)
      _ = _ := by dsimp [C]; ring

end

end SixVertexJams.Spectral.Reference
