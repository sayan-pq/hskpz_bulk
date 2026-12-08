import SixVertexJams.ReferenceComparison
import SixVertexJams.DensityDifference

/-!
# Comparison past the freezing pole

Continuous-regime Lemma 3.8. The signed-weight identity is used only for
the full pair of exponential inputs, and all other cross terms are finite
on the original one-variable strip.
-/

open MeasureTheory ProbabilityTheory Set SixVertexJams.ProjectionComparison
open scoped BigOperators

namespace SixVertexJams.Spectral

noncomputable section

/-- The continued orthogonal projection kernel of the original measure. -/
def kernelRemainder (P : Parameters) (n : ℕ) (ξ ζ : ℝ) : ℝ :=
  P.kernel (ξ + ζ) - ∑ j ∈ Finset.range n,
    orthogonalLaplace P j ξ * orthogonalLaplace P j ζ / FramedHankel.monicOrthogonalNorm P j

namespace Reference

/-- The explicit continued reference kernel in (3.7) for real tilts. -/
def continuousRejectionKernel (P : Parameters) (n : ℕ) (ξ ζ : ℝ) : ℝ :=
  ((continuousPhi P (ξ : ℂ) * continuousPhi P (ζ : ℂ)) ^ n *
    continuousKernel P ((ξ : ℂ) + (ζ : ℂ))).re

private theorem wide_positive_sine_ne_zero (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus)) (hPole : u ≠ P.gammaMinus) :
    Real.sin (kappa P * (P.gammaPlus + u)) ≠ 0 := by
  have hκ := kappa_pos P
  rcases lt_or_gt_of_ne hPole with h | h
  · apply (Real.sin_pos_of_pos_of_lt_pi (mul_pos hκ (add_pos P.gammaPlus_pos hu.1)) ?_).ne'
    rw [← kappa_mul_gamma_sum P]
    exact mul_lt_mul_of_pos_left (by linarith) hκ
  · have hArg : kappa P * (P.gammaPlus + u) =
        kappa P * (u - P.gammaMinus) + Real.pi := by
      linear_combination kappa_mul_gamma_sum P
    rw [hArg, Real.sin_add_pi, neg_ne_zero]
    apply (Real.sin_pos_of_pos_of_lt_pi (mul_pos hκ (sub_pos.mpr h)) ?_).ne'
    rw [← kappa_mul_gamma_sum P]
    exact mul_lt_mul_of_pos_left (by linarith [hu.2, P.gammaPlus_pos]) hκ

private theorem wide_positive_H_ne_zero (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus)) (hPole : u ≠ P.gammaMinus) :
    continuousH P ((P.gammaPlus : ℂ) + (u : ℂ)) ≠ 0 := by
  unfold continuousH
  have hArg : (kappa P : ℂ) * ((P.gammaPlus : ℂ) + (u : ℂ)) =
      ((kappa P * (P.gammaPlus + u) : ℝ) : ℂ) := by push_cast; rfl
  rw [hArg, ← Complex.ofReal_sin]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (wide_positive_sine_ne_zero P hu hPole))
    (Complex.ofReal_ne_zero.mpr (kappa_pos P).ne')

theorem spectral_cell_ne_zero_wide_positive (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus)) (hPole : u ≠ P.gammaMinus) :
    P.aAt u * P.bAt u ≠ 0 := by
  have hA : P.gammaMinus - u ≠ 0 := sub_ne_zero.mpr hPole.symm
  have hB : 0 < P.gammaPlus + u := add_pos P.gammaPlus_pos hu.1
  unfold Parameters.aAt Parameters.bAt
  cases hr : P.regime with
  | critical => exact mul_ne_zero hA hB.ne'
  | antiferroelectric => exact mul_ne_zero (Real.sinh_ne_zero.mpr hA) (Real.sinh_pos_iff.mpr hB).ne'
  | disordered =>
    change Real.sin (P.gammaMinus - u) * Real.sin (P.gammaPlus + u) ≠ 0
    have ha := P.gammaSum_lt_pi hr
    have hb := P.disordered_range hr
    have hw := le_max_left P.gammaMinus P.gammaPlus
    exact mul_ne_zero
      ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hu.2, P.gammaPlus_pos])
        (by linarith [hu.1, P.gammaPlus_pos])).not.mpr hA)
      (Real.sin_pos_of_pos_of_lt_pi hB (by linarith [hu.2])).ne'

theorem densityDifferenceLaplace_eq_continuousKernels (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus)) (hPole : u ≠ P.gammaMinus) :
    densityDifferenceLaplace P u = P.kernel u - (continuousKernel P (u : ℂ)).re := by
  let D := fun t : ℝ => Real.sin (kappa P * (P.gammaPlus + t))
  have hAnal (t : ℝ) : AnalyticAt ℝ D t :=
    Real.analyticAt_sin.comp (analyticAt_const.mul (analyticAt_const.add analyticAt_id))
  have hMatch (t : ℝ) (ht : t ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
      D t * mgf id (referenceMeasure P) t = kappa P := by
    have hT := congrArg Complex.re
      (complexMGF_referenceMeasure_eq_continuousKernel P h (z := (t : ℂ)) ht)
    rw [re_complexMGF_ofReal, continuousKernel_ofReal, Complex.ofReal_re] at hT
    rw [hT, mul_comm]
    have hD : D t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos (kappa_pos P) (by linarith [ht.1]))
      (by rw [← kappa_mul_gamma_sum P]; exact mul_lt_mul_of_pos_left (by linarith [ht.2]) (kappa_pos P))).ne'
    exact div_mul_cancel₀ _ hD
  have hWide : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus) :=
    ⟨by linarith [hu.1, P.gammaPlus_pos], hu.2⟩
  rw [continuousKernel_ofReal, Complex.ofReal_re]
  exact densityDifferenceLaplace_eq_kernels P (R := fun _ => kappa P) (D := D)
    (fun _ _ => analyticAt_const) (fun t _ => hAnal t) hMatch hWide
    (spectral_cell_ne_zero_wide_positive P hu hPole) (wide_positive_sine_ne_zero P hu hPole)

theorem signed_exponential_pair (P : Parameters) (ξ ζ : ℝ)
    (hWide : ξ + ζ ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus)) :
    let f := fun x : ℝ => Real.exp (ξ * x)
    let g := fun x : ℝ => Real.exp (ζ * x)
    PairIntegrable (baseMeasure P) (density P - referenceDensity P) f g ∧
      weightedPair (baseMeasure P) (density P - referenceDensity P) f g =
        densityDifferenceLaplace P (ξ + ζ) := by
  have heq (x : ℝ) : Real.exp (ξ * x) * Real.exp (ζ * x) *
      ((density P - referenceDensity P) x) = densityDifference P x * Real.exp ((ξ + ζ) * x) := by
    rw [← Real.exp_add, ← add_mul, mul_comm]
    rfl
  constructor
  · exact (integrable_densityDifference_tilt P hWide).congr (.of_forall fun x => (heq x).symm)
  · exact integral_congr_ae (.of_forall heq)

private theorem continuousRejectionKernel_eq_sum (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hu : ξ + ζ ∈ Ioo (0 : ℝ) (2 * P.gammaMinus)) (hPole : ξ + ζ ≠ P.gammaMinus) :
    continuousRejectionKernel P n ξ ζ =
      (continuousKernel P (((ξ + ζ : ℝ) : ℂ))).re -
        ∑ j ∈ Finset.range n, realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ *
          realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ζ / realContinuousNorm P j := by
  have hU := continuousH_gammaPlus_add_ne_zero P (z := (ξ : ℂ)) hξ
  have hV := continuousH_gammaPlus_add_ne_zero P (z := (ζ : ℂ)) hζ
  have hUV : continuousH P ((P.gammaPlus : ℂ) + ((ξ : ℂ) + (ζ : ℂ))) ≠ 0 := by
    simpa only [Complex.ofReal_add] using wide_positive_H_ne_zero P hu hPole
  have hR := continuousKernel_residual_of_nonzero P n hU hV hUV
  have hL (t : ℝ) (ht : t ∈ Ioo (-P.gammaPlus) P.gammaMinus) (j : ℕ) :
      (realPolynomialLaplace P (continuousOrthogonalPolynomial P j) t : ℂ) =
        continuousLaplace P j (t : ℂ) :=
    (realPolynomialLaplace_cast P _ t).trans (polynomialLaplace_continuousOrthogonalPolynomial P h j ht)
  have hK : ((continuousKernel P ((ξ : ℂ) + (ζ : ℂ))).re : ℂ) =
      continuousKernel P ((ξ : ℂ) + (ζ : ℂ)) := by
    rw [← Complex.ofReal_add, continuousKernel_ofReal, Complex.ofReal_re]
  have hR' : (((continuousKernel P ((ξ : ℂ) + (ζ : ℂ))).re -
      ∑ j ∈ Finset.range n, realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ *
        realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ζ / realContinuousNorm P j : ℝ) : ℂ) =
      (continuousPhi P (ξ : ℂ) * continuousPhi P (ζ : ℂ)) ^ n *
        continuousKernel P ((ξ : ℂ) + (ζ : ℂ)) := by
    push_cast
    simp_rw [hL ξ hξ, hL ζ hζ, realContinuousNorm_cast P h]
    rw [hK]
    exact hR
  have hp := congrArg Complex.re hR'
  simpa only [Complex.ofReal_re, continuousRejectionKernel, Complex.ofReal_add] using hp.symm

/-- The continued difference between projection kernels equals the bounded
signed-weight error expression from Lemma 3.6. -/
theorem continuousKernel_difference_eq_comparison (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) (hζ : ζ ∈ Ioo (0 : ℝ) P.gammaMinus)
    (hPole : ξ + ζ ≠ P.gammaMinus) :
    let hξ' : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
      ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
    let hζ' : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
      ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hζ.1, hζ.2⟩
    let Pf := actualExponentialProjection P n hξ'
    let Pg := actualExponentialProjection P n hζ'
    let Rf := continuousExponentialProjection P h n hξ'
    let Rg := continuousExponentialProjection P h n hζ'
    kernelRemainder P n ξ ζ - continuousRejectionKernel P n ξ ζ =
      weightedPair (baseMeasure P) (density P - referenceDensity P) Rf.residual Rg.residual -
        weightedPair (baseMeasure P) (density P) (Pf.difference Rf) (Pg.difference Rg) := by
  dsimp only
  have hξ' : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hζ' : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hζ.1, hζ.2⟩
  have hu : ξ + ζ ∈ Ioo (0 : ℝ) (2 * P.gammaMinus) :=
    ⟨add_pos hξ.1 hζ.1, by linarith [hξ.2, hζ.2]⟩
  have hWide : ξ + ζ ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus) :=
    ⟨by linarith [hu.1, P.gammaPlus_pos], hu.2⟩
  have hMix := signed_exponential_pair P ξ ζ hWide
  rw [comparison_terms_eq_signed_input_sub_components (polynomialSpace_momentSpace P n)
    (polynomialSpace_exp_input P n hξ') (polynomialSpace_exp_input P n hζ') _ _ _ _ hMix.1,
    hMix.2, densityDifferenceLaplace_eq_continuousKernels P h hu hPole,
    actualExponentialProjection_pair_components P n hξ' hζ',
    continuousExponentialProjection_pair_components P h n hξ' hζ',
    kernelRemainder, continuousRejectionKernel_eq_sum P h n hξ' hζ' hu hPole]
  ring

/-- Lemma 3.8 on compact positive tilts in regimes D and C. -/
theorem continuousKernel_comparison_bound (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (S : Set ℝ) (hS : IsCompact S) (hSub : S ⊆ Ioo (0 : ℝ) P.gammaMinus) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ ξ ∈ S, ∀ ζ ∈ S, ξ + ζ ≠ P.gammaMinus →
      |kernelRemainder P n ξ ζ - continuousRejectionKernel P n ξ ζ| ≤
        (C / (n : ℝ)) * (‖continuousPhi P (ξ : ℂ)‖ * ‖continuousPhi P (ζ : ℂ)‖) ^ n := by
  have hStrip : S ⊆ Ioo (-P.gammaPlus) P.gammaMinus := fun ξ hξ =>
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans (hSub hξ).1, (hSub hξ).2⟩
  obtain ⟨W, hW⟩ := densityComparison P
  have hW0 : 0 < W := zero_lt_one.trans_le hW.one_le_const
  obtain ⟨A, hA, hEnergy⟩ := continuous_referenceEnergy_bounds P h S hS hStrip
  refine ⟨2 * W * A, by positivity, fun n hn ξ hξ ζ hζ hPole => ?_⟩
  let Pf := actualExponentialProjection P n (hStrip hξ)
  let Pg := actualExponentialProjection P n (hStrip hζ)
  let Rf := continuousExponentialProjection P h n (hStrip hξ)
  let Rg := continuousExponentialProjection P h n (hStrip hζ)
  let D := fun r => errorEnergy (baseMeasure P) (density P) (referenceDensity P) r
  let c := A / (n : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < c := div_pos hA hnR
  have hf :
      PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) Rf.residual Rf.residual ∧
        D Rf.residual ≤ c * ‖continuousPhi P (ξ : ℂ)‖ ^ (2 * n) := by
    dsimp only [D, c]
    rw [show Rf.residual = _ from continuousExponentialProjection_residual P h n (hStrip hξ)]
    exact (hEnergy n hn).2 _ (mem_insert_of_mem _ hξ)
  have hg :
      PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) Rg.residual Rg.residual ∧
        D Rg.residual ≤ c * ‖continuousPhi P (ζ : ℂ)‖ ^ (2 * n) := by
    dsimp only [D, c]
    rw [show Rg.residual = _ from continuousExponentialProjection_residual P h n (hStrip hζ)]
    exact (hEnergy n hn).2 _ (mem_insert_of_mem _ hζ)
  obtain ⟨_, _, h₁, h₂⟩ := comparison_terms_bound hW (polynomialSpace_momentSpace P n)
    (polynomialSpace_exp_input P n (hStrip hξ)) (polynomialSpace_exp_input P n (hStrip hζ))
    Pf Rf Pg Rg hf.1 hg.1
  have heq := continuousKernel_difference_eq_comparison P h n (hSub hξ) (hSub hζ) hPole
  change kernelRemainder P n ξ ζ - continuousRejectionKernel P n ξ ζ =
    weightedPair (baseMeasure P) (density P - referenceDensity P) Rf.residual Rg.residual -
      weightedPair (baseMeasure P) (density P) (Pf.difference Rf) (Pg.difference Rg) at heq
  rw [heq]
  have hSqrt {E t : ℝ} (ht : 0 ≤ t) (hD : E ≤ c * t ^ (2 * n)) :
      Real.sqrt E ≤ Real.sqrt c * t ^ n := by
    have hL := Real.sqrt_le_sqrt hD
    rwa [Real.sqrt_mul hc.le, Nat.mul_comm 2 n, pow_mul,
      Real.sqrt_sq (pow_nonneg ht n)] at hL
  have ha := hSqrt (norm_nonneg _) hf.2
  have hb := hSqrt (norm_nonneg _) hg.2
  calc
    _ ≤ 2 * W * Real.sqrt (D Rf.residual) * Real.sqrt (D Rg.residual) :=
      (abs_sub _ _).trans (by linarith only [h₁, h₂])
    _ ≤ (2 * W * (Real.sqrt c * ‖continuousPhi P (ξ : ℂ)‖ ^ n)) *
        (Real.sqrt c * ‖continuousPhi P (ζ : ℂ)‖ ^ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow, show (2 * W * (Real.sqrt c * ‖continuousPhi P (ξ : ℂ)‖ ^ n)) *
          (Real.sqrt c * ‖continuousPhi P (ζ : ℂ)‖ ^ n) =
          2 * W * (Real.sqrt c * Real.sqrt c) *
            (‖continuousPhi P (ξ : ℂ)‖ ^ n * ‖continuousPhi P (ζ : ℂ)‖ ^ n) by ring,
        Real.mul_self_sqrt hc.le]
      unfold c
      ring

end Reference

end

end SixVertexJams.Spectral
