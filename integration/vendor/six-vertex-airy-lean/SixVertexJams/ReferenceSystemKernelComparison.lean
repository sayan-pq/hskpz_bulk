import SixVertexJams.ReferenceSystemComparison
import SixVertexJams.KernelComparison

/-!
# Continued comparison for an arbitrary reference kernel system
-/

open MeasureTheory Set SixVertexJams.ProjectionComparison
open scoped BigOperators

namespace SixVertexJams.Spectral.Reference.KernelSystem

noncomputable section

variable {P : Parameters} (K : KernelSystem P)

/-- The real continuation of the reference residual kernel of (3.7). -/
def rejectionKernel (n : ℕ) (ξ ζ : ℝ) : ℝ :=
  ((K.phi (ξ : ℂ) * K.phi (ζ : ℂ)) ^ n * K.kernel n ((ξ : ℂ) + (ζ : ℂ))).re

private theorem rejectionKernel_eq_sum (n : ℕ) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hWide : K.proper (((ξ + ζ : ℝ) : ℂ)))
    (hReal : (((K.kernel 0 (((ξ + ζ : ℝ) : ℂ))).re : ℝ) : ℂ) = K.kernel 0 (((ξ + ζ : ℝ) : ℂ))) :
    K.rejectionKernel n ξ ζ =
      (K.kernel 0 (((ξ + ζ : ℝ) : ℂ))).re -
        ∑ j ∈ Finset.range n, K.realLaplace j ξ *
          K.realLaplace j ζ / K.realNorm j := by
  have hU := K.strip_proper (z := (ξ : ℂ)) hξ
  have hV := K.strip_proper (z := (ζ : ℂ)) hζ
  have hUV : K.proper ((ξ : ℂ) + (ζ : ℂ)) := by
    simpa only [Complex.ofReal_add] using hWide
  have hR := K.residual n hU hV hUV
  have hK : ((K.kernel 0 ((ξ : ℂ) + (ζ : ℂ))).re : ℂ) =
      K.kernel 0 ((ξ : ℂ) + (ζ : ℂ)) := by
    simpa only [Complex.ofReal_add] using hReal
  have hR' : (((K.kernel 0 ((ξ : ℂ) + (ζ : ℂ))).re -
      ∑ j ∈ Finset.range n, K.realLaplace j ξ *
        K.realLaplace j ζ / K.realNorm j : ℝ) : ℂ) =
      (K.phi (ξ : ℂ) * K.phi (ζ : ℂ)) ^ n *
        K.kernel n ((ξ : ℂ) + (ζ : ℂ)) := by
    push_cast
    simp_rw [K.realLaplace_cast _ hξ, K.realLaplace_cast _ hζ, K.realNorm_cast]
    rw [hK]
    exact hR
  have hp := congrArg Complex.re hR'
  simpa only [Complex.ofReal_re, rejectionKernel, Complex.ofReal_add] using hp.symm

/-- The continued difference between projection kernels equals the bounded
signed-weight error expression from Lemma 3.6. -/
theorem kernel_difference_eq_comparison
    (hProper : ∀ u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus), u ≠ P.gammaMinus → K.proper (u : ℂ))
    (hReal : ∀ u : ℝ, ((K.kernel 0 (u : ℂ)).re : ℂ) = K.kernel 0 (u : ℂ))
    (hSigned : ∀ u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus), u ≠ P.gammaMinus →
      densityDifferenceLaplace P u = P.kernel u - (K.kernel 0 (u : ℂ)).re)
    (n : ℕ) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) (hζ : ζ ∈ Ioo (0 : ℝ) P.gammaMinus)
    (hPole : ξ + ζ ≠ P.gammaMinus) :
    let hξ' : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
      ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
    let hζ' : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
      ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hζ.1, hζ.2⟩
    let Pf := actualExponentialProjection P n hξ'
    let Pg := actualExponentialProjection P n hζ'
    let Rf := K.exponentialProjection n hξ'
    let Rg := K.exponentialProjection n hζ'
    kernelRemainder P n ξ ζ - K.rejectionKernel n ξ ζ =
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
    hMix.2, hSigned _ hu hPole,
    actualExponentialProjection_pair_components P n hξ' hζ',
    K.exponentialProjection_pair_components n hξ' hζ',
    kernelRemainder, K.rejectionKernel_eq_sum n hξ' hζ' (hProper _ hu hPole) (hReal _)]
  ring

/-- Lemma 3.8 once the reference approximation and signed transform are known. -/
theorem comparison_bound
    (hProper : ∀ u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus), u ≠ P.gammaMinus → K.proper (u : ℂ))
    (hReal : ∀ u : ℝ, ((K.kernel 0 (u : ℂ)).re : ℂ) = K.kernel 0 (u : ℂ))
    (hSigned : ∀ u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus), u ≠ P.gammaMinus →
      densityDifferenceLaplace P u = P.kernel u - (K.kernel 0 (u : ℂ)).re)
    (S : Set ℝ) (hSub : S ⊆ Ioo (0 : ℝ) P.gammaMinus)
    (rate : ℕ → ℝ) (hRate : ∀ n : ℕ, 0 < n → 0 ≤ rate n) (hEnergy : K.EnergyBounds S rate) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ ξ ∈ S, ∀ ζ ∈ S, ξ + ζ ≠ P.gammaMinus →
      |kernelRemainder P n ξ ζ - K.rejectionKernel n ξ ζ| ≤
        (C * rate n) * (‖K.phi (ξ : ℂ)‖ * ‖K.phi (ζ : ℂ)‖) ^ n := by
  have hStrip : S ⊆ Ioo (-P.gammaPlus) P.gammaMinus := fun ξ hξ =>
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans (hSub hξ).1, (hSub hξ).2⟩
  obtain ⟨W, hW⟩ := densityComparison P
  have hW0 : 0 < W := zero_lt_one.trans_le hW.one_le_const
  refine ⟨2 * W, by positivity, fun n hn ξ hξ ζ hζ hPole => ?_⟩
  let Pf := actualExponentialProjection P n (hStrip hξ)
  let Pg := actualExponentialProjection P n (hStrip hζ)
  let Rf := K.exponentialProjection n (hStrip hξ)
  let Rg := K.exponentialProjection n (hStrip hζ)
  let D := fun r => errorEnergy (baseMeasure P) (density P) (referenceDensity P) r
  let c := rate n
  have hc : 0 ≤ c := hRate n hn
  have hf :
      PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) Rf.residual Rf.residual ∧
        D Rf.residual ≤ c * ‖K.phi (ξ : ℂ)‖ ^ (2 * n) := by
    dsimp only [D, c]
    rw [show Rf.residual = _ from K.exponentialProjection_residual n (hStrip hξ)]
    exact (hEnergy n hn).2 _ (mem_insert_of_mem _ hξ)
  have hg :
      PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) Rg.residual Rg.residual ∧
        D Rg.residual ≤ c * ‖K.phi (ζ : ℂ)‖ ^ (2 * n) := by
    dsimp only [D, c]
    rw [show Rg.residual = _ from K.exponentialProjection_residual n (hStrip hζ)]
    exact (hEnergy n hn).2 _ (mem_insert_of_mem _ hζ)
  obtain ⟨_, _, h₁, h₂⟩ := comparison_terms_bound hW (polynomialSpace_momentSpace P n)
    (polynomialSpace_exp_input P n (hStrip hξ)) (polynomialSpace_exp_input P n (hStrip hζ))
    Pf Rf Pg Rg hf.1 hg.1
  have heq := K.kernel_difference_eq_comparison hProper hReal hSigned n (hSub hξ) (hSub hζ) hPole
  change kernelRemainder P n ξ ζ - K.rejectionKernel n ξ ζ =
    weightedPair (baseMeasure P) (density P - referenceDensity P) Rf.residual Rg.residual -
      weightedPair (baseMeasure P) (density P) (Pf.difference Rf) (Pg.difference Rg) at heq
  rw [heq]
  have hSqrt {E t : ℝ} (ht : 0 ≤ t) (hD : E ≤ c * t ^ (2 * n)) :
      Real.sqrt E ≤ Real.sqrt c * t ^ n := by
    have hL := Real.sqrt_le_sqrt hD
    rwa [Real.sqrt_mul hc, Nat.mul_comm 2 n, pow_mul,
      Real.sqrt_sq (pow_nonneg ht n)] at hL
  have ha := hSqrt (norm_nonneg _) hf.2
  have hb := hSqrt (norm_nonneg _) hg.2
  calc
    _ ≤ 2 * W * Real.sqrt (D Rf.residual) * Real.sqrt (D Rg.residual) :=
      (abs_sub _ _).trans (by linarith only [h₁, h₂])
    _ ≤ (2 * W * (Real.sqrt c * ‖K.phi (ξ : ℂ)‖ ^ n)) *
        (Real.sqrt c * ‖K.phi (ζ : ℂ)‖ ^ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow, show (2 * W * (Real.sqrt c * ‖K.phi (ξ : ℂ)‖ ^ n)) *
          (Real.sqrt c * ‖K.phi (ζ : ℂ)‖ ^ n) =
          2 * W * (Real.sqrt c * Real.sqrt c) *
            (‖K.phi (ξ : ℂ)‖ ^ n * ‖K.phi (ζ : ℂ)‖ ^ n) by ring,
        Real.mul_self_sqrt hc]

end

end SixVertexJams.Spectral.Reference.KernelSystem
