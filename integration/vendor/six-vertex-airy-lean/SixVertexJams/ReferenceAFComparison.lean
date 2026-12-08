import SixVertexJams.ReferenceAFOrthogonal
import SixVertexJams.ReferenceThetaBounds
import SixVertexJams.ReferenceSystemKernelComparison
import SixVertexJams.AFEnergy

/-!
# Antiferroelectric analytic continuation and comparison

The theta reference kernel has the same signed density correction across
the first freezing line. The comparison estimates use the explicit weighted
discrepancy bounds of (3.10).
-/

open ProbabilityTheory Set
open scoped Topology

namespace SixVertexJams.Spectral.Reference

noncomputable section

theorem afPhi_ofReal (P : Parameters) (ξ : ℝ) :
    afPhi P (ξ : ℂ) = ((((afH P (ξ : ℂ)).re /
      (afH P ((P.gammaPlus + ξ : ℝ) : ℂ)).re) : ℝ) : ℂ) := by
  unfold afPhi
  rw [← Complex.ofReal_add, Complex.ofReal_div, afH_ofReal_re, afH_ofReal_re]

theorem afPhi_re_pos (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    0 < (afPhi P (ξ : ℂ)).re := by
  rw [afPhi_ofReal, Complex.ofReal_re]
  apply div_pos (afH_real_pos P _) (afH_real_pos P _)
  · rw [two_mul_gamma]
    exact ⟨hξ.1, by linarith [hξ.2, P.gammaPlus_pos]⟩
  · rw [two_mul_gamma]
    exact ⟨add_pos P.gammaPlus_pos hξ.1, by linarith [hξ.2]⟩

theorem afH_wide_positive_ne_zero (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus)) (hPole : u ≠ P.gammaMinus) :
    afH P ((P.gammaPlus : ℂ) + (u : ℂ)) ≠ 0 := by
  rcases lt_or_gt_of_ne hPole with h | h
  · exact afH_gammaPlus_add_ne_zero P (z := (u : ℂ))
      ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hu.1, h⟩
  · have hδ : u - P.gammaMinus ∈ Ioo 0 (2 * gamma P) := by
      rw [two_mul_gamma]
      exact ⟨sub_pos.mpr h, by linarith [hu.2, P.gammaPlus_pos]⟩
    have hArg : (P.gammaPlus : ℂ) + (u : ℂ) =
        ((u - P.gammaMinus : ℝ) : ℂ) + 2 * (gamma P : ℂ) := by
      push_cast
      have hGamma : (2 : ℂ) * (gamma P : ℂ) = (P.gammaMinus : ℂ) + P.gammaPlus := by
        exact_mod_cast two_mul_gamma P
      rw [hGamma]
      ring
    rw [hArg, afH_antiperiod, neg_ne_zero]
    exact afH_ne_zero_of_re_mem P (z := ((u - P.gammaMinus : ℝ) : ℂ)) hδ

theorem densityDifferenceLaplace_eq_afKernels (P : Parameters)
    (h : P.regime = .antiferroelectric) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (2 * P.gammaMinus)) (hPole : u ≠ P.gammaMinus) :
    densityDifferenceLaplace P u = P.kernel u - (afK P 0 (u : ℂ)).re := by
  let T := fun x : ℝ => (thetaFourProduct P (x : ℂ)).re
  let H := fun x : ℝ => (afH P (x : ℂ)).re
  let D := fun x : ℝ => H (P.gammaPlus + x)
  let R := fun x : ℝ => T (P.gammaPlus + x) / T 0
  have hTa (x : ℝ) : AnalyticAt ℝ T x :=
    ((differentiable_thetaFourProduct P).analyticAt (x : ℂ)).re_ofReal
  have hHa (x : ℝ) : AnalyticAt ℝ H x :=
    ((differentiable_afH P).analyticAt (x : ℂ)).re_ofReal
  have hT0 : 0 < T 0 := thetaFourProduct_real_pos P 0
  have hRa (x : ℝ) : AnalyticAt ℝ R x :=
    ((hTa _).comp (analyticAt_const.add analyticAt_id)).div analyticAt_const hT0.ne'
  have hDa (x : ℝ) : AnalyticAt ℝ D x :=
    (hHa _).comp (analyticAt_const.add analyticAt_id)
  have hK (x : ℝ) : (afK P 0 (x : ℂ)).re = R x / D x := by
    rw [afK_re_ofReal]
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, R, D, T, H]
    ring
  have hDne (x : ℝ) (hx : afH P ((P.gammaPlus : ℂ) + (x : ℂ)) ≠ 0) : D x ≠ 0 := by
    intro hz
    apply hx
    rw [← Complex.ofReal_add, ← afH_ofReal_re P (P.gammaPlus + x)]
    change (D x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]
  have hProbe (x : ℝ) (hx : x ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
      D x * mgf id (referenceMeasure P) x = R x := by
    have hk := congrArg Complex.re (complexMGF_referenceMeasure_eq_afK_zero P h (z := (x : ℂ)) hx)
    rw [re_complexMGF_ofReal, hK] at hk
    rw [hk, mul_comm, div_mul_cancel₀ _
      (hDne x (afH_gammaPlus_add_ne_zero P (z := (x : ℂ)) hx))]
  have hWide : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus) :=
    ⟨by linarith [hu.1, P.gammaPlus_pos], hu.2⟩
  rw [hK]
  exact densityDifferenceLaplace_eq_kernels P (R := R) (D := D)
    (fun x _ => hRa x) (fun x _ => hDa x) hProbe hWide
    (spectral_cell_ne_zero_wide_positive P hu hPole) (hDne u (afH_wide_positive_ne_zero P hu hPole))

/-- Proposition 3.7 in regime AF from the explicit discrepancy bounds. -/
theorem af_reference_comparison_of_energy (P : Parameters) (h : P.regime = .antiferroelectric)
    (S : Set ℝ) (hS : IsCompact S) (hSub : S ⊆ Ioo (0 : ℝ) P.gammaMinus)
    (rate : ℕ → ℝ) (hRate : ∀ n : ℕ, 0 < n → 0 ≤ rate n)
    (hEnergy : (afKernelSystem P h).EnergyBounds S rate) :
    let K := afKernelSystem P h
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      |FramedHankel.monicOrthogonalNorm P n / K.realNorm n - 1| ≤ C * rate n ∧
      ∀ ξ ∈ S, |orthogonalLaplace P n ξ / K.realLaplace n ξ - 1| ≤ C * rate n := by
  dsimp only
  let K := afKernelSystem P h
  have hStrip : insert 0 S ⊆ Ioo (-P.gammaPlus) P.gammaMinus := by
    apply insert_subset (zero_mem_real_strip P)
    exact fun ξ hξ => ⟨(neg_neg_of_pos P.gammaPlus_pos).trans (hSub hξ).1, (hSub hξ).2⟩
  obtain ⟨B, hB, hBounds⟩ := exists_afK_real_uniform_bounds P (hS.insert 0) hStrip
  apply K.reference_comparison S hSub rate hRate hEnergy B hB
  · intro n ξ hξ
    change B⁻¹ ≤ ‖afK P n (ξ : ℂ)‖ ∧ ‖afK P n (ξ : ℂ)‖ ≤ B
    rw [(afK_real_pos_and_norm P n (hStrip hξ)).2]
    exact hBounds n ξ hξ
  · intro ξ hξ hZero
    have hpos := afPhi_re_pos P (hSub hξ)
    rw [show afPhi P (ξ : ℂ) = 0 from hZero, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos

/-- Lemma 3.8 in regime AF from the explicit discrepancy bounds. -/
theorem af_kernelComparison_of_energy (P : Parameters) (h : P.regime = .antiferroelectric)
    (S : Set ℝ) (hSub : S ⊆ Ioo (0 : ℝ) P.gammaMinus)
    (rate : ℕ → ℝ) (hRate : ∀ n : ℕ, 0 < n → 0 ≤ rate n)
    (hEnergy : (afKernelSystem P h).EnergyBounds S rate) :
    let K := afKernelSystem P h
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ ξ ∈ S, ∀ ζ ∈ S, ξ + ζ ≠ P.gammaMinus →
      |kernelRemainder P n ξ ζ - K.rejectionKernel n ξ ζ| ≤
        (C * rate n) * (‖afPhi P (ξ : ℂ)‖ * ‖afPhi P (ζ : ℂ)‖) ^ n :=
  (afKernelSystem P h).comparison_bound (fun _ hu hp => afH_wide_positive_ne_zero P hu hp)
    (afK_cast_re P 0) (fun _ hu hp => densityDifferenceLaplace_eq_afKernels P h hu hp)
    S hSub rate hRate hEnergy

/-- The exponentially small relative errors of Proposition 3.7 in regime AF. -/
theorem af_reference_comparison (P : Parameters) (h : P.regime = .antiferroelectric)
    (S : Set ℝ) (hS : IsCompact S) (hSub : S ⊆ Ioo (0 : ℝ) P.gammaMinus) :
    let K := afKernelSystem P h
    ∃ C > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, 0 < n →
      |FramedHankel.monicOrthogonalNorm P n / K.realNorm n - 1| ≤ C * r ^ (2 * n) ∧
      ∀ ξ ∈ S, |orthogonalLaplace P n ξ / K.realLaplace n ξ - 1| ≤ C * r ^ (2 * n) := by
  dsimp only
  obtain ⟨A, hA, r, hr, hEnergy⟩ := af_energy_bounds P h hS hSub
  obtain ⟨B, hB, hBound⟩ := af_reference_comparison_of_energy P h S hS hSub
    (fun n => A * r ^ (2 * n)) (fun _ _ => mul_nonneg hA.le (pow_nonneg hr.1.le _)) hEnergy
  refine ⟨B * A, mul_pos hB hA, r, hr, fun n hn => ?_⟩
  simpa only [mul_assoc] using hBound n hn

/-- The antiferroelectric bound of Lemma 3.8, with its exponential rate. -/
theorem af_kernel_comparison (P : Parameters) (h : P.regime = .antiferroelectric)
    (S : Set ℝ) (hS : IsCompact S) (hSub : S ⊆ Ioo (0 : ℝ) P.gammaMinus) :
    let K := afKernelSystem P h
    ∃ C > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, 0 < n → ∀ ξ ∈ S, ∀ ζ ∈ S, ξ + ζ ≠ P.gammaMinus →
      |kernelRemainder P n ξ ζ - K.rejectionKernel n ξ ζ| ≤ (C * r ^ (2 * n)) *
        (‖afPhi P (ξ : ℂ)‖ * ‖afPhi P (ζ : ℂ)‖) ^ n := by
  dsimp only
  obtain ⟨A, hA, r, hr, hEnergy⟩ := af_energy_bounds P h hS hSub
  obtain ⟨B, hB, hBound⟩ := af_kernelComparison_of_energy P h S hSub
    (fun n => A * r ^ (2 * n)) (fun _ _ => mul_nonneg hA.le (pow_nonneg hr.1.le _)) hEnergy
  refine ⟨B * A, mul_pos hB hA, r, hr, fun n hn ξ hξ ζ hζ hPole => ?_⟩
  simpa only [mul_assoc] using hBound n hn ξ hξ ζ hζ hPole

end

end SixVertexJams.Spectral.Reference
