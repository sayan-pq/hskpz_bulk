import AHMeasureCompat
import SixVertexJams.CurveIntegral
import SixVertexJams.ReferenceThetaLogDeriv

/-!
# The boundary derivative integral in the antiferroelectric regime

The atom at zero is retained when the positive and negative even sites
are paired. The resulting sum equals the logarithmic derivative
combination in (3.17).
-/

namespace SixVertexJams.Spectral

open Set Filter MeasureTheory Reference
open scoped Topology

noncomputable section

private theorem tsum_int_zero_add_pairs {f : ℤ → ℝ} (hf : Summable f) :
    (∑' j : ℤ, f j) = f 0 + ∑' n : ℕ, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
  have h := tsum_nat_add_neg hf
  rw [hf.nat_add_neg.tsum_eq_zero_add] at h
  simp only [Nat.cast_zero, neg_zero, Nat.cast_add, Nat.cast_one] at h
  linarith only [h]

private theorem secantDensity_zero_af (P : Parameters) (h : P.regime = .antiferroelectric) (u : ℝ) :
    2 * secantDensity P u 0 = P.gammaPlus / gamma P := by
  have hr : P.regime ≠ .disordered := by simp [h]
  rw [secantDensity, density_eq_tiltedDensity P hr]
  simp only [tiltedDensity, spectralExponential, mul_zero, abs_zero,
    Real.exp_zero, one_mul, mul_one, powerSecant, if_true, spectralBeta, inv_div, ← two_mul_gamma]
  have hg := (gamma_pos P).ne'
  field_simp [hg]
  simp

private theorem secantDensity_pair_af (P : Parameters) (h : P.regime = .antiferroelectric)
    (u : ℝ) (n : ℕ) :
    secantDensity P u (evenSite ((n : ℤ) + 1)) +
      secantDensity P u (evenSite (-((n : ℤ) + 1))) =
        2 * (afLogSeriesTerm P (P.gammaPlus + u) n - afLogSeriesTerm P u n) := by
  let x : ℝ := 2 * ((n + 1 : ℕ) : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hE : evenSite ((n : ℤ) + 1) = x := by
    unfold evenSite
    dsimp [x]
    push_cast
    rfl
  have hN : evenSite (-((n : ℤ) + 1)) = -x := by
    unfold evenSite
    dsimp [x]
    push_cast
    ring
  rw [hE, hN, folded_secantDensity P u hx]
  simp [foldedDensityFactor, h]
  unfold cotangentIntegrand afLogSeriesTerm
  rw [← two_mul_gamma]
  dsimp [x]
  rw [show 2 * gamma P * (2 * ((n + 1 : ℕ) : ℝ)) = 4 * gamma P * ((n + 1 : ℕ) : ℝ) by ring,
    show (P.gammaPlus + u) * (2 * ((n + 1 : ℕ) : ℝ)) = 2 * ((n + 1 : ℕ) : ℝ) * (P.gammaPlus + u) by ring,
    show u * (2 * ((n + 1 : ℕ) : ℝ)) = 2 * ((n + 1 : ℕ) : ℝ) * u by ring]
  ring

/-- The atom and paired series on the right of (3.17) in regime AF. -/
theorem spectralExpectation_powerSecant_af (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) (h : P.regime = .antiferroelectric) :
    spectralExpectation P (fun x => powerSecant (spectralBeta P) (spectralExponential P x)) u =
      (P.gammaPlus / gamma P + 4 * ((∑' n, afLogSeriesTerm P (P.gammaPlus + u) n) -
        (∑' n, afLogSeriesTerm P u n))) / P.kernel u := by
  let f := secantDensity P u
  let g := fun j : ℤ => f (evenSite j)
  have huz : u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hu.1, hu.2⟩
  have hI : Integrable f (baseMeasure P) := integrable_secantDensity P hu
  rw [baseMeasure, if_pos h, integrable_smul_measure (by norm_num) (by simp)] at hI
  have hIg : Integrable g (Measure.count : Measure ℤ) :=
    (integrable_map_measure hI.aestronglyMeasurable measurable_evenSite.aemeasurable).mp hI
  have hS : Summable g := (integrable_count_iff.mp hIg).of_norm
  rw [integral_spectralProbability P huz, integral_momentMeasure]
  change (∫ x, f x ∂baseMeasure P) / P.kernel u = _
  congr 1
  rw [baseMeasure, if_pos h, integral_smul_measure,
    integral_map measurable_evenSite.aemeasurable hI.aestronglyMeasurable, integral_countable hIg]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    one_mul]
  change 2 * (∑' j : ℤ, g j) = _
  rw [tsum_int_zero_add_pairs hS, mul_add]
  have hz : 2 * g 0 = P.gammaPlus / gamma P := by
    simpa only [g, f, evenSite, Int.cast_zero, mul_zero] using secantDensity_zero_af P h u
  rw [hz]
  have hPair (n : ℕ) : g ((n : ℤ) + 1) + g (-((n : ℤ) + 1)) =
      2 * (afLogSeriesTerm P (P.gammaPlus + u) n - afLogSeriesTerm P u n) :=
    secantDensity_pair_af P h u n
  simp_rw [hPair, tsum_mul_left]
  have hu' : u ∈ Ioo 0 (2 * gamma P) := by
    rw [two_mul_gamma]
    exact ⟨hu.1, by linarith [hu.2, P.gammaPlus_pos]⟩
  have hp : P.gammaPlus + u ∈ Ioo 0 (2 * gamma P) := by
    rw [two_mul_gamma]
    exact ⟨add_pos P.gammaPlus_pos hu.1, by linarith [hu.2]⟩
  rw [(summable_afLogSeriesTerm P hp).tsum_sub (summable_afLogSeriesTerm P hu')]
  ring

/-- Equation (3.17) with the exact AF moment measure and normalized (H). -/
theorem af_secantExpectation_eq_logDerivative (P : Parameters) {x : ℝ}
    (hx : x ∈ Ioo 0 P.gammaMinus) (h : P.regime = .antiferroelectric) :
    spectralExpectation P (fun t => powerSecant (spectralBeta P) (spectralExponential P t)) x =
      (Parameters.cotangent P.regime (P.gammaPlus + x) - Parameters.cotangent P.regime x +
        deriv (fun u : ℝ => (afH P (u : ℂ)).re) x / (afH P (x : ℂ)).re -
        deriv (fun u : ℝ => (afH P (u : ℂ)).re) (P.gammaPlus + x) /
          (afH P ((P.gammaPlus + x : ℝ) : ℂ)).re) / P.kernel x := by
  have hx' : x ∈ Ioo 0 (2 * gamma P) := by
    rw [two_mul_gamma]
    exact ⟨hx.1, by linarith [hx.2, P.gammaPlus_pos]⟩
  have hp : P.gammaPlus + x ∈ Ioo 0 (2 * gamma P) := by
    rw [two_mul_gamma]
    exact ⟨add_pos P.gammaPlus_pos hx.1, by linarith [hx.2]⟩
  rw [spectralExpectation_powerSecant_af P hx h, afH_logDeriv_real P hx', afH_logDeriv_real P hp,
    h]
  simp only [Parameters.cotangent, cosine, sine]
  congr 1
  ring

end

end SixVertexJams.Spectral
