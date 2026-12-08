import SixVertexJams.ProbeFourier
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Uniform bounds for the characteristic function of a probe increment
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

private theorem probeWave_re (t x : ℝ) : (probeWave t x).re = Real.cos (t * x) := by
  have h : (t : ℂ) * Complex.I * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [probeWave, h]
  exact Complex.exp_ofReal_mul_I_re _

private theorem probeWave_im (t x : ℝ) : (probeWave t x).im = Real.sin (t * x) := by
  have h : (t : ℂ) * Complex.I * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [probeWave, h]
  exact Complex.exp_ofReal_mul_I_im _

private theorem two_atom_norm_bound {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hS : p + q ≤ 1) :
    ‖(p : ℂ) + (q : ℂ) * probeWave t 1‖ ≤ p + q - p * q * (1 - Real.cos t) := by
  let z := (p : ℂ) + (q : ℂ) * probeWave t 1
  have hNorm : ‖z‖ ≤ p + q := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_probeWave, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
  have hSq : ‖z‖ ^ 2 = (p + q) ^ 2 - 2 * p * q * (1 - Real.cos t) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_im, Complex.mul_im, zero_add, add_zero, probeWave_re, probeWave_im, mul_one]
    linear_combination q ^ 2 * Real.sin_sq_add_cos_sq t
  have h := mul_le_mul_of_nonneg_left (show p + q + ‖z‖ ≤ 2 by linarith) (sub_nonneg.mpr hNorm)
  change ‖z‖ ≤ p + q - p * q * (1 - Real.cos t)
  nlinarith only [hSq, h]

theorem norm_stepCharacteristic_le_aperiodic (W : Weights) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ‖stepCharacteristic W lam t‖ ≤ 1 - stepMass W lam 0 * stepMass W lam 1 * (1 - Real.cos t) := by
  let p : ℕ → ℝ := stepMass W lam
  let f (d : ℕ) : ℂ := (p d : ℂ) * probeWave t d
  have hp (d : ℕ) : 0 ≤ p d := (stepMass_pos W hlam d).le
  have hNorm (d : ℕ) : ‖f d‖ = p d := by
    simp only [f, norm_mul, norm_probeWave, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp d)]
  have hSum := (hasSum_stepMass W hlam).summable
  have hPC := (hSum.sum_add_tsum_nat_add 2)
  rw [(hasSum_stepMass W hlam).tsum_eq] at hPC
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hPC
  have hPN : 0 ≤ ∑' d : ℕ, p (d + 2) := tsum_nonneg fun _ => hp _
  have hPb : p 0 + p 1 ≤ 1 := by
    change p 0 + p 1 + (∑' d : ℕ, p (d + 2)) = 1 at hPC
    linarith
  have hSC := (summable_norm_stepCharacteristic W hlam t).of_norm
  have hF := hSC.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hF
  change f 0 + f 1 + (∑' d : ℕ, f (d + 2)) = stepCharacteristic W lam t at hF
  have hNu : ‖∑' d : ℕ, f (d + 2)‖ ≤ ∑' d : ℕ, p (d + 2) := by
    have hSN : Summable fun d : ℕ => ‖f (d + 2)‖ := by
      simp only [hNorm]
      exact (summable_nat_add_iff 2).mpr hSum
    simpa only [hNorm] using norm_tsum_le_tsum_norm hSN
  have hNormTwo : ‖f 0 + f 1‖ ≤ p 0 + p 1 - p 0 * p 1 * (1 - Real.cos t) := by
    have hEq0 : f 0 = (p 0 : ℂ) := by simp [f, probeWave]
    have hEq1 : f 1 = (p 1 : ℂ) * probeWave t 1 := by simp [f]
    rw [hEq0, hEq1]
    exact two_atom_norm_bound (hp 0) (hp 1) hPb
  rw [← hF]
  have h := norm_add_le (f 0 + f 1) (∑' d : ℕ, f (d + 2))
  change _ ≤ 1 - p 0 * p 1 * (1 - Real.cos t)
  linarith only [h, hNu, hNormTwo, hPC]

/-- Uniform Gaussian domination of the one-step transform on the Fourier interval. -/
theorem exists_norm_stepCharacteristic_le_gaussian (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) :
    ∃ c > 0, ∀ lam ∈ K, ∀ t : ℝ, |t| ≤ Real.pi →
      ‖stepCharacteristic W lam t‖ ≤ Real.exp (-c * t ^ 2) := by
  obtain ⟨eps, hE, hB⟩ := exists_compact_active_success_bounds W hK hPos
  let c := eps ^ 3 * (2 / Real.pi ^ 2)
  have hc : 0 < c := mul_pos (pow_pos hE _) (div_pos (by norm_num) (pow_pos Real.pi_pos _))
  refine ⟨c, hc, ?_⟩
  intro lam hlam t ht
  have hl := hPos hlam
  obtain ⟨hP, hS⟩ := hB lam hlam
  have h0 : eps ≤ stepMass W lam 0 := by
    rw [stepMass_zero_eq_one_sub_active W hl]
    linarith only [hP.2]
  have h1 : eps ^ 2 ≤ stepMass W lam 1 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, stepMass_succ_eq_active_mul_geometric W hl 0]
    simp only [pow_zero, mul_one, pow_two]
    exact mul_le_mul hP.1 hS.1 hE.le (hE.le.trans hP.1)
  have hProd : eps ^ 3 ≤ stepMass W lam 0 * stepMass W lam 1 := by
    rw [pow_succ, mul_comm (eps ^ 2)]
    exact mul_le_mul h0 h1 (sq_nonneg _) (hE.le.trans h0)
  have hCos : 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
    have h := Real.cos_le_one_sub_mul_cos_sq ht
    linarith only [h]
  have hNonneg : 0 ≤ 2 / Real.pi ^ 2 * t ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hSmall : c * t ^ 2 ≤ stepMass W lam 0 * stepMass W lam 1 * (1 - Real.cos t) := by
    rw [show c * t ^ 2 = eps ^ 3 * (2 / Real.pi ^ 2 * t ^ 2) by dsimp [c]; ring]
    exact mul_le_mul hProd hCos hNonneg ((pow_pos hE _).le.trans hProd)
  refine (norm_stepCharacteristic_le_aperiodic W hl t).trans ?_
  calc
    _ ≤ 1 + (-c * t ^ 2) := by linarith only [hSmall]
    _ ≤ _ := Real.add_one_le_exp _ |>.trans_eq' (by ring)

end

end SixVertexJams.Probe
