module

public import HalfSpaceKPZ.Probability.SHEWeightedChain
public import HalfSpaceKPZ.Heat.HalfLineIncrements
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Endpoint increments of deterministic SHE coefficients -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- The heat chain extended by zero to nonpositive endpoint durations. -/
@[expose] def cutKernelChain (p : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (a b : SpaceTime) (z : Fin n → SpaceTime) : ℝ :=
  if a.2 < b.2 then kernelChain p n a b z else 0

theorem cutKernelChain_eq {p : ℝ → ℝ → ℝ → ℝ} (n : ℕ) {a b : SpaceTime}
    (hab : a.2 < b.2) (z : Fin n → SpaceTime) :
    cutKernelChain p n a b z = kernelChain p n a b z := ite_eq_left hab

private theorem cutKernelChain_succ {p : ℝ → ℝ → ℝ → ℝ} (n : ℕ) (a b : SpaceTime)
    (z : Fin (n+1) → SpaceTime) :
    cutKernelChain p (n+1) a b z = if a.2 < (z 0).2 then
      p ((z 0).2-a.2) a.1 (z 0).1 * cutKernelChain p n (z 0) b (z ∘ Fin.succ) else 0 := by
  by_cases ha : a.2 < (z 0).2
  · by_cases hb : (z 0).2 < b.2
    · simp only [cutKernelChain, ite_eq_left (ha.trans hb), ite_eq_left ha, ite_eq_left hb,
        kernelChain, ite_eq_left (show (z 0).2 ∈ Ioo a.2 b.2 from ⟨ha,hb⟩)]
    · by_cases hab : a.2 < b.2
      · simp only [ite_eq_left hab, kernelChain, ite_eq_right
          (show (z 0).2 ∉ Ioo a.2 b.2 from fun h ↦ hb h.2),
          cutKernelChain, ite_eq_left ha, ite_eq_right hb, mul_zero]
      · simp only [cutKernelChain, ite_eq_right hab, ite_eq_left ha, ite_eq_right hb, mul_zero]
  · by_cases hab : a.2 < b.2
    · simp only [cutKernelChain_eq _ hab, kernelChain,
        ite_eq_right (show (z 0).2 ∉ Ioo a.2 b.2 from fun h ↦ ha h.1), ite_eq_right ha]
    · simp only [cutKernelChain, ite_eq_right hab, ite_eq_right ha]

/-- A Gaussian comparison chain with a terminal time-gap weight. -/
@[expose] def weightedChainProfile (q : ℝ) (n : ℕ) (a b : SpaceTime) (z : Fin n → SpaceTime) : ℝ :=
  gapPower q (terminalChainGap n a.2 b.2 (fun i ↦ (z i).2)) *
    cutKernelChain (scaledFullChainKernel 4) n a b z

theorem weightedChainProfile_nonneg (q : ℝ) (n : ℕ) (a b : SpaceTime) (z : Fin n → SpaceTime) :
    0 ≤ weightedChainProfile q n a b z := by
  apply mul_nonneg ENNReal.toReal_nonneg
  by_cases h : a.2 < b.2
  · rw [cutKernelChain_eq _ h]
    exact kernelChain_nonneg (fun d x y _ ↦ heatKernel_nonneg (4 * d.toNNReal) (y-x)) h z
  · simp only [cutKernelChain, ite_eq_right h, le_refl]

private theorem weightedChainProfile_succ (q : ℝ) (n : ℕ) (a b : SpaceTime)
    (z : Fin (n+1) → SpaceTime) :
    weightedChainProfile q (n+1) a b z = if a.2 < (z 0).2 then
      scaledFullChainKernel 4 ((z 0).2-a.2) a.1 (z 0).1 *
        weightedChainProfile q n (z 0) b (z ∘ Fin.succ) else 0 := by
  simp only [weightedChainProfile, terminalChainGap_succ, cutKernelChain_succ]
  split
  · have hEq : ((fun i ↦ (z i).2) ∘ Fin.succ) = (fun i ↦ ((z ∘ Fin.succ) i).2) := rfl
    rw [hEq]
    ring
  · exact mul_zero _

theorem fullChainKernel_le_two_mul_scaledFullChainKernel_four {d : ℝ}
    (hd : 0 < d) (x y : ℝ) :
    fullChainKernel d x y ≤ 2 * scaledFullChainKernel 4 d x y := by
  let t := d.toNNReal
  have ht : 0 < t := Real.toNNReal_pos.mpr hd
  change heatKernel t (y-x) ≤ 2 * heatKernel (4*t) (y-x)
  calc
    _ ≤ √(2:ℝ) * heatKernel (2*t) (y-x) := heatKernel_le_mul_heatKernel_double ht _
    _ ≤ √(2:ℝ) * (√(2:ℝ) * heatKernel (2 * (2*t)) (y-x)) :=
      mul_le_mul_of_nonneg_left (heatKernel_le_mul_heatKernel_double (by positivity) _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← mul_assoc, Real.mul_self_sqrt (by norm_num), show (2 : ℝ≥0) * (2*t) = 4*t by ring]

/-- A bound on a terminal heat-kernel difference propagates through every
earlier factor of the ordered chain. The cutoff allows different terminal
times and includes the insertions that appear in just one of the chains. -/
theorem abs_cutKernelChain_sub_le {p : ℝ → ℝ → ℝ → ℝ} {T C q : ℝ}
    (h : GaussianKernelBound p T) (_hC : 0 ≤ C) (b c : SpaceTime)
    (hOne : ∀ a : SpaceTime, b.2 - a.2 ≤ T → c.2 - a.2 ≤ T → ∀ z : Fin 0 → SpaceTime,
      |cutKernelChain p 0 a c z - cutKernelChain p 0 a b z| ≤
        C * (weightedChainProfile q 0 a b z + weightedChainProfile q 0 a c z))
    (n : ℕ) (a : SpaceTime) (hb : b.2 - a.2 ≤ T) (hc : c.2 - a.2 ≤ T) (z : Fin n → SpaceTime) :
    |cutKernelChain p n a c z - cutKernelChain p n a b z| ≤
      C * (2 * h.constant) ^ n * (weightedChainProfile q n a b z + weightedChainProfile q n a c z) := by
  induction n generalizing a with
  | zero => simpa only [pow_zero, mul_one] using hOne a hb hc z
  | succ n ih =>
    rw [cutKernelChain_succ, cutKernelChain_succ, weightedChainProfile_succ, weightedChainProfile_succ]
    by_cases ha : a.2 < (z 0).2
    · simp only [ite_eq_left ha, ← mul_sub, abs_mul, abs_of_nonneg
        (h.nonneg _ _ _ (sub_pos.mpr ha))]
      by_cases ht : (z 0).2 < max b.2 c.2
      · have hd : (z 0).2 - a.2 ≤ T := by
          rcases lt_max_iff.mp ht with hh | hh
          · linarith only [hb, hh]
          · linarith only [hc, hh]
        have h0 := (h.le_mul_full _ a.1 (z 0).1 (sub_pos.mpr ha) hd).trans (mul_le_mul_of_nonneg_left
          (fullChainKernel_le_two_mul_scaledFullChainKernel_four (sub_pos.mpr ha) a.1 (z 0).1) h.constant_nonneg)
        have h1 := ih (z 0) (by linarith only [hb,ha]) (by linarith only [hc,ha]) (z ∘ Fin.succ)
        have hpos : 0 ≤ h.constant * (2 * scaledFullChainKernel 4 ((z 0).2-a.2) a.1 (z 0).1) :=
          mul_nonneg h.constant_nonneg (mul_nonneg (by norm_num) (heatKernel_nonneg _ _))
        exact (mul_le_mul h0 h1 (abs_nonneg _) hpos).trans_eq (by rw [pow_succ]; ring)
      · have hb' : ¬ (z 0).2 < b.2 := fun hlt ↦ ht (hlt.trans_le (le_max_left ..))
        have hc' : ¬ (z 0).2 < c.2 := fun hlt ↦ ht (hlt.trans_le (le_max_right ..))
        simp only [cutKernelChain, weightedChainProfile, ite_eq_right hb', ite_eq_right hc', mul_zero,
          add_zero, sub_self, abs_zero, le_refl]
    · simp only [ite_eq_right ha, sub_self, abs_zero, add_zero, mul_zero, le_refl]

private theorem gapPower_sq (q u : ℝ) : gapPower q u ^ 2 = gapPower (q*2) u := by
  rw [gapPower, gapPower, ← ENNReal.toReal_pow]
  exact congrArg ENNReal.toReal (ENNReal.rpow_mul_natCast (ENNReal.ofReal u) q 2).symm

/-- The squared weighted Gaussian comparison chain has an exact Gamma
integral. Two powers of the terminal factor add to the final gap exponent. -/
theorem integrable_sq_weightedChainProfile {q : ℝ} (hq : 0 < 2*q + 1/2)
    (n : ℕ) (a b : SpaceTime) (hab : a.2 < b.2) :
    Integrable (fun z ↦ weightedChainProfile q n a b z ^ 2) ∧
    (∫ z, weightedChainProfile q n a b z ^ 2) =
      heatKernelSquareMass 4 ^ (n+1) * scaledFullChainKernel 2 (b.2-a.2) a.1 b.1 *
        timeGapIntegral (2*q + 1/2) (List.replicate n (1/2)) (b.2-a.2) := by
  have hEq : (fun z ↦ weightedChainProfile q n a b z ^ 2) =
      fun z ↦ gapPower ((2*q+1/2)-1/2) (terminalChainGap n a.2 b.2 (fun i ↦ (z i).2)) *
        kernelChain (scaledFullChainKernel 4) n a b z ^ 2 := by
    funext z
    rw [weightedChainProfile, cutKernelChain_eq _ hab, mul_pow, gapPower_sq]
    congr 2
    ring
  rw [hEq]
  simpa only [show (4:ℝ≥0)/2 = 2 by norm_num] using
    (integrable_weighted_sq_scaledFullChain (by norm_num : (0:ℝ≥0) < 4) hq n a b hab)

/-- The squared L² distance between two coefficient tests is bounded by the
sum of two explicit Gaussian-Gamma integrals. -/
theorem norm_sq_kernelChainTest_sub_le {p : ℝ → ℝ → ℝ → ℝ} {T C q : ℝ}
    (h : GaussianKernelBound p T) (hC : 0 ≤ C) (hq : 0 < 2*q + 1/2)
    (a b c : SpaceTime) (hab : a.2 < b.2) (hac : a.2 < c.2)
    (hb : b.2 - a.2 ≤ T) (hc : c.2 - a.2 ≤ T)
    (hOne : ∀ w : SpaceTime, b.2 - w.2 ≤ T → c.2 - w.2 ≤ T → ∀ z : Fin 0 → SpaceTime,
      |cutKernelChain p 0 w c z - cutKernelChain p 0 w b z| ≤
        C * (weightedChainProfile q 0 w b z + weightedChainProfile q 0 w c z))
    (n : ℕ) (h₁ : GaussianKernelBound p (b.2-a.2)) (h₂ : GaussianKernelBound p (c.2-a.2)) :
    ‖kernelChainTest h₂ hac n - kernelChainTest h₁ hab n‖ ^ 2 ≤
      2 * (C * (2*h.constant)^n)^2 *
        ((∫ z, weightedChainProfile q n a b z ^ 2) + ∫ z, weightedChainProfile q n a c z ^ 2) := by
  change ‖(kernelChainTest h₂ hac n).val - (kernelChainTest h₁ hab n).val‖ ^ 2 ≤ _
  rw [norm_sq_L2_eq_integral_sq]
  have hB := (integrable_sq_weightedChainProfile hq n a b hab).1
  have hD := (integrable_sq_weightedChainProfile hq n a c hac).1
  rw [← integral_add hB hD, ← integral_const_mul]
  apply integral_mono_ae ((Lp.memLp _).integrable_sq) ((hB.add hD).const_mul _)
  filter_upwards [coeFn_kernelChainTest h₂ hac n, coeFn_kernelChainTest h₁ hab n,
    Lp.coeFn_sub (kernelChainTest h₂ hac n).val (kernelChainTest h₁ hab n).val] with z hZ₂ hZ₁ hSub
  rw [hSub, Pi.sub_apply, hZ₂, hZ₁, ← sq_abs]
  have ht := abs_cutKernelChain_sub_le h hC b c hOne n a hb hc z
  rw [cutKernelChain_eq _ hab, cutKernelChain_eq _ hac] at ht
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
  refine hsq.trans ?_
  rw [mul_pow]
  have hDiff := sq_nonneg (weightedChainProfile q n a b z - weightedChainProfile q n a c z)
  have hsum : (weightedChainProfile q n a b z + weightedChainProfile q n a c z)^2 ≤
      2 * (weightedChainProfile q n a b z ^ 2 + weightedChainProfile q n a c z ^ 2) := by
    nlinarith only [hDiff]
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by simp only [Pi.add_apply]; ring)

end HalfSpaceKPZ
