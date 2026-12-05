module

public import HalfSpaceKPZ.Polymer.RobinImageLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Gaussian bounds for the tilted reflected walk -/

public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

theorem robinImageCoefficient_bounds {A N : ℝ} (hN : 0 < N) (hlarge : 2 * |A| ≤ sqrt N) :
    1 / 2 ≤ sqrt N / (sqrt N + A) ∧
      0 ≤ robinImageCoefficient A N ∧ robinImageCoefficient A N ≤ 3 ∧
      |robinImageCoefficient A N ^ 2 - 1| ≤ 16 * |A| / sqrt N := by
  let s := sqrt N
  let r := robinImageCoefficient A N
  have hs : 0 < s := sqrt_pos.2 hN
  have hhalf : s / 2 ≤ s + A := by linarith [neg_abs_le A]
  have hden : 0 < s + A := by linarith
  have hm : 1 / 2 ≤ s / (s + A) :=
    (le_div_iff₀ hden).2 (by linarith [le_abs_self A, abs_nonneg A])
  have hr0 : 0 ≤ r := robinImageCoefficient_nonneg (by linarith [abs_nonneg A])
  have hr3 : r ≤ 3 := (div_le_iff₀ hden).2 (by linarith [neg_abs_le A])
  have hre : r - 1 = (-2 * A) / (s + A) := by
    change (s - A) / (s + A) - 1 = _
    field_simp [hden.ne']
    ring
  have hdiff : |r - 1| ≤ 4 * |A| / s := calc
    _ = 2 * |A| / (s + A) := by
      rw [hre, abs_div, abs_mul, abs_of_pos hden]
      norm_num
    _ ≤ 2 * |A| / (s / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = _ := by ring
  refine ⟨hm, hr0, hr3, ?_⟩
  change |r ^ 2 - 1| ≤ 16 * |A| / s
  calc
    _ = |r - 1| * (r + 1) := by
      rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, abs_mul, abs_of_nonneg (show 0 ≤ r + 1 by linarith)]
    _ ≤ (4 * |A| / s) * 4 :=
      mul_le_mul hdiff (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Pointwise reduction of the uniform Robin Gaussian estimate to one integral estimate. -/
private theorem reflectedTiltedTransition_le_gaussian_of_integral
    {G K T A : ℝ} (hG : 0 < G) (hK : 0 ≤ K) (hT : 0 < T)
    (hgauss : ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
      simpleWalkMass n j ≤ G / sqrt n * exp (-(j : ℝ) ^ 2 / (4 * n)))
    {N n : ℕ} (hN : 0 < N) (hlarge : 2 * |A| ≤ sqrt N)
    (hn : 0 < n) (hshort : (n : ℝ) ≤ T * N) {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hI : (∫ w in Ici (0 : ℝ), robinImageStepValue A N n (j + i) w) ≤
      K * exp (-((j + i : ℤ) : ℝ) ^ 2 / (4 * n))) :
    reflectedTiltedTransition (sqrt N / (sqrt N + A)) n i j ≤
      (4 * G + 16 * |A| * K * sqrt T) / sqrt n *
        exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * n)) := by
  let s := sqrt (N : ℝ)
  let m := s / (s + A)
  let r := robinImageCoefficient A N
  let I := ∫ w in Ici (0 : ℝ), robinImageStepValue A N n (j + i) w
  let e (z : ℤ) := exp (-(z : ℝ) ^ 2 / (4 * n))
  have he_nonneg (z : ℤ) : 0 ≤ e z := (exp_pos _).le
  have hs : 0 < s := sqrt_pos.2 (by exact_mod_cast hN)
  have hrootn : 0 < sqrt (n : ℝ) := sqrt_pos.2 (by exact_mod_cast hn)
  have hden : 0 < s + A := by linarith [neg_abs_le A]
  obtain ⟨hm, hr0, hr3, hrabs⟩ :=
    robinImageCoefficient_bounds (A := A) (N := (N : ℝ)) (by exact_mod_cast hN) hlarge
  change 1 / 2 ≤ m at hm
  change 0 ≤ r at hr0
  change r ≤ 3 at hr3
  change |r ^ 2 - 1| ≤ 16 * |A| / s at hrabs
  have hI0 : 0 ≤ I := by
    apply setIntegral_nonneg measurableSet_Ici
    intro w _
    let k := ⌊w * s / 2⌋₊
    change 0 ≤ r ^ k * ((s / 2) * simpleWalkMass n (j + i + 2 * ((k : ℤ) + 1)))
    exact mul_nonneg (pow_nonneg hr0 _) (mul_nonneg (by positivity) (simpleWalkMass_nonneg ..))
  have htailEq : robinImageTail r n (j + i) = (r ^ 2 - 1) * I := by
    apply mul_left_cancel₀ (show s / 2 ≠ 0 from by positivity)
    simpa only [mul_assoc] using integral_robinImageStepValue (A := A) (n := n) hN (add_nonneg hj hi)
  have hratio : 1 / s ≤ sqrt T / sqrt (n : ℝ) := by
    apply (div_le_div_iff₀ hs hrootn).2
    rw [one_mul, ← sqrt_mul hT.le]
    exact sqrt_le_sqrt hshort
  have he_order : e (j + i) ≤ e (j - i) := by
    apply exp_le_exp.mpr
    have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
    have hsq : ((j : ℝ) - i) ^ 2 ≤ ((j : ℝ) + i) ^ 2 := by
      nlinarith [mul_nonneg hi' hj']
    push_cast
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have htail : robinImageTail r n (j + i) ≤
      (16 * |A| * K * sqrt T) / sqrt (n : ℝ) * e (j - i) := calc
    _ ≤ |robinImageTail r n (j + i)| := le_abs_self _
    _ = |r ^ 2 - 1| * I := by rw [htailEq, abs_mul, abs_of_nonneg hI0]
    _ ≤ (16 * |A| / s) * (K * e (j + i)) := mul_le_mul hrabs hI hI0 (by positivity)
    _ = (16 * |A| * K) * ((1 / s) * e (j + i)) := by ring
    _ ≤ (16 * |A| * K) * ((sqrt T / sqrt (n : ℝ)) * e (j - i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hratio he_order (he_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring
  have hm0 : 0 ≤ m := by linarith
  have htilt : reflectedTiltedTransition m n i j ≤ robinImageKernel r n i j := by
    rw [show r = 2 * m - 1 from robinImageCoefficient_eq_two_mul_sub_one hden.ne',
      robinImageKernel_eq_terminalFactor_mul_reflectedTiltedTransition m n hi hj]
    apply le_mul_of_one_le_left (reflectedTiltedTransition_nonneg hm0 n i j)
    split_ifs <;> linarith
  have hsecond : r * simpleWalkMass n (j + i) ≤
      3 * (G / sqrt (n : ℝ) * e (j - i)) :=
    mul_le_mul hr3 ((hgauss n hn (j + i)).trans
      (mul_le_mul_of_nonneg_left he_order (by positivity))) (simpleWalkMass_nonneg ..) (by norm_num)
  change reflectedTiltedTransition m n i j ≤ _
  calc
    _ ≤ robinImageKernel r n i j := htilt
    _ ≤ G / sqrt (n : ℝ) * e (j - i) + 3 * (G / sqrt (n : ℝ) * e (j - i)) +
      (16 * |A| * K * sqrt T) / sqrt (n : ℝ) * e (j - i) := by
      unfold robinImageKernel
      exact add_le_add (add_le_add (hgauss n hn (j - i)) hsecond) htail
    _ = _ := by change _ = (4 * G + 16 * |A| * K * sqrt T) / sqrt (n : ℝ) * e (j - i); ring

/-- Uniform Gaussian upper bound for the Robin transition throughout a bounded diffusive time
window, including at a terminal wall visit. -/
theorem reflectedTiltedTransition_le_gaussian (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 0 < N → 2 * |A| ≤ sqrt N →
      0 < n → (n : ℝ) ≤ T * N → ∀ (i j : ℤ), 0 ≤ i → 0 ≤ j →
      reflectedTiltedTransition (sqrt N / (sqrt N + A)) n i j ≤
        C / sqrt n * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * n)) := by
  obtain ⟨G, hG, hgauss⟩ := simpleWalkMass_le_gaussian
  obtain ⟨K, hK, hI⟩ := integral_robinImageStepValue_le A T
  refine ⟨4 * G + 16 * |A| * K * sqrt T, by positivity, ?_⟩
  intro N n hN hlarge hn hshort i j hi hj
  exact reflectedTiltedTransition_le_gaussian_of_integral hG hK.le hT hgauss hN hlarge hn hshort hi hj
    (hI hN hn hshort hlarge (add_nonneg hj hi))

end HalfSpaceKPZ.Polymer
