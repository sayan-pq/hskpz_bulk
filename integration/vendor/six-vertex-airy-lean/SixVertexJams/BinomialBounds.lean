import SixVertexJams.ProbeHeatKernel
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Binomial probability bounds on the central window
-/

open Set
open scoped BigOperators

namespace SixVertexJams.Probe

noncomputable section

/-- Relative entropy of two Bernoulli laws. -/
def bernoulliEntropy (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

theorem bernoulliEntropy_nonneg {q p : ℝ} (hq : q ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    0 ≤ bernoulliEntropy q p := by
  have hQ : 0 < 1 - q := sub_pos.mpr hq.2
  have hP : 0 < 1 - p := sub_pos.mpr hp.2
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp.1 hq.1)) hq.1.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hP hQ)) hQ.le
  have hNeg : -bernoulliEntropy q p = q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q)) := by
    unfold bernoulliEntropy
    rw [← inv_div q p, ← inv_div (1 - q) (1 - p), Real.log_inv, Real.log_inv]
    ring
  apply neg_nonpos.mp
  rw [hNeg]
  calc
    _ ≤ q * (p / q - 1) + (1 - q) * ((1 - p) / (1 - q) - 1) := add_le_add h1 h2
    _ = 0 := by field_simp [hq.1.ne', hQ.ne']; ring

theorem bernoulliEntropy_le_sq {q p : ℝ} (hq : q ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    bernoulliEntropy q p ≤ (q - p) ^ 2 / (p * (1 - p)) := by
  have hQ : 0 < 1 - q := sub_pos.mpr hq.2
  have hP : 0 < 1 - p := sub_pos.mpr hp.2
  calc
    _ ≤ q * (q / p - 1) + (1 - q) * ((1 - q) / (1 - p) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq.1 hp.1)) hq.1.le)
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hQ hP)) hQ.le)
    _ = _ := by field_simp [hp.1.ne', hP.ne']; ring

private theorem factorial_eq_stirlingSeq (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) = Stirling.stirlingSeq n *
      (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
  rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]

private theorem stirlingSeq_le_first (n : ℕ) (hn : 0 < n) :
    Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Stirling.stirlingSeq'_antitone (Nat.zero_le j)

private theorem squared_binomialExponent (p : ℝ) {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (hp : p ∈ Ioo 0 1) :
    Real.exp (-(n : ℝ) * bernoulliEntropy ((k : ℝ) / n) p) =
      (p * n / k) ^ k * ((1 - p) * n / (n - k : ℕ)) ^ (n - k) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans hkn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : 0 < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hQ : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hkn.le]
    field_simp
  have hOne : (((k : ℝ) / n) / p)⁻¹ = p * n / k := by field_simp [hp.1.ne', hn.ne', hk'.ne']
  have hTwo : ((((n - k : ℕ) : ℝ) / n) / (1 - p))⁻¹ = (1 - p) * n / (n - k : ℕ) := by
    field_simp [hn.ne', hl.ne', (sub_pos.mpr hp.2).ne']
  unfold bernoulliEntropy
  rw [hQ, show -(n : ℝ) * ((k / (n : ℝ)) * Real.log ((k / (n : ℝ)) / p) +
        ((((n - k : ℕ) : ℝ) / n) * Real.log ((((n - k : ℕ) : ℝ) / n) / (1 - p)))) =
      (k : ℝ) * -Real.log ((k / (n : ℝ)) / p) +
        ((n - k : ℕ) : ℝ) * -Real.log ((((n - k : ℕ) : ℝ) / n) / (1 - p)) by
      field_simp; ring,
    ← Real.log_inv, ← Real.log_inv, hOne, hTwo, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (div_pos (mul_pos hp.1 hn) hk'),
    Real.exp_log (div_pos (mul_pos (sub_pos.mpr hp.2) hn) hl)]

/-- Stirling's formula with the exact entropy and variance factors. -/
theorem binomialMass_eq_stirlingEntropy (p : ℝ) {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (hp : p ∈ Ioo 0 1) :
    binomialMass p n k =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
      (Real.sqrt (2 * (n : ℝ)) / (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)))) *
      Real.exp (-(n : ℝ) * bernoulliEntropy ((k : ℝ) / n) p) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans hkn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : 0 < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hK : ∀ {j : ℕ}, 0 < j → 0 < Stirling.stirlingSeq j := by
    intro j hj
    unfold Stirling.stirlingSeq
    positivity
  rw [binomialMass, Nat.cast_choose ℝ hkn.le, factorial_eq_stirlingSeq n (hk.trans hkn),
    factorial_eq_stirlingSeq k hk, factorial_eq_stirlingSeq (n - k) (Nat.sub_pos_of_lt hkn),
    squared_binomialExponent p hk hkn hp]
  have hPow : ((n : ℝ) / Real.exp 1) ^ n =
      ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
    rw [← pow_add, Nat.add_comm k, Nat.sub_add_cancel hkn.le]
  rw [hPow]
  simp only [div_pow, mul_pow]
  field_simp [(hK hk).ne', (hK (Nat.sub_pos_of_lt hkn)).ne', hk'.ne', hl.ne',
    Real.exp_ne_zero, Real.sqrt_ne_zero'.mpr (by positivity : 0 < (2 * (k : ℝ))),
    Real.sqrt_ne_zero'.mpr (by positivity : 0 < (2 * ((n - k : ℕ) : ℝ)))]

/-- Uniform (n^{-1/2}) upper and lower bounds for binomial point masses in a
window of width (Bsqrt n), away from the endpoints of the probability range. -/
theorem exists_binomialMass_bounds_of_window {eps delta B : ℝ}
    (he : 0 < eps) (hd : 0 < delta) :
    ∃ A > 0, ∃ U > 0, ∀ {n k : ℕ} {p : ℝ}, 0 < k → k < n → p ∈ Icc eps (1 - eps) →
      (k : ℝ) / n ∈ Icc delta (1 - delta) → |(k : ℝ) - (n : ℝ) * p| ≤ B * Real.sqrt n →
      A ≤ Real.sqrt n * binomialMass p n k ∧ Real.sqrt n * binomialMass p n k ≤ U := by
  let lo := Real.sqrt Real.pi
  let hi := Stirling.stirlingSeq 1
  let root := Real.sqrt 2
  have hlo : 0 < lo := Real.sqrt_pos.mpr Real.pi_pos
  have hhi : 0 < hi := hlo.trans_le (Stirling.sqrt_pi_le_stirlingSeq (by decide : (1 : ℕ) ≠ 0))
  have hroot : 0 < root := Real.sqrt_pos.mpr (by norm_num)
  let A := (lo / (hi * hi)) * (root / 2) * Real.exp (-(B ^ 2 / eps ^ 2))
  let U := (hi / (lo * lo)) * (root / (2 * delta))
  have hA : 0 < A := mul_pos (mul_pos (div_pos hlo (mul_pos hhi hhi)) (div_pos hroot (by norm_num))) (Real.exp_pos _)
  have hU : 0 < U := mul_pos (div_pos hhi (mul_pos hlo hlo)) (div_pos hroot (by positivity))
  refine ⟨A, hA, U, hU, ?_⟩
  intro n k p hk hkn hp hq hWin
  let q := (k : ℝ) / n
  let l := n - k
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans hkn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : 0 < (l : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hNatL : (l : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn.le
  have hP : p ∈ Ioo 0 1 := ⟨he.trans_le hp.1, by linarith [hp.2]⟩
  have hQ : q ∈ Ioo 0 1 := ⟨hd.trans_le hq.1, by linarith [hq.2]⟩
  have hPosDen : 0 < p * (1 - p) := mul_pos hP.1 (sub_pos.mpr hP.2)
  have hPden : eps ^ 2 ≤ p * (1 - p) := by
    rw [pow_two]
    exact mul_le_mul hp.1 (by linarith [hp.2]) he.le hP.1.le
  have hSq : (q - p) ^ 2 * (n : ℝ) ≤ B ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hWin 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hn.le] at h
    have hEq : (k : ℝ) - (n : ℝ) * p = (q - p) * n := by
      unfold q
      field_simp
    rw [hEq, mul_pow, pow_two (n : ℝ), ← mul_assoc] at h
    exact le_of_mul_le_mul_right h hn
  have hEnt : (n : ℝ) * bernoulliEntropy q p ≤ B ^ 2 / eps ^ 2 := by
    calc
      _ ≤ (n : ℝ) * ((q - p) ^ 2 / (p * (1 - p))) :=
        mul_le_mul_of_nonneg_left (bernoulliEntropy_le_sq hQ hP) hn.le
      _ = ((q - p) ^ 2 * (n : ℝ)) / (p * (1 - p)) := by ring
      _ ≤ B ^ 2 / (p * (1 - p)) := div_le_div_of_nonneg_right hSq hPosDen.le
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos he) hPden
  have hExpL : Real.exp (-(B ^ 2 / eps ^ 2)) ≤
      Real.exp (-(n : ℝ) * bernoulliEntropy q p) := Real.exp_le_exp.mpr (by linarith)
  have hExpH : Real.exp (-(n : ℝ) * bernoulliEntropy q p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) (bernoulliEntropy_nonneg hQ hP))
  have hKappaL (j : ℕ) (hj : 0 < j) : lo ≤ Stirling.stirlingSeq j := Stirling.sqrt_pi_le_stirlingSeq hj.ne'
  have hKappaH := stirlingSeq_le_first
  have hKappaPos (j : ℕ) (hj : 0 < j) : 0 < Stirling.stirlingSeq j := hlo.trans_le (hKappaL j hj)
  let a := Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq l)
  have hlN : 0 < l := Nat.sub_pos_of_lt hkn
  have hApos : 0 < a := div_pos (hKappaPos n (hk.trans hkn)) (mul_pos (hKappaPos k hk) (hKappaPos l hlN))
  have hAL : lo / (hi * hi) ≤ a := by
    calc
      _ ≤ lo / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) :=
        div_le_div_of_nonneg_left hlo.le (mul_pos (hKappaPos k hk) (hKappaPos l hlN))
          (mul_le_mul (hKappaH k hk) (hKappaH l hlN) (hKappaPos l hlN).le hhi.le)
      _ ≤ _ := div_le_div_of_nonneg_right (hKappaL n (hk.trans hkn))
        (mul_nonneg (hKappaPos k hk).le (hKappaPos l hlN).le)
  have hAH : a ≤ hi / (lo * lo) := by
    calc
      _ ≤ hi / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) :=
        div_le_div_of_nonneg_right (hKappaH n (hk.trans hkn))
          (mul_nonneg (hKappaPos k hk).le (hKappaPos l hlN).le)
      _ ≤ _ := div_le_div_of_nonneg_left hhi.le (mul_pos hlo hlo)
        (mul_le_mul (hKappaL k hk) (hKappaL l hlN) hlo.le (hKappaPos k hk).le)
  let s := Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * (l : ℝ))
  have hs : 0 < s := by dsimp [s]; positivity
  have hSL : 2 * delta * n ≤ s := by
    have hK : delta * n ≤ (k : ℝ) := (le_div_iff₀ hn).mp hq.1
    have hL : delta * n ≤ (l : ℝ) := by
      have h := (div_le_iff₀ hn).mp hq.2
      rw [hNatL]
      linarith
    have hB := Real.sqrt_nonneg (2 * delta * n)
    calc
      _ = Real.sqrt (2 * delta * n) * Real.sqrt (2 * delta * n) := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (by linarith : 2 * delta * n ≤ 2 * k))
        (Real.sqrt_le_sqrt (by linarith : 2 * delta * n ≤ 2 * l)) hB (Real.sqrt_nonneg _)
  have hSH : s ≤ 2 * n := by
    have hK : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
    have hL : (l : ℝ) ≤ n := by rw [hNatL]; linarith
    calc
      _ ≤ Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * n) :=
        mul_le_mul (Real.sqrt_le_sqrt (by linarith : 2 * (k : ℝ) ≤ 2 * n))
          (Real.sqrt_le_sqrt (by linarith : 2 * (l : ℝ) ≤ 2 * n)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)
  have hNum : Real.sqrt n * Real.sqrt (2 * (n : ℝ)) = root * n := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_left_comm, Real.mul_self_sqrt hn.le]
  have hSL' : root / 2 ≤ root * n / s := by
    calc
      _ = root * (n : ℝ) / (2 * n) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hs hSH
  have hSH' : root * n / s ≤ root / (2 * delta) := by
    calc
      _ ≤ root * (n : ℝ) / (2 * delta * n) := div_le_div_of_nonneg_left (by positivity) (by positivity) hSL
      _ = _ := by field_simp
  have hEq : Real.sqrt n * binomialMass p n k = a * (root * n / s) *
      Real.exp (-(n : ℝ) * bernoulliEntropy q p) := by
    rw [binomialMass_eq_stirlingEntropy p hk hkn hP]
    change Real.sqrt n * (a * (Real.sqrt (2 * (n : ℝ)) / s) * _) = _
    rw [← hNum]
    ring
  rw [hEq]
  constructor
  · exact mul_le_mul (mul_le_mul hAL hSL' (by positivity) hApos.le) hExpL
      (Real.exp_pos _).le (by positivity)
  · calc
      _ ≤ (hi / (lo * lo)) * (root / (2 * delta)) * 1 := mul_le_mul
        (mul_le_mul hAH hSH' (by positivity) (by positivity)) hExpH (Real.exp_pos _).le (by positivity)
      _ = _ := mul_one _

/-- Uniform local binomial bounds for sufficiently large size and a fixed
multiple of the central window. -/
theorem exists_binomialMass_bounds_near_mean {eps B : ℝ} (he : 0 < eps) (hB : 0 ≤ B) :
    ∃ N₀ > 0, ∃ A > 0, ∃ U > 0, ∀ {n k : ℕ} {p : ℝ}, N₀ ≤ n → p ∈ Icc eps (1 - eps) →
      |(k : ℝ) - (n : ℝ) * p| ≤ B * Real.sqrt n →
      (0 < k ∧ k < n) ∧ A ≤ Real.sqrt n * binomialMass p n k ∧ Real.sqrt n * binomialMass p n k ≤ U := by
  let delta := eps / 2
  have hd : 0 < delta := half_pos he
  obtain ⟨A, hA, U, hU, hWin⟩ := exists_binomialMass_bounds_of_window (B := B) he hd
  let N₀ := ⌈max 1 ((B / delta) ^ 2)⌉₊
  have hN₀ : 0 < N₀ := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨N₀, hN₀, A, hA, U, hU, ?_⟩
  intro n k p hn hp hBnd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hN₀.trans_le hn
  have hN : (B / delta) ^ 2 ≤ n := (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have hSlope : B / delta ≤ Real.sqrt n := (Real.le_sqrt (div_nonneg hB hd.le) hn'.le).mpr hN
  have hT : B ≤ delta * Real.sqrt n := (div_le_iff₀' hd).mp hSlope
  have hSmall : B * Real.sqrt n ≤ delta * n := by
    calc
      _ ≤ delta * Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right hT (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hn'.le]
  have hK₁ : delta * (n : ℝ) ≤ k := by
    have hLo := (abs_le.mp (hBnd.trans hSmall)).1
    have hp₀ := mul_le_mul_of_nonneg_left hp.1 hn'.le
    dsimp [delta] at hLo ⊢
    nlinarith
  have hK₂ : (k : ℝ) ≤ (1 - delta) * n := by
    have hHi := (abs_le.mp (hBnd.trans hSmall)).2
    have hp₁ := mul_le_mul_of_nonneg_left hp.2 hn'.le
    dsimp [delta] at hHi ⊢
    nlinarith
  have hk : 0 < k := by exact_mod_cast (mul_pos hd hn').trans_le hK₁
  have hkn : k < n := by
    have h := hK₂.trans_lt (mul_lt_of_lt_one_left hn' (sub_lt_self 1 hd))
    exact_mod_cast h
  exact ⟨⟨hk, hkn⟩, hWin hk hkn hp ⟨(le_div_iff₀ hn').mpr hK₁, (div_le_iff₀ hn').mpr hK₂⟩ hBnd⟩

private theorem binomialMass_mul_next (p : ℝ) {n j : ℕ} (hj : j < n) :
    binomialMass p n (j + 1) * (j + 1 : ℝ) * (1 - p) =
      binomialMass p n j * ((n : ℝ) - j) * p := by
  have hChoose : (n.choose (j + 1) : ℝ) * (j + 1 : ℝ) =
      (n.choose j : ℝ) * ((n : ℝ) - j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq n j
  have hPow : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
    rw [← pow_succ, show n - (j + 1) + 1 = n - j by omega]
  unfold binomialMass
  rw [hPow, pow_succ p j]
  calc
    _ = ((n.choose (j + 1) : ℝ) * (j + 1 : ℝ)) *
        p ^ j * (1 - p) ^ (n - (j + 1)) * (1 - p) * p := by ring
    _ = _ := by rw [hChoose]; ring

private theorem binomialMass_le_succ_of_mode_le {p : ℝ} (hp : p ∈ Ioo 0 1) {n j : ℕ}
    (hj : j < n) (hMode : (j : ℝ) + 1 ≤ (n + 1 : ℝ) * p) :
    binomialMass p n j ≤ binomialMass p n (j + 1) := by
  have hPos : 0 < (j + 1 : ℝ) * (1 - p) := mul_pos (by positivity) (sub_pos.mpr hp.2)
  have hA : (j + 1 : ℝ) * (1 - p) ≤ ((n : ℝ) - j) * p := by nlinarith
  apply le_of_mul_le_mul_right _ hPos
  rw [← mul_assoc (binomialMass p n (j + 1)), binomialMass_mul_next p hj, mul_assoc]
  exact mul_le_mul_of_nonneg_left hA (binomialMass_nonneg hp.1.le hp.2.le _ _)

private theorem binomialMass_succ_le_of_le_mode {p : ℝ} (hp : p ∈ Ioo 0 1) {n j : ℕ}
    (hMode : (n + 1 : ℝ) * p ≤ (j : ℝ) + 1) : binomialMass p n (j + 1) ≤ binomialMass p n j := by
  by_cases hj : j < n
  · have hPos : 0 < (j + 1 : ℝ) * (1 - p) := mul_pos (by positivity) (sub_pos.mpr hp.2)
    have hA : ((n : ℝ) - j) * p ≤ (j + 1 : ℝ) * (1 - p) := by nlinarith
    apply le_of_mul_le_mul_right _ hPos
    rw [← mul_assoc (binomialMass p n (j + 1)), binomialMass_mul_next p hj, mul_assoc]
    exact mul_le_mul_of_nonneg_left hA (binomialMass_nonneg hp.1.le hp.2.le _ _)
  · rw [binomialMass_eq_zero_of_lt (show n < j + 1 by omega)]
    exact binomialMass_nonneg hp.1.le hp.2.le _ _

private theorem binomialMass_le_mode {p : ℝ} (hp : p ∈ Ioo 0 1) (n k : ℕ) :
    binomialMass p n k ≤ binomialMass p n ⌊(n + 1 : ℝ) * p⌋₊ := by
  let m := ⌊(n + 1 : ℝ) * p⌋₊
  have hp₀ : 0 ≤ (n + 1 : ℝ) * p := mul_nonneg (by positivity) hp.1.le
  have hm : m ≤ n := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt hp₀).mpr
    rw [Nat.cast_succ]
    exact mul_lt_of_lt_one_right (by positivity) hp.2
  by_cases hk : k ≤ m
  · let f := fun j : ℕ => binomialMass p n (min j m)
    have hMono : Monotone f := by
      apply monotone_nat_of_le_succ
      intro j
      by_cases hJ : j < m
      · change binomialMass p n (min j m) ≤ binomialMass p n (min (j + 1) m)
        rw [min_eq_left hJ.le, min_eq_left (Nat.succ_le_iff.mpr hJ)]
        apply binomialMass_le_succ_of_mode_le hp (hJ.trans_le hm)
        have h := (show ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast Nat.succ_le_iff.mpr hJ).trans
          (Nat.floor_le hp₀)
        simpa using h
      · change binomialMass p n (min j m) ≤ binomialMass p n (min (j + 1) m)
        rw [min_eq_right (by omega), min_eq_right (by omega)]
    simpa only [f, min_eq_left hk, min_self] using hMono hk
  · have hAnti : AntitoneOn (binomialMass p n) {j | m ≤ j} := by
      apply antitoneOn_nat_Ici_of_succ_le
      intro j hj
      apply binomialMass_succ_le_of_le_mode hp
      exact (Nat.lt_floor_add_one _).le.trans (by gcongr)
    exact hAnti (show m ≤ m from le_rfl) (show m ≤ k from le_of_not_ge hk) (le_of_not_ge hk)

private theorem binomialMass_le_one {p : ℝ} (hp : p ∈ Ioo 0 1) (n k : ℕ) : binomialMass p n k ≤ 1 := by
  by_cases hk : k ≤ n
  · rw [← sum_binomialMass p n]
    exact Finset.single_le_sum (fun j _ => binomialMass_nonneg hp.1.le hp.2.le n j)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))
  · rw [binomialMass_eq_zero_of_lt (not_le.mp hk)]
    exact zero_le_one

/-- Uniform global upper bound for binomial point masses with parameters
bounded away from 0 and 1. -/
theorem exists_binomialMass_global_upper {eps : ℝ} (he : 0 < eps) :
    ∃ U > 0, ∀ {n k : ℕ} {p : ℝ}, p ∈ Icc eps (1 - eps) →
      Real.sqrt n * binomialMass p n k ≤ U := by
  obtain ⟨N₀, hN₀, A, _, U, hU, hLocal⟩ := exists_binomialMass_bounds_near_mean (B := 1) he (by norm_num)
  refine ⟨max U (Real.sqrt N₀), hU.trans_le (le_max_left _ _), ?_⟩
  intro n k p hp
  have hP : p ∈ Ioo 0 1 := ⟨he.trans_le hp.1, by linarith [hp.2]⟩
  by_cases hn : N₀ ≤ n
  · let m := ⌊(n + 1 : ℝ) * p⌋₊
    have hP₀ : 0 ≤ (n + 1 : ℝ) * p := mul_nonneg (by positivity) hP.1.le
    have hAbove := Nat.floor_le hP₀
    have hBelow := Nat.lt_floor_add_one ((n + 1 : ℝ) * p)
    have hMode : |(m : ℝ) - (n : ℝ) * p| ≤ 1 := abs_le.mpr
      ⟨by nlinarith [hP.1, hBelow], by nlinarith [hP.2, hAbove]⟩
    have hS : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hN₀.trans_le hn)
    have h := (hLocal (k := m) hn hp (hMode.trans (by simpa using hS))).2.2
    exact (mul_le_mul_of_nonneg_left (binomialMass_le_mode hP n k) (Real.sqrt_nonneg _)).trans
      (h.trans (le_max_left _ _))
  · calc
      _ ≤ Real.sqrt n * 1 := mul_le_mul_of_nonneg_left (binomialMass_le_one hP n k) (Real.sqrt_nonneg _)
      _ = Real.sqrt n := mul_one _
      _ ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast (le_of_not_ge hn))
      _ ≤ _ := le_max_right _ _

end

end SixVertexJams.Probe
