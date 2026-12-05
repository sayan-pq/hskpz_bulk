module

public import HalfSpaceKPZ.Polymer.RobinGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp

/-! # Squared Robin transition estimates for sums over overlap marks -/

public section

open Real Set MeasureTheory

namespace HalfSpaceKPZ.Polymer

private theorem sum_int_gaussian_sub_le (s : Finset ℤ) (i : ℤ) {b : ℝ} (hb : 0 < b) :
    (∑ j ∈ s, exp (-b * ((j - i : ℤ) : ℝ) ^ 2)) ≤ 1 + sqrt (π / b) := by
  let f (x : ℝ) := exp (-b * x ^ 2)
  have hf : ∀ x : ℝ, 0 ≤ f x := fun x ↦ (exp_pos _).le
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (mem_Ici.mp hx) hxy 2) (neg_nonpos.mpr hb.le))
  have hint : IntegrableOn f (Ioi (0 : ℝ)) := (integrable_exp_neg_mul_sq hb).integrableOn
  have hsNat := hanti.summable_of_integrableOn_Ioi_zero hint (fun x _ ↦ hf x)
  have hsInt : Summable (fun j : ℤ ↦ f (j : ℝ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hsNat, by simpa [f] using hsNat⟩
  have hsShift : Summable (fun j : ℤ ↦ f ((j - i : ℤ) : ℝ)) :=
    (Equiv.subRight i).summable_iff.mpr hsInt
  have htail : (∑' n : ℕ+, f (n : ℝ)) ≤ sqrt (π / b) / 2 := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℝ)), ← integral_gaussian_Ioi]
    simpa only [Nat.cast_succ, f] using hanti.tsum_add_one_le_integral hint (fun x _ ↦ hf x)
  change ∑ j ∈ s, f ((j - i : ℤ) : ℝ) ≤ _
  calc
    _ ≤ ∑' j : ℤ, f ((j - i : ℤ) : ℝ) := hsShift.sum_le_tsum _ fun j _ ↦ hf _
    _ = ∑' j : ℤ, f (j : ℝ) := (Equiv.subRight i).tsum_eq (fun j : ℤ ↦ f (j : ℝ))
    _ = 1 + 2 * (∑' n : ℕ+, f (n : ℝ)) := by
      rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (f := fun j ↦ f (j : ℝ))]
      · simp [f]
      · intro j
        simp [f]
      · exact hsInt
    _ ≤ _ := by linarith

theorem sum_sq_le_of_gaussian (s : Finset ℤ) (i : ℤ) {d C : ℝ} (hd : 1 ≤ d)
    (K : ℤ → ℝ) (hnonneg : ∀ j ∈ s, 0 ≤ K j)
    (hgauss : ∀ j ∈ s, K j ≤ C / sqrt d * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * d))) :
    (∑ j ∈ s, K j ^ 2) ≤ C ^ 2 * (1 + sqrt (2 * π)) / sqrt d := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hsd : 0 < sqrt d := sqrt_pos.2 hd0
  have hexp (j : ℤ) :
      (C / sqrt d * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * d))) ^ 2 =
        (C ^ 2 / d) * exp (-(1 / (2 * d)) * ((j - i : ℤ) : ℝ) ^ 2) := by
    rw [mul_pow, div_pow, sq_sqrt hd0.le, pow_two (exp _), ← exp_add]
    congr 2
    ring
  calc
    _ ≤ ∑ j ∈ s, (C / sqrt d * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * d))) ^ 2 :=
      Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (hnonneg j hj) (hgauss j hj) 2
    _ = (C ^ 2 / d) * ∑ j ∈ s, exp (-(1 / (2 * d)) * ((j - i : ℤ) : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hexp j
    _ ≤ (C ^ 2 / d) * (1 + sqrt (π / (1 / (2 * d)))) :=
      mul_le_mul_of_nonneg_left (sum_int_gaussian_sub_le s i (by positivity)) (by positivity)
    _ ≤ _ := by
      have hrewrite : π / (1 / (2 * d)) = (2 * π) * d := by field_simp
      rw [hrewrite, sqrt_mul (by positivity : 0 ≤ 2 * π)]
      have hs1 : 1 ≤ sqrt d := by simpa using sqrt_le_sqrt hd
      have hbound : 1 + sqrt (2 * π) * sqrt d ≤ (1 + sqrt (2 * π)) * sqrt d := by linarith
      calc
        _ ≤ C ^ 2 / d * ((1 + sqrt (2 * π)) * sqrt d) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = C ^ 2 / (sqrt d) ^ 2 * ((1 + sqrt (2 * π)) * sqrt d) := by rw [sq_sqrt hd0.le]
        _ = _ := by field_simp

/-- Both squared Robin kernel marginals are uniformly bounded by `C / √d` over finite
sets of nonnegative sites. The fixed site may be at the wall. -/
theorem reflectedTiltedTransition_sum_sq_le (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ), 0 < N → 2 * |A| ≤ sqrt N →
      0 < d → (d : ℝ) ≤ T * N → ∀ (s : Finset ℤ) (i : ℤ),
      0 ≤ i → (∀ j ∈ s, 0 ≤ j) →
      let m := sqrt N / (sqrt N + A)
      (∑ j ∈ s, reflectedTiltedTransition m d i j ^ 2) ≤ C / sqrt d ∧
      (∑ j ∈ s, reflectedTiltedTransition m d j i ^ 2) ≤ C / sqrt d := by
  obtain ⟨G, hG, hGbound⟩ := reflectedTiltedTransition_le_gaussian A hT
  refine ⟨G ^ 2 * (1 + sqrt (2 * π)), by positivity, ?_⟩
  intro N d hN hNA hd hshort s i hi hsites m
  have hN0 : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  have hm : 0 ≤ m := div_nonneg hN0.le (by linarith [neg_abs_le A])
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · refine sum_sq_le_of_gaussian s i hd1 _
      (fun j _ ↦ reflectedTiltedTransition_nonneg hm d i j) ?_
    exact fun j hj ↦ hGbound N d hN hNA hd hshort i j hi (hsites j hj)
  · refine sum_sq_le_of_gaussian s i hd1 _
      (fun j _ ↦ reflectedTiltedTransition_nonneg hm d j i) ?_
    intro j hj
    have hsym : ((i - j : ℤ) : ℝ) ^ 2 = ((j - i : ℤ) : ℝ) ^ 2 := by push_cast; ring
    simpa only [hsym] using hGbound N d hN hNA hd hshort j i (hsites j hj) hi

/-- A specified wall mark or a single fixed terminal link costs the squared pointwise
bound `C / d` for any positive gap. -/
theorem reflectedTiltedTransition_sq_le_inv (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ), 0 < N → 2 * |A| ≤ sqrt N →
      0 < d → (d : ℝ) ≤ T * N → ∀ (i j : ℤ), 0 ≤ i → 0 ≤ j →
      reflectedTiltedTransition (sqrt N / (sqrt N + A)) d i j ^ 2 ≤ C / d := by
  obtain ⟨G, hG, hGbound⟩ := reflectedTiltedTransition_le_gaussian A hT
  refine ⟨G ^ 2, by positivity, ?_⟩
  intro N d hN hNA hd hshort i j hi hj
  have hN0 : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  have hm : 0 ≤ sqrt N / (sqrt N + A) := div_nonneg hN0.le (by linarith [neg_abs_le A])
  have hq : reflectedTiltedTransition (sqrt N / (sqrt N + A)) d i j ≤ G / sqrt d :=
    (hGbound N d hN hNA hd hshort i j hi hj).trans
      (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  calc
    _ ≤ (G / sqrt d) ^ 2 := pow_le_pow_left₀ (reflectedTiltedTransition_nonneg hm d i j) hq 2
    _ = _ := by rw [div_pow, sq_sqrt (Nat.cast_nonneg d)]

/-- A zero-duration gap forces its two positions to coincide. Either marginal of the
squared transition therefore has mass at most one. -/
theorem reflectedTiltedTransition_sum_sq_zero_le (m : ℝ) (S : Finset ℤ) (i : ℤ) (hi : 0 ≤ i) :
    (∑ j ∈ S, reflectedTiltedTransition m 0 i j ^ 2) ≤ 1 ∧
      (∑ j ∈ S, reflectedTiltedTransition m 0 j i ^ 2) ≤ 1 := by
  have h (j : ℤ) : reflectedTiltedTransition m 0 i j ^ 2 = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · simp [hj, hi]
    · simp [hj, Ne.symm hj, hi]
  have h' (j : ℤ) : reflectedTiltedTransition m 0 j i ^ 2 = if j = i then 1 else 0 := by
    by_cases hj : j = i <;> simp [hj, hi]
  simp only [h, h', Finset.sum_ite_eq', and_self]
  split_ifs <;> norm_num

end HalfSpaceKPZ.Polymer
