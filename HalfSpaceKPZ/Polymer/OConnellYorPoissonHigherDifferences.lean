module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonIncrement
import HalfSpaceKPZ.Polymer.OConnellYorPoissonBridgeMass
import Mathlib.Algebra.BigOperators.Intervals

/-! # All fixed-order differences of the Poisson transition -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private def oyConvolve (f g : ℤ → ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then ∑ j ∈ range (n.toNat+1), f (j:ℤ)*g (n-(j:ℤ)) else 0

private theorem oyConvolve_comm (f g : ℤ → ℝ) (n : ℤ) :
    oyConvolve f g n = oyConvolve g f n := by
  by_cases hn : 0 ≤ n
  · rw [oyConvolve,oyConvolve,ite_eq_left hn,ite_eq_left hn,← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n.toNat := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hn' := Int.toNat_of_nonneg hn
    have he : (n.toNat+1-1-i:ℕ) = n.toNat-i := by omega
    rw [he,Int.natCast_sub hi',hn',sub_sub_cancel,mul_comm]
  · simp [oyConvolve,hn]

private theorem oyConvolve_sub_one_left (f g : ℤ → ℝ) (hf : f (-1) = 0) (n : ℤ) :
    oyConvolve f g n - oyConvolve f g (n-1) =
      oyConvolve (fun j ↦ f j-f (j-1)) g n := by
  by_cases hn : 0 ≤ n
  · rw [← Int.toNat_of_nonneg hn]
    generalize n.toNat = k
    cases k with
    | zero => simp [oyConvolve,hf,Int.reduceNeg]
    | succ k =>
      have he : ((k+1:ℕ):ℤ)-1 = (k:ℤ) := by omega
      simp only [he,oyConvolve,Int.natCast_nonneg,ite_eq_left,Int.toNat_natCast,sub_mul,sum_sub_distrib]
      congr 1
      nth_rw 2 [sum_range_succ']
      simp only [Nat.cast_succ,add_sub_cancel_right,Nat.cast_zero,zero_sub,hf,zero_mul,add_zero]
      apply sum_congr rfl
      intro i _
      rw [show (k:ℤ)+1-((i:ℤ)+1) = (k:ℤ)-(i:ℤ) by ring]
  · have hn' : ¬ 0 ≤ n-1 := by omega
    simp only [oyConvolve,ite_eq_right hn,ite_eq_right hn',sub_zero]

private theorem oyConvolve_sub_one_right (f g : ℤ → ℝ) (hg : g (-1) = 0) (n : ℤ) :
    oyConvolve f g n - oyConvolve f g (n-1) =
      oyConvolve f (fun j ↦ g j-g (j-1)) n := by
  rw [oyConvolve_comm f g n,oyConvolve_comm f g (n-1),oyConvolve_sub_one_left g f hg,
    oyConvolve_comm]

private theorem oyPoissonAtom_eq_convolve (r s : ℝ≥0) (n : ℤ) :
    oyPoissonAtom (r+s) n = oyConvolve (oyPoissonAtom r) (oyPoissonAtom s) n := by
  by_cases hn : 0 ≤ n
  · rw [← Int.toNat_of_nonneg hn]
    generalize n.toNat = k
    rw [add_comm r s,poissonAtom_add_eq_sum_range]
    simp only [oyConvolve,Int.natCast_nonneg,ite_eq_left,Int.toNat_natCast]
    apply sum_congr rfl
    intro j hj
    rw [Int.natCast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj)),mul_comm]
  · simp [oyPoissonAtom,oyConvolve,hn]

/-- The k-fold backward difference, with the Poisson atom extended by zero
at negative levels. -/
@[expose] def oyPoissonBackwardDifference (r : ℝ≥0) : ℕ → ℤ → ℝ
  | 0, n => oyPoissonAtom r n
  | k+1, n => oyPoissonBackwardDifference r k n - oyPoissonBackwardDifference r k (n-1)

theorem oyPoissonBackwardDifference_eq_zero_of_neg (r : ℝ≥0) (k : ℕ) {n : ℤ} (hn : n < 0) :
    oyPoissonBackwardDifference r k n = 0 := by
  induction k generalizing n with
  | zero => simp [oyPoissonBackwardDifference,oyPoissonAtom,not_le_of_gt hn]
  | succ k ih =>
    simp only [oyPoissonBackwardDifference,ih hn,ih (by omega : n-1 < 0),sub_self]

private theorem oyPoissonBackwardDifference_add_eq_convolve (r s : ℝ≥0) (k : ℕ) (n : ℤ) :
    oyPoissonBackwardDifference (r+s) k n = oyConvolve (oyPoissonAtom r) (oyPoissonBackwardDifference s k) n := by
  induction k generalizing n with
  | zero => exact oyPoissonAtom_eq_convolve r s n
  | succ k ih =>
    simp only [oyPoissonBackwardDifference,ih]
    rw [oyConvolve_sub_one_right _ _ (oyPoissonBackwardDifference_eq_zero_of_neg _ _ (by decide))]

/-- One backward difference can be put on the first Poisson factor and
all remaining differences on the second factor in the exact convolution. -/
theorem oyPoissonBackwardDifference_add_succ (r s : ℝ≥0) (k n : ℕ) :
    oyPoissonBackwardDifference (r+s) (k+1) n =
      ∑ j ∈ range (n+1), (oyPoissonAtom r (j:ℤ)-oyPoissonAtom r ((j:ℤ)-1))*
        oyPoissonBackwardDifference s k ((n:ℤ)-(j:ℤ)) := by
  simp only [oyPoissonBackwardDifference,oyPoissonBackwardDifference_add_eq_convolve]
  rw [oyConvolve_sub_one_left _ _ (by norm_num [oyPoissonAtom])]
  simp [oyConvolve]

/-- With a bound M on the atoms at the split rate r, the k-fold difference
at the total rate (k+1)r is bounded by 2^k M^(k+1). -/
theorem abs_oyPoissonBackwardDifference_nsmul_le {r : ℝ≥0} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ n : ℕ, (poissonMeasure r).real {n} ≤ M) (k : ℕ) (n : ℤ) :
    |oyPoissonBackwardDifference ((k+1) • r) k n| ≤ (2:ℝ)^k*M^(k+1) := by
  induction k generalizing n with
  | zero =>
    simp only [zero_add,one_nsmul,oyPoissonBackwardDifference,pow_zero,pow_one,one_mul,abs_of_nonneg (oyPoissonAtom_nonneg _ _)]
    by_cases hn : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn,oyPoissonAtom_natCast]
      exact hM _
    · simpa only [oyPoissonAtom,ite_eq_right hn] using hM₀
  | succ k ih =>
    by_cases hn : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn,succ_nsmul',oyPoissonBackwardDifference_add_succ]
      let K := (2:ℝ)^k*M^(k+1)
      have hK : 0 ≤ K := by positivity
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j ∈ range (n.toNat+1), |oyPoissonAtom r (j:ℤ)-oyPoissonAtom r ((j:ℤ)-1)| *K := by
          apply sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)
        _ ≤ (2*M)*K := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right
            ((poissonAtom_sum_abs_sub_le r M hM n.toNat).trans (sub_le_self _ (oyPoissonAtom_nonneg _ _))) hK
        _ = _ := by simp only [K,pow_succ (2:ℝ),pow_succ M (k+1)]; ring
    · rw [oyPoissonBackwardDifference_eq_zero_of_neg _ _ (lt_of_not_ge hn),abs_zero]
      positivity

/-- In every order the backward Poisson difference has the diffusive
supremum bound r^(-(k+1)/2), uniformly in the integer level and positive rate. -/
theorem exists_oyPoissonBackwardDifference_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ≥0), 0 < r → ∀ n : ℤ,
      |oyPoissonBackwardDifference r k n| ≤ C/(√(r:ℝ))^(k+1) := by
  obtain ⟨C,hC,hB⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  refine ⟨(2:ℝ)^k*(C*√((k:ℝ)+1))^(k+1),by positivity,?_⟩
  intro r hr n
  let q : ℝ≥0 := r/(k+1:ℕ)
  have hq : 0 < q := div_pos hr (by positivity)
  have hSplit : (k+1) • q = r := by
    dsimp only [q]
    rw [nsmul_eq_mul,div_eq_mul_inv,mul_left_comm,mul_inv_cancel₀ _ ,mul_one]
    positivity
  have hEstimate := abs_oyPoissonBackwardDifference_nsmul_le (by positivity : 0 ≤ C/√(q:ℝ))
    (fun j ↦ hB q j hq) k n
  rw [hSplit] at hEstimate
  refine hEstimate.trans_eq ?_
  rw [show (q:ℝ) = (r:ℝ)/((k:ℝ)+1) by simp [q],Real.sqrt_div (NNReal.coe_nonneg r),
    div_div_eq_mul_div,div_pow,mul_div_assoc]

end HalfSpaceKPZ.Polymer
