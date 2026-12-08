import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reciprocal sum for linearly separated starting heights

A linear lower bound on the heights controls the reciprocal sum
obtained when testing a Gaussian perturbation below the lowest pin.
-/

namespace AggarwalHuang

open Set
open scoped BigOperators

noncomputable section

private theorem reciprocal_arithmetic_sum {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (n : ℕ) :
    ∑ i ∈ Finset.range n, (η+a*(i:ℝ))⁻¹ ≤
      η⁻¹+a⁻¹*Real.log (1+a*(n:ℝ)/η) := by
  have hLog (k : ℕ) : 0 ≤ Real.log (1+a*(k:ℝ)/η) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (mul_nonneg ha.le (Nat.cast_nonneg _)) hη.le))
  cases n with
  | zero =>
    rw [Finset.sum_range_zero]
    exact add_nonneg (inv_nonneg.mpr hη.le) (mul_nonneg (inv_nonneg.mpr ha.le) (hLog 0))
  | succ n =>
    let f (x : ℝ) := (η+a*x)⁻¹
    have hAnti : AntitoneOn f (Icc (0:ℝ) (0+(n:ℝ))) := by
      intro x hx y _ hxy
      exact inv_anti₀ (add_pos_of_pos_of_nonneg hη (mul_nonneg ha.le hx.1))
        (add_le_add_right (mul_le_mul_of_nonneg_left hxy ha.le) _)
    have hSum := hAnti.sum_le_integral
    simp only [zero_add] at hSum
    have hInt : (∫ x in (0:ℝ)..(n:ℝ), f x) = a⁻¹*Real.log (1+a*(n:ℝ)/η) := by
      change (∫ x in (0:ℝ)..(n:ℝ), (η+a*x)⁻¹) = _
      rw [intervalIntegral.integral_comp_add_mul (f := fun x : ℝ => x⁻¹) ha.ne',
        mul_zero,add_zero,integral_inv_of_pos hη (by positivity),smul_eq_mul,
        add_div,div_self hη.ne']
    rw [hInt] at hSum
    rw [Finset.sum_range_succ']
    have hn : (n:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.le_succ n
    have hLog' : Real.log (1+a*(n:ℝ)/η) ≤ Real.log (1+a*((n+1:ℕ):ℝ)/η) :=
      Real.log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn ha.le) hη.le) 1)
    have hMono := mul_le_mul_of_nonneg_left hLog' (inv_nonneg.mpr ha.le)
    have h := hSum.trans hMono
    change (∑ i ∈ Finset.range n, (η+a*((i+1:ℕ):ℝ))⁻¹) ≤ _ at h
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact (add_le_add_left h _).trans_eq (add_comm _ _)

/-- The dyadic Gaussian estimate uses this bound on the sum of
reciprocal distances to a point below the lowest starting height. -/
theorem reciprocal_sum_of_linear_height_bound
    (n : ℕ) (x : ℕ → ℝ) {a η M : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hM : 0 ≤ M) (hNonneg : ∀ i < n, 0 ≤ x i)
    (hGap : ∀ i < n, a*(i:ℝ)-M ≤ x i) :
    ∑ i ∈ Finset.range n, (η+x i)⁻¹ ≤ (M/a+2)/η+a⁻¹*Real.log (1+a*(n:ℝ)/η) := by
  let m := ⌈M/a⌉₊
  let f (i : ℕ) := (η+x i)⁻¹
  have hm : M/a ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < M/a+1 := Nat.ceil_lt_add_one (div_nonneg hM ha.le)
  have hMa : M ≤ a*(m:ℝ) := by
    simpa only [mul_comm a] using (div_le_iff₀ ha).mp hm
  have hEach (i : ℕ) (hi : i < n) : f i ≤ η⁻¹ :=
    inv_anti₀ hη (le_add_of_nonneg_right (hNonneg i hi))
  have hD : ((m:ℝ)+1)*η⁻¹ ≤ (M/a+2)/η := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith only [hm']) (inv_nonneg.mpr hη.le)
  have hLog : 0 ≤ Real.log (1+a*(n:ℝ)/η) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (mul_nonneg ha.le (Nat.cast_nonneg _)) hη.le))
  by_cases h : n ≤ m
  · have h₁ : (∑ i ∈ Finset.range n, f i) ≤ (n:ℝ)*η⁻¹ := by
      exact (Finset.sum_le_sum fun i hi => hEach i (Finset.mem_range.mp hi)).trans_eq (by simp)
    exact (h₁.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n ≤ m+1 by omega)) (inv_nonneg.mpr hη.le))).trans
      (hD.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ha.le) hLog)))
  have hMn : m ≤ n := Nat.le_of_lt (lt_of_not_ge h)
  have hSplit := Finset.sum_range_add f m (n-m)
  rw [Nat.add_sub_of_le hMn] at hSplit
  change ∑ i ∈ Finset.range n, f i ≤ _
  rw [hSplit]
  have hLow : (∑ i ∈ Finset.range m, f i) ≤ (m:ℝ)*η⁻¹ := by
    exact (Finset.sum_le_sum fun i hi => hEach i ((Finset.mem_range.mp hi).trans_le hMn)).trans_eq
      (by simp)
  have hHigh : (∑ i ∈ Finset.range (n-m), f (m+i)) ≤
      η⁻¹+a⁻¹*Real.log (1+a*(n:ℝ)/η) := by
    have hEach' (i : ℕ) (hi : i < n-m) : f (m+i) ≤ (η+a*(i:ℝ))⁻¹ := by
      apply inv_anti₀ (add_pos_of_pos_of_nonneg hη (mul_nonneg ha.le (Nat.cast_nonneg _)))
      have hR := hGap (m+i) (by omega)
      push_cast at hR
      linarith only [hR,hMa]
    refine (Finset.sum_le_sum fun i hi => hEach' i (Finset.mem_range.mp hi)).trans
      ((reciprocal_arithmetic_sum ha hη (n-m)).trans ?_)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
    apply Real.log_le_log (by positivity)
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le n m) ha.le) hη.le) 1
  have hFinal : (m:ℝ)*η⁻¹+(η⁻¹+a⁻¹*Real.log (1+a*(n:ℝ)/η)) ≤
      (M/a+2)/η+a⁻¹*Real.log (1+a*(n:ℝ)/η) := by linarith only [hD]
  exact (add_le_add hLow hHigh).trans hFinal

end
end AggarwalHuang
