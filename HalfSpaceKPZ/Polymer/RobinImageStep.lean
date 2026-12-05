module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring

/-! # An integral representation for finite image sums on a uniform grid -/

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- A sum over cells of width `δ` is the integral of its step function on the half-line.
The zero extension expresses finiteness without a varying upper integration limit. -/
theorem integral_floor_step_eq_sum {δ : ℝ} (hδ : 0 < δ) (f : ℕ → ℝ) (M : ℕ)
    (hf : ∀ n, M ≤ n → f n = 0) :
    (∫ x in Ici (0 : ℝ), f ⌊x / δ⌋₊) = δ * ∑ n ∈ Finset.range M, f n := by
  let cell (n : ℕ) := Ico (δ * (n : ℝ)) (δ * ((n : ℝ) + 1))
  have hcell (n : ℕ) : MeasurableSet (cell n) := measurableSet_Ico
  have hrepr : (Ici (0 : ℝ)).indicator (fun x ↦ f ⌊x / δ⌋₊) = fun x ↦
      ∑ n ∈ Finset.range M, (cell n).indicator (fun _ ↦ f n) x := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
      let k := ⌊x / δ⌋₊
      have hmem (n : ℕ) : x ∈ cell n ↔ k = n := by
        rw [Nat.floor_eq_iff (div_nonneg hx hδ.le)]
        change (δ * (n : ℝ) ≤ x ∧ x < δ * ((n : ℝ) + 1)) ↔
          ((n : ℝ) ≤ x / δ ∧ x / δ < (n : ℝ) + 1)
        rw [le_div_iff₀ hδ, div_lt_iff₀ hδ]
        simp only [mul_comm δ]
      simp only [indicator_apply, hmem]
      change f k = ∑ n ∈ Finset.range M, if k = n then f n else 0
      by_cases hk : k ∈ Finset.range M
      · rw [Finset.sum_eq_single k]
        · simp
        · intro n _ hne
          simp [Ne.symm hne]
        · exact fun h ↦ (h hk).elim
      · rw [hf k (Nat.le_of_not_gt (fun h ↦ hk (Finset.mem_range.mpr h)))]
        symm
        apply Finset.sum_eq_zero
        intro n hn
        have hne : k ≠ n := fun h ↦ hk (h ▸ hn)
        simp [hne]
    · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]
      symm
      apply Finset.sum_eq_zero
      intro n _
      have hnot : x ∉ cell n := fun h ↦ hx ((mul_nonneg hδ.le (Nat.cast_nonneg n)).trans h.1)
      exact indicator_of_notMem hnot _
  rw [← integral_indicator measurableSet_Ici, hrepr]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_indicator (hcell n), setIntegral_const, measureReal_def]
    have hlength : δ * ((n : ℝ) + 1) - δ * (n : ℝ) = δ := by ring
    simp [cell, Real.volume_Ico, hlength, hδ.le, smul_eq_mul]
  · intro n _
    rw [integrable_indicator_iff (hcell n)]
    exact integrableOn_const measure_Ico_lt_top.ne

end HalfSpaceKPZ.Polymer
