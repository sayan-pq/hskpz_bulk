import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The shrinking scales in Section 13

The contraction of the rank scale retains a definite margin between
the error exponents in (13.31) and the exponent required in (13.21).
-/

namespace AggarwalHuang

noncomputable section

/-- The scale exponent in (13.20). -/
def tallPreliminaryScaleExponent (α β : ℝ) : ℝ :=
  max (3/4) (β+(1-α)/2)

/-- The exponents of all three errors in (13.31). -/
def tallPreliminaryErrorExponent (α β : ℝ) : ℝ :=
  max (α-1/4) (β+(α-1)/2)

theorem tallPreliminaryScaleExponent_bounds {α β : ℝ}
    (hα : 2*β-9/10 ≤ α) :
    3/4 ≤ tallPreliminaryScaleExponent α β ∧ tallPreliminaryScaleExponent α β ≤ 19/20 := by
  exact ⟨le_max_left .., max_le (by norm_num) (by linarith only [hα])⟩

theorem tallPreliminary_rank_error_eq (α β : ℝ) :
    α-1+tallPreliminaryScaleExponent α β = tallPreliminaryErrorExponent α β := by
  rw [tallPreliminaryScaleExponent,tallPreliminaryErrorExponent,add_max]
  congr 1 <;> ring

/-- Uniform slack absorbs constant and logarithmic losses in both cases
of the proof of Proposition 13.2. -/
theorem tallPreliminary_error_exponent_le {α β : ℝ}
    (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    tallPreliminaryErrorExponent α β+1/10000 ≤
      tallPreliminaryScaleExponent α β*(α-1/200) := by
  have hD := (tallPreliminaryScaleExponent_bounds hα).2
  by_cases h : β+(1-α)/2 ≤ 3/4
  · rw [tallPreliminaryScaleExponent,max_eq_left h,tallPreliminaryErrorExponent,
      max_eq_left (by linarith only [h])]
    linarith only [hMax]
  · have h' : 3/4 ≤ β+(1-α)/2 := le_of_not_ge h
    have hE : α-1/4 ≤ β+(α-1)/2 := by linarith only [h']
    have hProduct : (1-α)*(α-2*β+1) ≥ 1/100 := by
      calc
        _ ≥ (1/10:ℝ)*(α-2*β+1) :=
          mul_le_mul_of_nonneg_right (by linarith only [hMax]) (by linarith only [hα])
        _ ≥ _ := by linarith only [hα]
    rw [tallPreliminaryScaleExponent,max_eq_right h'] at hD ⊢
    rw [tallPreliminaryErrorExponent,max_eq_right hE]
    nlinarith only [hProduct,hD]

/-- Every legal starting exponent reaches the terminal tolerance after
at most 257 steps of size 1/250. The terminal exponent remains in the
range required by the one-step estimate. -/
theorem exists_tallPreliminary_stop {α β : ℝ}
    (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    ∃ m : ℕ, m ≤ 257 ∧
      2*β-9/10 ≤ α-(m:ℝ)/250 ∧ α-(m:ℝ)/250 ≤ 2*β-7/8 ∧
      ∀ j < m, 2*β-7/8 < α-(j:ℝ)/250 := by
  have hExists : ∃ m : ℕ, α-(m:ℝ)/250 ≤ 2*β-7/8 := by
    refine ⟨257,?_⟩
    norm_num
    linarith only [hβ,hMax]
  let m := Nat.find hExists
  have hm : α-(m:ℝ)/250 ≤ 2*β-7/8 := Nat.find_spec hExists
  have hBefore (j : ℕ) (hj : j < m) : 2*β-7/8 < α-(j:ℝ)/250 :=
    lt_of_not_ge (Nat.find_min hExists hj)
  refine ⟨m,Nat.find_min' hExists (show α-(257:ℕ)/250 ≤ 2*β-7/8 by
    norm_num; linarith only [hβ,hMax]),?_,hm,hBefore⟩
  by_cases h0 : m=0
  · simpa only [h0,Nat.cast_zero,zero_div,sub_zero] using hα
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h := hBefore j (by rw [hj]; exact Nat.lt_succ_self j)
    rw [hj,Nat.cast_succ]
    linarith only [h]

end
end AggarwalHuang
