import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# A deterministic median for a bounded particle count
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem exists_bounded_count_median {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → ℕ) (hN : Measurable N)
    (n : ℕ) (hBound : ∀ ω,N ω ≤ n) :
    ∃ m ≤ n, (1/2:ℝ) ≤ P.real {ω | N ω ≤ m} ∧
      (1/2:ℝ) ≤ P.real {ω | m ≤ N ω} := by
  classical
  have hExists : ∃ m : ℕ,(1/2:ℝ) ≤ P.real {ω | N ω ≤ m} := by
    refine ⟨n,?_⟩
    have hEq : {ω | N ω ≤ n}=(univ : Set Ω) := Set.eq_univ_of_forall hBound
    rw [hEq,measureReal_univ_eq_one]
    norm_num
  let m := Nat.find hExists
  have hLow : (1/2:ℝ) ≤ P.real {ω | N ω ≤ m} := Nat.find_spec hExists
  have hM : m ≤ n := Nat.find_min' hExists (by
    have hEq : {ω | N ω ≤ n}=(univ : Set Ω) := Set.eq_univ_of_forall hBound
    rw [hEq,measureReal_univ_eq_one]
    norm_num)
  refine ⟨m,hM,hLow,?_⟩
  cases hm : m with
  | zero => simp only [hm,Nat.zero_le,setOf_true,measureReal_univ_eq_one]; norm_num
  | succ j =>
    have hNo : ¬(1/2:ℝ) ≤ P.real {ω | N ω ≤ j} := Nat.find_min hExists (by dsimp only [m] at hm; omega)
    have hMeas : MeasurableSet {ω | N ω ≤ j} := measurableSet_le hN measurable_const
    have hEq : {ω | N ω ≤ j}ᶜ={ω | m ≤ N ω} := by ext ω; simp only [mem_compl_iff,mem_setOf_eq,hm]; omega
    have hMass := measureReal_add_measureReal_compl (μ := P) hMeas
    rw [hEq,measureReal_univ_eq_one] at hMass
    rw [hm] at hMass
    have hNo' := lt_of_not_ge hNo
    linarith only [hMass,hNo']

theorem bounded_count_median_le_of_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → ℕ) (m : ℕ)
    (hMedian : (1/2:ℝ) ≤ P.real {ω | m ≤ N ω}) {B : ℝ}
    (hTail : P.real {ω | B < (N ω:ℝ)} < 1/2) : (m:ℝ) ≤ B := by
  by_contra! h
  have hSub : {ω | m ≤ N ω} ⊆ {ω | B < (N ω:ℝ)} := by
    intro ω hω
    exact h.trans_le (by exact_mod_cast hω)
  have hMeasure := measureReal_mono hSub (measure_ne_top P _)
  exact hTail.not_ge (hMedian.trans hMeasure)

end
end AggarwalHuang
