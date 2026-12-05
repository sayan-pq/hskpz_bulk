module

public import HalfSpaceKPZ.Probability.DyadicMidpointChaining
public import Mathlib.MeasureTheory.Measure.OuterMeasure

/-! # Probability of a modulus violation from dyadic midpoint errors -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Union bound over dyadic levels and the initial chord. This lets each level
be controlled by the sum of the conditional midpoint errors in its cells. -/
theorem measure_dyadic_modulus_bad_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ → ℝ) (hf : ∀ ω, Continuous (f ω)) {A B α r : ℝ}
    (hA : 0 ≤ A) (hα : 0 < α) (hr : 0 < r) (hr₁ : r < 1) (hrα : r ≤ (1/2:ℝ)^α)
    (hAB : B ≤ A*(r-1/2)) :
    let K := (A+2*(A*r)/(1-r))*(2:ℝ)^α
    μ {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, K*dist s t^α < dist (f ω s) (f ω t)} ≤
      μ {ω | A < dist (f ω 1) (f ω 0)} +
        ∑' n : ℕ, μ {ω | ∃ k : ℤ, 0 ≤ k ∧ k < ((2^n:ℕ):ℤ) ∧
          B*r^n < |dyadicMidpointChordDefect (f ω) n k|} := by
  intro K
  let E : Set Ω := {ω | A < dist (f ω 1) (f ω 0)}
  let D (n : ℕ) : Set Ω := {ω | ∃ k : ℤ, 0 ≤ k ∧ k < ((2^n:ℕ):ℤ) ∧
    B*r^n < |dyadicMidpointChordDefect (f ω) n k|}
  have hSub : {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, K*dist s t^α < dist (f ω s) (f ω t)} ⊆
      E ∪ ⋃ n, D n := by
    rintro ω ⟨s,hs,t,ht,hst⟩
    by_contra hn
    have hbase : dist (f ω 1) (f ω 0) ≤ A := le_of_not_gt fun h ↦ hn (Or.inl h)
    have hmid (n : ℕ) (k : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < ((2^n:ℕ):ℤ)) :
        |dyadicMidpointChordDefect (f ω) n k| ≤ B*r^n := by
      apply le_of_not_gt
      intro h
      exact hn (Or.inr (mem_iUnion.mpr ⟨n,⟨k,hk₀,hk₁,h⟩⟩))
    exact hst.not_ge (dyadic_holder_bound_of_chordDefect_le (f ω) (hf ω)
      hA hα hr hr₁ hrα hAB hbase hmid s hs t ht)
  exact (measure_mono hSub).trans ((measure_union_le ..).trans
    (add_le_add le_rfl (measure_iUnion_le D)))

end HalfSpaceKPZ
