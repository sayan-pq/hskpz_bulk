import SixVertexJams.TightProbabilityLaws
import Mathlib.MeasureTheory.Measure.Real

/-!
# Weak convergence from shifted tail comparisons

A fixed positive separation of the thresholds lets mesh estimates be
combined with the Portmanteau theorem even when the target law has atoms.
-/

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section

private theorem measure_Ioi_le_of_shifted_tails {μ ν : Measure ℝ} {a : ℝ}
    (h : ∀ b > a, μ (Ioi b) ≤ ν (Ioi a)) : μ (Ioi a) ≤ ν (Ioi a) := by
  let b (n : ℕ) := a + 1 / (n + 1 : ℝ)
  have hB (n : ℕ) : a < b n := lt_add_of_pos_right a (by positivity)
  have hM : Monotone (fun n => Ioi (b n)) := by
    intro i j hij
    apply Ioi_subset_Ioi
    dsimp only [b]
    apply add_le_add_left
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_right (by exact_mod_cast hij) _
  have hUnion : (⋃ n, Ioi (b n)) = Ioi a := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => Ioi_subset_Ioi (hB i).le
    · intro x hx
      have hp : 0 < x - a := sub_pos.mpr hx
      obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hp).exists
      apply mem_iUnion.mpr
      refine ⟨n, ?_⟩
      change a + 1 / (n + 1 : ℝ) < x
      linarith only [hn]
  have hT := tendsto_measure_iUnion_atTop (μ := μ) hM
  rw [hUnion] at hT
  change Tendsto (fun n : ℕ => μ (Ioi (b n))) atTop (𝓝 (μ (Ioi a))) at hT
  exact le_of_tendsto' hT (fun n => h (b n) (hB n))

private theorem measure_eq_of_weak_shifted_tails
    {μs : ℕ → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hOver : ∀ a b : ℝ, a < b → ∀ ε : ℝ≥0, 0 < ε →
      ∀ᶠ n in atTop, (μs n : Measure ℝ) (Ioi b) ≤ (ν : Measure ℝ) (Ioi a) + ε)
    (hUnder : ∀ a b : ℝ, a < b → ∀ ε : ℝ≥0, 0 < ε →
      ∀ᶠ n in atTop, (ν : Measure ℝ) (Ioi b) ≤ (μs n : Measure ℝ) (Ioi a) + ε) :
    μ = ν := by
  have h₁ (a b : ℝ) (hab : a < b) : (μ : Measure ℝ) (Ioi b) ≤ (ν : Measure ℝ) (Ioi a) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_Ioi).trans
      (liminf_le_of_frequently_le' (hOver a b hab ε hε).frequently)
  have h₂ (a b : ℝ) (hab : a < b) : (ν : Measure ℝ) (Ioi b) ≤ (μ : Measure ℝ) (Ioi a) := by
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    apply (tsub_le_iff_right).mp
    have hU := hUnder c b hcb ε hε
    have hE : ∀ᶠ n in atTop, (ν : Measure ℝ) (Ioi b) - (ε : ℝ≥0∞) ≤ (μs n : Measure ℝ) (Ici c) :=
      hU.mono fun n hn => (tsub_le_iff_right.mpr hn).trans (measure_mono Ioi_subset_Ici_self)
    exact (le_limsup_of_frequently_le' hE.frequently).trans
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ isClosed_Ici).trans
        (measure_mono fun _ hx => hac.trans_le hx))
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_Iic
  intro a
  have hEq : (μ : Measure ℝ) (Ioi a) = (ν : Measure ℝ) (Ioi a) :=
    le_antisymm
      (measure_Ioi_le_of_shifted_tails (fun b hb => h₁ a b hb))
      (measure_Ioi_le_of_shifted_tails (fun b hb => h₂ a b hb))
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, hEq]

/-- Tight laws squeezed between shifted tails of a target law converge weakly. -/
theorem tendsto_probabilityMeasure_of_shifted_tails
    {μs : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hT : IsTightMeasureSet (range fun n => (μs n : Measure ℝ)))
    (hOver : ∀ a b : ℝ, a < b → ∀ ε : ℝ≥0, 0 < ε →
      ∀ᶠ n in atTop, (μs n : Measure ℝ) (Ioi b) ≤ (ν : Measure ℝ) (Ioi a) + ε)
    (hUnder : ∀ a b : ℝ, a < b → ∀ ε : ℝ≥0, 0 < ε →
      ∀ᶠ n in atTop, (ν : Measure ℝ) (Ioi b) ≤ (μs n : Measure ℝ) (Ioi a) + ε) :
    Tendsto μs atTop (𝓝 ν) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hTf : IsTightMeasureSet (range fun n => (μs (f n) : Measure ℝ)) :=
    hT.subset (by rintro _ ⟨n, rfl⟩; exact mem_range_self (f n))
  obtain ⟨μ, g, hg, hWeak⟩ := exists_weakSubsequence_of_tight (μs ∘ f) hTf
  have hFG : Tendsto (f ∘ g) atTop atTop := hf.comp hg.tendsto_atTop
  have hEq : μ = ν := measure_eq_of_weak_shifted_tails hWeak
    (fun a b hab ε hε => hFG.eventually (hOver a b hab ε hε))
    (fun a b hab ε hε => hFG.eventually (hUnder a b hab ε hε))
  exact ⟨g, hEq ▸ hWeak⟩

end

end SixVertexJams
