import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import SixVertexJams.BrownianGibbs
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Tightness from the coordinate path laws

A product of compact path sets controls the infinitely many ranks.
The complement estimate sums errors over the ranks.
-/

namespace SixVertexJams

open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

/-- A strictly positive summable allocation of a prescribed total mass. -/
theorem exists_positive_tsum_le {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ e : ℕ → ℝ≥0∞, (∀ i, 0 < e i) ∧ (∑' i, e i) ≤ ε := by
  let d := min ε 1
  have hd : 0 < d := lt_min hε zero_lt_one
  let e (i : ℕ) := d * ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1))
  have he (i : ℕ) : 0 < e i := by
    apply ENNReal.mul_pos hd.ne'
    exact (ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) _)).ne'
  refine ⟨e, he, ?_⟩
  ·
    have hS : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) :=
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left _
        |>.congr fun i => by rw [pow_succ']
    have hSS : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)]
      norm_num
    unfold e
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hS,
      hSS, ENNReal.ofReal_one, mul_one]
    exact min_le_left _ _

theorem isTightMeasureSet_pi_of_marginals {X : ℕ → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, OpensMeasurableSpace (X i)] {μs : ℕ → ProbabilityMeasure (∀ i, X i)}
    (h : ∀ i : ℕ, IsTightMeasureSet (range fun n =>
      (μs n : Measure (∀ i, X i)).map (fun L => L i))) :
    IsTightMeasureSet (range fun n => (μs n : Measure (∀ i, X i))) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨e, he, hsum⟩ := exists_positive_tsum_le hε
  have hK (i : ℕ) := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i) (e i) (he i)
  choose K hKc hKμ using hK
  let S : Set (∀ i, X i) := {L | ∀ i, L i ∈ K i}
  refine ⟨S, isCompact_pi_infinite hKc, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hSc : Sᶜ = ⋃ i : ℕ, (fun L : (∀ i, X i) => L i) ⁻¹' (K i)ᶜ := by
    ext L
    simp [S]
  rw [hSc]
  apply (measure_iUnion_le _).trans
  apply le_trans _ hsum
  apply ENNReal.tsum_le_tsum
  intro i
  have hEval : Measurable (fun L : (∀ i, X i) => L i) := measurable_pi_apply i
  rw [← Measure.map_apply hEval ((hKc i).isClosed.measurableSet.compl)]
  exact hKμ i _ (mem_range_self n)

theorem LineEnsemble.isTightMeasureSet_arcticEnsemble_of_rank
    {μs : ℕ → ProbabilityMeasure LineEnsemble.Ensemble}
    (h : ∀ i : ℕ, IsTightMeasureSet (range fun n =>
      (μs n : Measure LineEnsemble.Ensemble).map (fun L => L i))) :
    IsTightMeasureSet (range fun n => (μs n : Measure LineEnsemble.Ensemble)) :=
  isTightMeasureSet_pi_of_marginals h

end

end SixVertexJams
