import SixVertexJams.TightProbabilityLaws
import SixVertexJams.EnsembleTightness
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A weakly convergent sequence of laws is uniformly tight

At each metric scale a finite collection of balls controls the whole
sequence. The intersection over the scales is closed and totally bounded.
-/

namespace SixVertexJams

open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ENNReal Topology

noncomputable section

private theorem exists_finite_closedBall_cover_of_weak {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Set X, F.Finite ∧ ∀ n, (μs n : Measure X) (⋃ y ∈ F, closedBall y δ)ᶜ ≤ ε := by
  by_cases hεTop : ε = ∞
  · exact ⟨∅, finite_empty, fun _ => by simp [hεTop]⟩
  have hεHalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  have hs : IsTightMeasureSet {(μ : Measure X)} := isTightMeasureSet_singleton
  obtain ⟨K, hK, hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hs (ε / 2) hεHalf
  obtain ⟨E, hE, hCover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ
  let U := ⋃ y ∈ E, Metric.ball y δ
  have hU : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hLim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hU.isClosed_compl
  have hμU : (μ : Measure X) Uᶜ ≤ ε / 2 :=
    (measure_mono (compl_subset_compl.mpr hCover)).trans (hKμ _ (mem_singleton _))
  have hLimStrict := (hLim.trans hμU).trans_lt (ENNReal.half_lt_self hε.ne' hεTop)
  have hEventually : ∀ᶠ n in atTop, (μs n : Measure X) Uᶜ < ε :=
    eventually_lt_of_limsup_lt hLimStrict (by isBoundedDefault)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  have hc (i : Fin N) : ∃ K : Set X, IsCompact K ∧ (μs i.val : Measure X) Kᶜ ≤ ε := by
    have hT : IsTightMeasureSet {(μs i.val : Measure X)} := isTightMeasureSet_singleton
    obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT ε hε
    exact ⟨K, hK, h _ (mem_singleton _)⟩
  choose Ks hKs hKsn using hc
  obtain ⟨F, hF, hFcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_iUnion hKs).totallyBounded δ hδ
  let V := ⋃ y ∈ E ∪ F, Metric.closedBall y δ
  refine ⟨E ∪ F, hE.union hF, ?_⟩
  intro n
  change (μs n : Measure X) Vᶜ ≤ _
  have hSubU : U ⊆ V := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp hx
    obtain ⟨hyE, hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨Or.inl hyE, ball_subset_closedBall hxy⟩⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (compl_subset_compl.mpr hSubU)).trans (hN n hn).le
  · let i : Fin N := ⟨n, lt_of_not_ge hn⟩
    have hSub : Ks i ⊆ V := by
      intro x hx
      obtain ⟨y, hy⟩ := mem_iUnion.mp (hFcover (mem_iUnion.mpr ⟨i, hx⟩))
      obtain ⟨hyF, hxy⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨Or.inr hyF, ball_subset_closedBall hxy⟩⟩
    exact (measure_mono (compl_subset_compl.mpr hSub)).trans (hKsn i)

/-- Weak convergence implies tightness of the sequence on a Polish space. -/
theorem isTightMeasureSet_of_weak {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun n => (μs n : Measure X)) := by
  letI := upgradeIsCompletelyMetrizable X
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨e, he, hSum⟩ := exists_positive_tsum_le hε
  let δ (j : ℕ) := (1 : ℝ) / (j + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  choose F hF hFμ using fun j => exists_finite_closedBall_cover_of_weak hμ (hδ j) (he j)
  let K (j : ℕ) := ⋃ y ∈ F j, closedBall y (δ j)
  let C := ⋂ j, K j
  have hC : IsClosed C := by
    apply isClosed_iInter
    intro j
    exact (hF j).isClosed_biUnion fun _ _ => isClosed_closedBall
  have hTot : TotallyBounded C := by
    apply Metric.totallyBounded_iff.mpr
    intro r hr
    obtain ⟨j, hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr).exists
    refine ⟨F j, hF j, ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (mem_iInter.mp hx j)
    obtain ⟨hyF, hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyF, (mem_closedBall.mp hxy).trans_lt hj⟩⟩
  refine ⟨C, isCompact_iff_totallyBounded_isComplete.mpr ⟨hTot, hC.isComplete⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  unfold C
  rw [compl_iInter]
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => hFμ j n).trans hSum)

end

end SixVertexJams
