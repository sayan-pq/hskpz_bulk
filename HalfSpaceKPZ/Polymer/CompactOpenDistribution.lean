module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Comparing random fields in the compact-open topology -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Uniformity

namespace HalfSpaceKPZ.Polymer

/-- Sequential weak limits along every sequence approaching a countably
generated filter imply the full weak limit along that filter. -/
theorem tendstoInDistribution_of_sequences {ι E Ω Ω' : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → Measure Ω} {ν : Measure Ω'} [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν]
    {X : ι → Ω → E} {Z : Ω' → E} (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hZ : AEMeasurable Z ν)
    (h : ∀ s : ℕ → ι, Tendsto s atTop l →
      letI : ∀ n, IsProbabilityMeasure ((μ ∘ s) n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (s n)))
      TendstoInDistribution (X ∘ s) atTop Z (μ ∘ s) ν) :
    TendstoInDistribution X l Z μ ν := by
  refine ⟨hX,hZ,Filter.tendsto_of_seq_tendsto fun s hs ↦ ?_⟩
  have : ∀ n, IsProbabilityMeasure ((μ ∘ s) n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (s n)))
  exact (h s hs).tendsto

private theorem tendstoInDistribution_of_dist_small {E Ω Ω' : Type*}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hY : TendstoInDistribution Y atTop Z (fun _ ↦ μ) ν)
    (mX : ∀ N, Measurable (X N)) (mY : ∀ N, Measurable (Y N))
    (hClose : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ {ω | ε ≤ dist (X N ω) (Y N ω)}) atTop (𝓝 0)) :
    TendstoInDistribution X atTop Z (fun _ ↦ μ) ν := by
  let P (N : ℕ) : ProbabilityMeasure E :=
    ⟨μ.map (X N),(Measure.isProbabilityMeasure_map_iff (μ := μ) (mX N).aemeasurable).mpr inferInstance⟩
  let Q (N : ℕ) : ProbabilityMeasure E :=
    ⟨μ.map (Y N),(Measure.isProbabilityMeasure_map_iff (μ := μ) (mY N).aemeasurable).mpr inferInstance⟩
  let Q₀ : ProbabilityMeasure E :=
    ⟨ν.map Z,(Measure.isProbabilityMeasure_map_iff hY.aemeasurable_limit).mpr inferInstance⟩
  let P' (N : ℕ) := LevyProkhorov.ofMeasure (P N)
  let Q' (N : ℕ) := LevyProkhorov.ofMeasure (Q N)
  let Q₀' := LevyProkhorov.ofMeasure Q₀
  have hQ : Tendsto Q' atTop (𝓝 Q₀') :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp hY.tendsto
  have hdist : Tendsto (fun N ↦ dist (P' N) (Q' N)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(hClose (ε/2) (half_pos hε)).eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hε))]
      with N hN
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    refine levyProkhorovDist_le_of_forall_le _ _ (half_pos hε).le fun δ S hδ mS ↦ ?_
    change μ.map (X N) S ≤ μ.map (Y N) (Metric.thickening δ S)+ENNReal.ofReal δ
    rw [Measure.map_apply (mX N) mS,Measure.map_apply (mY N) Metric.isOpen_thickening.measurableSet]
    have hsub : X N ⁻¹' S ⊆ (Y N ⁻¹' Metric.thickening δ S) ∪ {ω | ε/2 ≤ dist (X N ω) (Y N ω)} := by
      intro ω hω
      by_cases hh : ε/2 ≤ dist (X N ω) (Y N ω)
      · exact Or.inr hh
      · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨X N ω,hω,by
          rw [dist_comm]; exact (lt_of_not_ge hh).trans hδ⟩)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (hN.le.trans (ENNReal.ofReal_le_ofReal hδ.le))))
  have hP : Tendsto P' atTop (𝓝 Q₀') := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd := hdist.add (tendsto_iff_dist_tendsto_zero.mp hQ)
    rw [add_zero] at hd
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ dist_triangle (P' N) (Q' N) Q₀') hd
  exact ⟨fun N ↦ (mX N).aemeasurable,hY.aemeasurable_limit,
    LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hP⟩

/-- In the compact-open topology, a sequence of measurable random fields
has the same weak limit as a comparison sequence if they are uniformly
close in probability on each compact of the spatial domain. -/
theorem tendstoInDistribution_of_compactOpen_close {E Ω Ω' : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SigmaCompactSpace E]
    [SecondCountableTopology C(E,ℝ)] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → C(E,ℝ)} {Z : Ω' → C(E,ℝ)}
    (hY : TendstoInDistribution Y atTop Z (fun _ ↦ μ) ν)
    (mX : ∀ N, Measurable (X N)) (mY : ∀ N, Measurable (Y N))
    (hClose : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ μ {ω | ∃ e ∈ K, ε ≤ |X N ω e-Y N ω e|}) atTop (𝓝 0)) :
    TendstoInDistribution X atTop Z (fun _ ↦ μ) ν := by
  let : MetricSpace C(E,ℝ) := UniformSpace.metricSpace _
  apply tendstoInDistribution_of_dist_small hY mX mY
  intro ε hε
  let U : Set (C(E,ℝ) × C(E,ℝ)) := {q | dist q.1 q.2 < ε}
  have hU : U ∈ 𝓤 C(E,ℝ) := Metric.dist_mem_uniformity hε
  obtain ⟨K,V,hK,hV,hKV⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff U).mp hU
  obtain ⟨δ,hδ,hδV⟩ := Metric.uniformity_basis_dist.mem_iff.mp hV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hClose K hK δ hδ)
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun N ↦ measure_mono ?_)
  intro ω hω
  by_contra hn
  have hh : (X N ω,Y N ω) ∈ {q : C(E,ℝ) × C(E,ℝ) | ∀ e ∈ K, (q.1 e,q.2 e) ∈ V} := by
    intro e he
    have hdist : dist (X N ω e) (Y N ω e) < δ := by
      rw [Real.dist_eq]
      exact lt_of_not_ge fun h ↦ hn ⟨e,he,h⟩
    exact hδV (show (X N ω e,Y N ω e) ∈ {q : ℝ × ℝ | dist q.1 q.2 < δ} from hdist)
  have hdist : dist (X N ω) (Y N ω) < ε := hKV hh
  exact (not_le_of_gt hdist) hω

end HalfSpaceKPZ.Polymer
