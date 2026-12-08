import SixVertexJams.BrownianGibbs
import SixVertexJams.OrderedLimitCoupling
import SixVertexJams.ProbeDonsker
import SixVertexJams.TightProbabilityLaws
import SixVertexJams.WeakSequenceTightness
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Convergence under ordered bridge couplings

The upper and lower bridge laws determine the law of any ordered middle
bridge when their limits agree.
-/

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory Brownian Probe
open scoped ENNReal Topology

noncomputable section

private theorem tight_pair_of_projections {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {μs : ℕ → ProbabilityMeasure (X × Y)}
    (hX : IsTightMeasureSet (range fun j => (μs j : Measure (X × Y)).map Prod.fst))
    (hY : IsTightMeasureSet (range fun j => (μs j : Measure (X × Y)).map Prod.snd)) :
    IsTightMeasureSet (range fun j => (μs j : Measure (X × Y))) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK, hXK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hX _ hε₂
  obtain ⟨L, hL, hYL⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hY _ hε₂
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hh : (K ×ˢ L)ᶜ = Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
    ext z
    change ¬(z.1 ∈ K ∧ z.2 ∈ L) ↔ z.1 ∉ K ∨ z.2 ∉ L
    tauto
  rw [hh]
  calc
    _ ≤ (μs j : Measure (X × Y)) (Prod.fst ⁻¹' Kᶜ) +
        (μs j : Measure (X × Y)) (Prod.snd ⁻¹' Lᶜ) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := by
      rw [← Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl,
        ← Measure.map_apply measurable_snd hL.isClosed.measurableSet.compl]
      exact add_le_add (hXK _ (mem_range_self j)) (hYL _ (mem_range_self j))
    _ = ε := ENNReal.add_halves ε

private theorem dist_block_le_of_between {m : ℕ} {U Z V : Block m}
    (hUZ : ∀ i t, U i t ≤ Z i t) (hZV : ∀ i t, Z i t ≤ V i t) :
    dist Z U ≤ dist U V := by
  letI : Nonempty UnitTime := ⟨unitTimeZero⟩
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  apply ContinuousMap.dist_le_iff_of_nonempty.2
  intro t
  have hc := (ContinuousMap.dist_apply_le_dist (f := U i) (g := V i) t).trans
    (dist_le_pi_dist U V i)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((hUZ i t).trans (hZV i t)))] at hc
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hUZ i t))]
  linarith only [hZV i t, hc]

private theorem isOpen_unorderedPair {m : ℕ} :
    IsOpen {z : Block m × Block m | ¬∀ i t, z.1 i t ≤ z.2 i t} := by
  have he : {z : Block m × Block m | ¬∀ i t, z.1 i t ≤ z.2 i t} =
      ⋃ i : Fin (m + 1), ⋃ t : UnitTime, {z | z.2 i t < z.1 i t} := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, not_forall, not_le]
  rw [he]
  exact isOpen_iUnion fun i => isOpen_iUnion fun t =>
    isOpen_lt (by fun_prop) (by fun_prop)

/-- Weak identification of the middle bridge in a sequence of ordered
couplings whose bounding bridge laws have a common limit. -/
theorem tendsto_of_ordered_bridge_couplings {m : ℕ} {μ : ProbabilityMeasure (Block m)}
    (κ : ℕ → ProbabilityMeasure (Block m × Block m × Block m))
    (hOrder : ∀ j, ∀ᵐ z ∂(κ j : Measure (Block m × Block m × Block m)),
      (∀ i t, z.1 i t ≤ z.2.1 i t) ∧ (∀ i t, z.2.1 i t ≤ z.2.2 i t))
    (hU : Tendsto (fun j => (κ j).map Prod.fst) atTop (𝓝 μ))
    (hV : Tendsto (fun j => (κ j).map (Prod.snd ∘ Prod.snd))
      atTop (𝓝 μ)) :
    Tendsto (fun j => (κ j).map (Prod.fst ∘ Prod.snd))
      atTop (𝓝 μ) := by
  let X := Block m
  letI : PolishSpace UnitPath := by infer_instance
  letI : PolishSpace X := by dsimp [X]; infer_instance
  let f : X × X × X → X := Prod.fst
  let g : X × X × X → X := Prod.fst ∘ Prod.snd
  let h : X × X × X → X := Prod.snd ∘ Prod.snd
  have hf : Continuous f := continuous_fst
  have hg : Continuous g := continuous_fst.comp continuous_snd
  have hh : Continuous h := continuous_snd.comp continuous_snd
  let p : X × X × X → X × X := fun z => (f z, h z)
  have hp : Continuous p := hf.prodMk hh
  let π (j : ℕ) := (κ j).map p
  have hπ₁ (j : ℕ) : (π j).map Prod.fst =
      (κ j).map f := by
    apply Subtype.ext
    exact Measure.map_map measurable_fst hp.measurable
  have hπ₂ (j : ℕ) : (π j).map Prod.snd =
      (κ j).map h := by
    apply Subtype.ext
    exact Measure.map_map measurable_snd hp.measurable
  have hπT : IsTightMeasureSet (range fun j => (π j : Measure (X × X))) := by
    apply tight_pair_of_projections
    · have h₁ := isTightMeasureSet_of_weak hU
      suffices he : (fun j => (π j : Measure (X × X)).map Prod.fst) =
          (fun j => ((κ j).map f : Measure X)) by rw [he]; exact h₁
      funext j
      exact congrArg Subtype.val (hπ₁ j)
    · have h₂ := isTightMeasureSet_of_weak hV
      suffices he : (fun j => (π j : Measure (X × X)).map Prod.snd) =
          (fun j => ((κ j).map h : Measure X)) by rw [he]; exact h₂
      funext j
      exact congrArg Subtype.val (hπ₂ j)
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  change Tendsto (fun j => (κ j).map g) atTop (𝓝 μ)
  apply e.isInducing.tendsto_nhds_iff.mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra! hb
  have hz : ∀ n : ℕ, ∃ j ≥ n, ε ≤
      dist (e ((κ j).map g)) (e μ) := by
    simpa only [not_eventually, frequently_atTop, not_lt, Function.comp_def] using hb
  choose ψ hψ hBad using hz
  have hψT : Tendsto ψ atTop atTop := tendsto_atTop_mono (fun n => hψ n) tendsto_id
  obtain ⟨μPair, φ, hφ, hμPair⟩ := exists_weakSubsequence_of_tight (π ∘ ψ)
    (hπT.subset (by rintro _ ⟨j, rfl⟩; exact mem_range_self (ψ j)))
  let α := ψ ∘ φ
  have hα : Tendsto α atTop atTop := hψT.comp hφ.tendsto_atTop
  have hLim : Tendsto (π ∘ α) atTop (𝓝 μPair) := hμPair
  have hμPair₁ : μPair.map Prod.fst = μ := by
    apply tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (π ∘ α) μPair hLim continuous_fst)
    simpa only [Function.comp_def, hπ₁] using hU.comp hα
  have hμPair₂ : μPair.map Prod.snd = μ := by
    apply tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (π ∘ α) μPair hLim continuous_snd)
    simpa only [Function.comp_def, hπ₂, h] using! hV.comp hα
  let A : Set (X × X) := {z | ¬∀ i t, z.1 i t ≤ z.2 i t}
  have hA : IsOpen A := isOpen_unorderedPair
  have hπA (j : ℕ) : (π j : Measure (X × X)) A = 0 := by
    rw [ProbabilityMeasure.map_apply' _ hp.measurable.aemeasurable hA.measurableSet]
    apply ae_iff.mp
    filter_upwards [hOrder j] with z hz
    simpa only [A, p, Set.mem_preimage, Set.mem_setOf_eq, not_not, f, h, Function.comp_def]
      using fun i t => (hz.1 i t).trans (hz.2 i t)
  have hμPairA := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLim hA
  simp only [Function.comp_def, hπA, liminf_const, nonpos_iff_eq_zero] at hμPairA
  have hμPairOrder : ∀ᵐ z ∂(μPair : Measure (X × X)), ∀ i t, z.1 i t ≤ z.2 i t := ae_iff.mpr hμPairA
  have hSame : ∀ᵐ z ∂(μPair : Measure (X × X)), z.1 = z.2 :=
    ae_eq_of_ordered_same_path_law measurable_fst measurable_snd
      (congrArg Subtype.val (hμPair₁.trans hμPair₂.symm)) hμPairOrder
  let D : Set (X × X) := {z | ε / 3 ≤ dist z.1 z.2}
  have hD : IsClosed D := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hμPairD : (μPair : Measure (X × X)) D = 0 := by
    have h : ∀ᵐ z ∂(μPair : Measure (X × X)), z ∉ D := by
      filter_upwards [hSame] with z hz
      simp only [D, Set.mem_setOf_eq, not_le]
      rw [hz, dist_self]
      positivity
    simpa only [not_not, setOf_mem_eq] using ae_iff.mp h
  have hSmall : ∀ᶠ j in atTop, (π (α j) : Measure (X × X)) D ≤ ENNReal.ofReal (ε / 3) := by
    have hL := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hLim hD
    rw [hμPairD] at hL
    exact (eventually_lt_of_limsup_lt
      (hL.trans_lt (ENNReal.ofReal_pos.mpr (by positivity))) (by isBoundedDefault)).mono
      fun j hj => hj.le
  have hUV : ∀ᶠ j in atTop, dist (e ((κ (α j)).map f)) (e μ) < ε / 3 :=
    Metric.tendsto_nhds.mp ((e.continuous.tendsto μ).comp (hU.comp hα)) _ (by positivity)
  obtain ⟨j, hjD, hjUV⟩ := (hSmall.and hUV).exists
  have hCouple : (κ (α j) : Measure (X × X × X))
      {z | ε / 3 < dist (g z) (f z)} ≤ ENNReal.ofReal (ε / 3) := by
    rw [ProbabilityMeasure.map_apply' _ hp.measurable.aemeasurable hD.measurableSet] at hjD
    apply (measure_mono_ae ?_).trans hjD
    filter_upwards [hOrder (α j)] with z hz hBadZ
    exact hBadZ.le.trans (dist_block_le_of_between hz.1 hz.2)
  have hDist : dist (e ((κ (α j)).map g))
      (e ((κ (α j)).map f)) ≤ ε / 3 :=
    probabilityMeasure_levyProkhorovDist_map_le _ hg.measurable hf.measurable (by positivity) hCouple
  have hδ := dist_triangle (e ((κ (α j)).map g))
    (e ((κ (α j)).map f)) (e μ)
  have hBad' : ε ≤ dist (e ((κ (α j)).map g)) (e μ) := hBad (φ j)
  linarith only [hδ, hDist, hjUV, hBad', hε]

set_option maxHeartbeats 1000000 in
/-- Ordered couplings are closed under weak marginal convergence. -/
theorem exists_orderedBridgeCoupling_of_weak {m : ℕ} {μ ν : ProbabilityMeasure (Block m)}
    (κ : ℕ → ProbabilityMeasure (Block m × Block m))
    (hOrder : ∀ᶠ j in atTop, ∀ᵐ z ∂(κ j : Measure (Block m × Block m)),
      ∀ i t, z.1 i t ≤ z.2 i t)
    (hLeft : Tendsto (fun j => (κ j).map Prod.fst) atTop (𝓝 μ))
    (hRight : Tendsto (fun j => (κ j).map Prod.snd) atTop (𝓝 ν)) :
    ∃ ρ : ProbabilityMeasure (Block m × Block m),
      ρ.map Prod.fst = μ ∧
      ρ.map Prod.snd = ν ∧
      (∀ᵐ z ∂(ρ : Measure (Block m × Block m)), ∀ i t, z.1 i t ≤ z.2 i t) := by
  let X := Block m
  letI : PolishSpace UnitPath := by infer_instance
  letI : PolishSpace X := by dsimp [X]; infer_instance
  have hL : IsTightMeasureSet (range fun j => (κ j : Measure (X × X)).map Prod.fst) := by
    have ht := isTightMeasureSet_of_weak (X := X)
      (μs := fun j => (κ j).map Prod.fst) hLeft
    simpa only [ProbabilityMeasure.toMeasure_map] using ht
  have hR : IsTightMeasureSet (range fun j => (κ j : Measure (X × X)).map Prod.snd) := by
    have ht := isTightMeasureSet_of_weak (X := X)
      (μs := fun j => (κ j).map Prod.snd) hRight
    simpa only [ProbabilityMeasure.toMeasure_map] using ht
  have hκ := tight_pair_of_projections (μs := κ) hL hR
  obtain ⟨ρ, ψ, hψ, hρ⟩ := exists_weakSubsequence_of_tight κ hκ
  have hLeft' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (κ ∘ ψ) ρ hρ continuous_fst
  have hRight' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (κ ∘ ψ) ρ hρ continuous_snd
  refine ⟨ρ, tendsto_nhds_unique hLeft' (hLeft.comp hψ.tendsto_atTop),
    tendsto_nhds_unique hRight' (hRight.comp hψ.tendsto_atTop), ?_⟩
  let A : Set (Block m × Block m) := {z | ¬∀ i t, z.1 i t ≤ z.2 i t}
  have hA : IsOpen A := isOpen_unorderedPair
  have hEv : ∀ᶠ j in atTop, ((κ ∘ ψ) j : Measure (Block m × Block m)) A = 0 := by
    filter_upwards [hψ.tendsto_atTop.eventually hOrder] with j hj
    exact ae_iff.mp hj
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ hA
  rw [liminf_congr hEv, liminf_const] at h
  exact ae_iff.mpr (nonpos_iff_eq_zero.mp h)

end

end SixVertexJams.LineEnsemble
