import SixVertexJams.CompactProbabilityLaws
import Mathlib.MeasureTheory.Measure.Tight
import SixVertexJams.WeakOpenConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Weak subsequences of tight probability laws

An embedding into a countable compact cube gives a subsequential limit.
Tightness ensures that the limit has full mass on the embedded space.
-/

namespace SixVertexJams

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal Topology

noncomputable section

private theorem exists_isEmbedding_compactCube (X : Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X] :
    ∃ e : X → ℕ → Set.Icc (0 : ℝ) 1, IsEmbedding e := by
  obtain ⟨d, hd⟩ := exists_dense_seq X
  let e (x : X) (i : ℕ) : Set.Icc (0 : ℝ) 1 :=
    ⟨min 1 (dist x (d i)), le_min zero_le_one dist_nonneg, min_le_left _ _⟩
  have hCont (i : ℕ) : Continuous (fun x => (e x i : ℝ)) :=
    continuous_const.min (continuous_id.dist continuous_const)
  have hC : Continuous e :=
    continuous_pi fun i => (hCont i).subtype_mk _
  refine ⟨e, isEmbedding_iff_isInducing.mpr (isInducing_iff_nhds.mpr fun x => ?_)⟩
  refine le_antisymm (hC.continuousAt (x := x)).le_comap ?_
  intro S hS
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp hS
  let δ := min (ε / 3) (1 / 3)
  have hd₀ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x hd₀
  let U : Set (ℕ → Set.Icc (0 : ℝ) 1) := {f | (f i : ℝ) < 2 * δ}
  have hU : IsOpen U :=
    isOpen_lt (continuous_subtype_val.comp (continuous_apply i)) continuous_const
  have hx : e x ∈ U := by
    change min 1 (dist x (d i)) < 2 * δ
    exact (min_le_right _ _).trans_lt (hi.trans (by linarith only [hd₀]))
  refine mem_of_superset (preimage_mem_comap (hU.mem_nhds hx)) fun y hy => hB ?_
  have hy' : min 1 (dist y (d i)) < 2 * δ := hy
  have hd₁ : 2 * δ < 1 := by linarith only [min_le_right (ε / 3) (1 / 3)]
  have hD : dist y (d i) < 2 * δ := (min_lt_iff.mp hy').resolve_left (not_lt_of_ge hd₁.le)
  rw [Metric.mem_ball]
  have hTri := dist_triangle y (d i) x
  rw [dist_comm (d i) x] at hTri
  linarith only [hTri, hi, hD, min_le_left (ε / 3) (1 / 3)]

set_option maxHeartbeats 2000000 in
theorem exists_weakSubsequence_of_tight {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μs : ℕ → ProbabilityMeasure X)
    (hT : IsTightMeasureSet (range fun n => (μs n : Measure X))) :
    ∃ μ : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  letI : Nonempty X := by
    by_contra h
    haveI : IsEmpty X := not_nonempty_iff.mp h
    have hOne : (μs 0 : Measure X) univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty univ, measure_empty] at hOne
    exact zero_ne_one hOne
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let Y := ℕ → Set.Icc (0 : ℝ) 1
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨e, he⟩ := exists_isEmbedding_compactCube X
  have hm : MeasurableEmbedding e := he.continuous.measurableEmbedding he.injective
  let νs (j : ℕ) : ProbabilityMeasure Y := (μs j).map e
  obtain ⟨ν, _, φ, hφ, hν⟩ := (isCompact_probabilityMeasure_univ Y).tendsto_subseq
    (x := νs) (fun _ => mem_univ _)
  have hRange : (ν : Measure Y) (range e)ᶜ = 0 := by
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    change (ν : Measure Y) (range e)ᶜ ≤ 0 + (ε : ℝ≥0∞)
    rw [zero_add]
    have hε' : 0 < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
    obtain ⟨K, hK, hMass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT ε hε'
    have hClosed : IsClosed (e '' K) := (hK.image he.continuous).isClosed
    have hL := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hClosed.isOpen_compl
    have hAll : ∀ᶠ j in atTop, (νs (φ j) : Measure Y) (e '' K)ᶜ ≤ ε := by
      apply Eventually.of_forall
      intro j
      change ((μs (φ j) : Measure X).map e) (e '' K)ᶜ ≤ _
      rw [Measure.map_apply hm.measurable hClosed.measurableSet.compl, preimage_compl,
        he.injective.preimage_image]
      exact hMass _ (mem_range_self _)
    exact (measure_mono (compl_subset_compl.mpr (image_subset_range _ _))).trans
      (hL.trans (liminf_le_of_frequently_le' hAll.frequently))
  have heAe : ∀ᵐ z ∂(ν : Measure Y), z ∈ range e := ae_iff.mpr hRange
  have hRestrict : (ν : Measure Y).restrict (range e) = (ν : Measure Y) :=
    Measure.restrict_eq_self_of_ae_mem heAe
  let μ : ProbabilityMeasure X := ⟨(ν : Measure Y).comap e, ⟨by
    rw [hm.comap_apply, image_univ]
    simpa only [Measure.restrict_apply_univ, measure_univ] using congrArg (fun m : Measure Y => m univ) hRestrict⟩⟩
  refine ⟨μ, φ, hφ, ?_⟩
  apply tendsto_probabilityMeasure_of_liminf_measure_open
  intro O hO
  obtain ⟨G, hG, rfl⟩ := he.isInducing.isOpen_iff.mp hO
  have hLimit : (μ : Measure X) (e ⁻¹' G) = (ν : Measure Y) G := by
    change ((ν : Measure Y).comap e) (e ⁻¹' G) = _
    rw [← hm.map_apply, hm.map_comap, hRestrict]
  change (μ : Measure X) (e ⁻¹' G) ≤ atTop.liminf (fun j => (μs (φ j) : Measure X) (e ⁻¹' G))
  rw [hLimit]
  convert (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG) using 1
  congr 1
  funext j
  exact (Measure.map_apply hm.measurable hG.measurableSet).symm

end

end SixVertexJams
