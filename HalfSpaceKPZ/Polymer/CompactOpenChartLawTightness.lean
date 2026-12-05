module

public import HalfSpaceKPZ.Polymer.CompactOpenChartTightness
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.ContinuousMap.Compact

/-! # Assembling tight path laws from compact windows and ranked marginals -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Tightness of the restrictions to a countable compact chart cover implies
tightness on the full compact-open space. -/
theorem isTightMeasureSet_continuousMap_of_chartLaws
    {X U I : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    [SecondCountableTopology X] [LocallyCompactSpace X]
    [PseudoMetricSpace U] [CompactSpace U] [Countable I]
    (P : I → C(U,X)) (hInj : ∀ i, Function.Injective (P i))
    (hCover : ∀ x, ∃ i, range (P i) ∈ 𝓝 x)
    (μ : ℕ → Measure C(X,ℝ))
    (h : ∀ i, IsTightMeasureSet (range fun n ↦ (μ n).map (fun f : C(X,ℝ) ↦ f.comp (P i)))) :
    IsTightMeasureSet (range μ) := by
  let R (i : I) (f : C(X,ℝ)) : C(U,ℝ) := f.comp (P i)
  have mR (i) : Measurable (R i) := (ContinuousMap.continuous_precomp (P i)).measurable
  have hMass (i) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ K : Set C(U,ℝ), IsCompact K ∧ ∀ n, μ n ((R i) ⁻¹' Kᶜ) ≤ ε := by
    obtain ⟨K,hK,hB⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i) ε hε
    refine ⟨K,hK,?_⟩
    intro n
    have hMap := hB _ (mem_range_self n)
    rw [Measure.map_apply (mR i) hK.isClosed.measurableSet.compl] at hMap
    exact hMap
  have hz := isTightMeasureSet_range_map_continuousMap_of_chart_moduli P hInj hCover μ
    (fun _ ↦ id) (fun _ ↦ measurable_id) ?_ ?_
  · simpa only [Measure.map_id] using hz
  · intro x ε hε
    obtain ⟨i,hi⟩ := hCover x
    obtain ⟨u,rfl⟩ := mem_of_mem_nhds hi
    obtain ⟨K,hK,hB⟩ := hMass i ε hε
    obtain ⟨L,hL⟩ := (hK.image ((continuous_eval_const u).abs)).bddAbove
    refine ⟨L,fun n ↦ (measure_mono ?_).trans (hB n)⟩
    intro f hf hmem
    exact hf.not_ge (hL (mem_image_of_mem _ hmem))
  · intro i r hr ε hε
    obtain ⟨K,hK,hB⟩ := hMass i ε hε
    have hEval : Continuous (fun p : C(U,ℝ) × U ↦ p.1 p.2) := continuous_fst.eval continuous_snd
    have hUC := (hK.prod (isCompact_univ : IsCompact (univ : Set U))).uniformContinuousOn_of_continuous
      hEval.continuousOn
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hUC r hr
    refine ⟨δ,hδ,fun n ↦ (measure_mono ?_).trans (hB n)⟩
    intro f hf hfK
    obtain ⟨u,v,huv,hrv⟩ := hf
    have hClose : dist (R i f,u) (R i f,v) < δ := by
      rw [Prod.dist_eq,max_lt_iff,dist_self]
      exact ⟨hδ,huv⟩
    have hdist := h (x := (R i f,u)) ⟨hfK,mem_univ _⟩ (y := (R i f,v)) ⟨hfK,mem_univ _⟩ hClose
    rw [Real.dist_eq] at hdist
    exact hrv.not_ge hdist.le

/-- Coordinate tightness gives tightness on a countable product. -/
theorem isTightMeasureSet_pi_of_coordinate {I : Type*} [Countable I] {A : I → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (μ : ℕ → Measure (∀ i, A i))
    (h : ∀ i, IsTightMeasureSet (range fun n ↦ (μ n).map (fun f ↦ f i))) :
    IsTightMeasureSet (range μ) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨p,hp,hSum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' I
  choose K hK hBound using fun i ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i) (p i) (hp i)
  refine ⟨pi univ K,isCompact_univ_pi hK,?_⟩
  rintro _ ⟨n,rfl⟩
  have hC : (pi univ K)ᶜ = ⋃ i, (fun f ↦ f i) ⁻¹' (K i)ᶜ := by
    ext f
    simp [not_forall]
  rw [hC]
  refine (measure_iUnion_le _).trans ?_
  apply (tsum_le_tsum fun i ↦ ?_).trans hSum.le
  have hMap := hBound i _ (mem_range_self n)
  rwa [Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl] at hMap

end HalfSpaceKPZ.Polymer
