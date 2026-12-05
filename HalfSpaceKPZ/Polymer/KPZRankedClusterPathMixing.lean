module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterBlockMixing
public import HalfSpaceKPZ.Probability.PairedPathLaws
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Weak mixing of the restored top path of every ranked cluster limit -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Translation on compact-open real paths. -/
@[expose] def spatialPathShift (a : ℝ) (f : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  f.comp ⟨fun x ↦ x+a,continuous_id.add continuous_const⟩

theorem continuous_spatialPathShift (a : ℝ) : Continuous (spatialPathShift a) :=
  ContinuousMap.continuous_precomp _

theorem spatialPathShift_restoredTopCurve (a : ℝ) (f : ℕ → C(ℝ,ℝ)) :
    spatialPathShift a (kpzRankedRestoredTopCurve 0 f) = kpzRankedRestoredTopCurve a f := by
  ext x
  change f 0 (x+a+0)+(x+a+0)^2 = f 0 (x+a)+(x+a)^2
  rw [add_zero]

theorem measurePreserving_spatialPathShift_cluster_top
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) (a : ℝ) :
    MeasurePreserving (spatialPathShift a) (μ.map (kpzRankedRestoredTopCurve 0)).toMeasure
      (μ.map (kpzRankedRestoredTopCurve 0)).toMeasure := by
  have hm := (continuous_spatialPathShift a).measurable
  refine ⟨hm,?_⟩
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hm (continuous_kpzRankedRestoredTopCurve 0).measurable]
  have hF : spatialPathShift a ∘ kpzRankedRestoredTopCurve 0 = kpzRankedRestoredTopCurve a :=
    funext (spatialPathShift_restoredTopCurve a)
  rw [hF]
  have he := congrArg (fun ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) ↦
    ν.toMeasure.map (fun f ↦ f 0)) (map_oyLargeDurationRankedProbabilityLaw_cluster_spatial_shift τ hτ G hμ a)
  unfold kpzRankedRestoredTopCurve
  simpa only [ProbabilityMeasure.toMeasure_map,Function.comp_def,
    Measure.map_map (measurable_pi_apply 0) (continuous_kpzRestoredRankedPathShift a).measurable,
    Measure.map_map (measurable_pi_apply 0) (continuous_kpzRestoredRankedPathShift 0).measurable] using he

/-- The joint law of the restored top path and its spatial translate
converges to the product of the marginal path laws. -/
theorem tendsto_map_oyLargeDurationRankedProbabilityLaw_cluster_top_path_pair_atTop
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    let P := μ.map (kpzRankedRestoredTopCurve 0)
    Tendsto (fun a ↦ P.map (fun f ↦ (f,spatialPathShift a f))) atTop (𝓝 (P.prod P)) := by
  intro P
  let X (a : ℝ) (f : C(ℝ,ℝ)) := (f,spatialPathShift a f)
  let Q (a : ℝ) := P.map (X a)
  have mX a : Measurable (X a) := measurable_id.prodMk (continuous_spatialPathShift a).measurable
  have hfst a : (Q a).toMeasure.map Prod.fst = P.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst (mX a)]
    exact Measure.map_id
  have hsnd a : (Q a).toMeasure.map Prod.snd = P.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd (mX a)]
    exact (measurePreserving_spatialPathShift_cluster_top τ hτ G hμ a).map_eq
  apply tendsto_pairedPathLaw_of_tight_of_finset_eval
    (isTightMeasureSet_pair_of_fixed_marginals isTightMeasureSet_singleton isTightMeasureSet_singleton hfst hsnd)
  intro s t
  let E (q : C(ℝ,ℝ) × C(ℝ,ℝ)) := (s.restrict (⇑q.1),t.restrict (⇑q.2))
  let A (f : C(ℝ,ℝ)) := s.restrict (⇑f)
  let B (f : C(ℝ,ℝ)) := t.restrict (⇑f)
  have mA : Measurable A := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval i.1
  have mB : Measurable B := Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval j.1
  have mE : Measurable E := (mA.comp measurable_fst).prodMk (mB.comp measurable_snd)
  have hTarget : (P.prod P).map E =
      (μ.map (kpzRankedRestoredTopBlock (fun i : s ↦ i.1) 0)).prod
        (μ.map (kpzRankedRestoredTopBlock (fun j : t ↦ j.1) 0)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    change (P.toMeasure.prod P.toMeasure).map (Prod.map A B) = _
    rw [← Measure.map_prod_map P.toMeasure P.toMeasure mA mB]
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map mA (continuous_kpzRankedRestoredTopCurve 0).measurable,
      Measure.map_map mB (continuous_kpzRankedRestoredTopCurve 0).measurable]
    rfl
  rw [hTarget]
  refine (tendsto_map_oyLargeDurationRankedProbabilityLaw_cluster_top_blocks_atTop
    F mF hLaw τ hτ hScale G hμ (fun i : s ↦ i.1) (fun j : t ↦ j.1)).congr fun a ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change _ = (P.toMeasure.map (X a)).map E
  rw [Measure.map_map mE (mX a), ProbabilityMeasure.toMeasure_map,
    Measure.map_map (mE.comp (mX a)) (continuous_kpzRankedRestoredTopCurve 0).measurable]
  congr 1
  funext f
  exact Prod.ext rfl (congrArg B (spatialPathShift_restoredTopCurve a f)).symm

end HalfSpaceKPZ.Polymer
