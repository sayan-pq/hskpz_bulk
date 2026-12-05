module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterPathMixing
public import HalfSpaceKPZ.Probability.ErgodicFromWeakPairLimit
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Ergodicity of every stationary restored cluster top law -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem spatialPathShift_zero : spatialPathShift 0 = id := by
  funext f
  ext x
  change f (x+0) = f x
  rw [add_zero]

private theorem spatialPathShift_comp (a b : ℝ) :
    spatialPathShift a ∘ spatialPathShift b = spatialPathShift (a+b) := by
  funext f
  ext x
  change f ((x+a)+b) = f (x+(a+b))
  rw [add_assoc]

private theorem spatialPathShift_iterate (a : ℝ) (n : ℕ) :
    (spatialPathShift a)^[n] = spatialPathShift ((n:ℝ)*a) := by
  induction n with
  | zero => simp only [Function.iterate_zero,Nat.cast_zero,zero_mul,spatialPathShift_zero]
  | succ n ih =>
    rw [Function.iterate_succ,ih,spatialPathShift_comp,Nat.cast_succ,add_mul,one_mul]

/-- Every nonzero spatial translation is ergodic for the parabolically
restored top law of each compact-open ranked KPZ subsequential limit. -/
theorem ergodic_spatialPathShift_cluster_top
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    {a : ℝ} (ha : a ≠ 0) :
    Ergodic (spatialPathShift a) (μ.map (kpzRankedRestoredTopCurve 0)).toMeasure := by
  let P := μ.map (kpzRankedRestoredTopCurve 0)
  have hPres (b : ℝ) : MeasurePreserving (spatialPathShift b) P.toMeasure P.toMeasure :=
    measurePreserving_spatialPathShift_cluster_top τ hτ G hμ b
  have hLim := tendsto_map_oyLargeDurationRankedProbabilityLaw_cluster_top_path_pair_atTop
    F mF hLaw τ hτ hScale G hμ
  have hPos {b : ℝ} (hb : 0 < b) : Ergodic (spatialPathShift b) P.toMeasure := by
    apply ergodic_of_tendsto_pair_iterates P (hPres b)
    have hB : Tendsto (fun n : ℕ ↦ (n:ℝ)*b) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hb
    simpa only [spatialPathShift_iterate,Function.comp_def] using hLim.comp hB
  rcases lt_or_gt_of_ne ha with hNeg | hPos'
  · refine Ergodic.of_preimage_eq (hPres a) ?_
    intro S hS hInv
    have hInv' := congrArg (fun U ↦ spatialPathShift (-a) ⁻¹' U) hInv
    rw [← preimage_comp,spatialPathShift_comp,add_neg_cancel,spatialPathShift_zero,preimage_id] at hInv'
    apply (hPos (neg_pos.mpr hNeg)).aeconst_set hS.nullMeasurableSet
    rw [← hInv']
  · exact hPos hPos'

end HalfSpaceKPZ.Polymer
