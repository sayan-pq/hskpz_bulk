import AggarwalHuang.FreeBridgeRankComparison
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Rank comparison for uniform bridge height events

An arbitrary collection of strict height violations is open in path
space and therefore has a countable subcover. Finite unions are
limits of bounded continuous increasing cylinder tests.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal BigOperators

noncomputable section

/-- Violation of at least one prescribed upper bound. -/
def bridgeHeightExceedance {I : Type*} {n : ℕ} (sites : I → Fin n × UnitTime)
    (u : I → ℝ) : Set (BridgeFamily n) :=
  ⋃ j, {p | u j < p (sites j).1 (sites j).2}

theorem isOpen_bridgeHeightExceedance {I : Type*} {n : ℕ}
    (sites : I → Fin n × UnitTime) (u : I → ℝ) :
    IsOpen (bridgeHeightExceedance sites u) := by
  unfold bridgeHeightExceedance
  exact isOpen_iUnion fun _ => isOpen_lt continuous_const
    ((continuous_eval_const (x := (_ : UnitTime))).comp (continuous_apply _))

private def heightRamp (M : ℕ) (x : ℝ) : ℝ := min 1 (max 0 ((M:ℝ)*x))

private theorem heightRamp_mem (M : ℕ) (x : ℝ) : heightRamp M x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

private theorem continuous_heightRamp (M : ℕ) : Continuous (heightRamp M) :=
  continuous_const.min (continuous_const.max (continuous_const.mul continuous_id))

private theorem monotone_heightRamp (M : ℕ) : Monotone (heightRamp M) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))

private theorem tendsto_integral_heightExceedance
    {n k : ℕ} {μ : Measure (BridgeFamily n)} [IsFiniteMeasure μ]
    (sites : Fin k → Fin n × UnitTime) (u : Fin k → ℝ) :
    Tendsto (fun M : ℕ =>
      ∫ p, min 1 (∑ j : Fin k, heightRamp M (bridgeSites sites p j-u j)) ∂μ)
      atTop (𝓝 (μ.real (bridgeHeightExceedance sites u))) := by
  let E := bridgeHeightExceedance sites u
  let f := E.indicator (fun _ : BridgeFamily n => (1:ℝ))
  have hE : MeasurableSet E := (isOpen_bridgeHeightExceedance _ _).measurableSet
  have hm (M : ℕ) : Continuous (fun p : BridgeFamily n =>
      min 1 (∑ j : Fin k, heightRamp M (bridgeSites sites p j-u j))) :=
    continuous_const.min (continuous_finsetSum _ fun j _ =>
      (continuous_heightRamp M).comp (((continuous_apply j).comp (continuous_bridgeSites sites)).sub continuous_const))
  have hI : (∫ p, f p ∂μ) = μ.real E := by
    dsimp only [f]
    rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  rw [← hI]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun M => (hm M).measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun M => ae_of_all _ fun p => by
      have h₀ : 0 ≤ ∑ j : Fin k, heightRamp M (bridgeSites sites p j-u j) :=
        Finset.sum_nonneg fun _ _ => (heightRamp_mem _ _).1
      rw [Real.norm_of_nonneg (le_min zero_le_one h₀)]
      exact min_le_left _ _
  · exact integrable_const _
  · apply ae_of_all
    intro p
    by_cases hp : p ∈ E
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      have hj' : 0 < bridgeSites sites p j-u j := sub_pos.mpr hj
      have hM := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        ((bridgeSites sites p j-u j)⁻¹))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hM] with M hM
      have hr : heightRamp M (bridgeSites sites p j-u j) = 1 := by
        unfold heightRamp
        apply min_eq_left
        apply (le_max_right _ _).trans' 
        have hh := mul_le_mul_of_nonneg_right hM hj'.le
        rwa [inv_mul_cancel₀ hj'.ne'] at hh
      have hsum := Finset.single_le_sum
        (f := fun j : Fin k => heightRamp M (bridgeSites sites p j-u j))
        (fun _ _ => (heightRamp_mem _ _).1) (Finset.mem_univ j)
      change heightRamp M (bridgeSites sites p j-u j) ≤
        ∑ i : Fin k, heightRamp M (bridgeSites sites p i-u i) at hsum
      rw [hr] at hsum
      simp [f,indicator_of_mem hp,min_eq_left hsum]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun M => ?_)
      have he : ∀ j : Fin k, heightRamp M (bridgeSites sites p j-u j) = 0 := by
        intro j
        have hj : bridgeSites sites p j ≤ u j := le_of_not_gt (fun h => hp (mem_iUnion.mpr ⟨j,h⟩))
        have hmul := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (sub_nonpos.mpr hj)
        simp [heightRamp,max_eq_left hmul]
      simp [f,indicator_of_notMem hp,he]

/-- Rank comparison for a finite union of strict height violations. -/
theorem freeBridgeOrdered_heightExceedance_compare_finite
    {n d k : ℕ} {a a' b b' : Fin n → ℝ}
    (ha : ∀ i : Fin n, d ≤ i.val → a i ≤ a' (shiftedBridgeRank d i))
    (hb : ∀ i : Fin n, d ≤ i.val → b i ≤ b' (shiftedBridgeRank d i))
    (sites : Fin k → Fin n × UnitTime) (hSites : ∀ j, d ≤ (sites j).1.val)
    (u : Fin k → ℝ) :
    let sites' := fun j => (shiftedBridgeRank d (sites j).1,(sites j).2)
    let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
    let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
    μ.real (bridgeHeightExceedance sites u)*ν.real univ ≤
      μ.real univ*ν.real (bridgeHeightExceedance sites' u) := by
  let sites' := fun j => (shiftedBridgeRank d (sites j).1,(sites j).2)
  let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
  let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
  let F (M : ℕ) (z : Fin k → ℝ) := min 1 (∑ i : Fin k, heightRamp M (z i-u i))
  have hF (M : ℕ) : Continuous (F M) :=
    continuous_const.min (continuous_finsetSum _ fun i _ =>
      (continuous_heightRamp M).comp ((continuous_apply i).sub continuous_const))
  have hFm (M : ℕ) : Monotone (F M) := by
    intro z z' hz
    exact min_le_min le_rfl (Finset.sum_le_sum fun i _ =>
      monotone_heightRamp M (sub_le_sub_right (hz i) _))
  have hFI (M : ℕ) (z : Fin k → ℝ) : F M z ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _ => (heightRamp_mem _ _).1),min_le_left _ _⟩
  have hX := (tendsto_integral_heightExceedance (μ := μ) sites u).mul_const (ν.real univ)
  have hY := (tendsto_integral_heightExceedance (μ := ν) sites' u).const_mul (μ.real univ)
  apply le_of_tendsto_of_tendsto hX hY
  exact Eventually.of_forall fun M => by
    simpa only [μ,ν,integral_const,smul_eq_mul,mul_one,F,sites'] using
      freeBridgeOrdered_expectation_compare_rankShift ha hb sites hSites (F M) (hF M) (hFm M) (hFI M)

set_option maxHeartbeats 1300000 in
/-- The comparison also holds for any collection of times and levels,
simultaneously. No regularity of the threshold family is needed. -/
theorem freeBridgeOrdered_heightExceedance_compare
    {I : Type*} {n d : ℕ} {a a' b b' : Fin n → ℝ}
    (ha : ∀ i : Fin n, d ≤ i.val → a i ≤ a' (shiftedBridgeRank d i))
    (hb : ∀ i : Fin n, d ≤ i.val → b i ≤ b' (shiftedBridgeRank d i))
    (sites : I → Fin n × UnitTime) (hSites : ∀ j, d ≤ (sites j).1.val)
    (u : I → ℝ) :
    let sites' := fun j => (shiftedBridgeRank d (sites j).1,(sites j).2)
    let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
    let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
    μ.real (bridgeHeightExceedance sites u)*ν.real univ ≤
      μ.real univ*ν.real (bridgeHeightExceedance sites' u) := by
  classical
  letI : SecondCountableTopology UnitPath := by infer_instance
  let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
  let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
  let sites' := fun j => (shiftedBridgeRank d (sites j).1,(sites j).2)
  let W (j : I) := {p : BridgeFamily n | u j < p (sites j).1 (sites j).2}
  obtain ⟨C,hC,hEq⟩ := TopologicalSpace.isOpen_iUnion_countable W
    (fun j => isOpen_lt continuous_const
      ((continuous_eval_const (x := (_ : UnitTime))).comp (continuous_apply _)))
  letI : Countable C := hC.to_subtype
  let D (T : Finset C) := ⋃ j ∈ T, W j.val
  have hD : Monotone D := by
    intro T T' h p hp
    obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨j,h hj,hp⟩
  have hUnion : (⋃ T, D T) = bridgeHeightExceedance sites u := by
    change (⋃ T, D T) = ⋃ j, W j
    rw [← hEq]
    ext p
    simp only [D,mem_iUnion]
    constructor
    · rintro ⟨T,j,_,hj⟩
      exact ⟨j.val,j.2,hj⟩
    · rintro ⟨j,hj,hp⟩
      exact ⟨{⟨j,hj⟩},⟨j,hj⟩,Finset.mem_singleton_self _,hp⟩
  have hNear : Tendsto (fun T : Finset C => μ.real (D T)) atTop
      (𝓝 (μ.real (bridgeHeightExceedance sites u))) := by
    rw [← hUnion]
    have h := tendsto_measure_iUnion_atTop (μ := μ) hD
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h
  apply le_of_tendsto_of_tendsto (hNear.mul_const (ν.real univ)) tendsto_const_nhds
  exact Eventually.of_forall fun T => by
    let S := {v : C // v ∈ T}
    let e := Fintype.equivFin S
    let j (i : Fin (Fintype.card S)) : I := (e.symm i).val.val
    have hT : D T = bridgeHeightExceedance (sites ∘ j) (u ∘ j) := by
      ext p
      simp only [D,bridgeHeightExceedance,mem_iUnion,Function.comp_apply,mem_setOf_eq,W]
      constructor
      · rintro ⟨v,hv,hh⟩
        exact ⟨e ⟨v,hv⟩,by simpa [j] using hh⟩
      · rintro ⟨i,hi⟩
        exact ⟨(e.symm i).val,(e.symm i).2,hi⟩
    change μ.real (D T)*ν.real univ ≤ μ.real univ*ν.real (bridgeHeightExceedance sites' u)
    rw [hT]
    have hF := freeBridgeOrdered_heightExceedance_compare_finite ha hb (sites ∘ j)
      (fun i => hSites (j i)) (u ∘ j)
    refine hF.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨j i,hi⟩

end

end AggarwalHuang
