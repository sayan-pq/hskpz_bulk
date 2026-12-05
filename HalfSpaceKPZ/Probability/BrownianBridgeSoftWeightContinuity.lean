module

public import HalfSpaceKPZ.Probability.BrownianBridgeSoftWeight
public import HalfSpaceKPZ.Probability.BoundedDensityLimit
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity of a soft bridge weight on compact-open path space -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ

/-- The soft bridge weight depends continuously on both path arguments
in the compact-open topology. -/
theorem continuous_bridgeSoftWeight (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Continuous (fun p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦ bridgeSoftWeight T H p.1 p.2) := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  let K (q : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) (y : ℝ) := H (q.1 y.toNNReal-q.2 y.toNNReal)
  let J := Icc (0:ℝ) (T:ℝ)
  have cK : Continuous (Function.uncurry K) := by
    unfold K Function.uncurry
    fun_prop
  have hCompact : IsCompact ((insert p (range u)) ×ˢ J) := hu.isCompact_insert_range.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hCompact.bddAbove_image cK.norm.continuousOn
  have hConv : Tendsto (fun n ↦ ∫ y in J, K (u n) y) atTop (𝓝 (∫ y in J, K p y)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (cK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrable_const _)
    · intro n
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with y hy
      exact hB (mem_image_of_mem _ ⟨mem_insert_of_mem _ (mem_range_self n),hy⟩)
    · exact Eventually.of_forall fun y ↦ (cK.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu
  exact Real.continuous_exp.continuousAt.tendsto.comp hConv.neg

/-- On two curve inputs the soft weight lies in `(0,1]`. -/
@[expose] noncomputable def boundedBridgeSoftWeight (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ bridgeSoftWeight T H p.1 p.2,continuous_bridgeSoftWeight T H⟩ 1 fun p q ↦ by
    change dist (bridgeSoftWeight T H p.1 p.2) (bridgeSoftWeight T H q.1 q.2) ≤ 1
    have hRange (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : bridgeSoftWeight T H p.1 p.2 ∈ Icc 0 1 := by
      unfold bridgeSoftWeight
      exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hH _))⟩
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [(hRange p).1,(hRange q).2],by linarith [(hRange p).2,(hRange q).1]⟩

/-- Whenever the reference two-curve laws converge weakly on path space,
their normalized tilts by a common continuous soft interaction converge. -/
theorem tendsto_probabilityTilt_bridgeSoftWeight {ι : Type*} {l : Filter ι}
    {μ : ProbabilityMeasure (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ))}
    {μs : ι → ProbabilityMeasure (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ))}
    (h : Tendsto μs l (𝓝 μ)) (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    let w := boundedBridgeSoftWeight T H hH
    let hw : ∀ p, 0 < w p := fun p ↦ by
      change 0 < bridgeSoftWeight T H p.1 p.2
      exact exp_pos _
    Tendsto (fun i ↦ probabilityTilt (μs i) w hw) l (𝓝 (probabilityTilt μ w hw)) := by
  intro w hw
  exact tendsto_probabilityTilt h w hw

end HalfSpaceKPZ
