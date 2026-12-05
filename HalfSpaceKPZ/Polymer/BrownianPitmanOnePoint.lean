module

public import HalfSpaceKPZ.Polymer.BrownianChamberDisintegration
public import HalfSpaceKPZ.Probability.BridgeBarrier
public import HalfSpaceKPZ.Probability.HeatKernelMoments
public import HalfSpaceKPZ.Heat.Boundary
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # One-point law of the Brownian Pitman gap -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The running maximum of a Brownian path started at time zero. -/
@[expose] def brownianRunningMaximum (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : ℝ :=
  sSup (p '' Icc 0 T)

/-- The normalized two-line Pitman gap, `2 max B - B`. -/
@[expose] def brownianPitmanGap (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : ℝ :=
  2*brownianRunningMaximum T p-p T

theorem brownianRunningMaximum_le_iff (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) (a : ℝ) :
    brownianRunningMaximum T p ≤ a ↔ ∀ t ≤ T, p t ≤ a := by
  have hBound : BddAbove (p '' Icc 0 T) := (isCompact_Icc.image p.continuous).bddAbove
  have hNonempty : (p '' Icc 0 T).Nonempty := (nonempty_Icc.mpr (by positivity : (0:ℝ≥0) ≤ T)).image _
  rw [brownianRunningMaximum,csSup_le_iff hBound hNonempty]
  constructor
  · intro h t ht
    exact h _ ⟨t,⟨zero_le,ht⟩,rfl⟩
  · rintro h q ⟨t,ht,rfl⟩
    exact h t ht.2

theorem measurable_brownianRunningMaximum (T : ℝ≥0) : Measurable (brownianRunningMaximum T) := by
  apply measurable_of_Iic
  intro a
  have he : brownianRunningMaximum T ⁻¹' Iic a =
      ⋂ t : Iic T, {p : C(ℝ≥0,ℝ) | p t.1 ≤ a} := by
    ext p
    simp only [mem_preimage,mem_Iic,brownianRunningMaximum_le_iff,mem_iInter,mem_ofPred_eq,Subtype.forall]
  rw [he]
  exact (isClosed_iInter fun t : Iic T ↦ isClosed_le (continuous_eval_const t.1) continuous_const).measurableSet

theorem measurable_brownianPitmanGap (T : ℝ≥0) : Measurable (brownianPitmanGap T) :=
  ((measurable_brownianRunningMaximum T).const_mul _).sub (ContinuousMap.measurable_eval T)

private def pitmanEndpointSet (T : ℝ≥0) (z : ℝ) : Set (ℝ × C(ℝ≥0,ℝ)) :=
  {w | ∀ u ≤ T, w.2 u + (u:ℝ)/(T:ℝ)*w.1 ≤ (z+w.1)/2}

theorem measure_bridge_upper_barrier {T : ℝ≥0} (hT : 0 < T) (b c : ℝ) :
    brownianPathLaw {p | ∀ u ≤ T, brownianBridgePath T 0 b p u ≤ c} =
      if 0 < min c (c-b) then
        1-ENNReal.ofReal (exp (-2*c*(c-b)/(T:ℝ))) else 0 := by
  let A : Set C(ℝ≥0,ℝ) := {p | ∀ u ≤ T, 0 ≤ brownianBridgePath T c (c-b) p u}
  have mA : MeasurableSet A := by
    have he : A = ⋂ u : Iic T, {p : C(ℝ≥0,ℝ) | 0 ≤ brownianBridgePath T c (c-b) p u.1} := by
      ext p
      simp only [A,mem_iInter,mem_ofPred_eq,Subtype.forall,mem_Iic]
    rw [he]
    exact (isClosed_iInter fun u : Iic T ↦ isClosed_le continuous_const (by
      simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge]
      fun_prop)).measurableSet
  have hE : {p | ∀ u ≤ T, brownianBridgePath T 0 b p u ≤ c} = (fun p ↦ -p) ⁻¹' A := by
    ext p
    have he (u : ℝ≥0) : brownianBridgePath T c (c-b) (-p) u = c-brownianBridgePath T 0 b p u := by
      simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge,neg_apply,zero_add,sub_zero]
      ring
    simp only [A,mem_ofPred_eq,mem_preimage,he,sub_nonneg]
  rw [hE,← Measure.map_apply measurePreserving_neg_brownianPath.measurable mA,measurePreserving_neg_brownianPath.map_eq]
  simpa only [A,scaledBrownianBridgePath,one_smul,div_one,one_pow,one_mul,sub_zero] using
    (measure_scaledBrownianBridgePath_ge (σ := 1) (x := c) (y := c-b) (by norm_num) hT 0)


/-- The density at positive time of the three-dimensional Bessel entrance at zero. -/
@[expose] def besselThreeEntranceDensity (T : ℝ≥0) (b : ℝ) : ℝ :=
  if 0 < b then 2*b^2/(T:ℝ)*heatKernel T b else 0

end HalfSpaceKPZ.Polymer
