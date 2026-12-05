module

public import HalfSpaceKPZ.Probability.BridgeBarrier
public import HalfSpaceKPZ.Probability.BrownianPathVersion
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Writing the centered bridge as a time change of Brownian motion -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ

/-- Brownian time `u` corresponds to bridge time `T*u/(T+u)`. -/
@[expose] noncomputable def bridgeTimeOfBrownianTime (T u : ℝ≥0) : ℝ≥0 := T*u/(T+u)

theorem monotone_bridgeTimeOfBrownianTime {T : ℝ≥0} (hT : 0 < T) :
    Monotone (bridgeTimeOfBrownianTime T) := by
  intro u v huv
  have ht : 0 < (T:ℝ) := hT
  have huv' : (u:ℝ) ≤ v := huv
  show (bridgeTimeOfBrownianTime T u : ℝ) ≤ (bridgeTimeOfBrownianTime T v : ℝ)
  simp only [bridgeTimeOfBrownianTime,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left huv' (sq_nonneg (T:ℝ))]

theorem bridgeTimeOfBrownianTime_lt {T : ℝ≥0} (hT : 0 < T) (u : ℝ≥0) :
    bridgeTimeOfBrownianTime T u < T := by
  have ht : 0 < (T:ℝ) := hT
  show (bridgeTimeOfBrownianTime T u : ℝ) < (T:ℝ)
  simp only [bridgeTimeOfBrownianTime,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add]
  exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

/-- Undo the bridge time change and attenuation to recover Brownian motion
from a centered bridge. -/
@[expose] noncomputable def bridgeToBrownianPath {T : ℝ≥0} (hT : 0 < T) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) where
  toFun u := ((T:ℝ)+(u:ℝ))/(T:ℝ) * brownianBridgePath T 0 0 p (bridgeTimeOfBrownianTime T u)
  continuous_toFun := by
    have hTime : Continuous (bridgeTimeOfBrownianTime T) := by
      unfold bridgeTimeOfBrownianTime
      exact (continuous_const.mul continuous_id).div (continuous_const.add continuous_id) (fun u ↦ by positivity)
    exact ((continuous_const.add NNReal.continuous_coe).div_const _).mul
      ((brownianBridgePath T 0 0 p).continuous.comp hTime)

theorem measurable_bridgeToBrownianPath {T : ℝ≥0} (hT : 0 < T) : Measurable (bridgeToBrownianPath hT) :=
  ContinuousMap.measurable_iff_eval.mpr fun u ↦
    ((ContinuousMap.measurable_eval (bridgeTimeOfBrownianTime T u)).comp
      (measurable_brownianBridgePath T 0 0)).const_mul _

/-- The inverse time change sends the centered bridge to standard
Brownian motion, jointly over its entire continuous path. -/
theorem hasLaw_bridgeToBrownianPath {T : ℝ≥0} (hT : 0 < T) :
    HasLaw (bridgeToBrownianPath hT) brownianPathLaw brownianPathLaw := by
  classical
  let B := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  let s := bridgeTimeOfBrownianTime T
  let c (u : ℝ≥0) := ((T:ℝ)+(u:ℝ))/(T:ℝ)
  have hEval (u : ℝ≥0) (p : C(ℝ≥0,ℝ)) : bridgeToBrownianPath hT p u =
      c u*centeredBridge T (fun t (p : C(ℝ≥0,ℝ)) ↦ p t) (s u) p := by
    simp [bridgeToBrownianPath,brownianBridgePath,bridge,s,c]
  refine hasLaw_brownianPath_of_isPreBrownianReal _ (measurable_bridgeToBrownianPath hT) ?_
  apply IsGaussianProcess.isPreBrownianReal_of_covariance
  · apply B.isGaussianProcess.of_isGaussianProcess
    intro u
    let I : Finset ℝ≥0 := {s u,T}
    let L : (I → ℝ) →L[ℝ] ℝ := c u • (ContinuousLinearMap.proj ⟨s u,by simp [I]⟩ -
      ((s u:ℝ)/(T:ℝ)) • ContinuousLinearMap.proj ⟨T,by simp [I]⟩)
    refine ⟨I,L,fun p ↦ ?_⟩
    rw [hEval]
    rfl
  · intro u
    simp_rw [hEval,centeredBridge,integral_const_mul]
    rw [integral_sub (B.isGaussianProcess.hasGaussianLaw_eval _).integrable
      ((B.isGaussianProcess.hasGaussianLaw_eval _).integrable.const_mul _),
      integral_const_mul,B.integral_eval,B.integral_eval,mul_zero,sub_zero,mul_zero]
  · intro u v huv
    simp_rw [hEval]
    rw [covariance_const_mul_left,covariance_const_mul_right,
      covariance_centeredBridge B hT.ne' (bridgeTimeOfBrownianTime_lt hT _).le
        (bridgeTimeOfBrownianTime_lt hT _).le, min_eq_left (monotone_bridgeTimeOfBrownianTime hT huv)]
    dsimp only [c,s,bridgeTimeOfBrownianTime,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add]
    have hT' : 0 < (T:ℝ) := hT
    field_simp
    ring

end HalfSpaceKPZ
