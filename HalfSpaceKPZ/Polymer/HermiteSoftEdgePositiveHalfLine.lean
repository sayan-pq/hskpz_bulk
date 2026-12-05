module

public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeSpectralLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Passage to the occupied positive spectral half-line -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

private def unitRamp : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min 1 (max 0 x),continuous_const.min (continuous_const.max continuous_id)⟩
    2 (fun x y => by
      change dist (min 1 (max 0 x)) (min 1 (max 0 y)) ≤ 2
      rw [Real.dist_eq,abs_le]
      have hx := min_le_left (1:ℝ) (max 0 x)
      have hy := min_le_left (1:ℝ) (max 0 y)
      have hx₀ := le_min (show (0:ℝ) ≤ 1 by norm_num) (le_max_left 0 x)
      have hy₀ := le_min (show (0:ℝ) ≤ 1 by norm_num) (le_max_left 0 y)
      constructor <;> linarith)

private theorem unitRamp_nonneg (x : ℝ) : 0 ≤ unitRamp x := le_min zero_le_one (le_max_left _ _)

private theorem unitRamp_le_one (x : ℝ) : unitRamp x ≤ 1 := min_le_left _ _

private theorem unitRamp_eq_zero {x : ℝ} (hx : x ≤ 0) : unitRamp x = 0 := by
  change min 1 (max 0 x) = 0
  rw [max_eq_left hx,min_eq_right zero_le_one]

private theorem unitRamp_eq_one {x : ℝ} (hx : 1 ≤ x) : unitRamp x = 1 := by
  change min 1 (max 0 x) = 1
  exact min_eq_left (hx.trans (le_max_right _ _))

/-- Weak convergence transfers upper half-line integrals of nonnegative
bounded continuous tests when the limit has no mass at zero. -/
theorem tendsto_integralOn_Ioi_of_weak_of_null_zero {μ : ℕ → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (h : Tendsto μ atTop (𝓝 ν)) (h0 : (ν : Measure ℝ) {0} = 0) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun n => ∫ x in Ioi (0:ℝ),f x ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ x in Ioi (0:ℝ),f x ∂(ν : Measure ℝ))) := by
  let L (m : ℕ) := f * unitRamp.compContinuous ⟨fun x => (m:ℝ)*x,continuous_const.mul continuous_id⟩
  let U (m : ℕ) := f * unitRamp.compContinuous ⟨fun x => 1+(m:ℝ)*x,continuous_const.add (continuous_const.mul continuous_id)⟩
  let G := (Ioi (0:ℝ)).indicator f
  have hL (m : ℕ) (x : ℝ) : L m x ≤ G x := by
    by_cases hx : 0 < x
    · change f x*unitRamp ((m:ℝ)*x) ≤ G x
      rw [show G x=f x from indicator_of_mem hx _]
      exact mul_le_of_le_one_right (hf x) (unitRamp_le_one _)
    · change f x*unitRamp ((m:ℝ)*x) ≤ G x
      rw [unitRamp_eq_zero (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hx)),mul_zero]
      exact le_of_eq (indicator_of_notMem hx _).symm
  have hU (m : ℕ) (x : ℝ) : G x ≤ U m x := by
    by_cases hx : 0 < x
    · change G x ≤ f x*unitRamp (1+(m:ℝ)*x)
      rw [show G x=f x from indicator_of_mem hx _,unitRamp_eq_one (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hx.le)),mul_one]
    · change G x ≤ f x*unitRamp (1+(m:ℝ)*x)
      rw [show G x=0 from indicator_of_notMem hx _]
      exact mul_nonneg (hf x) (unitRamp_nonneg _)
  have hLlim (x : ℝ) : Tendsto (fun m => L m x) atTop (𝓝 (G x)) := by
    apply tendsto_const_nhds.congr'
    by_cases hx : 0 < x
    · filter_upwards [((tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).atTop_mul_const hx).eventually_ge_atTop 1] with m hm
      change G x = f x*unitRamp ((m:ℝ)*x)
      rw [unitRamp_eq_one hm,mul_one]
      exact indicator_of_mem hx _
    · exact Eventually.of_forall fun m => by
        change G x = f x*unitRamp ((m:ℝ)*x)
        rw [unitRamp_eq_zero (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hx)),mul_zero]
        exact indicator_of_notMem hx _
  have hUlim (x : ℝ) (hx₀ : x ≠ 0) : Tendsto (fun m => U m x) atTop (𝓝 (G x)) := by
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx₀ with hx | hx
    · filter_upwards [((tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).atTop_mul_const_of_neg hx).eventually_le_atBot (-1)] with m hm
      change G x = f x*unitRamp (1+(m:ℝ)*x)
      rw [unitRamp_eq_zero (by linarith),mul_zero]
      exact indicator_of_notMem hx.not_gt _
    · exact Eventually.of_forall fun m => by
        change G x = f x*unitRamp (1+(m:ℝ)*x)
        rw [unitRamp_eq_one (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hx.le)),mul_one]
        exact indicator_of_mem hx _
  have hν0 : ∀ᵐ x ∂(ν : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simpa using h0
  have hLi : Tendsto (fun m => ∫ x,L m x ∂(ν : Measure ℝ)) atTop (𝓝 (∫ x,G x ∂(ν : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun m => (L m).continuous.aestronglyMeasurable)
      (f.integrable _).norm (fun m => Eventually.of_forall fun x => ?_) (Eventually.of_forall hLlim)
    change ‖f x*unitRamp ((m:ℝ)*x)‖ ≤ ‖f x‖
    rw [norm_mul,Real.norm_of_nonneg (unitRamp_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (unitRamp_le_one _)
  have hUi : Tendsto (fun m => ∫ x,U m x ∂(ν : Measure ℝ)) atTop (𝓝 (∫ x,G x ∂(ν : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun m => (U m).continuous.aestronglyMeasurable)
      (f.integrable _).norm (fun m => Eventually.of_forall fun x => ?_) (hν0.mono hUlim)
    change ‖f x*unitRamp (1+(m:ℝ)*x)‖ ≤ ‖f x‖
    rw [norm_mul,Real.norm_of_nonneg (unitRamp_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (unitRamp_le_one _)
  simp_rw [←integral_indicator measurableSet_Ioi]
  change Tendsto (fun n => ∫ x,G x ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ x,G x ∂(ν : Measure ℝ)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hl,hu⟩ := ((Metric.tendsto_nhds.mp hLi (ε/2) (half_pos hε)).and
    (Metric.tendsto_nhds.mp hUi (ε/2) (half_pos hε))).exists
  have hl' := Metric.tendsto_nhds.mp (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h (L m)) (ε/2) (half_pos hε)
  have hu' := Metric.tendsto_nhds.mp (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h (U m)) (ε/2) (half_pos hε)
  filter_upwards [hl',hu'] with n hnL hnU
  have hInt : Integrable G (μ n : Measure ℝ) := (f.integrable _).indicator measurableSet_Ioi
  have hLower := integral_mono ((L m).integrable _) hInt (hL m)
  have hUpper := integral_mono hInt ((U m).integrable _) (hU m)
  rw [Real.dist_eq,abs_lt] at hl hu hnL hnU ⊢
  exact ⟨by linarith only [hl.1,hnL.1,hLower],by linarith only [hu.2,hnU.2,hUpper]⟩

private def positiveSpectralTest (d : ℝ) (hd : d ≤ 0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => exp (d*max 0 x),
    continuous_exp.comp (continuous_const.mul (continuous_const.max continuous_id))⟩ 2 (fun x y => by
      change dist (exp (d*max 0 x)) (exp (d*max 0 y)) ≤ 2
      rw [Real.dist_eq,abs_le]
      have hx := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hd (le_max_left (0:ℝ) x))
      have hy := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hd (le_max_left (0:ℝ) y))
      constructor <;> linarith [exp_nonneg (d*max 0 x),exp_nonneg (d*max 0 y)])

/-- Exponentially tilted spectral measures converge when tested with the
occupied half-line weight. The tilt makes the remaining weight bounded. -/
theorem tendsto_integralOn_Ioi_exp_hermiteTiltedSpectralMeasure (a : ℝ) (ha : 0 < a) (x y c d : ℝ) (hd : d ≤ 0) :
    Tendsto (fun n => ∫ r in Ioi (0:ℝ),exp (d*r) ∂hermiteTiltedSpectralMeasure n a x y c) atTop
      (𝓝 (∫ r in Ioi (0:ℝ),exp (d*r) ∂airyTiltedSpectralMeasure a x y c)) := by
  let f := positiveSpectralTest d hd
  have hf (r : ℝ) : 0 ≤ f r := exp_nonneg _
  have he (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : f r = exp (d*r) := by
    change exp (d*max 0 r) = _
    rw [max_eq_right hr.le]
  have h := tendsto_integralOn_Ioi_of_weak_of_null_zero (tendsto_hermiteTiltedSpectralFiniteMeasure a ha x y c)
    (airyTiltedSpectralMeasure_singleton a x y c 0) f hf
  have hEq (μ : Measure ℝ) : (∫ r in Ioi (0:ℝ),f r ∂μ) = ∫ r in Ioi (0:ℝ),exp (d*r) ∂μ :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono he)
  have h1 : (∫ r in Ioi (0:ℝ),f r ∂airyTiltedSpectralMeasure a x y c) = _ := hEq _
  change Tendsto (fun n => ∫ r in Ioi (0:ℝ),f r ∂hermiteTiltedSpectralMeasure n a x y c) atTop
    (𝓝 (∫ r in Ioi (0:ℝ),f r ∂airyTiltedSpectralMeasure a x y c)) at h
  simp_rw [hEq] at h
  exact h

end HalfSpaceKPZ.Polymer
