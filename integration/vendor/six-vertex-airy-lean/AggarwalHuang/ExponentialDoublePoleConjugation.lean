import AggarwalHuang.ExponentialDoublePolePrimitive
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Conjugation symmetry of the actual exponential residue primitive -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

theorem exponentialLogRemainderSlope_conj (z : ℂ) :
    exponentialLogRemainderSlope (conj z) = conj (exponentialLogRemainderSlope z) := by
  by_cases hz : z = 0
  · simp only [hz,map_zero,exponentialLogRemainderSlope_zero,map_neg,map_one]
  · rw [exponentialLogRemainderSlope_of_ne (by simpa using hz),exponentialLogRemainderSlope_of_ne hz]
    simp only [map_div₀,map_sub,map_one,←map_neg,Complex.exp_conj]

theorem exponentialLogRemainder_conj (z : ℂ) :
    exponentialLogRemainder (conj z) = conj (exponentialLogRemainder z) := by
  have hD (w : ℂ) : HasDerivAt
      (fun w => exponentialLogRemainder w-conj (exponentialLogRemainder (conj w))) 0 w := by
    have hC : HasDerivAt (fun w => conj (exponentialLogRemainder (conj w)))
        (exponentialLogRemainderSlope w) w := by
      simpa only [Function.comp_def, Complex.conj_conj, exponentialLogRemainderSlope_conj] using
        (hasDerivAt_exponentialLogRemainder (conj w)).conj_conj
    have h := (hasDerivAt_exponentialLogRemainder w).sub hC
    rw [sub_self] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun w => (hD w).differentiableAt) (fun w => (hD w).deriv) z 0
  simp only [map_zero,exponentialLogRemainder_zero,sub_zero] at h
  have hEq := congrArg conj (sub_eq_zero.mp h)
  simpa only [Complex.conj_conj] using hEq.symm

theorem exponentialLogPrimitive_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    exponentialLogPrimitive (conj z) = conj (exponentialLogPrimitive z) := by
  rw [exponentialLogPrimitive,exponentialLogPrimitive,exponentialLogRemainder_conj,
    Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz),map_add]

theorem exponentialDoublePolePrimitive_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    exponentialDoublePolePrimitive (conj z) = conj (exponentialDoublePolePrimitive z) := by
  simp only [exponentialDoublePolePrimitive,exponentialLogPrimitive_conj hz,map_sub,map_neg,
    map_mul,map_add,map_one,←Complex.exp_conj]

theorem scaledExponentialDoublePolePrimitive_conj {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    scaledExponentialDoublePolePrimitive δ (conj z) =
      conj (scaledExponentialDoublePolePrimitive δ z) := by
  unfold scaledExponentialDoublePolePrimitive
  rw [show (δ:ℂ)*conj z = conj ((δ:ℂ)*z) by simp]
  exact exponentialDoublePolePrimitive_conj (pos_real_mul_mem_slitPlane hδ hz)

end
end AggarwalHuang
