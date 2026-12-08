import AggarwalHuang.ContinuumEdgeInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating the density estimate in Section 10.4

Lemma 10.8 bounds the square-root density with errors of order
`|τ| √w` and `w` at depth `w`. Integration gives exactly the two
orders appearing in (10.55).
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

private theorem intervalIntegral_sqrt_zero (w : ℝ) :
    (∫ s in (0:ℝ)..w, Real.sqrt s) = (2/3)*w^(3/2:ℝ) := by
  have h := integral_rpow (a := 0) (b := w) (r := 1/2) (Or.inl (by norm_num))
  simp_rw [Real.sqrt_eq_rpow]
  rw [h,show (1/2:ℝ)+1=3/2 by norm_num,Real.zero_rpow (by norm_num),sub_zero]
  ring

/-- The coefficient in (10.55) is the integral of the coefficient
`2 √c / π` in Lemma 10.8, where `c=-γ''/2`. -/
theorem cumulativeEdgeMass_error_of_density
    {ρ : ℝ → ℝ} {γ τ c K w : ℝ}
    (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hρ : IntervalIntegrable (fun s : ℝ => ρ (γ-s)) volume 0 w)
    (hDensity : ∀ s ∈ Icc 0 w,
      |ρ (γ-s) - (2*Real.sqrt c/Real.pi)*Real.sqrt s| ≤
        K*(|τ| * Real.sqrt s + s)) :
    |(∫ s in (γ-w)..γ, ρ s) - continuumEdgeTailCoefficient c*w^(3/2:ℝ)| ≤
      K*(|τ| * w^(3/2:ℝ) + w^2) := by
  let f (s : ℝ) := ρ (γ-s)
  let A : ℝ := 2*Real.sqrt c/Real.pi
  let g (s : ℝ) := f s - A*Real.sqrt s
  let h (s : ℝ) := K*(|τ| * Real.sqrt s + s)
  have hA : IntervalIntegrable (fun s : ℝ => A*Real.sqrt s) volume 0 w :=
    (continuous_const.mul Real.continuous_sqrt).intervalIntegrable _ _
  have hg : IntervalIntegrable g volume 0 w := hρ.sub hA
  have hh : IntervalIntegrable h volume 0 w :=
    (continuous_const.mul ((continuous_const.mul Real.continuous_sqrt).add continuous_id)).intervalIntegrable _ _
  have heq : (∫ s in (γ-w)..γ, ρ s) - continuumEdgeTailCoefficient c*w^(3/2:ℝ) =
      ∫ s in (0:ℝ)..w, g s := by
    unfold g
    rw [intervalIntegral.integral_sub hρ hA,intervalIntegral.integral_const_mul,
      intervalIntegral_sqrt_zero]
    have hSub : (∫ s in (0:ℝ)..w, f s) = (∫ s in (γ-w)..γ, ρ s) := by
      unfold f
      simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left (a := 0) (b := w) ρ γ
    rw [hSub]
    unfold A continuumEdgeTailCoefficient
    ring
  rw [heq,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hw).trans ?_
  have hDom : ∀ s ∈ Icc 0 w, ‖g s‖ ≤ h s := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact hDensity s hs
  refine (intervalIntegral.integral_mono_on hw hg.norm hh hDom).trans ?_
  have hSqrt : IntervalIntegrable (fun s : ℝ => |τ| * Real.sqrt s) volume 0 w :=
    (continuous_const.mul Real.continuous_sqrt).intervalIntegrable _ _
  have hId : IntervalIntegrable (fun s : ℝ => s) volume 0 w := continuous_id.intervalIntegrable _ _
  unfold h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hSqrt hId,
    intervalIntegral.integral_const_mul,intervalIntegral_sqrt_zero,integral_id,zero_pow (by norm_num : (2:ℕ) ≠ 0),
    sub_zero]
  apply mul_le_mul_of_nonneg_left _ hK
  nlinarith only [mul_nonneg (abs_nonneg τ) (Real.rpow_nonneg hw (3/2:ℝ)),sq_nonneg w]

end

end AggarwalHuang
