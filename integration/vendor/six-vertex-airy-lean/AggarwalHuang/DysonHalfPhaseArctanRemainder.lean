import AggarwalHuang.DysonMidquantileSharpHeight
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A fourth-order remainder for the argument and saddle drift

After subtracting the rational cubic term, the arctangent drift has
a uniform fourth-order weighted bound.  This scalar estimate is
independent of the source configuration.
-/

namespace AggarwalHuang

open Set

noncomputable section

def dysonArctanCubicRemainder (r : ℝ) : ℝ :=
  Real.arctan r-r/(1+r^2)-(2/3:ℝ)*r^3/(1+r^2)^2

theorem hasDerivAt_dysonArctanCubicRemainder (r : ℝ) :
    HasDerivAt dysonArctanCubicRemainder ((8/3:ℝ)*r^4/(1+r^2)^3) r := by
  have hDen : 1+r^2 ≠ 0 := ne_of_gt (by positivity)
  have hD := (hasDerivAt_const r (1:ℝ)).add ((hasDerivAt_id r).pow 2)
  have h := ((Real.hasDerivAt_arctan r).sub ((hasDerivAt_id r).div hD hDen)).sub
    ((((hasDerivAt_id r).pow 3).const_mul (2/3:ℝ)).div (hD.pow 2) (pow_ne_zero 2 hDen))
  convert h using 1
  · rfl
  · simp only [id_eq]
    norm_num
    field_simp
    ring

theorem dysonArctanCubicRemainder_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ dysonArctanCubicRemainder r := by
  have hMono : MonotoneOn dysonArctanCubicRemainder (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun q _ => (hasDerivAt_dysonArctanCubicRemainder q).continuousAt.continuousWithinAt)
      (fun q _ => (hasDerivAt_dysonArctanCubicRemainder q).differentiableAt.differentiableWithinAt)
    intro q _
    rw [(hasDerivAt_dysonArctanCubicRemainder q).deriv]
    positivity
  have h := hMono (show (0:ℝ) ∈ Ici 0 by simp) hr hr
  simpa only [dysonArctanCubicRemainder,Real.arctan_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,zero_div,sub_self] using h

theorem dysonArctanCubicRemainder_le_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    dysonArctanCubicRemainder r ≤ 8*r^4/(1+r^2)^2 := by
  by_cases hSmall : r ≤ 1
  · let H (q : ℝ) := 8*q^4/(1+q^2)^2-dysonArctanCubicRemainder q
    have hHD (q : ℝ) : HasDerivAt H
        ((32*q^3-(8/3:ℝ)*q^4)/(1+q^2)^3) q := by
      have hDen : 1+q^2 ≠ 0 := ne_of_gt (by positivity)
      have hD := (hasDerivAt_const q (1:ℝ)).add ((hasDerivAt_id q).pow 2)
      have h := ((((hasDerivAt_id q).pow 4).const_mul 8).div (hD.pow 2)
        (pow_ne_zero 2 hDen)).sub (hasDerivAt_dysonArctanCubicRemainder q)
      convert h using 1
      · rfl
      · simp only [id_eq]
        norm_num
        field_simp
        ring
    have hMono : MonotoneOn H (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun q _ => (hHD q).continuousAt.continuousWithinAt)
        (fun q _ => (hHD q).differentiableAt.differentiableWithinAt)
      intro q hq
      rw [(hHD q).deriv]
      have hq0 : 0 ≤ q := (interior_subset hq).1
      have hq1 : q ≤ 1 := (interior_subset hq).2
      apply div_nonneg _ (by positivity)
      have hPow : q^4 ≤ q^3 := by
        calc
          _ = q^3*q := by ring
          _ ≤ q^3*1 := mul_le_mul_of_nonneg_left hq1 (pow_nonneg hq0 _)
          _ = _ := mul_one _
      nlinarith only [hPow,pow_nonneg hq0 3]
    have h := hMono (show (0:ℝ) ∈ Icc 0 1 by norm_num) ⟨hr,hSmall⟩ hr
    have hZero : H 0=0 := by simp [H,dysonArctanCubicRemainder]
    rw [hZero] at h
    exact sub_nonneg.mp h
  · have hOne : 1 ≤ r := (lt_of_not_ge hSmall).le
    have hF : dysonArctanCubicRemainder r ≤ Real.arctan r := by
      unfold dysonArctanCubicRemainder
      have hRat : 0 ≤ r/(1+r^2) := by positivity
      have hCubic : 0 ≤ (2/3:ℝ)*r^3/(1+r^2)^2 := by positivity
      linarith only [hRat,hCubic]
    have hAtan : Real.arctan r ≤ 2 := by
      have hPi := Real.pi_lt_four
      linarith only [Real.arctan_lt_pi_div_two r,hPi]
    have hBudget : 2 ≤ 8*r^4/(1+r^2)^2 := by
      apply (le_div_iff₀ (by positivity : 0 < (1+r^2)^2)).mpr
      have hSq : 1 ≤ r^2 := by nlinarith only [hOne]
      nlinarith only [sq_nonneg (r^2-1),hSq]
    exact hF.trans (hAtan.trans hBudget)

/-- The argument-minus-drift error after its rational cubic term is
bounded by a universal weighted fourth-order remainder. -/
theorem abs_arctan_cubic_drift_remainder_le (r : ℝ) :
    |Real.arctan r-r/(1+r^2)-(2/3:ℝ)*r^3/(1+r^2)^2| ≤
      8*r^4/(1+r^2)^2 := by
  change |dysonArctanCubicRemainder r| ≤ _
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg (dysonArctanCubicRemainder_nonneg hr)]
    exact dysonArctanCubicRemainder_le_of_nonneg hr
  · have hNonneg := dysonArctanCubicRemainder_nonneg (neg_nonneg.mpr hr.le)
    have hUpper := dysonArctanCubicRemainder_le_of_nonneg (neg_nonneg.mpr hr.le)
    have hNeg : dysonArctanCubicRemainder (-r) = -dysonArctanCubicRemainder r := by
      unfold dysonArctanCubicRemainder
      rw [Real.arctan_neg]
      ring
    rw [hNeg] at hNonneg hUpper
    rw [abs_of_nonpos (by linarith only [hNonneg])]
    simpa only [neg_sq,show (-r)^4=r^4 by ring] using hUpper

end
end AggarwalHuang
