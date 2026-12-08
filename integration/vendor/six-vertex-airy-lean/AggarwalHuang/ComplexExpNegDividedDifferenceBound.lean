import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exponential phase differences cancel their apparent pole globally -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1000000

theorem norm_exp_neg_sub_le_real_lower_bound {z w : ℂ} {r : ℝ}
    (hz : r ≤ z.re) (hw : r ≤ w.re) :
    ‖Complex.exp (-z)-Complex.exp (-w)‖ ≤ Real.exp (-r)*‖z-w‖ := by
  let f := fun u : ℂ => Complex.exp (-u)
  have hDer (u : ℂ) : HasDerivAt f (-Complex.exp (-u)) u := by
    simpa only [f,Function.comp_def,mul_neg_one] using
      (Complex.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  have hBound (u : ℂ) (hu : r ≤ u.re) : ‖deriv f u‖ ≤ Real.exp (-r) := by
    rw [(hDer u).deriv,norm_neg,Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg hu)
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u (_ : u ∈ {v : ℂ | r ≤ v.re}) => (hDer u).differentiableAt) hBound
    ((convex_Ici r).linear_preimage Complex.reCLM.toLinearMap) hw hz

theorem norm_dslope_exp_neg_le_real_lower_bound {z w : ℂ} {r : ℝ}
    (hz : r ≤ z.re) (hw : r ≤ w.re) :
    ‖dslope (fun u : ℂ => Complex.exp (-u)) z w‖ ≤ Real.exp (-r) := by
  by_cases hEq : w=z
  · subst w
    rw [dslope_same]
    have hDer : HasDerivAt (fun u : ℂ => Complex.exp (-u)) (-Complex.exp (-z)) z := by
      simpa only [Function.comp_def,mul_neg_one] using
        (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    rw [hDer.deriv,norm_neg,Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg hz)
  · rw [dslope_of_ne _ hEq,slope_def_field,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hEq))).mpr
      (norm_exp_neg_sub_le_real_lower_bound hw hz)

theorem norm_dslope_exp_neg_comp_le_phase_dslope (Φ : ℂ → ℂ) {z w : ℂ}
    (hΦ : DifferentiableAt ℂ Φ z) :
    ‖dslope (fun u : ℂ => Complex.exp (-(Φ u))) z w‖ ≤
      Real.exp (-min (Φ z).re (Φ w).re)*‖dslope Φ z w‖ := by
  by_cases hEq : w=z
  · subst w
    rw [dslope_same,dslope_same]
    have hNeg : HasDerivAt (fun u : ℂ => -(Φ u)) (-(deriv Φ z)) z := by
      simpa only [Pi.neg_apply] using! hΦ.hasDerivAt.neg
    have hDer : HasDerivAt (fun u : ℂ => Complex.exp (-(Φ u)))
        (Complex.exp (-(Φ z))*(-deriv Φ z)) z := by
      simpa only [Function.comp_def] using (Complex.hasDerivAt_exp (-(Φ z))).comp z hNeg
    rw [hDer.deriv,norm_mul,norm_neg,Complex.norm_exp,Complex.neg_re,min_self]
  · rw [dslope_of_ne _ hEq,dslope_of_ne _ hEq,slope_def_field,slope_def_field,norm_div,norm_div]
    have h := norm_exp_neg_sub_le_real_lower_bound
      (min_le_right (Φ z).re (Φ w).re) (min_le_left (Φ z).re (Φ w).re)
    exact (div_le_div_of_nonneg_right h (norm_nonneg (w-z))).trans_eq (by ring)

end
end AggarwalHuang
