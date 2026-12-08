import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Right derivatives of the norm and absolute value at zero

For a positive increment, the slope of the norm of a function vanishing
at the base point is exactly the norm of its vector-valued slope. This
proves the one-sided rule without differentiability of the norm at zero.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

theorem hasDerivWithinAt_norm_right_of_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hf0 : f x=0) :
    HasDerivWithinAt (fun y => ‖f y‖) ‖f'‖ (Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from self_notMem_Ioi)]
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from self_notMem_Ioi)).mp hf
  have hNorm := hSlope.norm
  have hEq : slope (fun y => ‖f y‖) x =ᶠ[𝓝[Ioi x] x] (fun y => ‖slope f x y‖) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field,slope_def_module,hf0,norm_zero,sub_zero,sub_zero,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr hy)),div_eq_mul_inv]
    ring
  exact (tendsto_congr' hEq).mpr hNorm

theorem hasDerivWithinAt_abs_right_of_zero {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hf0 : f x=0) :
    HasDerivWithinAt (fun y => |f y|) |f'| (Ioi x) x := by
  simpa only [Real.norm_eq_abs] using hasDerivWithinAt_norm_right_of_zero hf hf0

theorem hasDerivWithinAt_abs_right {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) :
    HasDerivWithinAt (fun y => |f y|)
      (if f x=0 then |f'| else (SignType.sign (f x):ℝ)*f') (Ioi x) x := by
  by_cases hx : f x=0
  · simpa only [if_pos hx] using hasDerivWithinAt_abs_right_of_zero hf hx
  · simpa only [if_neg hx] using! (hasDerivAt_abs hx).comp_hasDerivWithinAt x hf

end
end AggarwalHuang
