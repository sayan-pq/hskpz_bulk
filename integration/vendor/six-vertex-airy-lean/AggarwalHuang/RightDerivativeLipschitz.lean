import AggarwalHuang.RightDerivativeAbs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # One-sided derivative bounds under a Lipschitz map -/

namespace AggarwalHuang

open Set Filter
open scoped Topology NNReal

noncomputable section

theorem norm_right_derivative_comp_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} {K : ℝ≥0} (hLip : LipschitzWith K φ)
    {γ : ℝ → E} {d : E} {e : F} {q : ℝ}
    (hγ : HasDerivWithinAt γ d (Ioi q) q)
    (hφ : HasDerivWithinAt (φ ∘ γ) e (Ioi q) q) : ‖e‖ ≤ (K:ℝ)*‖d‖ := by
  have hLeft := ((hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp hφ).norm
  have hRight := (((hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp hγ).norm).const_mul (K:ℝ)
  apply le_of_tendsto_of_tendsto hLeft hRight
  apply Eventually.of_forall
  intro r
  have h := mul_le_mul_of_nonneg_left (hLip.norm_sub_le (γ r) (γ q)) (norm_nonneg ((r-q)⁻¹))
  simpa only [slope_def_module,norm_smul,Function.comp_apply,mul_assoc,mul_left_comm,mul_comm] using h

theorem exists_hasDerivWithinAt_norm_right
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {d : E} {q : ℝ} (hγ : HasDerivWithinAt γ d (Ioi q) q) :
    ∃ e : ℝ,HasDerivWithinAt (fun r => ‖γ r‖) e (Ioi q) q ∧ |e| ≤ ‖d‖ := by
  have hExists : ∃ e : ℝ,HasDerivWithinAt (fun r => ‖γ r‖) e (Ioi q) q := by
    by_cases hZero : γ q=0
    · exact ⟨‖d‖,hasDerivWithinAt_norm_right_of_zero hγ hZero⟩
    · have hSq := hγ.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hZero))
      have hEq : (fun r => Real.sqrt (‖γ r‖^2))=(fun r => ‖γ r‖) :=
        funext fun _ => Real.sqrt_sq (norm_nonneg _)
      rw [hEq] at hSq
      exact ⟨_,hSq⟩
  obtain ⟨e,he⟩ := hExists
  refine ⟨e,he,?_⟩
  simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul] using
    norm_right_derivative_comp_le (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ)) hγ he

end
end AggarwalHuang
