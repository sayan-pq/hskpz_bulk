import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic

/-!
# Complex projection bounds from a positive real derivative

Restriction to each straight segment turns a lower bound on the real
part of a complex derivative into real strong monotonicity.  The
resulting projection inequality implies a co-Lipschitz estimate and,
for a positive lower bound, injectivity on the convex set.
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

theorem complex_projection_lower_of_re_derivative_ge
    {U : Set ℂ} {F D : ℂ → ℂ} {c : ℝ}
    (hU : Convex ℝ U) (hF : ∀ ζ ∈ U, HasDerivAt F (D ζ) ζ)
    (hRe : ∀ ζ ∈ U, c ≤ (D ζ).re)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    c*‖w-z‖^2 ≤ ((F w-F z)*conj (w-z)).re := by
  let γ : ℝ → ℂ := fun r => z+(r:ℂ)*(w-z)
  let f : ℝ → ℝ := fun r => ((F (γ r)-F z)*conj (w-z)).re
  have hMem (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : γ r ∈ U := by
    simpa only [γ,real_smul] using hU.add_smul_sub_mem hz hw hr
  have hGamma (r : ℝ) : HasDerivAt γ (w-z) r := by
    simpa only [γ,id_eq,Complex.ofReal_one,one_mul] using!
      (((hasDerivAt_id r).ofReal_comp).mul_const (w-z)).const_add z
  have hDerivative (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (‖w-z‖^2*(D (γ r)).re) r := by
    have hComp := (hF (γ r) (hMem r hr)).scomp r (hGamma r)
    have hMul := (hComp.sub_const (F z)).mul_const (conj (w-z))
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hMul
    convert h using 1
    · rfl
    change ‖w-z‖^2*(D (γ r)).re = (((w-z)*D (γ r))*conj (w-z)).re
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have hContinuous : ContinuousOn f (Icc (0:ℝ) 1) :=
    fun r hr => (hDerivative r hr).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ f (interior (Icc (0:ℝ) 1)) :=
    fun r hr => (hDerivative r (interior_subset hr)).differentiableAt.differentiableWithinAt
  have hLower (r : ℝ) (hr : r ∈ interior (Icc (0:ℝ) 1)) :
      c*‖w-z‖^2 ≤ deriv f r := by
    rw [(hDerivative r (interior_subset hr)).deriv]
    simpa only [mul_comm c] using mul_le_mul_of_nonneg_left
      (hRe (γ r) (hMem r (interior_subset hr))) (sq_nonneg ‖w-z‖)
  have h := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv hContinuous hDiff hLower
    0 (by norm_num) 1 (by norm_num) (by norm_num)
  simpa only [f,γ,Complex.ofReal_zero,zero_mul,add_zero,sub_self,zero_mul,Complex.zero_re,
    Complex.ofReal_one,one_mul,show z+(w-z)=w by ring,sub_zero,mul_one] using h

theorem norm_sub_mul_le_of_re_derivative_ge
    {U : Set ℂ} {F D : ℂ → ℂ} {c : ℝ}
    (hU : Convex ℝ U) (hF : ∀ ζ ∈ U, HasDerivAt F (D ζ) ζ)
    (hRe : ∀ ζ ∈ U, c ≤ (D ζ).re)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    c*‖w-z‖ ≤ ‖F w-F z‖ := by
  by_cases hZero : w-z=0
  · rw [hZero,norm_zero,mul_zero]
    exact norm_nonneg _
  have hPos : 0 < ‖w-z‖ := norm_pos_iff.mpr hZero
  have hProjection := complex_projection_lower_of_re_derivative_ge hU hF hRe hz hw
  have hNorm := Complex.re_le_norm ((F w-F z)*conj (w-z))
  rw [norm_mul,Complex.norm_conj] at hNorm
  apply (mul_le_mul_iff_right₀ hPos).mp
  convert hProjection.trans hNorm using 1 <;> ring

theorem injectiveOn_of_re_derivative_pos
    {U : Set ℂ} {F D : ℂ → ℂ} {c : ℝ}
    (hU : Convex ℝ U) (hF : ∀ ζ ∈ U, HasDerivAt F (D ζ) ζ)
    (hRe : ∀ ζ ∈ U, c ≤ (D ζ).re) (hc : 0 < c) :
    InjOn F U := by
  intro z hz w hw hEq
  have hNorm := norm_sub_mul_le_of_re_derivative_ge hU hF hRe hz hw
  rw [hEq,sub_self,norm_zero] at hNorm
  have hZero : ‖w-z‖=0 := by nlinarith only [hNorm,norm_nonneg (w-z),hc]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hZero)).symm

end
end AggarwalHuang
