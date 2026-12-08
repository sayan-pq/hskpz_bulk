import AggarwalHuang.WeightedPrimitiveReflectionLimit
import AggarwalHuang.ExponentialDoublePoleConjugation
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Local size and remote reflected cancellation for the first double-pole primitive -/

namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem norm_exponentialDoublePolePrimitiveDeriv_le_local {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖exponentialDoublePolePrimitiveDeriv z‖ ≤ |Real.log ‖z‖|+Real.pi+2+3/‖z‖ := by
  have hLog : ‖Complex.log z‖ ≤ |Real.log ‖z‖|+Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re,Complex.log_im]
    exact add_le_add_right (Complex.abs_arg_le_pi z) _
  have hRem : ‖exponentialLogRemainder z‖ ≤ 2 :=
    (norm_exponentialLogRemainder_le_two_mul hz).trans (by linarith only [hz])
  have hE : ‖exponentialLogPrimitive z‖ ≤ |Real.log ‖z‖|+Real.pi+2 :=
    (norm_add_le _ _).trans (add_le_add hLog hRem)
  have hExp : ‖Complex.exp (-z)‖ ≤ 3 :=
    ((Complex.norm_exp_le_exp_norm (-z)).trans (Real.exp_le_exp.mpr (by simpa only [norm_neg] using hz))).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  calc
    _ ≤ ‖exponentialLogPrimitive z‖+‖Complex.exp (-z)‖/‖z‖ := by
      simpa only [exponentialDoublePolePrimitiveDeriv,norm_neg,norm_div] using
        norm_sub_le (-exponentialLogPrimitive z) (Complex.exp (-z)/z)
    _ ≤ _ := add_le_add hE (div_le_div_of_nonneg_right hExp (norm_nonneg z))

theorem norm_scaledExponentialDoublePolePrimitiveDeriv_le_local {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ≠ 0) (hLocal : ‖(δ:ℂ)*z‖ ≤ 1) :
    ‖scaledExponentialDoublePolePrimitiveDeriv δ z‖ ≤
      δ*(|Real.log ‖(δ:ℂ)*z‖|+Real.pi+2)+3/‖z‖ := by
  have h := mul_le_mul_of_nonneg_left (norm_exponentialDoublePolePrimitiveDeriv_le_local hLocal) hδ.le
  rw [scaledExponentialDoublePolePrimitiveDeriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  refine h.trans_eq ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  field_simp [hδ.ne',norm_ne_zero_iff.mpr hz]

theorem scaledExponentialDoublePolePrimitiveDeriv_conj {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    scaledExponentialDoublePolePrimitiveDeriv δ (conj z)=
      conj (scaledExponentialDoublePolePrimitiveDeriv δ z) := by
  let u := (δ:ℂ)*z
  have hMul : (δ:ℂ)*conj z=conj u := by simp only [u,map_mul,Complex.conj_ofReal]
  have hE := exponentialLogPrimitive_conj (pos_real_mul_mem_slitPlane hδ hz)
  have hExp : Complex.exp (-conj u)=conj (Complex.exp (-u)) := by
    simpa only [map_neg] using Complex.exp_conj (-u)
  change (δ:ℂ)*(-exponentialLogPrimitive ((δ:ℂ)*conj z)-
    Complex.exp (-((δ:ℂ)*conj z))/((δ:ℂ)*conj z))=
      conj ((δ:ℂ)*(-exponentialLogPrimitive u-Complex.exp (-u)/u))
  rw [hMul,hE,hExp]
  simp only [u,map_mul,map_sub,map_neg,map_div₀,Complex.conj_ofReal]

theorem norm_exponentialDoublePole_kernel_le_one_on_right {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : 1 ≤ z.re) : ‖Complex.exp (-(δ:ℂ)*z)/z^2‖ ≤ 1 := by
  have hN : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hRe : (-(δ:ℂ)*z).re= -δ*z.re := by simp [Complex.mul_re]
  have hExp : Real.exp (-δ*z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hδ,hz])
  rw [norm_div,norm_pow,Complex.norm_exp,hRe]
  apply (div_le_one (sq_pos_of_pos (by linarith only [hN] : 0 < ‖z‖))).mpr
  exact hExp.trans (by nlinarith only [hN])

theorem tendsto_re_scaledExponentialFirstPrimitive_weighted_reflection_zero
    {α : Type*} {F : Filter α} (W Z : α → ℂ) {δ B : ℝ} (hδ : 0 < δ) (a : ℂ)
    (hHeight : Tendsto (fun q => (W q).im) F (𝓝 0))
    (hIm : ∀ᶠ q in F,|(W q).im|+|(Z q).im| ≤ B)
    (hRe : ∀ᶠ q in F,1 ≤ (W q).re-(Z q).re) :
    Tendsto (fun q =>
      (a*scaledExponentialDoublePolePrimitiveDeriv δ (W q-Z q)-
        conj a*scaledExponentialDoublePolePrimitiveDeriv δ (W q-conj (Z q))).re) F (𝓝 0) := by
  apply tendsto_re_weighted_primitive_reflection_zero W Z
    (f':=fun z => Complex.exp (-(δ:ℂ)*z)/z^2) (R:=1) (M:=1)
    (fun z hz => hasDerivAt_scaledExponentialDoublePolePrimitiveDeriv hδ
      (Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by norm_num) hz.1))))
    (fun z hz => norm_exponentialDoublePole_kernel_le_one_on_right hδ hz.1)
    (fun z hz => scaledExponentialDoublePolePrimitiveDeriv_conj hδ
      (Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by norm_num) hz.1)))) a hHeight hIm hRe

end
end AggarwalHuang
