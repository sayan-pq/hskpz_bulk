import AggarwalHuang.CurvePrimitiveReflectionLimit
import AggarwalHuang.ExponentialDoublePoleConjugation
import AggarwalHuang.ExponentialDoublePoleRightStrip

/-!
# The actual exponential reflected residue corners vanish at real ends

The derivative strip bounds and conjugation symmetry are proved for
the explicit primitive. Only the genuine curve limits enter here.
-/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

theorem exists_scaledExponentialDoublePolePrimitive_right_strip_bound
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      (∀ z ∈ rightRealStrip R B,
        HasDerivAt (scaledExponentialDoublePolePrimitive δ)
          (scaledExponentialDoublePolePrimitiveDeriv δ z) z) ∧
      (∀ z ∈ rightRealStrip R B, ‖scaledExponentialDoublePolePrimitiveDeriv δ z‖ ≤ M) ∧
      (∀ z ∈ rightRealStrip R B, scaledExponentialDoublePolePrimitive δ (conj z) =
        conj (scaledExponentialDoublePolePrimitive δ z)) := by
  obtain ⟨R,M,hR,hM,hBound⟩ := exists_exponentialDoublePolePrimitiveDeriv_right_strip_bound
    (mul_nonneg hδ.le hB)
  have hRPos : 0 < R/δ := div_pos (zero_lt_one.trans_le hR) hδ
  refine ⟨R/δ,δ*M,hRPos,mul_nonneg hδ.le hM,?_,?_,?_⟩
  · intro z hz
    exact hasDerivAt_scaledExponentialDoublePolePrimitive hδ
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hRPos.trans_le hz.1)))
  · intro z hz
    have hRe : R ≤ ((δ:ℂ)*z).re := by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have h := (div_le_iff₀ hδ).mp hz.1
      nlinarith only [h]
    have hIm : |((δ:ℂ)*z).im| ≤ δ*B := by
      simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
        abs_mul,abs_of_pos hδ] using mul_le_mul_of_nonneg_left hz.2 hδ.le
    have h := mul_le_mul_of_nonneg_left (hBound ((δ:ℂ)*z) hRe hIm) hδ.le
    simpa only [scaledExponentialDoublePolePrimitiveDeriv,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hδ] using h
  · intro z hz
    exact scaledExponentialDoublePolePrimitive_conj hδ
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hRPos.trans_le hz.1)))

theorem tendsto_re_curveExponentialPrimitiveReflectionDifference_zero_of_outer_height
    {α : Type*} {F : Filter α} (W Z : α → ℂ) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hWHeight : Tendsto (fun q => (W q).im) F (𝓝 0))
    (hIm : ∀ᶠ q in F, |(W q).im|+|(Z q).im| ≤ B)
    (hRe : Tendsto (fun q => (W q).re-(Z q).re) F atTop) :
    Tendsto (fun q => (curveExponentialPrimitiveReflectionDifference δ (W q) (Z q)).re)
      F (𝓝 0) := by
  obtain ⟨R,M,_,_,hD,hBound,hConj⟩ :=
    exists_scaledExponentialDoublePolePrimitive_right_strip_bound hδ hB
  exact tendsto_re_primitive_reflection_difference_zero_of_strip_derivative_bound W Z
    hD hBound hConj hWHeight hIm (hRe.eventually_ge_atTop R)

theorem tendsto_curveExponentialPrimitiveReflectionDifference_zero_of_inner_height
    {α : Type*} {F : Filter α} (W Z : α → ℂ) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hZHeight : Tendsto (fun q => (Z q).im) F (𝓝 0))
    (hIm : ∀ᶠ q in F, |(W q).im|+|(Z q).im| ≤ B)
    (hRe : Tendsto (fun q => (W q).re-(Z q).re) F atTop) :
    Tendsto (fun q => curveExponentialPrimitiveReflectionDifference δ (W q) (Z q)) F (𝓝 0) := by
  obtain ⟨R,M,_,_,hD,hBound,_⟩ :=
    exists_scaledExponentialDoublePolePrimitive_right_strip_bound hδ hB
  apply squeeze_zero_norm' (a := fun q => 2*M*|(Z q).im|)
  · filter_upwards [hRe.eventually_ge_atTop R,hIm] with q hq hSmall
    exact norm_primitive_reflection_difference_le hD hBound hq hSmall
  · simpa only [abs_zero,mul_zero] using hZHeight.abs.const_mul (2*M)

end
end AggarwalHuang
