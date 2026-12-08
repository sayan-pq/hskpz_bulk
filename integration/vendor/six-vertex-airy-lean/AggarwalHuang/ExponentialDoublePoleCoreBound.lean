import AggarwalHuang.CurveExponentialDoublePole

/-!
# Logarithmic bounds for the finite exponential residue corners

Scaling separates the observation shift from the genuine spatial
distance. The entire remainder contributes only a fixed constant.
-/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

theorem norm_scaledExponentialDoublePolePrimitive_le_log_norm
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) (hSmall : δ*‖z‖ ≤ 1) :
    ‖scaledExponentialDoublePolePrimitive δ z‖ ≤
      Real.exp 1+2*(Real.pi+2)+2*|Real.log δ|+2*|Real.log ‖z‖| := by
  have hNorm : ‖(δ:ℂ)*z‖ = δ*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have h := norm_exponentialDoublePolePrimitive_le_log_norm (hNorm.symm ▸ hSmall)
  change ‖exponentialDoublePolePrimitive ((δ:ℂ)*z)‖ ≤ _
  rw [hNorm,Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hz)] at h
  have hLog := abs_add_le (Real.log δ) (Real.log ‖z‖)
  linarith

theorem norm_curveExponentialPrimitiveReflectionDifference_le_log_norm
    {δ : ℝ} (hδ : 0 < δ) {w z : ℂ} (hNo : w ≠ z) (hNoStar : w ≠ conj z)
    (hSmall : δ*‖w-z‖ ≤ 1) (hSmallStar : δ*‖w-conj z‖ ≤ 1) :
    ‖curveExponentialPrimitiveReflectionDifference δ w z‖ ≤
      2*(Real.exp 1+2*(Real.pi+2))+4*|Real.log δ|+
        2*|Real.log ‖w-z‖|+2*|Real.log ‖w-conj z‖| := by
  have h := norm_sub_le (scaledExponentialDoublePolePrimitive δ (w-z))
    (scaledExponentialDoublePolePrimitive δ (w-conj z))
  have hA := norm_scaledExponentialDoublePolePrimitive_le_log_norm hδ
    (sub_ne_zero.mpr hNo) hSmall
  have hB := norm_scaledExponentialDoublePolePrimitive_le_log_norm hδ
    (sub_ne_zero.mpr hNoStar) hSmallStar
  change ‖scaledExponentialDoublePolePrimitive δ (w-z)-
    scaledExponentialDoublePolePrimitive δ (w-conj z)‖ ≤ _
  linarith

theorem norm_curveExponentialPrimitiveReflectionDifference_le_of_log_bounds
    {δ Lδ L Lstar : ℝ} (hδ : 0 < δ) {w z : ℂ} (hNo : w ≠ z) (hNoStar : w ≠ conj z)
    (hSmall : δ*‖w-z‖ ≤ 1) (hSmallStar : δ*‖w-conj z‖ ≤ 1)
    (hδLog : |Real.log δ| ≤ Lδ) (hLog : |Real.log ‖w-z‖| ≤ L)
    (hLogStar : |Real.log ‖w-conj z‖| ≤ Lstar) :
    ‖curveExponentialPrimitiveReflectionDifference δ w z‖ ≤
      2*(Real.exp 1+2*(Real.pi+2))+4*Lδ+2*L+2*Lstar := by
  have h := norm_curveExponentialPrimitiveReflectionDifference_le_log_norm hδ hNo hNoStar hSmall hSmallStar
  linarith

end
end AggarwalHuang
