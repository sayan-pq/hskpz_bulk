import AggarwalHuang.DysonNativeArcConcatenation
import AggarwalHuang.DysonTiltedEnclosingContour
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Closing a native upper arc by its conjugate
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

def dysonNativeEnclosingContourOfUpper {a b : ℝ} (U : DysonContourArc a b)
    (hStart : U.path a=(a:ℂ)) (hEnd : U.path b=(b:ℂ))
    (hUpper : ∀ q ∈ Ioo a b,0 < (U.path q).im)
    (hRight : ∀ q ∈ Icc a b,(U.path q).re ≤ b) : DysonEnclosingContour a b where
  lower := U.conjugate
  upper := U
  lower_start := by change conj (U.path a)=(a:ℂ);rw [hStart,Complex.conj_ofReal]
  upper_start := hStart
  lower_end := by change conj (U.path b)=(b:ℂ);rw [hEnd,Complex.conj_ofReal]
  upper_end := hEnd
  lower_im_neg := fun q hq => by
    change (conj (U.path q)).im < 0
    rw [Complex.conj_im]
    exact neg_neg_of_pos (hUpper q hq)
  upper_im_pos := hUpper
  lower_re_le := fun q hq => by
    change (conj (U.path q)).re ≤ b
    simpa only [Complex.conj_re] using hRight q hq
  upper_re_le := hRight

theorem intervalIntegral_conj_native {a b : ℝ} (f : ℝ → ℂ) :
    (∫ q in a..b,conj (f q))=conj (∫ q in a..b,f q) := by
  unfold intervalIntegral
  rw [integral_conj,integral_conj,map_sub]

theorem DysonContourArc.integral_conjugate_eq {a b : ℝ} (U : DysonContourArc a b)
    (f : ℂ → ℂ) :
    U.conjugate.integral f=conj (U.integral (fun z => conj (f (conj z)))) := by
  unfold DysonContourArc.integral DysonContourArc.conjugate
  rw [←intervalIntegral_conj_native]
  apply intervalIntegral.integral_congr
  intro q _
  simp only [map_mul,Complex.conj_conj]

theorem dysonNativeEnclosingContourOfUpper_integral {a b : ℝ} (U : DysonContourArc a b)
    (hStart : U.path a=(a:ℂ)) (hEnd : U.path b=(b:ℂ))
    (hUpper : ∀ q ∈ Ioo a b,0 < (U.path q).im)
    (hRight : ∀ q ∈ Icc a b,(U.path q).re ≤ b) (f : ℂ → ℂ) :
    (dysonNativeEnclosingContourOfUpper U hStart hEnd hUpper hRight).integral f=
      conj (U.integral (fun z => conj (f (conj z))))-U.integral f := by
  change U.conjugate.integral f-U.integral f=_
  rw [U.integral_conjugate_eq]

end

end AggarwalHuang
