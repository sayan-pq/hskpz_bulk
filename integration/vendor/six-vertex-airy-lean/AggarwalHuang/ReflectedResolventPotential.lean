import AggarwalHuang.WeightedReflectedResolventBound
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The reflected Cauchy tail is dominated by a decreasing height-over-distance potential -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem norm_weighted_reflected_resolvent_le_height_potential {w z V : ℂ}
    (hx : z.re < 0) (hy : 0 ≤ z.im) (hVI : V.im ≤ 0)
    (hCone : ‖V‖ ≤ 2*(-V.re)) (hW : |w.re| ≤ (-z.re)/2) :
    ‖V/(w-z)-conj V/(w-conj z)‖ ≤
      16*((-V.im)/(-z.re)+z.im*(-V.re)/(-z.re)^2) := by
  let u := -z.re
  have hu : 0 < u := neg_pos.mpr hx
  have hD : 0 < u/2 := by positivity
  have hOrd : u/2 ≤ ‖w-z‖ := by
    have hRe : u/2 ≤ (w-z).re := by
      simp only [Complex.sub_re]
      have h := (abs_le.mp hW).1
      dsimp only [u]
      linarith only [h]
    exact hRe.trans (Complex.re_le_norm _)
  have hRef : u/2 ≤ ‖w-conj z‖ := by
    have hRe : u/2 ≤ (w-conj z).re := by
      simp only [Complex.sub_re,Complex.conj_re]
      have h := (abs_le.mp hW).1
      dsimp only [u]
      linarith only [h]
    exact hRe.trans (Complex.re_le_norm _)
  have h := norm_weighted_reflected_resolvent_le (V:=V) hD hy hOrd hRef
  rw [abs_of_nonpos hVI] at h
  have hEq : 2*(-V.im)/(u/2)+2*z.im*‖V‖/(u/2)^2=
      4*((-V.im)/u)+8*z.im*‖V‖/u^2 := by field_simp;ring
  rw [hEq] at h
  have hSecond : 8*z.im*‖V‖/u^2 ≤ 16*(z.im*(-V.re)/u^2) := by
    have hM := mul_le_mul_of_nonneg_left hCone (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hy)
    exact (div_le_div_of_nonneg_right hM (sq_nonneg u)).trans_eq (by ring)
  have hFirst0 : 0 ≤ (-V.im)/u := div_nonneg (neg_nonneg.mpr hVI) hu.le
  have hBound := h.trans (add_le_add_left hSecond (4*((-V.im)/u)))
  change ‖V/(w-z)-conj V/(w-conj z)‖ ≤ 16*((-V.im)/u+z.im*(-V.re)/u^2)
  linarith only [hBound,hFirst0]

theorem hasDerivAt_height_over_negative_re {W : ℝ → ℂ} {q : ℝ} {V : ℂ}
    (hW : HasDerivAt W V q) (hx : (W q).re < 0) :
    HasDerivAt (fun r => (W r).im/(-(W r).re))
      (-((-V.im)/(-(W q).re)+(W q).im*(-V.re)/(-(W q).re)^2)) q := by
  have hIm : HasDerivAt (fun r => (W r).im) V.im q :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt q hW
  have hRe : HasDerivAt (fun r => (W r).re) V.re q :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hW
  have h := hIm.div hRe.neg (neg_ne_zero.mpr hx.ne)
  convert h using 1
  simp only [Pi.neg_apply]
  field_simp [hx.ne]
  ring

end
end AggarwalHuang
