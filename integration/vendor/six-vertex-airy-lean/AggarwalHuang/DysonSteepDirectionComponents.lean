import AggarwalHuang.DysonGeneralSaddleDirections

/-!
# Positive graph components of the two steep directions
-/

namespace AggarwalHuang

open Complex
open scoped ComplexConjugate

noncomputable section

theorem exists_unit_positive_steep_directions (H : ℂ) (hH : 0 < H.re) :
    ∃ b c : ℂ, ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ H*b^2 = -(‖H‖:ℂ) ∧
      H*c^2 = (‖H‖:ℂ) ∧ b = I*c ∧ (1/2:ℝ) ≤ b.im ∧ (1/2:ℝ) ≤ c.re := by
  obtain ⟨b,c,hb,hc,hDes,hAsc,hOrth⟩ := exists_unit_opposite_phase_directions H
  have hNormSq : c.re^2+c.im^2 = 1 := by
    have h := Complex.sq_norm c
    rw [hc,one_pow,Complex.normSq_apply] at h
    linarith only [h]
  have hOne : c*conj c = 1 := by
    rw [Complex.mul_conj]
    congr 1
    simpa only [Complex.normSq_apply,pow_two] using hNormSq
  have hHc : H = (‖H‖:ℂ)*(conj c)^2 := by
    calc
      H = (H*c^2)*(conj c)^2 := by
        rw [mul_assoc,← mul_pow,hOne,one_pow,mul_one]
      _ = _ := by rw [hAsc]
  have hHre : H.re = ‖H‖*(c.re^2-c.im^2) := by
    conv_lhs => rw [hHc]
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,zero_mul,sub_zero]
    ring
  have hHp : 0 < ‖H‖ := hH.trans_le (Complex.re_le_norm H)
  have hDiff : 0 < c.re^2-c.im^2 := (mul_pos_iff_of_pos_left hHp).mp (hHre ▸ hH)
  have hAbs : (1/2:ℝ) ≤ |c.re| := by
    have hSq : (1/2:ℝ) < c.re^2 := by nlinarith only [hNormSq,hDiff]
    by_contra! hBad
    have hAbsNonneg := abs_nonneg c.re
    have hAbsSq := sq_abs c.re
    nlinarith only [hSq,hBad,hAbsNonneg,hAbsSq]
  let d := if 0 ≤ c.re then c else -c
  have hd : ‖d‖ = 1 := by dsimp only [d]; split_ifs <;> simpa only [norm_neg] using hc
  have hdRe : (1/2:ℝ) ≤ d.re := by
    dsimp only [d]
    split_ifs with h
    · simpa only [abs_of_nonneg h] using hAbs
    · simpa only [abs_of_neg (lt_of_not_ge h),Complex.neg_re] using hAbs
  have hAscD : H*d^2 = (‖H‖:ℂ) := by
    dsimp only [d]
    split_ifs <;> simpa only [neg_sq] using hAsc
  refine ⟨I*d,d,?_,hd,?_,hAscD,rfl,?_,hdRe⟩
  · rw [norm_mul,Complex.norm_I,hd,mul_one]
  · rw [mul_pow,Complex.I_sq,neg_one_mul,mul_neg,hAscD]
  · simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] using hdRe

end
end AggarwalHuang
