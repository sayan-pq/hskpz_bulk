import SixVertexJams.ReferenceThetaAddition

/-!
# The dual product for the antiferroelectric theta function

The hyperbolic product has the same lattice of zeros and the same
quasiperiods as the normalized trigonometric product. Their common
derivative at zero fixes the normalization.
-/

namespace SixVertexJams.Spectral.Reference

open Complex Filter Set
open scoped Topology

noncomputable section

def dualNome (P : Parameters) : ℝ := Real.exp (-(2 * gamma P))

theorem dualNome_pos (P : Parameters) : 0 < dualNome P := Real.exp_pos _

theorem dualNome_lt_one (P : Parameters) : dualNome P < 1 := by
  apply Real.exp_lt_one_iff.mpr
  linarith [gamma_pos P]

theorem norm_dualNome_sq_lt_one (P : Parameters) : ‖((dualNome P : ℂ) ^ 2)‖ < 1 := by
  rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos (dualNome_pos P)]
  exact pow_lt_one₀ (dualNome_pos P).le (dualNome_lt_one P) (by norm_num)

private def jacobiOddProduct (q h : ℂ) : ℂ :=
  (h - h⁻¹) * qProduct (q ^ 2) (h ^ 2) * qProduct (q ^ 2) ((h⁻¹) ^ 2)

private theorem jacobiOddProduct_neg (q h : ℂ) :
    jacobiOddProduct q (-h) = -jacobiOddProduct q h := by
  simp only [jacobiOddProduct, inv_neg, neg_sq, neg_sub_neg]
  ring

private theorem jacobiOddProduct_mul_nome {q h : ℂ} (hq : q ≠ 0) (hh : h ≠ 0)
    (hQ : ‖q ^ 2‖ < 1) :
    jacobiOddProduct q (q * h) = (-(h⁻¹) ^ 2 / q) * jacobiOddProduct q h := by
  let v := h ^ 2
  let w := (h⁻¹) ^ 2
  have hvw : w * v = 1 := by dsimp [w, v]; rw [← mul_pow, inv_mul_cancel₀ hh, one_pow]
  have hv : (q * h) ^ 2 = v * q ^ 2 := by dsimp [v]; ring
  have hw : ((q * h)⁻¹) ^ 2 = w / q ^ 2 := by
    try dsimp [w]
    simp only [mul_inv_rev, mul_pow, inv_pow, div_eq_mul_inv]
  have hp := qProduct_shift hQ v
  have hm := qProduct_shift hQ (w / q ^ 2)
  rw [show q ^ 2 * (w / q ^ 2) = w by field_simp [hq]] at hm
  rw [show q ^ 2 * v = v * q ^ 2 by ring] at hp
  have hF : 1 - w = -w * (1 - v) := by linear_combination -hvw
  have hhF : h - h⁻¹ = (v - 1) / h := by dsimp [v]; field_simp
  have hqhF : q * h - (q * h)⁻¹ = (v * q ^ 2 - 1) / (q * h) := by
    rw [← hv]
    field_simp [hq, hh]
  rw [jacobiOddProduct, jacobiOddProduct, hv, hw, hhF, hqhF, hp, hm, hF]
  change _ = (-w / q) * _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The imaginary-transform product, including the Gaussian factor. -/
def dualReferenceH (P : Parameters) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ 2) / (2 * (gamma P : ℂ))) *
    (jacobiOddProduct (dualNome P : ℂ) (Complex.exp z) /
      (2 * qProduct ((dualNome P : ℂ) ^ 2) 1 ^ 2))

theorem dualReferenceH_eq_sinh_product (P : Parameters) (z : ℂ) :
    dualReferenceH P z = Complex.exp (-(z ^ 2) / (2 * (gamma P : ℂ))) * Complex.sinh z *
      (qProduct ((dualNome P : ℂ) ^ 2) (Complex.exp (2 * z)) *
        qProduct ((dualNome P : ℂ) ^ 2) (Complex.exp (-(2 * z))) /
          qProduct ((dualNome P : ℂ) ^ 2) 1 ^ 2) := by
  have h1 : Complex.exp z ^ 2 = Complex.exp (2 * z) := by
    rw [pow_two, ← Complex.exp_add, two_mul]
  have h2 : ((Complex.exp z)⁻¹) ^ 2 = Complex.exp (-(2 * z)) := by
    rw [← Complex.exp_neg, pow_two, ← Complex.exp_add]
    congr 1
    ring
  rw [dualReferenceH, jacobiOddProduct, h1, h2, ← Complex.exp_neg, Complex.sinh]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem differentiable_dualReferenceH (P : Parameters) : Differentiable ℂ (dualReferenceH P) := by
  rw [show dualReferenceH P = fun z => Complex.exp (-(z ^ 2) / (2 * (gamma P : ℂ))) * Complex.sinh z *
      (qProduct ((dualNome P : ℂ) ^ 2) (Complex.exp (2 * z)) *
        qProduct ((dualNome P : ℂ) ^ 2) (Complex.exp (-(2 * z))) /
          qProduct ((dualNome P : ℂ) ^ 2) 1 ^ 2) from funext (dualReferenceH_eq_sinh_product P)]
  have hQ := differentiable_qProduct (norm_dualNome_sq_lt_one P)
  fun_prop

theorem dualReferenceH_zero (P : Parameters) : dualReferenceH P 0 = 0 := by
  simp [dualReferenceH_eq_sinh_product]

theorem dualReferenceH_hasDerivAt_zero (P : Parameters) : HasDerivAt (dualReferenceH P) 1 0 := by
  let R := fun z => qProduct ((dualNome P : ℂ) ^ 2) (Complex.exp (2 * z)) *
    qProduct ((dualNome P : ℂ) ^ 2) (Complex.exp (-(2 * z))) / qProduct ((dualNome P : ℂ) ^ 2) 1 ^ 2
  have hR : Differentiable ℂ R := by
    have hQ := differentiable_qProduct (norm_dualNome_sq_lt_one P)
    try dsimp [R]
    fun_prop
  have hR0 : R 0 = 1 := by
    simp only [R, mul_zero, neg_zero, Complex.exp_zero, ← pow_two]
    exact div_self (pow_ne_zero _ (qProduct_one_ne_zero_of_norm_lt_one (norm_dualNome_sq_lt_one P)))
  let E := fun z : ℂ => Complex.exp (-(z ^ 2) / (2 * (gamma P : ℂ)))
  have hE : Differentiable ℂ E := by dsimp [E]; fun_prop
  have hE0 : E 0 = 1 := by simp [E]
  rw [show dualReferenceH P = fun z => E z * Complex.sinh z * R z from
    funext (dualReferenceH_eq_sinh_product P)]
  change HasDerivAt ((E * Complex.sinh) * R) _ _
  have h := (((hE 0).hasDerivAt).mul (Complex.hasDerivAt_sinh 0)).mul ((hR 0).hasDerivAt)
  simpa only [hR0, hE0, Complex.sinh_zero, Complex.cosh_zero, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, Pi.mul_apply] using! h

private theorem dualReferenceH_antiperiod_neg (P : Parameters) (z : ℂ) :
    dualReferenceH P (z - 2 * (gamma P : ℂ)) = -dualReferenceH P z := by
  let q : ℂ := dualNome P
  let c : ℂ := 2 * (gamma P : ℂ)
  let E := fun z : ℂ => Complex.exp (-(z ^ 2) / c)
  have hc : c ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (gamma_pos P).ne')
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (dualNome_pos P).ne'
  have hh : Complex.exp z ≠ 0 := Complex.exp_ne_zero _
  have hProd : qProduct (q ^ 2) 1 ≠ 0 :=
    qProduct_one_ne_zero_of_norm_lt_one (norm_dualNome_sq_lt_one P)
  have hqE : q = Complex.exp (-c) := by
    try dsimp [q, c, dualNome]
    push_cast
    rfl
  have hA : Complex.exp (z - c) = q * Complex.exp z := by
    rw [sub_eq_neg_add, Complex.exp_add, hqE]
  have hE : E (z - c) = E z * (Complex.exp z ^ 2 * q) := by
    try dsimp [E]
    rw [hqE, pow_two (Complex.exp z), ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hc]
    ring
  change E (z - c) * (jacobiOddProduct q (Complex.exp (z - c)) / (2 * qProduct (q ^ 2) 1 ^ 2)) =
    -(E z * (jacobiOddProduct q (Complex.exp z) / (2 * qProduct (q ^ 2) 1 ^ 2)))
  rw [hA, hE, jacobiOddProduct_mul_nome hq hh (norm_dualNome_sq_lt_one P)]
  field_simp [hq, hh, hProd]

theorem dualReferenceH_antiperiod (P : Parameters) (z : ℂ) :
    dualReferenceH P (z + 2 * (gamma P : ℂ)) = -dualReferenceH P z := by
  have h := dualReferenceH_antiperiod_neg P (z + 2 * (gamma P : ℂ))
  rw [add_sub_cancel_right] at h
  rw [h, neg_neg]

theorem dualReferenceH_ipi (P : Parameters) (z : ℂ) :
    dualReferenceH P (z + (Real.pi : ℂ) * I) =
      (-thetaPhase P (-z) / (afNome P : ℂ)) * dualReferenceH P z := by
  let E := fun z : ℂ => Complex.exp (-(z ^ 2) / (2 * (gamma P : ℂ)))
  let b := (Real.pi : ℂ) * I
  have hg : (gamma P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gamma_pos P).ne'
  have hA : Complex.exp (z + b) = -Complex.exp z := by
    try dsimp [b]
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hE : E (z + b) = E z * (thetaPhase P (-z) / (afNome P : ℂ)) := by
    try dsimp [E, thetaPhase, afNome, b]
    push_cast
    rw [← Complex.exp_sub, ← Complex.exp_add]
    congr 1
    unfold kappa
    push_cast
    field_simp [hg]
    linear_combination -(Real.pi : ℂ)^2 * Complex.I_sq
  change E (z + b) * (jacobiOddProduct (dualNome P : ℂ) (Complex.exp (z + b)) /
      (2 * qProduct ((dualNome P : ℂ) ^ 2) 1 ^ 2)) =
    _ * (E z * (jacobiOddProduct (dualNome P : ℂ) (Complex.exp z) /
      (2 * qProduct ((dualNome P : ℂ) ^ 2) 1 ^ 2)))
  rw [hA, hE, jacobiOddProduct_neg]
  simp only [div_eq_mul_inv]
  ring

theorem qProduct_dual_exp_ne_zero (P : Parameters) {z : ℂ} (hz : z.re < 2 * gamma P) :
    qProduct ((dualNome P : ℂ) ^ 2) (Complex.exp (2 * z)) ≠ 0 := by
  apply qProduct_ne_zero_of_norm_mul_lt_one (norm_dualNome_sq_lt_one P)
  rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos (dualNome_pos P),
    Complex.norm_exp, dualNome, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  simp [Complex.mul_re]
  linarith

private theorem sinh_ne_zero_on_centered_strip {z : ℂ} (hz : |z.im| < Real.pi) (h₀ : z ≠ 0) :
    Complex.sinh z ≠ 0 := by
  intro h
  have hE : Complex.exp z = Complex.exp (-z) := by
    unfold Complex.sinh at h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE
  have hRe := congrArg Complex.re hm
  have hIm := congrArg Complex.im hm
  simp [Complex.mul_re, Complex.mul_im] at hRe hIm
  have hR : z.re = 0 := by linarith
  have hI : z.im = (m : ℝ) * Real.pi := by linarith
  have hm0 : m = 0 := by
    by_contra hN
    have hM : (1 : ℤ) ≤ |m| := by have := abs_pos.mpr hN; omega
    have hMR : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hM
    rw [hI, abs_mul, abs_of_pos Real.pi_pos] at hz
    nlinarith [mul_le_mul_of_nonneg_right hMR Real.pi_pos.le]
  apply h₀
  apply Complex.ext
  · simpa only [Complex.zero_re] using hR
  · simpa only [hm0, Int.cast_zero, zero_mul, Complex.zero_im] using hI

private theorem dualReferenceH_ne_zero_on_rectangle (P : Parameters) {z : ℂ}
    (hR : |z.re| < 2 * gamma P) (hI : |z.im| < Real.pi) (hz : z ≠ 0) : dualReferenceH P z ≠ 0 := by
  rw [dualReferenceH_eq_sinh_product]
  refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (sinh_ne_zero_on_centered_strip hI hz)) ?_
  apply div_ne_zero
  · apply mul_ne_zero
    · exact qProduct_dual_exp_ne_zero P (abs_lt.mp hR).2
    · rw [← mul_neg]
      apply qProduct_dual_exp_ne_zero P
      rw [Complex.neg_re]
      linarith [(abs_lt.mp hR).1]
  · exact pow_ne_zero _ (qProduct_one_ne_zero_of_norm_lt_one (norm_dualNome_sq_lt_one P))

set_option maxHeartbeats 600000 in
/-- Jacobi's imaginary transformation for the normalized (H) of (3.3). -/
theorem afH_eq_dualReferenceH (P : Parameters) : afH P = dualReferenceH P := by
  let f := afH P
  let g := dualReferenceH P
  let a := 2 * gamma P
  let b := Real.pi
  let A := fun z => -thetaPhase P (-z) / (afNome P : ℂ)
  have ha : 0 < a := mul_pos (by norm_num) (gamma_pos P)
  have hb : 0 < b := Real.pi_pos
  have hF : Differentiable ℂ f := differentiable_afH P
  have hG : Differentiable ℂ g := differentiable_dualReferenceH P
  have hA : Differentiable ℂ A := by dsimp [A, thetaPhase]; fun_prop
  have hAN (z : ℂ) : A z ≠ 0 := div_ne_zero (neg_ne_zero.mpr (thetaPhase_ne_zero P _))
    (Complex.ofReal_ne_zero.mpr (afNome_pos P).ne')
  have hFRe (z : ℂ) : f (z + (a : ℂ)) = (-1 : ℂ) * f z := by
    simp only [neg_one_mul, a, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact afH_antiperiod P z
  have hGRe (z : ℂ) : g (z + (a : ℂ)) = (-1 : ℂ) * g z := by
    simp only [neg_one_mul, a, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact dualReferenceH_antiperiod P z
  have hFIm (z : ℂ) : f (z + (b : ℂ) * I) = A z * f z := afH_ipi P z
  have hGIm (z : ℂ) : g (z + (b : ℂ) * I) = A z * g z := dualReferenceH_ipi P z
  have hRe : Function.Periodic (simpleCanceled f g) (a : ℂ) := fun z =>
    propext (simpleCanceled_shift (a := fun _ => -1) (b := fun _ => -1) (z := z)
      hG (differentiable_const (-1)) hFRe hGRe (by norm_num) (by norm_num))
  have hIm : Function.Periodic (simpleCanceled f g) ((b : ℂ) * I) := fun z =>
    propext (simpleCanceled_shift hG hA hFIm hGIm (hAN z) (hAN z))
  have hS (z : ℂ) : simpleCanceled f g z := by
    obtain ⟨x, hx, y, hy, he⟩ := exists_eq_on_period_rectangle (simpleCanceled f g) ha hb hRe hIm
      0 (-b / 2) z
    rw [he]
    let w := (x : ℂ) + (y : ℂ) * I
    have hwRe : |w.re| < 2 * gamma P := by
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero, abs_of_nonneg hx.1]
      simpa only [zero_add, a] using hx.2
    have hwIm : |w.im| < Real.pi := by
      simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      apply abs_lt.mpr
      constructor <;> dsimp [b] at hy <;> linarith [hy.1, hy.2, Real.pi_pos]
    change simpleCanceled f g w
    intro hw
    have hw0 : w = 0 := by
      by_contra hW
      exact dualReferenceH_ne_zero_on_rectangle P hwRe hwIm hW hw
    rw [hw0]
    exact ⟨afH_zero P, (dualReferenceH_hasDerivAt_zero P).deriv.trans_ne one_ne_zero⟩
  let Q := regularizedQuotient f g
  have hQ : Differentiable ℂ Q := fun z => differentiableAt_regularizedQuotient hF hG (hS z)
  have hQR : Function.Periodic Q (a : ℂ) := by
    intro z
    have h := regularizedQuotient_shift (a := fun _ => -1) (b := fun _ => -1) hF hG
      (differentiable_const (-1)) (differentiable_const (-1)) hFRe hGRe (by norm_num) (hS z)
    simpa only [div_self (show (-1 : ℂ) ≠ 0 by norm_num), one_mul] using h
  have hQI : Function.Periodic Q ((b : ℂ) * I) := by
    intro z
    have h := regularizedQuotient_shift hF hG hA hA hFIm hGIm (hAN z) (hS z)
    simpa only [div_self (hAN z), one_mul] using h
  let R := fun p : ℝ × ℝ => Q ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hR : Continuous R := by
    apply hQ.continuous.comp
    try dsimp [R]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) hR.continuousOn
  have hBound : Bornology.IsBounded (range Q) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, y, hy, he⟩ := exists_eq_on_period_rectangle Q ha hb hQR hQI 0 0 z
    rw [he]
    exact hC (x, y) ⟨Ico_subset_Icc_self (by simpa only [zero_add] using hx),
      Ico_subset_Icc_self (by simpa only [zero_add] using hy)⟩
  have h₀ : Q 0 = 1 := by
    unfold Q regularizedQuotient
    rw [if_pos (dualReferenceH_zero P), (afH_hasDerivAt_zero P).deriv,
      (dualReferenceH_hasDerivAt_zero P).deriv, div_one]
  funext z
  change f z = g z
  by_cases hz : g z = 0
  · rw [hz]
    exact (hS z hz).1
  have h := (hQ.apply_eq_apply_of_bounded hBound z 0).trans h₀
  change regularizedQuotient f g z = 1 at h
  rw [regularizedQuotient, if_neg hz] at h
  exact (div_eq_one_iff_eq hz).mp h

end

end SixVertexJams.Spectral.Reference
