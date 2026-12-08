import SixVertexJams.ReferenceTransform
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Jacobi products for the reference kernel

The normalizations in (3.3) and (3.4) cancel the constant product factors.
We use the convergent products directly in these normalizations.
-/

namespace SixVertexJams.Spectral.Reference

open Complex Filter Set
open scoped Topology ComplexConjugate

noncomputable section

/-- The product over strictly positive powers of the nome. -/
def qProduct (q z : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1) * z)

private theorem summable_qProduct_perturbation {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun i : ℕ => ‖-(q ^ (i + 1) * z)‖) := by
  simpa only [norm_neg, norm_mul, norm_pow, pow_succ, mul_assoc] using
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (‖q‖ * ‖z‖)

theorem multipliable_qProduct {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Multipliable (fun i : ℕ => 1 - q ^ (i + 1) * z) := by
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable
    (summable_qProduct_perturbation hq z)

theorem qProduct_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {z : ℂ}
    (hz : ∀ n : ℕ, q ^ (n + 1) * z ≠ 1) : qProduct q z ≠ 0 := by
  unfold qProduct
  simpa only [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable
    (f := fun n : ℕ => -(q ^ (n + 1) * z))
    (fun n => by simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr (hz n).symm)
    (summable_qProduct_perturbation hq z)

theorem qProduct_shift {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    qProduct q z = (1 - q * z) * qProduct q (q * z) := by
  have hG : (fun n : ℕ => 1 - q ^ (n + 1 + 1) * z) =
      fun n : ℕ => 1 - q ^ (n + 1) * (q * z) := by
    funext n
    rw [pow_succ q (n + 1), mul_assoc]
  have hTail : Multipliable (fun n : ℕ => 1 - q ^ (n + 1 + 1) * z) := by
    rw [hG]
    exact multipliable_qProduct hq (q * z)
  have hf := tprod_eq_zero_mul' (f := fun n : ℕ => 1 - q ^ (n + 1) * z) hTail
  try dsimp only at hf
  rw [Nat.zero_add, pow_one, hG] at hf
  exact hf

theorem qProduct_hasProdLocallyUniformlyOn {q : ℂ} (hq : ‖q‖ < 1) :
    HasProdLocallyUniformlyOn (fun n : ℕ => fun z : ℂ => 1 - q ^ (n + 1) * z)
      (qProduct q) univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  simp only [sub_eq_add_neg]
  refine Summable.hasProdUniformlyOn_nat_one_add hK
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (‖q‖ * R)) ?_
    (fun n => by fun_prop)
  refine Eventually.of_forall fun n z hz => ?_
  simp only [norm_neg, norm_mul, norm_pow, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz)
    (mul_nonneg (pow_nonneg (norm_nonneg q) _) (norm_nonneg q))

theorem differentiable_qProduct {q : ℂ} (hq : ‖q‖ < 1) : Differentiable ℂ (qProduct q) := by
  apply differentiableOn_univ.mp
  apply ((qProduct_hasProdLocallyUniformlyOn hq).tendstoLocallyUniformlyOn_finsetRange).differentiableOn
    _ isOpen_univ
  exact Eventually.of_forall fun n => by fun_prop

theorem analyticAt_qProduct {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) : AnalyticAt ℂ (qProduct q) z :=
  (differentiable_qProduct hq).analyticAt z

/-- The antiferroelectric nome in (3.3). -/
def afNome (P : Parameters) : ℝ := Real.exp (-Real.pi * kappa P)

theorem afNome_pos (P : Parameters) : 0 < afNome P := Real.exp_pos _

theorem afNome_lt_one (P : Parameters) : afNome P < 1 := by
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (kappa_pos P))

theorem norm_afNome_sq_lt_one (P : Parameters) : ‖((afNome P : ℂ) ^ 2)‖ < 1 := by
  rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos (afNome_pos P)]
  exact pow_lt_one₀ (afNome_pos P).le (afNome_lt_one P) (by norm_num)

def thetaPhase (P : Parameters) (z : ℂ) : ℂ :=
  Complex.exp (2 * I * (kappa P : ℂ) * z)

theorem thetaPhase_add (P : Parameters) (z w : ℂ) :
    thetaPhase P (z + w) = thetaPhase P z * thetaPhase P w := by
  rw [thetaPhase, mul_add, Complex.exp_add]
  rfl

theorem thetaPhase_zero (P : Parameters) : thetaPhase P 0 = 1 := by simp [thetaPhase]

theorem thetaPhase_neg_mul (P : Parameters) (z : ℂ) : thetaPhase P (-z) * thetaPhase P z = 1 := by
  rw [← thetaPhase_add, neg_add_cancel, thetaPhase_zero]

theorem thetaPhase_ne_zero (P : Parameters) (z : ℂ) : thetaPhase P z ≠ 0 :=
  Complex.exp_ne_zero _

theorem thetaPhase_neg_eq_inv (P : Parameters) (z : ℂ) :
    thetaPhase P (-z) = (thetaPhase P z)⁻¹ := by
  field_simp [thetaPhase_ne_zero]
  exact thetaPhase_neg_mul P z

theorem thetaPhase_ipi (P : Parameters) :
    thetaPhase P ((Real.pi : ℂ) * I) = (afNome P : ℂ) ^ 2 := by
  unfold thetaPhase afNome
  rw [show 2 * I * (kappa P : ℂ) * ((Real.pi : ℂ) * I) =
      (↑(2 * (-Real.pi * kappa P)) : ℂ) by
    push_cast
    calc
      _ = (2 * (Real.pi : ℂ) * kappa P) * I ^ 2 := by ring
      _ = _ := by rw [I_sq]; ring]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  norm_num

theorem kappa_mul_period (P : Parameters) :
    (kappa P : ℂ) * (2 * (gamma P : ℂ)) = (Real.pi : ℂ) := by
  have h : kappa P * (2 * gamma P) = Real.pi := by
    unfold kappa
    exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (gamma_pos P).ne')
  exact_mod_cast h

theorem thetaPhase_period (P : Parameters) (z : ℂ) :
    thetaPhase P (z + 2 * (gamma P : ℂ)) = thetaPhase P z := by
  rw [thetaPhase_add]
  have hp : thetaPhase P (2 * (gamma P : ℂ)) = 1 := by
    rw [thetaPhase, mul_assoc, kappa_mul_period]
    convert Complex.exp_two_pi_mul_I using 2
    ring
  rw [hp, mul_one]

theorem thetaPhase_neg_period (P : Parameters) (z : ℂ) :
    thetaPhase P (z - 2 * (gamma P : ℂ)) = thetaPhase P z := by
  conv_rhs => rw [← sub_add_cancel z (2 * (gamma P : ℂ)), thetaPhase_period]

/-- The theta-four factor, up to its constant independent of the argument. -/
def thetaFourProduct (P : Parameters) (z : ℂ) : ℂ :=
  qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P z / (afNome P : ℂ)) *
    qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P (-z) / (afNome P : ℂ))

/-- The antiferroelectric function (H) with its derivative normalized to one. -/
def afH (P : Parameters) (z : ℂ) : ℂ :=
  Complex.sin ((kappa P : ℂ) * z) / (kappa P : ℂ) *
    (qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P z) *
      qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P (-z)) /
        qProduct ((afNome P : ℂ) ^ 2) 1 ^ 2)

theorem afH_zero (P : Parameters) : afH P 0 = 0 := by simp [afH]

theorem afH_neg (P : Parameters) (z : ℂ) : afH P (-z) = -afH P z := by
  simp only [afH, mul_neg, Complex.sin_neg, neg_neg, neg_div, neg_mul]
  ring

theorem thetaFourProduct_neg (P : Parameters) (z : ℂ) :
    thetaFourProduct P (-z) = thetaFourProduct P z := by
  simp only [thetaFourProduct, neg_neg, mul_comm]

theorem thetaFourProduct_period (P : Parameters) (z : ℂ) :
    thetaFourProduct P (z + 2 * (gamma P : ℂ)) = thetaFourProduct P z := by
  simp only [thetaFourProduct, thetaPhase_period, neg_add_rev, add_comm (-(2 * (gamma P : ℂ))),
    ← sub_eq_add_neg, thetaPhase_neg_period]

theorem thetaFourProduct_ipi (P : Parameters) (z : ℂ) :
    thetaFourProduct P (z + (Real.pi : ℂ) * I) =
      (-thetaPhase P (-z) / (afNome P : ℂ)) * thetaFourProduct P z := by
  let q : ℂ := afNome P
  let v := thetaPhase P z
  let w := thetaPhase P (-z)
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (afNome_pos P).ne'
  have hvw : w * v = 1 := thetaPhase_neg_mul P z
  have hQ := norm_afNome_sq_lt_one P
  have hA : thetaPhase P (z + (Real.pi : ℂ) * I) = v * q ^ 2 := by
    rw [thetaPhase_add, thetaPhase_ipi]
  have hB : thetaPhase P (-(z + (Real.pi : ℂ) * I)) = w / q ^ 2 := by
    rw [neg_add_rev, thetaPhase_add, thetaPhase_neg_eq_inv P ((Real.pi : ℂ) * I),
      thetaPhase_ipi, mul_comm, div_eq_mul_inv]
  have hp := qProduct_shift hQ (v / q)
  have hm := qProduct_shift hQ ((w / q ^ 2) / q)
  change ‖q ^ 2‖ < 1 at hQ
  change qProduct (q ^ 2) (v / q) =
    (1 - q ^ 2 * (v / q)) * qProduct (q ^ 2) (q ^ 2 * (v / q)) at hp
  change qProduct (q ^ 2) (w / q ^ 2 / q) =
    (1 - q ^ 2 * (w / q ^ 2 / q)) * qProduct (q ^ 2) (q ^ 2 * (w / q ^ 2 / q)) at hm
  rw [show q ^ 2 * (w / q ^ 2 / q) = w / q by field_simp [hq]] at hm
  rw [show q ^ 2 * (v / q) = v * q ^ 2 / q by ring] at hp
  rw [thetaFourProduct, hA, hB]
  change qProduct (q ^ 2) (v * q ^ 2 / q) * qProduct (q ^ 2) (w / q ^ 2 / q) =
    (-w / q) * (qProduct (q ^ 2) (v / q) * qProduct (q ^ 2) (w / q))
  rw [hm, hp]
  have hFactor : 1 - w / q = (-w / q) * (1 - v * q ^ 2 / q) := by
    field_simp [hq]
    linear_combination -q * hvw
  rw [hFactor]
  ring

theorem afH_antiperiod (P : Parameters) (z : ℂ) :
    afH P (z + 2 * (gamma P : ℂ)) = -afH P z := by
  simp only [afH, thetaPhase_period, neg_add_rev, add_comm (-(2 * (gamma P : ℂ))),
    ← sub_eq_add_neg, thetaPhase_neg_period, mul_add, kappa_mul_period, Complex.sin_add_pi,
    neg_div, neg_mul]

theorem afH_reflect (P : Parameters) (z : ℂ) :
    afH P (2 * (gamma P : ℂ) - z) = afH P z := by
  rw [sub_eq_neg_add, afH_antiperiod, afH_neg, neg_neg]

private def thetaHalfPhase (P : Parameters) (z : ℂ) : ℂ :=
  Complex.exp (I * (kappa P : ℂ) * z)

private theorem thetaHalfPhase_add (P : Parameters) (z w : ℂ) :
    thetaHalfPhase P (z + w) = thetaHalfPhase P z * thetaHalfPhase P w := by
  rw [thetaHalfPhase, mul_add, Complex.exp_add]
  rfl

private theorem thetaHalfPhase_ipi (P : Parameters) :
    thetaHalfPhase P ((Real.pi : ℂ) * I) = (afNome P : ℂ) := by
  rw [thetaHalfPhase, afNome, Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    _ = ((Real.pi : ℂ) * kappa P) * I ^ 2 := by ring
    _ = _ := by rw [I_sq]; ring

private theorem sin_eq_thetaHalfPhase (P : Parameters) (z : ℂ) :
    Complex.sin ((kappa P : ℂ) * z) =
      (1 - thetaPhase P z) * I / (2 * thetaHalfPhase P z) := by
  let u := I * (kappa P : ℂ) * z
  have hA : thetaPhase P z = Complex.exp u ^ 2 := by
    rw [thetaPhase, pow_two, ← Complex.exp_add]
    congr 1
    dsimp [u]
    ring
  have hB : thetaHalfPhase P z = Complex.exp u := rfl
  rw [hA, hB, Complex.sin, show -((kappa P : ℂ) * z) * I = -u by dsimp [u]; ring,
    show (kappa P : ℂ) * z * I = u by dsimp [u]; ring, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

theorem afH_ipi (P : Parameters) (z : ℂ) :
    afH P (z + (Real.pi : ℂ) * I) = (-thetaPhase P (-z) / (afNome P : ℂ)) * afH P z := by
  let q : ℂ := afNome P
  let v := thetaPhase P z
  let w := thetaPhase P (-z)
  let h := thetaHalfPhase P z
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (afNome_pos P).ne'
  have hvw : w * v = 1 := thetaPhase_neg_mul P z
  have hA : thetaPhase P (z + (Real.pi : ℂ) * I) = v * q ^ 2 := by
    rw [thetaPhase_add, thetaPhase_ipi]
  have hB : thetaPhase P (-(z + (Real.pi : ℂ) * I)) = w / q ^ 2 := by
    rw [neg_add_rev, thetaPhase_add, thetaPhase_neg_eq_inv P ((Real.pi : ℂ) * I),
      thetaPhase_ipi, mul_comm, div_eq_mul_inv]
  have hh : thetaHalfPhase P (z + (Real.pi : ℂ) * I) = h * q := by
    rw [thetaHalfPhase_add, thetaHalfPhase_ipi]
  have hQ : ‖q ^ 2‖ < 1 := norm_afNome_sq_lt_one P
  have hp := qProduct_shift hQ v
  have hm := qProduct_shift hQ (w / q ^ 2)
  rw [show q ^ 2 * (w / q ^ 2) = w by field_simp [hq]] at hm
  rw [show q ^ 2 * v = v * q ^ 2 by ring] at hp
  have hF : 1 - w = -w * (1 - v) := by
    linear_combination -hvw
  simp only [afH, sin_eq_thetaHalfPhase, hA, hB, hh]
  change (1 - v * q ^ 2) * I / (2 * (h * q)) / (kappa P : ℂ) *
      (qProduct (q ^ 2) (v * q ^ 2) * qProduct (q ^ 2) (w / q ^ 2) / qProduct (q ^ 2) 1 ^ 2) =
    (-w / q) * ((1 - v) * I / (2 * h) / (kappa P : ℂ) *
      (qProduct (q ^ 2) v * qProduct (q ^ 2) w / qProduct (q ^ 2) 1 ^ 2))
  rw [hm, hp, hF]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem differentiable_thetaFourProduct (P : Parameters) :
    Differentiable ℂ (thetaFourProduct P) := by
  unfold thetaFourProduct
  apply Differentiable.mul <;> apply (differentiable_qProduct (norm_afNome_sq_lt_one P)).comp
  all_goals unfold thetaPhase; fun_prop

theorem afH_product_differentiable (P : Parameters) :
    Differentiable ℂ (fun z => qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P z) *
      qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P (-z)) / qProduct ((afNome P : ℂ) ^ 2) 1 ^ 2) := by
  apply Differentiable.div_const
  apply Differentiable.mul <;> apply (differentiable_qProduct (norm_afNome_sq_lt_one P)).comp
  all_goals unfold thetaPhase; fun_prop

theorem differentiable_afH (P : Parameters) : Differentiable ℂ (afH P) := by
  apply Differentiable.mul (b := fun z => qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P z) *
      qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P (-z)) / qProduct ((afNome P : ℂ) ^ 2) 1 ^ 2)
    _ (afH_product_differentiable P)
  fun_prop

theorem qProduct_one_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) : qProduct q 1 ≠ 0 := by
  apply qProduct_ne_zero hq
  intro n hn
  have h := congrArg norm hn
  rw [mul_one, norm_pow, norm_one] at h
  exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)).ne h

theorem qProduct_ne_zero_of_norm_mul_lt_one {q z : ℂ} (hq : ‖q‖ < 1)
    (h : ‖q‖ * ‖z‖ < 1) : qProduct q z ≠ 0 := by
  apply qProduct_ne_zero hq
  intro n hn
  have hN := congrArg norm hn
  rw [norm_mul, norm_pow, norm_one, pow_succ, mul_assoc] at hN
  have hL : ‖q‖ ^ n * (‖q‖ * ‖z‖) ≤ ‖q‖ * ‖z‖ :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
  linarith

theorem qProduct_conj_ofReal {q : ℝ} (hq : ‖(q : ℂ)‖ < 1) (z : ℂ) :
    conj (qProduct q z) = qProduct q (conj z) := by
  unfold qProduct
  rw [(multipliable_qProduct hq z).map_tprod (starRingEnd ℂ) Complex.continuous_conj]
  simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal]

theorem thetaPhase_conj_real (P : Parameters) (x : ℝ) :
    conj (thetaPhase P x) = thetaPhase P (-(x : ℂ)) := by
  simp only [thetaPhase, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  ring

theorem norm_thetaPhase (P : Parameters) (z : ℂ) :
    ‖thetaPhase P z‖ = Real.exp (-2 * kappa P * z.im) := by
  rw [thetaPhase, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem thetaFourProduct_real (P : Parameters) (x : ℝ) :
    thetaFourProduct P x =
      (‖qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P x / (afNome P : ℂ))‖ ^ 2 : ℝ) := by
  have hQ : ‖(((afNome P ^ 2 : ℝ) : ℂ))‖ < 1 := by
    push_cast
    exact norm_afNome_sq_lt_one P
  have hC := qProduct_conj_ofReal hQ (thetaPhase P x / (afNome P : ℂ))
  push_cast at hC
  rw [map_div₀, thetaPhase_conj_real, Complex.conj_ofReal] at hC
  rw [thetaFourProduct, ← hC, Complex.mul_conj']
  push_cast
  rfl

theorem thetaFourProduct_real_pos (P : Parameters) (x : ℝ) :
    0 < (thetaFourProduct P x).re := by
  rw [thetaFourProduct_real, Complex.ofReal_re]
  apply pow_pos (norm_pos_iff.mpr _)
  apply qProduct_ne_zero_of_norm_mul_lt_one (norm_afNome_sq_lt_one P)
  rw [norm_div, norm_thetaPhase, Complex.ofReal_im, mul_zero, Real.exp_zero, norm_pow,
    norm_real, Real.norm_eq_abs, abs_of_pos (afNome_pos P), div_eq_mul_inv, one_mul,
    pow_two, mul_assoc, mul_inv_cancel₀ (afNome_pos P).ne', mul_one]
  exact afNome_lt_one P

theorem qProduct_thetaPhase_ne_zero (P : Parameters) {z : ℂ} (hz : |z.im| < Real.pi) :
    qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P z) ≠ 0 := by
  apply qProduct_ne_zero_of_norm_mul_lt_one (norm_afNome_sq_lt_one P)
  rw [norm_thetaPhase, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos (afNome_pos P)]
  rw [afNome, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_lt_one_iff.mpr
  norm_num
  nlinarith [mul_pos (kappa_pos P) (show 0 < Real.pi + z.im by linarith [(abs_lt.mp hz).1])]

theorem afH_ne_zero_of_sin_ne_zero (P : Parameters) {z : ℂ} (hIm : |z.im| < Real.pi)
    (hSin : Complex.sin ((kappa P : ℂ) * z) ≠ 0) : afH P z ≠ 0 := by
  have hImNeg : |(-z).im| < Real.pi := by simpa using hIm
  unfold afH
  exact mul_ne_zero (div_ne_zero hSin (Complex.ofReal_ne_zero.mpr (kappa_pos P).ne'))
    (div_ne_zero (mul_ne_zero (qProduct_thetaPhase_ne_zero P hIm) (qProduct_thetaPhase_ne_zero P hImNeg))
      (pow_ne_zero _ (qProduct_one_ne_zero_of_norm_lt_one (norm_afNome_sq_lt_one P))))

theorem afH_ofReal_formula (P : Parameters) (x : ℝ) :
    afH P x = ((Real.sin (kappa P * x) / kappa P *
      (‖qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P x)‖ ^ 2 /
        ‖qProduct ((afNome P : ℂ) ^ 2) 1‖ ^ 2) : ℝ) : ℂ) := by
  have hQ : ‖(((afNome P ^ 2 : ℝ) : ℂ))‖ < 1 := by
    push_cast
    exact norm_afNome_sq_lt_one P
  have hC := qProduct_conj_ofReal hQ (thetaPhase P x)
  have hC1 := qProduct_conj_ofReal hQ (1 : ℂ)
  push_cast at hC hC1
  rw [thetaPhase_conj_real] at hC
  rw [map_one] at hC1
  have hD1 : qProduct ((afNome P : ℂ) ^ 2) 1 ^ 2 =
      (‖qProduct ((afNome P : ℂ) ^ 2) 1‖ : ℂ) ^ 2 := by
    rw [pow_two (qProduct _ _)]
    nth_rw 2 [← hC1]
    exact Complex.mul_conj' _
  rw [afH, ← hC, Complex.mul_conj', hD1, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
    ← Complex.ofReal_div]
  rw [← Complex.ofReal_pow (‖qProduct ((afNome P : ℂ) ^ 2) 1‖) 2,
    ← Complex.ofReal_pow (‖qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P x)‖) 2, ← Complex.ofReal_div,
    ← Complex.ofReal_mul]

theorem afH_ofReal_re (P : Parameters) (x : ℝ) :
    ((afH P x).re : ℂ) = afH P x := by
  rw [afH_ofReal_formula, Complex.ofReal_re]

theorem afH_real_pos (P : Parameters) {x : ℝ} (hx : x ∈ Ioo 0 (2 * gamma P)) :
    0 < (afH P x).re := by
  rw [afH_ofReal_formula, Complex.ofReal_re]
  have hSin : 0 < Real.sin (kappa P * x) := by
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos (kappa_pos P) hx.1)
    have hπ : kappa P * (2 * gamma P) = Real.pi := by exact_mod_cast kappa_mul_period P
    rw [← hπ]
    exact mul_lt_mul_of_pos_left hx.2 (kappa_pos P)
  have hxIm : |((x : ℂ)).im| < Real.pi := by simpa using Real.pi_pos
  exact mul_pos (div_pos hSin (kappa_pos P))
    (div_pos (pow_pos (norm_pos_iff.mpr (qProduct_thetaPhase_ne_zero P hxIm)) _)
      (pow_pos (norm_pos_iff.mpr (qProduct_one_ne_zero_of_norm_lt_one
        (norm_afNome_sq_lt_one P))) _))

theorem afH_hasDerivAt_zero (P : Parameters) : HasDerivAt (afH P) 1 0 := by
  let k : ℂ := kappa P
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos P).ne'
  have hS : HasDerivAt (fun z => Complex.sin (k * z) / k) 1 0 := by
    have h := ((Complex.hasDerivAt_sin (k * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul k)).div_const k
    simpa only [mul_zero, Complex.cos_zero, mul_one, one_mul, div_self hk] using! h
  let g := fun z => qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P z) *
      qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P (-z)) / qProduct ((afNome P : ℂ) ^ 2) 1 ^ 2
  have hG : HasDerivAt g (deriv g 0) 0 := (afH_product_differentiable P 0).hasDerivAt
  have hG0 : g 0 = 1 := by
    simp only [g, neg_zero, thetaPhase_zero, ← pow_two]
    exact div_self (pow_ne_zero _ (qProduct_one_ne_zero_of_norm_lt_one (norm_afNome_sq_lt_one P)))
  have h := hS.mul hG
  simpa only [hG0, mul_one, mul_zero, Complex.sin_zero, zero_div, zero_mul, add_zero] using! h

/-- The reference ratio in (3.3) for the antiferroelectric regime. -/
def afPhi (P : Parameters) (z : ℂ) : ℂ :=
  afH P z / afH P ((P.gammaPlus : ℂ) + z)

/-- The antiferroelectric reference functions (K_n) in (3.4). -/
def afK (P : Parameters) (n : ℕ) (z : ℂ) : ℂ :=
  thetaFourProduct P (((n : ℂ) + 1) * (P.gammaPlus : ℂ) + z) /
    (afH P ((P.gammaPlus : ℂ) + z) * thetaFourProduct P ((n : ℂ) * (P.gammaPlus : ℂ)))

/-- The periodic factor in (3.4) that enters the freezing-pole expansion. -/
def afTheta (P : Parameters) (n : ℕ) (δ : ℂ) : ℂ :=
  thetaFourProduct P ((n : ℂ) * (P.gammaPlus : ℂ) + δ) /
    thetaFourProduct P ((n : ℂ) * (P.gammaPlus : ℂ))

theorem afTheta_zero (P : Parameters) (n : ℕ) : afTheta P n 0 = 1 := by
  rw [afTheta, add_zero]
  apply div_self
  have h := thetaFourProduct_real_pos P ((n : ℝ) * P.gammaPlus)
  push_cast at h
  exact fun hZero => h.ne' (by rw [hZero, Complex.zero_re])

/-- The exact first identity of Lemma 3.5(iii), with totalized values at zeros. -/
theorem afK_pole_shift (P : Parameters) (n : ℕ) (δ : ℂ) :
    afK P n ((P.gammaMinus : ℂ) + δ) = -(afTheta P n δ) / afH P δ := by
  have hPeriod : 2 * (gamma P : ℂ) = (P.gammaPlus : ℂ) + P.gammaMinus := by
    unfold gamma
    push_cast
    ring
  have hB : (P.gammaPlus : ℂ) + ((P.gammaMinus : ℂ) + δ) = δ + 2 * (gamma P : ℂ) := by
    rw [hPeriod]
    ring
  have hA : ((n : ℂ) + 1) * (P.gammaPlus : ℂ) + ((P.gammaMinus : ℂ) + δ) =
      ((n : ℂ) * (P.gammaPlus : ℂ) + δ) + 2 * (gamma P : ℂ) := by
    rw [hPeriod]
    ring
  rw [afK, hA, hB, thetaFourProduct_period, afH_antiperiod, afTheta]
  simp only [neg_mul, div_eq_mul_inv]
  ring

end

end SixVertexJams.Spectral.Reference
