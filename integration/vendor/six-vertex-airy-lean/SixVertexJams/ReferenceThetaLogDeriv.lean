import SixVertexJams.ReferenceThetaDual
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The antiferroelectric logarithmic derivative

The derivative of the dual Jacobi product is an absolutely convergent
Lambert series. Swapping the two geometric sums identifies its
coefficients with those in (3.17).
-/

namespace SixVertexJams.Spectral.Reference

open Complex Filter Set
open scoped Topology

noncomputable section

private def lambertTerm (q r : ℝ) (n : ℕ) : ℝ :=
  q ^ (n + 1) * r / (1 - q ^ (n + 1) * r)

private def lambertCoefficientTerm (q r : ℝ) (n : ℕ) : ℝ :=
  q ^ (n + 1) * r ^ (n + 1) / (1 - q ^ (n + 1))

private theorem lambert_qpow_mul_le {q r : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hr : 0 < r) (n : ℕ) :
    q ^ (n + 1) * r ≤ q * r := by
  rw [pow_succ, mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg hq.le hr.le) (pow_le_one₀ hq.le hq₁.le)

set_option maxHeartbeats 700000 in
private theorem lambert_sum_swap {q r : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hr : 0 < r)
    (hqr : q * r < 1) :
    Summable (lambertTerm q r) ∧ Summable (lambertCoefficientTerm q r) ∧
      (∑' n, lambertTerm q r n) = ∑' n, lambertCoefficientTerm q r n := by
  let A := fun n : ℕ => q ^ (n + 1) * r
  let F := fun p : ℕ × ℕ => A p.1 ^ (p.2 + 1)
  have hA (n : ℕ) : 0 < A n := mul_pos (pow_pos hq _) hr
  have hB (n : ℕ) : A n ≤ q * r := lambert_qpow_mul_le hq hq₁ hr n
  have hAs : Summable A := by
    simpa only [A, pow_succ, mul_assoc] using
      (summable_geometric_of_lt_one hq.le hq₁).mul_right (q * r)
  have hBs := summable_geometric_of_lt_one (mul_nonneg hq.le hr.le) hqr
  have hMajor := hAs.mul_of_nonneg hBs (fun n => (hA n).le)
    (fun n => pow_nonneg (mul_nonneg hq.le hr.le) n)
  have hS : Summable F := hMajor.of_nonneg_of_le (fun p => pow_nonneg (hA p.1).le _) (fun p => by
    change A p.1 ^ (p.2 + 1) ≤ A p.1 * (q * r) ^ p.2
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hA p.1).le (hB p.1) _) (hA p.1).le)
  have hLeft (m : ℕ) : (∑' n : ℕ, F (m, n)) = lambertTerm q r m := by
    have hEq : (fun n : ℕ => F (m, n)) = fun n : ℕ => A m * A m ^ n := by
      funext n
      exact pow_succ' _ _
    rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (hA m).le ((hB m).trans_lt hqr)]
    rfl
  have hRight (n : ℕ) : (∑' m : ℕ, F (m, n)) = lambertCoefficientTerm q r n := by
    let t := q ^ (n + 1)
    have ht := pow_lt_one₀ hq.le hq₁ (Nat.succ_ne_zero n)
    have hEq : (fun m : ℕ => F (m, n)) = fun m : ℕ => t ^ m * (t * r ^ (n + 1)) := by
      funext m
      change (q ^ (m + 1) * r) ^ (n + 1) = t ^ m * (t * r ^ (n + 1))
      rw [mul_pow, ← pow_mul, Nat.mul_comm (m + 1) (n + 1), pow_mul]
      change t ^ (m + 1) * r ^ (n + 1) = _
      rw [pow_succ, mul_assoc]
    rw [hEq, tsum_mul_right, tsum_geometric_of_lt_one (pow_nonneg hq.le _) ht]
    unfold lambertCoefficientTerm
    dsimp [t]
    ring
  have hL := hS.prod
  have hR := hS.prod_symm.prod
  simp_rw [hLeft] at hL
  change Summable (fun n : ℕ => ∑' m : ℕ, F (m, n)) at hR
  simp_rw [hRight] at hR
  refine ⟨hL, hR, ?_⟩
  simp_rw [← hLeft, ← hRight]
  exact hS.prod_symm.tsum_comm

private theorem qProduct_logDeriv_at_pos {q r : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hr : 0 < r)
    (hqr : q * r < 1) :
    logDeriv (qProduct (q : ℂ)) (r : ℂ) = -(↑(∑' n, lambertTerm q r n) : ℂ) / (r : ℂ) := by
  let F := fun (n : ℕ) (z : ℂ) => 1 - (q : ℂ) ^ (n + 1) * z
  have hx (n : ℕ) : F n (r : ℂ) ≠ 0 := by
    have h := sub_pos.mpr ((lambert_qpow_mul_le hq hq₁ hr n).trans_lt hqr)
    unfold F
    exact_mod_cast h.ne'
  have hPoint (n : ℕ) : logDeriv (F n) (r : ℂ) = (-(r : ℂ)⁻¹) * (lambertTerm q r n : ℂ) := by
    have hD : HasDerivAt (F n) (-(q : ℂ) ^ (n + 1)) (r : ℂ) := by
      simpa only [F, Pi.sub_apply, id_eq, mul_one, zero_sub] using!
        (hasDerivAt_const (r : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (r : ℂ)).const_mul ((q : ℂ) ^ (n + 1)))
    rw [logDeriv_apply, hD.deriv]
    dsimp only [F, lambertTerm]
    push_cast
    have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hD₀ : 1 - (q : ℂ) ^ (n + 1) * (r : ℂ) ≠ 0 := hx n
    field_simp [hR, hD₀]
  have hs : Summable (fun n => (lambertTerm q r n : ℂ)) :=
    Complex.ofRealCLM.summable ((lambert_sum_swap hq hq₁ hr hqr).1)
  have hm : Summable (fun n => logDeriv (F n) (r : ℂ)) := by
    simp_rw [hPoint]
    exact hs.mul_left _
  have hQ : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact hq₁
  have hNZ : qProduct (q : ℂ) (r : ℂ) ≠ 0 := by
    apply qProduct_ne_zero_of_norm_mul_lt_one hQ
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hq, abs_of_pos hr] using hqr
  have h := logDeriv_tprod_eq_tsum (s := (univ : Set ℂ)) isOpen_univ
    (x := (r : ℂ)) (mem_univ _) (f := F) hx
    (fun n => by unfold F; fun_prop) hm
    (qProduct_hasProdLocallyUniformlyOn hQ).multipliableLocallyUniformlyOn hNZ
  change logDeriv (qProduct (q : ℂ)) (r : ℂ) = _ at h
  rw [h]
  simp_rw [hPoint, tsum_mul_left, ← Complex.ofReal_tsum]
  ring

/-- The hyperbolic series in (3.17), indexed so that its first frequency is one. -/
def afLogSeriesTerm (P : Parameters) (u : ℝ) (n : ℕ) : ℝ :=
  Real.sinh (2 * (n + 1 : ℕ) * u) / (Real.exp (4 * gamma P * (n + 1 : ℕ)) - 1)

private theorem dual_lambert_coefficient_eq (P : Parameters) (u : ℝ) (n : ℕ) :
    lambertCoefficientTerm (dualNome P ^ 2) (Real.exp (2 * u)) n -
      lambertCoefficientTerm (dualNome P ^ 2) (Real.exp (-(2 * u))) n =
      2 * afLogSeriesTerm P u n := by
  let m : ℝ := (n + 1 : ℕ)
  let E := Real.exp (4 * gamma P * m)
  have hE : 1 < E := Real.one_lt_exp_iff.mpr (by dsimp [E, m]; have := gamma_pos P; positivity)
  have hQ : (dualNome P ^ 2) ^ (n + 1) = E⁻¹ := by
    unfold dualNome
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    dsimp [E, m]
    ring
  have hu (v : ℝ) : Real.exp (2 * v) ^ (n + 1) = Real.exp (2 * m * v) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  unfold lambertCoefficientTerm afLogSeriesTerm
  rw [hQ, hu, show -(2 * u) = 2 * (-u) by ring, hu, mul_neg, Real.sinh_eq]
  change E⁻¹ * Real.exp (2 * m * u) / (1 - E⁻¹) -
    E⁻¹ * Real.exp (-(2 * m * u)) / (1 - E⁻¹) =
      2 * ((Real.exp (2 * m * u) - Real.exp (-(2 * m * u))) / 2 / (E - 1))
  have hE0 : E ≠ 0 := (lt_trans zero_lt_one hE).ne'
  have hE1 : E - 1 ≠ 0 := (sub_pos.mpr hE).ne'
  have hI : 1 - E⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hE)).ne'
  field_simp [hE0, hE1, hI]

private theorem dualNome_mul_exp_lt_one (P : Parameters) {a : ℝ} (ha : a < 4 * gamma P) :
    dualNome P ^ 2 * Real.exp a < 1 := by
  unfold dualNome
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  norm_num
  linarith

set_option maxHeartbeats 900000 in
private theorem logDeriv_qProduct_exp_real (P : Parameters) (a x : ℝ) (hx : a * x < 4 * gamma P) :
    logDeriv (fun z : ℂ => qProduct ((dualNome P : ℂ) ^ 2) (Complex.exp ((a : ℂ) * z))) (x : ℂ) =
      -(a : ℂ) * (↑(∑' n, lambertTerm (dualNome P ^ 2) (Real.exp (a * x)) n) : ℂ) := by
  let q := dualNome P ^ 2
  let r := Real.exp (a * x)
  let F := fun z : ℂ => Complex.exp ((a : ℂ) * z)
  have hR : 0 < r := Real.exp_pos _
  have hQ : 0 < q := pow_pos (dualNome_pos P) _
  have hQ₁ : q < 1 := pow_lt_one₀ (dualNome_pos P).le (dualNome_lt_one P) (by norm_num)
  have hQR : q * r < 1 := dualNome_mul_exp_lt_one P hx
  have hEq : (q : ℂ) = (dualNome P : ℂ) ^ 2 := Complex.ofReal_pow _ _
  have hFx : F x = (r : ℂ) := by dsimp [F, r]; push_cast; rfl
  have hD : HasDerivAt F ((r : ℂ) * a) (x : ℂ) := by
    have h := (Complex.hasDerivAt_exp ((a : ℂ) * x)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).const_mul (a : ℂ))
    rw [← hFx]
    change HasDerivAt (fun z : ℂ => Complex.exp ((a : ℂ) * z))
      (Complex.exp ((a : ℂ) * x) * a) (x : ℂ)
    simpa only [Function.comp_def, id_eq, mul_one] using h
  change logDeriv (qProduct ((dualNome P : ℂ) ^ 2) ∘ F) (x : ℂ) = _
  rw [logDeriv_comp ((differentiable_qProduct (norm_dualNome_sq_lt_one P)) _) hD.differentiableAt,
    hFx, hD.deriv, ← hEq, qProduct_logDeriv_at_pos hQ hQ₁ hR hQR]
  field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
  ring

private theorem logDeriv_gaussian (P : Parameters) (u : ℂ) :
    logDeriv (fun z : ℂ => Complex.exp (-(z ^ 2) / (2 * (gamma P : ℂ)))) u = -u / (gamma P : ℂ) := by
  let E := fun z : ℂ => -(z ^ 2) / (2 * (gamma P : ℂ))
  have h : HasDerivAt E (-u / (gamma P : ℂ)) u := by
    have h := (((hasDerivAt_id u).pow 2).neg).div_const (2 * (gamma P : ℂ))
    have h' : HasDerivAt E (-(2 * u) / (2 * (gamma P : ℂ))) u := by
      simpa only [E, Pi.neg_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using! h
    convert h' using 1
    field_simp [Complex.ofReal_ne_zero.mpr (gamma_pos P).ne']
  change logDeriv (Complex.exp ∘ E) u = _
  rw [logDeriv_comp (Complex.differentiableAt_exp) h.differentiableAt, Complex.logDeriv_exp,
    Pi.one_apply, one_mul, h.deriv]

theorem summable_afLogSeriesTerm (P : Parameters) {u : ℝ} (hu : u ∈ Ioo 0 (2 * gamma P)) :
    Summable (afLogSeriesTerm P u) := by
  let q := dualNome P ^ 2
  have hQ : 0 < q := pow_pos (dualNome_pos P) _
  have hQ₁ : q < 1 := pow_lt_one₀ (dualNome_pos P).le (dualNome_lt_one P) (by norm_num)
  have hp := lambert_sum_swap hQ hQ₁ (Real.exp_pos (2 * u))
    (dualNome_mul_exp_lt_one P (by linarith [hu.2]))
  have hm := lambert_sum_swap hQ hQ₁ (Real.exp_pos (-(2 * u)))
    (dualNome_mul_exp_lt_one P (by linarith [hu.1, gamma_pos P]))
  have hs := hp.2.1.sub hm.2.1
  change Summable (fun n => lambertCoefficientTerm q (Real.exp (2 * u)) n -
    lambertCoefficientTerm q (Real.exp (-(2 * u))) n) at hs
  simp_rw [show q = dualNome P ^ 2 from rfl, dual_lambert_coefficient_eq] at hs
  exact summable_mul_left_iff (show (2 : ℝ) ≠ 0 by norm_num) |>.mp hs

private theorem dual_lambert_series_difference (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 (2 * gamma P)) :
    (∑' n, lambertTerm (dualNome P ^ 2) (Real.exp (2 * u)) n) -
      (∑' n, lambertTerm (dualNome P ^ 2) (Real.exp (-(2 * u))) n) =
        2 * (∑' n, afLogSeriesTerm P u n) := by
  let q := dualNome P ^ 2
  have hQ : 0 < q := pow_pos (dualNome_pos P) _
  have hQ₁ : q < 1 := pow_lt_one₀ (dualNome_pos P).le (dualNome_lt_one P) (by norm_num)
  have hp := lambert_sum_swap hQ hQ₁ (Real.exp_pos (2 * u))
    (dualNome_mul_exp_lt_one P (by linarith [hu.2]))
  have hm := lambert_sum_swap hQ hQ₁ (Real.exp_pos (-(2 * u)))
    (dualNome_mul_exp_lt_one P (by linarith [hu.1, gamma_pos P]))
  rw [hp.2.2, hm.2.2, ← hp.2.1.tsum_sub hm.2.1]
  simp_rw [show q = dualNome P ^ 2 from rfl, dual_lambert_coefficient_eq, tsum_mul_left]

set_option maxHeartbeats 1500000 in
theorem afH_logDeriv_complex (P : Parameters) {u : ℝ} (hu : u ∈ Ioo 0 (2 * gamma P)) :
    logDeriv (afH P) (u : ℂ) = (Real.cosh u / Real.sinh u - u / gamma P -
      4 * (∑' n, afLogSeriesTerm P u n) : ℝ) := by
  let x : ℂ := u
  let E := fun z : ℂ => Complex.exp (-(z ^ 2) / (2 * (gamma P : ℂ)))
  let Q := (dualNome P : ℂ) ^ 2
  let L := fun z : ℂ => qProduct Q (Complex.exp (2 * z))
  let R := fun z : ℂ => qProduct Q (Complex.exp (-(2 * z)))
  let c := qProduct Q 1 ^ 2
  have hE : Differentiable ℂ E := by dsimp [E]; fun_prop
  have hS : Differentiable ℂ Complex.sinh := Complex.differentiable_sinh
  have hL : Differentiable ℂ L := (differentiable_qProduct (norm_dualNome_sq_lt_one P)).comp (by fun_prop)
  have hR : Differentiable ℂ R := (differentiable_qProduct (norm_dualNome_sq_lt_one P)).comp (by fun_prop)
  have hEN : E x ≠ 0 := Complex.exp_ne_zero _
  have hSN : Complex.sinh x ≠ 0 := by
    dsimp [x]
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hu.1.ne')
  have hLN : L x ≠ 0 := qProduct_dual_exp_ne_zero P hu.2
  have hRN : R x ≠ 0 := by
    dsimp [R]
    rw [← mul_neg]
    apply qProduct_dual_exp_ne_zero P
    simp only [x, Complex.neg_re, Complex.ofReal_re]
    linarith [hu.1, gamma_pos P]
  have hc : c ≠ 0 := pow_ne_zero _ (qProduct_one_ne_zero_of_norm_lt_one (norm_dualNome_sq_lt_one P))
  have hESN : E x * Complex.sinh x ≠ 0 := mul_ne_zero hEN hSN
  have hLRN : L x * R x / c ≠ 0 := div_ne_zero (mul_ne_zero hLN hRN) hc
  have h' : logDeriv (dualReferenceH P) x =
      (logDeriv E x + logDeriv Complex.sinh x) + (logDeriv L x + logDeriv R x) := by
    rw [show dualReferenceH P = fun z => (E z * Complex.sinh z) * (L z * R z / c) from
      funext (dualReferenceH_eq_sinh_product P)]
    have hES : DifferentiableAt ℂ (fun z => E z * Complex.sinh z) x := (hE x).mul (hS x)
    have hLR : DifferentiableAt ℂ (fun z => L z * R z) x := (hL x).mul (hR x)
    have hLRC : DifferentiableAt ℂ (fun z => L z * R z / c) x := hLR.div_const c
    have hND : (fun z => L z * R z) x ≠ 0 := mul_ne_zero hLN hRN
    have hD : logDeriv (fun z => L z * R z / c) x =
        logDeriv (fun z => L z * R z) x - logDeriv (fun _ : ℂ => c) x :=
      logDeriv_fun_div (f := fun z => L z * R z) (g := fun _ => c)
        x hND hc hLR (differentiableAt_const c)
    rw [logDeriv_fun_mul x hESN hLRN hES hLRC,
      logDeriv_fun_mul x hEN hSN (hE x) (hS x), hD,
      logDeriv_fun_mul x hLN hRN (hL x) (hR x), logDeriv_const, Pi.zero_apply, sub_zero]
  have hEL : logDeriv E x = -x / (gamma P : ℂ) := logDeriv_gaussian P x
  have hSL : logDeriv Complex.sinh x = (Real.cosh u / Real.sinh u : ℝ) := by
    rw [logDeriv_apply, (Complex.hasDerivAt_sinh x).deriv]
    dsimp [x]
    simp only [Complex.ofReal_div, Complex.ofReal_cosh, Complex.ofReal_sinh]
  have hLL := logDeriv_qProduct_exp_real P 2 u (by linarith [hu.2])
  have hRL := logDeriv_qProduct_exp_real P (-2) u (by linarith [hu.1, gamma_pos P])
  have hL' : logDeriv L x = -(2 : ℂ) * (↑(∑' n, lambertTerm (dualNome P ^ 2) (Real.exp (2 * u)) n) : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using hLL
  have hR' : logDeriv R x = (2 : ℂ) * (↑(∑' n, lambertTerm (dualNome P ^ 2) (Real.exp (-(2 * u))) n) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat, neg_neg, neg_mul] using hRL
  rw [afH_eq_dualReferenceH, show (u : ℂ) = x from rfl, h', hEL, hSL, hL', hR']
  have hLam := congrArg Complex.ofReal (dual_lambert_series_difference P hu)
  push_cast at hLam ⊢
  dsimp [x]
  linear_combination -2 * hLam

/-- The logarithmic derivative on the real axis used in (3.17). -/
theorem afH_logDeriv_real (P : Parameters) {u : ℝ} (hu : u ∈ Ioo 0 (2 * gamma P)) :
    deriv (fun u : ℝ => (afH P (u : ℂ)).re) u / (afH P (u : ℂ)).re =
      Real.cosh u / Real.sinh u - u / gamma P - 4 * (∑' n, afLogSeriesTerm P u n) := by
  have h := congrArg Complex.re (afH_logDeriv_complex P hu)
  rw [logDeriv_apply, ← afH_ofReal_re P u, Complex.div_ofReal_re, Complex.ofReal_re] at h
  have hD := ((differentiable_afH P (u : ℂ)).hasDerivAt).real_of_complex
  rwa [← hD.deriv] at h

end

end SixVertexJams.Spectral.Reference
