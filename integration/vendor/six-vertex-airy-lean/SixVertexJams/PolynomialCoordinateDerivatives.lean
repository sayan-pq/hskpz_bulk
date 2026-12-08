import SixVertexJams.HermitianRadialLaplacian
import SixVertexJams.PolynomialLaplacian
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Analytic coordinate derivatives of multivariate polynomial evaluations
-/

namespace SixVertexJams.Dyson

open MvPolynomial
open scoped BigOperators

noncomputable section

open SixVertexJams.Brownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem contDiff_eval_mvPolynomial (p : MvPolynomial ι ℝ) :
    ContDiff ℝ 2 (fun z => eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const : ContDiff ℝ 2 (fun _ : ι → ℝ => a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X] using! hp.mul (ContinuousLinearMap.proj (R := ℝ) i).contDiff

theorem hasDerivAt_eval_mvPolynomial_line (p : MvPolynomial ι ℝ) (x w : ι → ℝ) (h : ℝ) :
    HasDerivAt (fun t => eval (x + t • w) p)
      (∑ i, eval (x + h • w) (pderiv i p) * w i) h := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const h a
  | add p q hp hq =>
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using HasDerivAt.fun_add hp hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t => (x + t • w) j) (w j) h := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id, one_mul] using
        ((hasDerivAt_id h).mul_const (w j)).const_add (x j)
    have hD := hp.mul hj
    simp only [map_mul, eval_X] at hD ⊢
    convert hD using 1
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, Pi.single_apply,
      apply_ite (eval (x + h • w)), map_one, map_zero, add_mul, Finset.sum_add_distrib]
    have hL : (∑ k, eval (x + h • w) (pderiv k p) * (x + h • w) j * w k) =
        (∑ k, eval (x + h • w) (pderiv k p) * w k) * (x + h • w) j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hR : (∑ k, eval (x + h • w) p * (if j = k then (1 : ℝ) else 0) * w k) =
        eval (x + h • w) p * w j := by
      simp [mul_ite, ite_mul]
    rw [hL, hR]

theorem fderiv_eval_mvPolynomial_apply (p : MvPolynomial ι ℝ) (x w : ι → ℝ) :
    fderiv ℝ (fun z => eval z p) x w = ∑ i, eval x (pderiv i p) * w i := by
  have hD := hasDerivAt_eval_mvPolynomial_line p x w 0
  have hF : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hE := ((contDiff_eval_mvPolynomial p).differentiable (by norm_num) (x + (0 : ℝ) • w)).hasFDerivAt
  have hG := hE.comp_hasDerivAt (0 : ℝ) hF
  simpa only [Function.comp_apply, zero_smul, add_zero] using hG.unique hD

theorem hasDerivAt_eval_mvPolynomial_vary (p : MvPolynomial ι ℝ) (x : ι → ℝ) (i : ι) (h : ℝ) :
    HasDerivAt (fun t => eval (varyRealCoordinate x i t) p)
      (eval (varyRealCoordinate x i h) (pderiv i p)) h := by
  let w := Pi.single (M := fun _ : ι => ℝ) i 1
  have he (t : ℝ) : x + t • w = varyRealCoordinate x i t := by
    funext j
    simp [Pi.single_apply, w, varyRealCoordinate, mul_ite]
  have h := hasDerivAt_eval_mvPolynomial_line p x w h
  simp only [he] at h
  simpa [w, Pi.single_apply, mul_ite] using h

theorem realCoordinateLaplacian_eval_mvPolynomial (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    realCoordinateLaplacian (fun z => eval z p) x = eval x (polynomialLaplacian p) := by
  unfold realCoordinateLaplacian
  rw [polynomialLaplacian_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : deriv (fun t => eval (varyRealCoordinate x i t) p) =
      fun t => eval (varyRealCoordinate x i t) (pderiv i p) :=
    funext fun t => (hasDerivAt_eval_mvPolynomial_vary p x i t).deriv
  rw [h, (hasDerivAt_eval_mvPolynomial_vary (pderiv i p) x i 0).deriv]
  have h0 : varyRealCoordinate x i 0 = x := by
    funext j
    simp [varyRealCoordinate]
  rw [h0]

end

end SixVertexJams.Dyson
