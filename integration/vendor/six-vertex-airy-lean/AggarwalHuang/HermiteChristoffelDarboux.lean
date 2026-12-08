import AggarwalHuang.HermiteOrnsteinUhlenbeck
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Finite Christoffel–Darboux identities for the Hermite projection
-/

namespace AggarwalHuang

open Polynomial

noncomputable section

theorem eval_realHermite_twoStep (n : ℕ) (x : ℝ) :
    (realHermite (n+2)).eval x =
      x*(realHermite (n+1)).eval x-((n:ℝ)+1)*(realHermite n).eval x := by
  rw [show n+2=n+1+1 by omega,realHermite_succ (n+1),derivative_realHermite_succ]
  simp

private theorem gaussianHermite_mul_eq (n : ℕ) (x y : ℝ) :
    gaussianHermite n x*gaussianHermite n y =
      (realHermite n).eval x*(realHermite n).eval y/(n.factorial:ℝ) := by
  rw [gaussianHermite,gaussianHermite,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]

private theorem gaussianHermiteKernel_succ (n : ℕ) (x y : ℝ) :
    gaussianHermiteKernel (n+1) x y =
      gaussianHermiteKernel n x y+gaussianHermite n x*gaussianHermite n y := by
  unfold gaussianHermiteKernel
  rw [Fin.sum_univ_castSucc]
  rfl

/-- The Christoffel–Darboux identity in a form valid also on the diagonal. -/
theorem gaussianHermiteKernel_mul_sub (n : ℕ) (x y : ℝ) :
    (x-y)*gaussianHermiteKernel (n+1) x y =
      ((realHermite (n+1)).eval x*(realHermite n).eval y-
        (realHermite n).eval x*(realHermite (n+1)).eval y)/(n.factorial:ℝ) := by
  induction n with
  | zero =>
      simp [gaussianHermiteKernel,gaussianHermite,realHermite,Polynomial.hermite_zero]
  | succ n ih =>
      rw [gaussianHermiteKernel_succ,mul_add,ih,gaussianHermite_mul_eq,
        eval_realHermite_twoStep,eval_realHermite_twoStep,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
        Nat.cast_one]
      have hN : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hJ : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring

/-- The two-polynomial representation away from the diagonal. -/
theorem gaussianHermiteKernel_offDiag (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    gaussianHermiteKernel (n+1) x y =
      ((realHermite (n+1)).eval x*(realHermite n).eval y-
        (realHermite n).eval x*(realHermite (n+1)).eval y)/
          ((n.factorial:ℝ)*(x-y)) := by
  rw [← div_div]
  exact (eq_div_iff (sub_ne_zero.mpr hxy)).mpr (by rw [mul_comm,gaussianHermiteKernel_mul_sub])

private theorem differentiable_gaussianHermiteKernel_left (n : ℕ) (y : ℝ) :
    Differentiable ℝ (fun x => gaussianHermiteKernel n x y) := by
  unfold gaussianHermiteKernel
  apply Differentiable.fun_sum
  intro j _
  exact ((realHermite j.val).differentiable.div_const _).mul_const _

/-- The exact diagonal formula, from differentiation at a repeated point. -/
theorem gaussianHermiteKernel_diag (n : ℕ) (x : ℝ) :
    gaussianHermiteKernel (n+1) x x =
      ((realHermite (n+1)).derivative.eval x*(realHermite n).eval x-
        (realHermite n).derivative.eval x*(realHermite (n+1)).eval x)/(n.factorial:ℝ) := by
  let K (y : ℝ) := gaussianHermiteKernel (n+1) y x
  have hK := (differentiable_gaussianHermiteKernel_left (n+1) x x).hasDerivAt
  have hLeft := ((hasDerivAt_id x).sub_const x).mul hK
  have hRight := ((((realHermite (n+1)).hasDerivAt x).mul_const ((realHermite n).eval x)).sub
    (((realHermite n).hasDerivAt x).mul_const ((realHermite (n+1)).eval x))).div_const (n.factorial:ℝ)
  have hEq : (fun y => (id y-x)*K y) = _ := funext fun y => gaussianHermiteKernel_mul_sub n y x
  change HasDerivAt (fun y => (id y-x)*K y) _ x at hLeft
  rw [hEq] at hLeft
  simpa only [id_eq,sub_self,zero_mul,one_mul,add_zero,K] using hLeft.unique hRight

end
end AggarwalHuang
