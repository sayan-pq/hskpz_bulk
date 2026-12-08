import AggarwalHuang.HermiteChristoffelDarboux
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Hermite wave equation and diagonal kernel energy
-/

namespace AggarwalHuang

open Polynomial ProbabilityTheory

noncomputable section

def hermiteWaveScale (x : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹*Real.exp (-x^2/4)

def hermiteWave (n : ℕ) (x : ℝ) : ℝ := hermiteWaveScale x*gaussianHermite n x

theorem hermiteWaveScale_sq (x : ℝ) : hermiteWaveScale x ^ 2 = gaussianPDFReal 0 1 x := by
  rw [hermiteWaveScale,mul_pow,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _),← Real.exp_nat_mul]
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero,Nat.cast_ofNat]
  congr 1
  congr 1
  ring

theorem hasDerivAt_hermiteWaveScale (x : ℝ) :
    HasDerivAt hermiteWaveScale (-x/2*hermiteWaveScale x) x := by
  have h := (((hasDerivAt_id x).pow 2).neg.div_const 4).exp.const_mul (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹
  convert h using 1
  · rfl
  · simp only [id_eq, hermiteWaveScale, Pi.neg_apply, Pi.pow_apply]
    ring

private theorem hasDerivAt_gaussianHermite (n : ℕ) (x : ℝ) :
    HasDerivAt (gaussianHermite n)
      ((realHermite n).derivative.eval x/Real.sqrt (n.factorial:ℝ)) x :=
  ((realHermite n).hasDerivAt x).div_const _

theorem hasDerivAt_hermiteWave (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteWave n)
      (hermiteWaveScale x*((realHermite n).derivative.eval x-x/2*(realHermite n).eval x)/
        Real.sqrt (n.factorial:ℝ)) x := by
  have h := (hasDerivAt_hermiteWaveScale x).mul (hasDerivAt_gaussianHermite n x)
  convert h using 1
  · rfl
  · unfold gaussianHermite
    ring

theorem eval_realHermite_second_derivative (n : ℕ) (x : ℝ) :
    (realHermite n).derivative.derivative.eval x =
      x*(realHermite n).derivative.eval x-(n:ℝ)*(realHermite n).eval x := by
  cases n with
  | zero => simp [realHermite,Polynomial.hermite_zero]
  | succ n =>
      rw [derivative_realHermite_succ,derivative_C_mul,eval_mul,eval_C,eval_mul,eval_C,
        realHermite_succ n]
      simp only [eval_sub,eval_mul,eval_X,Nat.cast_succ]
      ring

/-- With the standard-Gaussian normalization the Hermite waves satisfy
the harmonic oscillator equation at frequency squared (n + 1/2 - x^2/4). -/
theorem hasDerivAt_hermiteWave_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (hermiteWave n))
      (-(n+1/2-x^2/4)*hermiteWave n x) x := by
  have h₁ : deriv (hermiteWave n) =
      fun y => hermiteWaveScale y*((realHermite n).derivative.eval y-y/2*(realHermite n).eval y)/
        Real.sqrt (n.factorial:ℝ) := funext fun y => (hasDerivAt_hermiteWave n y).deriv
  rw [h₁]
  have hP := ((realHermite n).derivative.hasDerivAt x).sub
    (((hasDerivAt_id x).div_const 2).mul ((realHermite n).hasDerivAt x))
  have h := ((hasDerivAt_hermiteWaveScale x).mul hP).div_const (Real.sqrt (n.factorial:ℝ))
  convert h using 1 <;>
    first | rfl | (simp only [Pi.sub_apply, Pi.mul_apply, id_eq,
      eval_realHermite_second_derivative, hermiteWave, gaussianHermite]; ring)

/-- The Lebesgue density of the diagonal Hermite projection is the sum
of the derivative energy and the position-dependent oscillator energy. -/
theorem gaussianHermiteKernel_diag_eq_waveEnergy (n : ℕ) (x : ℝ) :
    gaussianPDFReal 0 1 x*gaussianHermiteKernel (n+1) x x =
      (deriv (hermiteWave (n+1)) x)^2+((n:ℝ)+1-x^2/4)*(hermiteWave (n+1) x)^2 := by
  rw [← hermiteWaveScale_sq,gaussianHermiteKernel_diag,(hasDerivAt_hermiteWave (n+1) x).deriv,
    hermiteWave,gaussianHermite,derivative_realHermite_succ,eval_mul,eval_C]
  have hDer : (realHermite n).derivative.eval x = x*(realHermite n).eval x-(realHermite (n+1)).eval x := by
    rw [realHermite_succ n,eval_sub,eval_mul,eval_X,sub_sub_cancel]
  rw [hDer]
  simp only [mul_pow,div_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg (n+1).factorial)]
  simp only [Nat.factorial_succ (n := n), Nat.cast_mul,Nat.cast_succ]
  have hN : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hN' : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

end
end AggarwalHuang
