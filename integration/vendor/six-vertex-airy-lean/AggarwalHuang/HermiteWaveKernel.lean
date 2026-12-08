import AggarwalHuang.GUECountKernelIntegrals
import AggarwalHuang.HermiteWaveODE

/-!
# Christoffel–Darboux and the variance integral with Lebesgue reference measure
-/

namespace AggarwalHuang

open Polynomial Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

def hermiteWaveKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ j : Fin n, hermiteWave j.val x*hermiteWave j.val y

theorem hermiteWaveKernel_eq (n : ℕ) (x y : ℝ) :
    hermiteWaveKernel n x y =
      (hermiteWaveScale x*hermiteWaveScale y)*gaussianHermiteKernel n x y := by
  unfold hermiteWaveKernel gaussianHermiteKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold hermiteWave
  ring

theorem hermiteWaveKernel_diag (n : ℕ) (x : ℝ) :
    hermiteWaveKernel n x x = gaussianPDFReal 0 1 x*gaussianHermiteKernel n x x := by
  rw [hermiteWaveKernel_eq,← pow_two,hermiteWaveScale_sq]

theorem hermiteWaveKernel_sq_le_diag (n : ℕ) (x y : ℝ) :
    hermiteWaveKernel n x y ^ 2 ≤ hermiteWaveKernel n x x * hermiteWaveKernel n y y := by
  simpa only [hermiteWaveKernel,pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n => hermiteWave j.val x)
      (fun j : Fin n => hermiteWave j.val y)

/-- The Wronskian form of the Hermite kernel. The derivative normalization
keeps the two terms at their natural local scales. -/
theorem hermiteWaveKernel_mul_sub (n : ℕ) (x y : ℝ) :
    (x-y)*hermiteWaveKernel (n+1) x y =
      hermiteWave (n+1) x*deriv (hermiteWave (n+1)) y-
        deriv (hermiteWave (n+1)) x*hermiteWave (n+1) y-
        (x-y)/2*hermiteWave (n+1) x*hermiteWave (n+1) y := by
  rw [hermiteWaveKernel_eq,mul_left_comm,gaussianHermiteKernel_mul_sub,
    (hasDerivAt_hermiteWave _ x).deriv,(hasDerivAt_hermiteWave _ y).deriv]
  simp only [hermiteWave,gaussianHermite,derivative_realHermite_succ,eval_mul,eval_C]
  let c := Real.sqrt (((n+1).factorial:ℕ):ℝ)
  have hcpos : 0 < c := by unfold c; positivity
  have hc : c*c = ((n:ℝ)+1)*(n.factorial:ℝ) := by
    unfold c
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hN : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change _ =
    hermiteWaveScale x*((realHermite (n+1)).eval x/c)*
      (hermiteWaveScale y*(((n:ℝ)+1)*(realHermite n).eval y-y/2*(realHermite (n+1)).eval y)/c)-
      hermiteWaveScale x*(((n:ℝ)+1)*(realHermite n).eval x-x/2*(realHermite (n+1)).eval x)/c*
        (hermiteWaveScale y*((realHermite (n+1)).eval y/c))-
      (x-y)/2*(hermiteWaveScale x*((realHermite (n+1)).eval x/c))*
        (hermiteWaveScale y*((realHermite (n+1)).eval y/c))
  have hRewrite : (hermiteWaveScale x*((realHermite (n+1)).eval x/c)*
      (hermiteWaveScale y*(((n:ℝ)+1)*(realHermite n).eval y-y/2*(realHermite (n+1)).eval y)/c)-
      hermiteWaveScale x*(((n:ℝ)+1)*(realHermite n).eval x-x/2*(realHermite (n+1)).eval x)/c*
        (hermiteWaveScale y*((realHermite (n+1)).eval y/c))-
      (x-y)/2*(hermiteWaveScale x*((realHermite (n+1)).eval x/c))*
        (hermiteWaveScale y*((realHermite (n+1)).eval y/c))) =
      ((n:ℝ)+1)*(hermiteWaveScale x*hermiteWaveScale y)*
        ((realHermite (n+1)).eval x*(realHermite n).eval y-
          (realHermite n).eval x*(realHermite (n+1)).eval y)/(c*c) := by ring
  rw [hRewrite,hc]
  have hA : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem gueCountVarianceProxy_eq_waveKernel (n : ℕ) (s : ℝ) :
    gueCountVarianceProxy n s =
      ∫ x in Ioi s, (∫ y in Iic s, hermiteWaveKernel n x y ^ 2) := by
  rw [gueCountVarianceProxy_eq_crossKernel]
  have hExpand (x y : ℝ) : hermiteWaveKernel n x y ^ 2 =
      gaussianPDFReal 0 1 x*(gaussianPDFReal 0 1 y * gaussianHermiteKernel n x y ^ 2) := by
    rw [hermiteWaveKernel_eq,mul_pow,mul_pow,hermiteWaveScale_sq,hermiteWaveScale_sq,mul_assoc]
  have hI (S : Set ℝ) (hS : MeasurableSet S) (f : ℝ → ℝ) :
      (∫ x in S, f x ∂gaussianReal 0 1) = ∫ x in S, gaussianPDFReal 0 1 x*f x := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    have h := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hS
    simpa only [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul]
      using h
  rw [hI _ measurableSet_Ioi]
  simp_rw [hI _ measurableSet_Iic,hExpand,integral_const_mul]

end
end AggarwalHuang
