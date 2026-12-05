module

public import HalfSpaceKPZ.Polymer.WhittakerBoundaryBeta
public import HalfSpaceKPZ.Polymer.WhittakerOddBoundary
import Mathlib.MeasureTheory.Integral.Pi

/-! # The residual mixed integral after adjoint contraction in rank two -/

noncomputable section

public section

open MeasureTheory Real Finset

namespace HalfSpaceKPZ.Polymer

private def singletonLogRow (z : ℝ) : Fin 1 → ℝ := fun _ ↦ z

private def boundaryBaxterScalar (p : ℂ) (w z : ℝ) : ℂ :=
  whittakerBaxterKernel p (whittakerLogCoordinates (singletonLogRow w))
    (whittakerLogCoordinates (singletonLogRow z))

private theorem boundaryBaxterScalar_eq (p : ℂ) (w z : ℝ) :
    boundaryBaxterScalar p w z = Complex.exp (p*((z-w:ℝ):ℂ)-(exp (z-w):ℂ)) := by
  simp only [boundaryBaxterScalar,whittakerBaxterKernel,whittakerLogCoordinates,singletonLogRow,
    Real.log_exp,Fin.sum_univ_one,Fin.val_zero,ite_true,add_zero,exp_sub]

private theorem integral_boundaryBaxterScalar_shared_input {p : ℂ} (hp : 0 < p.re)
    (z y : ℝ) :
    (∫ w : ℝ, boundaryBaxterScalar p w z * boundaryBaxterScalar 0 w y) =
      Complex.Gamma p * Complex.exp (p*((z-log (exp z+exp y):ℝ):ℂ)) := by
  let c := exp z+exp y
  have hc : 0 < c := add_pos (exp_pos _) (exp_pos _)
  have hF (w : ℝ) : boundaryBaxterScalar p w z * boundaryBaxterScalar 0 w y =
      Complex.exp (p*(z:ℂ))*complexScaledLogInverseGammaWeight p c w := by
    simp only [boundaryBaxterScalar_eq,complexScaledLogInverseGammaWeight,zero_mul,zero_sub,
      exp_sub,div_eq_mul_inv,← exp_neg,← Complex.exp_add,c]
    congr 1
    push_cast
    ring
  simp_rw [hF,integral_const_mul,integral_complexScaledLogInverseGammaWeight hp hc]
  rw [← mul_assoc,mul_comm (Complex.exp _),← Complex.exp_add,mul_comm (Complex.exp _)]
  congr 1
  unfold c
  push_cast
  ring_nf

/-- With shared Baxter input (w), separate reciprocal terminal
potentials on (z,y), and the characters produced by the first
adjoint contraction, the whole rank-two mixed integral is a Beta ratio. -/
theorem integral_whittakerRankTwo_shared_mixed {ell k : ℂ} (hell : 0 < ell.re) (hk : 0 < k.re)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ y : ℝ, ∫ z : ℝ,
      Complex.exp (-(ell+(a:ℂ))*(z:ℂ)+(a:ℂ)*(y:ℂ)-
        ((r*exp (-z)+r*exp (-y):ℝ):ℂ)) *
          (∫ w : ℝ, whittakerBaxterKernel (k+(a:ℂ))
              (whittakerLogCoordinates (fun _ : Fin 1 ↦ w)) (whittakerLogCoordinates (fun _ : Fin 1 ↦ z)) *
            whittakerBaxterKernel 0
              (whittakerLogCoordinates (fun _ : Fin 1 ↦ w)) (whittakerLogCoordinates (fun _ : Fin 1 ↦ y)))) =
      Complex.Gamma (k+(a:ℂ))*Complex.exp (-ell*(log r:ℂ))*
        Complex.Gamma ell*(Complex.Gamma (ell+(a:ℂ))*Complex.Gamma k/Complex.Gamma (ell+(a:ℂ)+k)) := by
  have hp : 0 < (k+(a:ℂ)).re := by
    rw [Complex.add_re,Complex.ofReal_re]
    exact add_pos hk ha
  have hi (z y : ℝ) :
      (∫ w : ℝ, whittakerBaxterKernel (k+(a:ℂ))
          (whittakerLogCoordinates (fun _ : Fin 1 ↦ w)) (whittakerLogCoordinates (fun _ : Fin 1 ↦ z)) *
        whittakerBaxterKernel 0
          (whittakerLogCoordinates (fun _ : Fin 1 ↦ w)) (whittakerLogCoordinates (fun _ : Fin 1 ↦ y))) =
        Complex.Gamma (k+(a:ℂ))*Complex.exp ((k+(a:ℂ))*((z-log (exp z+exp y):ℝ):ℂ)) :=
    integral_boundaryBaxterScalar_shared_input hp z y
  simp_rw [hi]
  have hF (z y : ℝ) :
      Complex.exp (-(ell+(a:ℂ))*(z:ℂ)+(a:ℂ)*(y:ℂ)-((r*exp (-z)+r*exp (-y):ℝ):ℂ)) *
        (Complex.Gamma (k+(a:ℂ))*Complex.exp ((k+(a:ℂ))*((z-log (exp z+exp y):ℝ):ℂ))) =
      Complex.Gamma (k+(a:ℂ))*Complex.exp (-(ell+(a:ℂ))*(z:ℂ)+(a:ℂ)*(y:ℂ)+
        (k+(a:ℂ))*((z-log (exp z+exp y):ℝ):ℂ)-((r*exp (-z)+r*exp (-y):ℝ):ℂ)) := by
    rw [← mul_assoc,mul_comm (Complex.exp _),mul_assoc,← Complex.exp_add]
    congr 2
    ring
  simp_rw [hF,integral_const_mul,integral_logWhittakerRankTwoBoundary hell hk ha hr]
  ring

end HalfSpaceKPZ.Polymer
