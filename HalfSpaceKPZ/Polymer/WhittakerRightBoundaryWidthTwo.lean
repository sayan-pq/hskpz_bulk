module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundarySharedInput
public import HalfSpaceKPZ.Polymer.WhittakerBoundaryRankTwoMixed
import HalfSpaceKPZ.Polymer.WhittakerPlancherelRankOne
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exact right-boundary transform at width two -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

private theorem integral_singletonLogRow (f : (Fin 1 → ℝ) → ℂ) :
    (∫ x, f x) = ∫ t : ℝ, f (fun _ ↦ t) := by
  have h := integral_fintype_prod_volume_eq_prod (fun _ : Fin 1 ↦ fun t : ℝ ↦ f (fun _ ↦ t))
  simp only [Fin.prod_univ_one] at h
  calc
    (∫ x, f x) = ∫ x : Fin 1 → ℝ, f (fun _ ↦ x 0) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ congrArg f ?_
      funext i
      exact congrArg x (Subsingleton.elim i 0)
    _ = _ := h

/-- At width two the mixed boundary integral reduces to a scalar beta integral. -/
theorem whittakerMixedBoundaryRemainder_widthTwo (ell : Fin 2 → ℂ) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    whittakerMixedBoundaryRemainder ell b r =
      Complex.Gamma (ell 1+2*(b:ℂ))*Complex.exp (-ell 0*(log r:ℂ))*
        Complex.Gamma (ell 0)*(Complex.Gamma (ell 0+2*(b:ℂ))*Complex.Gamma (ell 1)/
          Complex.Gamma (ell 0+ell 1+2*(b:ℂ))) := by
  let Y := Fin 1 → ℝ
  let a := 2*(b:ℂ)
  let p := ell 1+a
  let B (z : Y) := whittakerTerminalLaplace r (whittakerLogCoordinates z)
  let W (z : Y) := grskComplexWhittakerIntegral (fun i : Fin 1 ↦ -ell i.castSucc-a) (fun i ↦ -z i)
  let Q (s : ℂ) (w z : Y) := whittakerBaxterKernel s (whittakerLogCoordinates w) (whittakerLogCoordinates z)
  let P := whittakerRightTrapezoidProfile 0 a r
  have ha : ((2*b:ℝ):ℂ) = a := by unfold a; push_cast; ring
  rw [whittakerMixedBoundaryRemainder_eq_sharedInput ell hb hr hell]
  change (∫ y : Fin 1 → ℝ, ∫ z : Fin 1 → ℝ, B z*W z*P y*
    (∫ w : Fin 1 → ℝ, Q p w z*Q 0 w y)) = _
  simp_rw [integral_singletonLogRow]
  have hChar (z y : ℝ) : B (fun _ ↦ z)*W (fun _ ↦ z)*P (fun _ ↦ y) =
      Complex.exp (-(ell 0+a)*(z:ℂ)+a*(y:ℂ)-((r*exp (-z)+r*exp (-y):ℝ):ℂ)) := by
    simp only [B,W,P,whittakerRightTrapezoidProfile,whittakerTerminalLaplace,whittakerLogCoordinates,
      whittakerLogCharacter,grskComplexWhittakerIntegral_rankOne,
      Fin.castSucc_zero,div_eq_mul_inv,← exp_neg,← Complex.exp_add]
    congr 1
    push_cast
    erw [Fin.sum_univ_one (fun _ : Fin 1 ↦ (y:ℂ))]
    ring
  simp_rw [hChar]
  have h := integral_whittakerRankTwo_shared_mixed (hell 0) (hell 1) (a := 2*b) (by positivity) hr
  rw [ha] at h
  have hDen : ell 0 + a + ell 1 = ell 0 + ell 1 + a := by ring
  rw [hDen] at h
  exact h

/-- The right-trapezoid transform at width two and positive boundary rate. -/
theorem whittakerRightTrapezoidTransform_widthTwo (ell : Fin 2 → ℂ) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    whittakerRightTrapezoidTransform ell (b:ℂ) r =
      Complex.exp (-(ell 0+ell 1)*(log r:ℂ))*
        ((Complex.Gamma (ell 0))^2*(Complex.Gamma (ell 1))^2*
          Complex.Gamma (ell 0+2*(b:ℂ))*Complex.Gamma (ell 1+2*(b:ℂ)))/
            Complex.Gamma (ell 0+ell 1+2*(b:ℂ)) := by
  rw [whittakerRightTrapezoidTransform_eq_mixedBoundaryRemainder (n := 0) ell hb hr hell,
    whittakerMixedBoundaryRemainder_widthTwo ell hb hr hell,Fin.prod_univ_one]
  have hExp : Complex.exp (-(ell 0+ell 1)*(log r:ℂ)) =
      Complex.exp (-ell 0*(log r:ℂ))*Complex.exp (-ell 1*(log r:ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hExp]
  change Complex.Gamma (ell 1) * Complex.exp (-ell 1*(log r:ℂ)) * Complex.Gamma (ell 0) * _ = _
  ring

/-- The equal-parameter Ishii–Stade pairing at width two. -/
theorem whittakerOddBoundaryPairing_widthTwo (ell : Fin 2 → ℂ) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    whittakerOddBoundaryPairing ell (b:ℂ) r =
      Complex.exp (-(ell 0+ell 1)*(log r:ℂ))*
        (∏ i : Fin 2, Complex.Gamma (ell i)^2*Complex.Gamma (ell i+2*(b:ℂ))^2)/
          Complex.Gamma (ell 0+ell 1+2*(b:ℂ)) := by
  rw [whittakerOddBoundaryPairing_eq_rightTransform_of_pos ell hb hr hell,
    whittakerRightTrapezoidTransform_widthTwo ell hb hr hell,
    Fin.prod_univ_two,Fin.prod_univ_two]
  ring

end HalfSpaceKPZ.Polymer
