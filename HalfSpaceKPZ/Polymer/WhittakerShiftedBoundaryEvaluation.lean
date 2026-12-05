module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundaryPinned
public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundaryBetaEvaluation

/-! # The exact shifted Whittaker evaluation remaining in higher width -/

noncomputable section

public section

open MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The right boundary transform after pairing a same-width Baxter kernel
with the last positive Whittaker argument shifted by the unit rate. -/
@[expose] def whittakerShiftedBoundaryPairing {n : ℕ} (ell : Fin (n+3) → ℂ) (b : ℝ) : ℂ :=
  let a := 2*(b:ℂ)
  let p := ell (Fin.last (n+2))+a
  let ρ (i : Fin (n+2)) := -ell i.castSucc-a
  let U (h : ℝ) (u : Fin (n+1) → ℝ) := Fin.snoc (α := fun _ ↦ ℝ) u h
  ∫ h : ℝ, ∫ u : Fin (n+1) → ℝ,
    grskComplexWhittakerIntegral ρ (fun i ↦ -U (log (1+exp h)) u i)*
      ∫ w : Fin (n+2) → ℝ, whittakerBaxterKernel p (whittakerLogCoordinates w)
        (whittakerLogCoordinates (U h u))*whittakerRightTrapezoidProfile (n+1) a 1 w

/-- Width four and above require a Gamma product for the shifted basis
pairing. Its spectrum is in the positive Euler strip. -/
@[expose] def WhittakerShiftedBoundaryGammaEvaluation : Prop :=
  ∀ n : ℕ, ∀ ell : Fin (n+4) → ℂ, (∀ i, 0 < (ell i).re) → ∀ b : ℝ, 0 < b →
    let e := ell (Fin.last (n+3))
    let p := e+2*(b:ℂ)
    whittakerShiftedBoundaryPairing (n := n+1) ell b =
      ((Complex.Gamma p*Complex.Gamma e)^(n+3)/
        ∏ i : Fin (n+3), Complex.Gamma (ell i.castSucc+p))*
      whittakerRightTrapezoidTransform (fun i ↦ ell i.castSucc) (b:ℂ) 1

/-- The shifted evaluation and the mixed beta evaluation are equivalent. -/
theorem whittakerShiftedBoundaryGammaEvaluation_iff_mixedBeta :
    WhittakerShiftedBoundaryGammaEvaluation ↔ WhittakerMixedBoundaryBetaEvaluation := by
  have hStep (n : ℕ) (ell : Fin (n+4) → ℂ) (hell : ∀ i, 0 < (ell i).re) (b : ℝ) (hb : 0 < b) :
      let e := ell (Fin.last (n+3))
      let a := 2*(b:ℂ)
      let p := e+a
      let T := whittakerRightTrapezoidTransform (fun i ↦ ell i.castSucc) (b:ℂ) 1
      (whittakerShiftedBoundaryPairing (n := n+1) ell b =
        ((Complex.Gamma p*Complex.Gamma e)^(n+3)/
          ∏ i : Fin (n+3), Complex.Gamma (ell i.castSucc+p))*T) ↔
        (whittakerMixedBoundaryRemainder (n := n+2) ell b 1 = Complex.Gamma p^(n+3)*
          (∏ i : Fin (n+3), Complex.betaIntegral (ell i.castSucc+a) e)*T) := by
    intro e a p T
    let g := ∏ i : Fin (n+3), Complex.Gamma (ell i.castSucc+a)
    let D := ∏ i : Fin (n+3), Complex.Gamma (ell i.castSucc+p)
    have ha : 0 < a.re := by
      unfold a
      rw [show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,Complex.ofReal_re]
      positivity
    have hi (i : Fin (n+3)) : 0 < (ell i.castSucc+a).re := by rw [Complex.add_re]; exact add_pos (hell _) ha
    have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero_of_re_pos (hi i)
    have hB (i : Fin (n+3)) : Complex.betaIntegral (ell i.castSucc+a) e =
        Complex.Gamma (ell i.castSucc+a)*Complex.Gamma e/Complex.Gamma (ell i.castSucc+p) := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (hi i) (hell _)]
      unfold p
      rw [add_right_comm (ell i.castSucc),add_assoc]
    have hProd : (∏ i : Fin (n+3), Complex.betaIntegral (ell i.castSucc+a) e) = g*Complex.Gamma e^(n+3)/D := by
      simp only [hB,prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,g,D]
    have hShift := whittakerMixedBoundaryRemainder_eq_shiftedWhittaker ell hb (r := 1) (by norm_num) hell
    change whittakerMixedBoundaryRemainder (n := n+2) ell b 1 = g*whittakerShiftedBoundaryPairing (n := n+1) ell b at hShift
    rw [hShift,hProd]
    have hFact : Complex.Gamma p^(n+3)*(g*Complex.Gamma e^(n+3)/D)*T =
      g*((Complex.Gamma p*Complex.Gamma e)^(n+3)/D*T) := by rw [mul_pow]; ring
    change (_ = (Complex.Gamma p*Complex.Gamma e)^(n+3)/D*T) ↔ g*_ = _
    rw [hFact]
    exact (mul_right_inj' hg).symm
  constructor
  · intro h n ell hell b hb
    exact (hStep n ell hell b hb).mp (h n ell hell b hb)
  · intro h n ell hell b hb
    exact (hStep n ell hell b hb).mpr (h n ell hell b hb)

theorem whittakerOddBoundaryIshiiStade_of_shiftedGammaEvaluation
    (h : WhittakerShiftedBoundaryGammaEvaluation) : WhittakerOddBoundaryIshiiStade :=
  whittakerOddBoundaryIshiiStade_of_mixedBetaEvaluation
    (whittakerShiftedBoundaryGammaEvaluation_iff_mixedBeta.mp h)

end HalfSpaceKPZ.Polymer
