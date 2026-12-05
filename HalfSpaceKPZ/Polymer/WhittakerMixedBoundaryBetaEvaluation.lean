module

public import HalfSpaceKPZ.Polymer.WhittakerRankThreeBoundary
public import HalfSpaceKPZ.Polymer.WhittakerBoundaryBetaRecurrence

/-! # The mixed beta evaluation sufficient for higher-rank Ishii–Stade -/

noncomputable section

public section

open Finset

namespace HalfSpaceKPZ.Polymer

/-- The unevaluated mixed boundary integral for a rank step into width at
least four, expressed as a beta factor for each old spectral parameter. -/
@[expose] def WhittakerMixedBoundaryBetaEvaluation : Prop :=
  ∀ n : ℕ, ∀ ell : Fin (n+4) → ℂ, (∀ i, 0 < (ell i).re) → ∀ b : ℝ, 0 < b →
    whittakerMixedBoundaryRemainder (n := n+2) ell b 1 =
      Complex.Gamma (ell (Fin.last (n+3))+2*(b:ℂ))^(n+3)*
        (∏ i : Fin (n+3), Complex.betaIntegral (ell i.castSucc+2*(b:ℂ)) (ell (Fin.last (n+3))))*
        whittakerRightTrapezoidTransform (fun i ↦ ell i.castSucc) (b:ℂ) 1

/-- The mixed beta evaluation yields the right profile recurrence. Widths
two and three are discharged by the scalar boundary integrals. -/
theorem whittakerRightBoundaryBetaRecurrence_of_mixedEvaluation
    (hMix : WhittakerMixedBoundaryBetaEvaluation) : WhittakerRightBoundaryBetaRecurrence := by
  intro n ell hell b hb
  rw [whittakerRightTrapezoidTransform_eq_mixedBoundaryRemainder ell hb (by norm_num) hell]
  simp only [Real.log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  cases n with
  | zero =>
    rw [whittakerMixedBoundaryRemainder_widthTwo ell hb (by norm_num) hell,
      whittakerRightTrapezoidTransform_rankOne _ _ (by norm_num) (hell 0),
      Fin.prod_univ_one,Fin.prod_univ_one]
    have ha : 0 < (ell 0+2*(b:ℂ)).re := by
      rw [show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,Complex.add_re,Complex.ofReal_re]
      linarith [hell 0]
    change _ = Complex.Gamma (ell 1)*Complex.Gamma (ell 1+2*(b:ℂ))^1*
      (Complex.Gamma (ell 0)*Complex.betaIntegral (ell 0+2*(b:ℂ)) (ell 1))*
      (Complex.exp (-ell 0*(Real.log 1:ℂ))*Complex.Gamma (ell 0))
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha (hell 1),add_right_comm (ell 0)]
    simp only [Real.log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,pow_one]
    rw [show Fin.last (0+1) = (1 : Fin 2) from rfl,
      show Fin.castSucc (0 : Fin (0+1)) = (0 : Fin 2) from rfl]
    ring
  | succ n =>
    cases n with
    | zero =>
      rw [whittakerMixedBoundaryRemainder_widthThree ell hell hb,prod_mul_distrib,
        show Fin.last (0+1+1) = (2 : Fin 3) from rfl]
      ring
    | succ n =>
      rw [hMix n ell hell b hb, prod_mul_distrib]
      ring

/-- The candidate higher-rank mixed evaluation is equivalent to the right
profile beta recurrence after cancellation of the nonzero Euler factors. -/
theorem whittakerMixedBoundaryBetaEvaluation_of_rightBoundaryBetaRecurrence
    (hR : WhittakerRightBoundaryBetaRecurrence) : WhittakerMixedBoundaryBetaEvaluation := by
  intro n ell hell b hb
  have h := hR (n+2) ell hell b hb
  rw [whittakerRightTrapezoidTransform_eq_mixedBoundaryRemainder ell hb (by norm_num) hell] at h
  simp only [Real.log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at h
  let e := ell (Fin.last (n+3))
  let g := ∏ i : Fin (n+3), Complex.Gamma (ell i.castSucc)
  have he : Complex.Gamma e ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (hell _)
  have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero_of_re_pos (hell i.castSucc)
  apply mul_left_cancel₀ (mul_ne_zero he hg)
  rw [h,prod_mul_distrib]
  ring

theorem whittakerOddBoundaryIshiiStade_of_mixedBetaEvaluation
    (hMix : WhittakerMixedBoundaryBetaEvaluation) : WhittakerOddBoundaryIshiiStade :=
  whittakerOddBoundaryIshiiStade_of_betaRecurrence
    (whittakerRightBoundaryBetaRecurrence_of_mixedEvaluation hMix)

end HalfSpaceKPZ.Polymer
