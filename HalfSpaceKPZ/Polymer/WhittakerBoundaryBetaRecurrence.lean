module

public import HalfSpaceKPZ.Polymer.WhittakerOddBoundaryAbsolute
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # A scalar beta recurrence sufficient for the right boundary transform -/

noncomputable section

public section

open Finset

namespace HalfSpaceKPZ.Polymer

/-- The right-boundary transform at unit rate can be evaluated using a
single beta factor per old spectral variable in its rank step. -/
@[expose] def WhittakerRightBoundaryBetaRecurrence : Prop :=
  ∀ n : ℕ, ∀ ell : Fin (n+2) → ℂ, (∀ i, 0 < (ell i).re) →
    ∀ b : ℝ, 0 < b →
      whittakerRightTrapezoidTransform ell (b:ℂ) 1 =
        Complex.Gamma (ell (Fin.last (n+1)))*
          Complex.Gamma (ell (Fin.last (n+1))+2*(b:ℂ))^(n+1)*
            (∏ i : Fin (n+1), Complex.Gamma (ell i.castSucc)*
              Complex.betaIntegral (ell i.castSucc+2*(b:ℂ)) (ell (Fin.last (n+1))))*
        whittakerRightTrapezoidTransform (fun i ↦ ell i.castSucc) (b:ℂ) 1

private theorem prod_increasing_pairs_append {n : ℕ} (F : Fin (n+1) → Fin (n+1) → ℂ) :
    (∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2), F p.1 p.2) =
      (∏ i : Fin n, F i.castSucc (Fin.last n)) *
        (∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), F p.1.castSucc p.2.castSucc) := by
  classical
  simp only [prod_filter,Fintype.prod_prod_type]
  rw [Fin.prod_univ_castSucc (fun i : Fin (n+1) ↦ ∏ j : Fin (n+1), if i < j then F i j else 1)]
  have h0 : (∏ j : Fin (n+1), if Fin.last n < j then F (Fin.last n) j else 1) = 1 := by
    apply prod_eq_one
    intro j _
    exact ite_eq_right (Fin.le_last j).not_gt
  rw [h0,mul_one]
  have hi (i : Fin n) :
      (∏ j : Fin (n+1), if i.castSucc < j then F i.castSucc j else 1) =
        (∏ j : Fin n, if i < j then F i.castSucc j.castSucc else 1)*F i.castSucc (Fin.last n) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,ite_true]
  simp_rw [hi,prod_mul_distrib]
  exact mul_comm _ _

/-- The proposed beta recurrence gives the stated Gamma product by rank
induction, with the initial width supplied by the scalar Euler integral. -/
theorem whittakerRightTrapezoidTransform_unit_eq_gamma_of_betaRecurrence
    (hR : WhittakerRightBoundaryBetaRecurrence) (n : ℕ) (ell : Fin (n+1) → ℂ)
    (hell : ∀ i, 0 < (ell i).re) (b : ℝ) (hb : 0 < b) :
    whittakerRightTrapezoidTransform ell (b:ℂ) 1 =
      (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*(b:ℂ))^n) /
        (∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2),
          Complex.Gamma (ell p.1+ell p.2+2*(b:ℂ))) := by
  induction n with
  | zero =>
    rw [whittakerRightTrapezoidTransform_rankOne ell _ (by norm_num) (hell 0)]
    simp only [Real.log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,pow_zero,mul_one,
      Nat.zero_add,pow_one]
    have hNum : (∏ i : Fin (0+1), Complex.Gamma (ell i)) = Complex.Gamma (ell 0) :=
      Fin.prod_univ_one (fun i ↦ Complex.Gamma (ell i))
    have hDen : (∏ p ∈ univ.filter (fun p : Fin (0+1) × Fin (0+1) ↦ p.1 < p.2),
        Complex.Gamma (ell p.1+ell p.2+2*(b:ℂ))) = 1 := by
      apply prod_eq_one
      intro p hp
      have hlt := (mem_filter.mp hp).2
      have hh := p.2.isLt
      omega
    rw [hNum,hDen,div_one]
  | succ n ih =>
    let a := 2*(b:ℂ)
    let l := ell (Fin.last (n+1))
    let G (i : Fin (n+2)) := Complex.Gamma (ell i)
    let H (i : Fin (n+2)) := Complex.Gamma (ell i+a)
    let f (i j : Fin (n+2)) := Complex.Gamma (ell i+ell j+a)
    let D := ∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2), f p.1.castSucc p.2.castSucc
    let A := ∏ i : Fin (n+1), f i.castSucc (Fin.last (n+1))
    have ha : 0 < a.re := by
      unfold a
      rw [show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,Complex.ofReal_re]
      positivity
    have hEta (i : Fin (n+2)) : 0 < (ell i+a).re := by
      rw [Complex.add_re]
      exact add_pos (hell i) ha
    have hF (i j : Fin (n+2)) : f i j ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      simp only [Complex.add_re]
      linarith [hell i,hell j]
    have hA : A ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hF i.castSucc _
    have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hF i.1.castSucc i.2.castSucc
    have hBeta :
        (∏ i : Fin (n+1), G i.castSucc*Complex.betaIntegral (ell i.castSucc+a) l) =
          (∏ i : Fin (n+1), G i.castSucc*H i.castSucc)*(G (Fin.last (n+1)))^(n+1)/A := by
      have hB (i : Fin (n+1)) :
          Complex.betaIntegral (ell i.castSucc+a) l =
            H i.castSucc * G (Fin.last (n+1))/f i.castSucc (Fin.last (n+1)) := by
        rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (hEta _) (hell _)]
        unfold G H f
        rw [add_right_comm (ell i.castSucc)]
      simp only [hB,← mul_div_assoc,prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      unfold A
      ring
    have hPi : (∏ i : Fin (n+1), G i.castSucc^(n+1+1)*H i.castSucc^(n+1)) =
        (∏ i : Fin (n+1), G i.castSucc*H i.castSucc)*
          (∏ i : Fin (n+1), G i.castSucc^(n+1)*H i.castSucc^n) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      simp only [pow_succ]
      ring
    have hRstep := hR n ell hell b hb
    have hInd := ih (fun i ↦ ell i.castSucc) (fun i ↦ hell i.castSucc)
    change _ = (∏ i, G i^(n+1+1)*H i^(n+1)) /
      (∏ p ∈ univ.filter (fun p : Fin (n+2) × Fin (n+2) ↦ p.1 < p.2), f p.1 p.2)
    rw [hRstep,hInd,prod_increasing_pairs_append f,
      Fin.prod_univ_castSucc (fun i : Fin (n+2) ↦ G i^(n+1+1)*H i^(n+1))]
    change G (Fin.last (n+1))*H (Fin.last (n+1))^(n+1)*
        (∏ i : Fin (n+1), G i.castSucc*Complex.betaIntegral (ell i.castSucc+a) l) *
        ((∏ i : Fin (n+1), G i.castSucc^(n+1)*H i.castSucc^n)/D) =
      (∏ i : Fin (n+1), G i.castSucc^(n+1+1)*H i.castSucc^(n+1))*
        (G (Fin.last (n+1))^(n+1+1)*H (Fin.last (n+1))^(n+1))/(A*D)
    rw [hBeta,hPi]
    field_simp [hA,hD]
    rw [pow_succ (G (Fin.last (n+1))) (n+1)]
    ring

/-- It suffices to prove the beta recurrence to obtain the
equal-parameter Ishii–Stade pairing in every width. -/
theorem whittakerOddBoundaryIshiiStade_of_betaRecurrence (hR : WhittakerRightBoundaryBetaRecurrence) :
    WhittakerOddBoundaryIshiiStade := by
  unfold WhittakerOddBoundaryIshiiStade
  intro n ell hell b hb
  rw [whittakerOddBoundaryPairing_eq_rightTransform_of_pos ell hb (by norm_num) hell,
    whittakerRightTrapezoidTransform_unit_eq_gamma_of_betaRecurrence hR n ell hell b hb,← mul_div_assoc,
    ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [pow_succ (Complex.Gamma (ell i+2*(b:ℂ))) n]
  ring

end HalfSpaceKPZ.Polymer
