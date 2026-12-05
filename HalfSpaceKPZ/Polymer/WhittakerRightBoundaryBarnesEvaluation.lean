module

public import HalfSpaceKPZ.Polymer.WhittakerRightBoundaryBarnesPin
public import HalfSpaceKPZ.Polymer.WhittakerRightBoundaryBarnesSpectral
public import HalfSpaceKPZ.Polymer.WhittakerPlancherel

/-! # All-width equal-parameter odd boundary Ishii–Stade evaluation -/

noncomputable section
public section

open Finset MeasureTheory
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private theorem whittakerOddBoundaryPairing_succ_unitRate {n : ℕ}
    (ell : Fin (n+2) → ℂ) (hell : ∀ i, 0 < (ell i).re) {b : ℝ} (hb : 0 < b)
    (hLower : ∀ w : Fin (n+1) → ℂ, (∀ i, 0 < (w i).re) →
      whittakerOddBoundaryPairing w (b:ℂ) 1 =
        (∏ i, Complex.Gamma (w i)^(n+1)*Complex.Gamma (w i+2*(b:ℂ))^(n+1)) /
          (∏ q ∈ spectrumPairs (n+1), Complex.Gamma (w q.1+w q.2+2*(b:ℂ)))) :
    whittakerOddBoundaryPairing ell (b:ℂ) 1 =
      (∏ i, Complex.Gamma (ell i)^(n+2)*Complex.Gamma (ell i+2*(b:ℂ))^(n+2)) /
        (∏ q ∈ spectrumPairs (n+2), Complex.Gamma (ell q.1+ell q.2+2*(b:ℂ))) := by
  obtain ⟨j,_,hj⟩ := exists_min_image (univ : Finset (Fin (n+2))) (fun i ↦ (ell i).re) univ_nonempty
  let c := (ell j).re/2
  have hc : 0 < c := by unfold c; linarith [hell j]
  have hcEll (i : Fin (n+2)) : c < (ell i).re := by
    exact (show c < (ell j).re by unfold c; linarith [hell j]).trans_le (hj i (mem_univ _))
  let L := whittakerBoundaryBarnesLeft ell c
  let R := whittakerBoundaryBarnesRight (n := n) b c
  have hL := memLp_whittakerBoundaryBarnesLeft ell c hcEll
  have hR := whittakerBoundaryBarnesRight_transform (n := n) hb hc
  have hPair := grskWhittakerPlancherel n L R hL hR.1
    (Filter.Eventually.of_forall fun ξ ↦
      ⟨(whittakerBoundaryBarnesLeft_transform ell hcEll ξ).1,(hR.2 ξ).1⟩)
  have hRReal (d : Fin (n+1) → ℝ) : conj (R d) = R d := conj_whittakerBoundaryBarnesRight b c d
  have hRT (ξ : Fin (n+1) → ℝ) : grskWhittakerTransform R ξ =
      (∏ i, Complex.Gamma (bwSpectralShift c ξ i)^(n+1)*Complex.Gamma
        (bwSpectralShift c ξ i+2*(b:ℂ))^(n+1)) /
        (∏ q ∈ spectrumPairs (n+1), Complex.Gamma
          (bwSpectralShift c ξ q.1+bwSpectralShift c ξ q.2+2*(b:ℂ))) := by
    have hPos (i : Fin (n+1)) : 0 < (bwSpectralShift c ξ i).re := by
      simpa [bwSpectralShift,Complex.mul_re] using hc
    change grskWhittakerTransform (whittakerBoundaryBarnesRight b c) ξ = _
    rw [(hR.2 ξ).2,← whittakerOddBoundaryPairing_eq_rightTransform_of_pos _ hb zero_lt_one hPos,
      hLower _ hPos]
  have hLT (ξ : Fin (n+1) → ℝ) : grskWhittakerTransform L (-ξ) =
      ∏ i, ∏ j, Complex.Gamma (ell i-bwSpectralShift c ξ j) := by
    simpa only [L,Pi.neg_apply,neg_neg] using (whittakerBoundaryBarnesLeft_transform ell hcEll (-ξ)).2
  have hSpectral :
      (∫ d, L d*conj (R d)) =
        (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*(b:ℂ))^(n+1)) /
          (∏ q ∈ spectrumPairs (n+2), Complex.Gamma (ell q.1+ell q.2+2*(b:ℂ))) := by
    rw [hPair,← integral_whittakerSklyaninMeasure_neg
      (fun ξ ↦ grskWhittakerTransform L ξ*conj (grskWhittakerTransform R ξ))]
    simp_rw [conj_grskWhittakerTransform_neg_of_real R hRReal,hLT,hRT]
    exact integral_whittakerBoundaryBarnesSpectral_eq_gamma ell hb hc hcEll
  rw [whittakerOddBoundaryPairing_eq_rightTransform_of_pos ell hb one_pos hell,
    rightTransform_eq_boundaryBarnesPairing ell b c hb hell]
  change (∏ i, Complex.Gamma (ell i+2*(b:ℂ)))*((∏ i, Complex.Gamma (ell i))*
    (∫ d, L d*conj (R d))) = _
  rw [hSpectral,← mul_div_assoc,← mul_div_assoc,← mul_assoc,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_succ' (Complex.Gamma (ell i)) (n+1),
    pow_succ' (Complex.Gamma (ell i+2*(b:ℂ))) (n+1)]
  ring

/-- The equal-parameter odd boundary Ishii–Stade identity holds for all
widths and all positive real parts in the stated domain. -/
theorem whittakerOddBoundaryIshiiStade : WhittakerOddBoundaryIshiiStade := by
  intro n
  induction n with
  | zero =>
    intro ell hell b hb
    rw [whittakerOddBoundaryPairing_rankOne_unitRate ell b hb (hell 0)]
    have hp : ((univ : Finset (Fin (0+1) × Fin (0+1))).filter (fun p ↦ p.1 < p.2)) = ∅ := by decide
    rw [hp,Finset.prod_empty,div_one,Fin.prod_univ_one (fun i ↦ Complex.Gamma (ell i)^(0+1)*
      Complex.Gamma (ell i+2*(b:ℂ))^(0+1))]
    simp only [Nat.zero_add,pow_one]
  | succ n ih =>
    intro ell hell b hb
    exact whittakerOddBoundaryPairing_succ_unitRate ell hell hb fun w hw ↦ ih w hw b hb

end HalfSpaceKPZ.Polymer
