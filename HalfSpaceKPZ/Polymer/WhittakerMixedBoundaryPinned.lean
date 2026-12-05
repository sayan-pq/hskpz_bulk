module

public import HalfSpaceKPZ.Polymer.WhittakerTerminalRightBranching
public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundaryRate
public import HalfSpaceKPZ.Polymer.WhittakerTerminalShift

/-! # Pinning the terminal coordinate in the higher boundary integral -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The common-rate deformation can be expressed directly in the old
Whittaker width, with its terminal coordinate pinned at `r+exp h`. -/
theorem whittakerMixedBoundaryRemainder_eq_pinnedRate {n : ℕ} (ell : Fin (n+3) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let a := 2*(b:ℂ)
    let p := ell (Fin.last (n+2))+a
    let ρ (i : Fin (n+2)) := -ell i.castSucc-a
    let Y := Fin (n+1) → ℝ
    let X := Fin (n+2) → ℝ
    let S (h : ℝ) := r+exp h
    let U (h : ℝ) (u : Y) := Fin.snoc (α := fun _ ↦ ℝ) u (log (S h))
    let Q (w z : X) := whittakerBaxterKernel p (whittakerLogCoordinates w) (whittakerLogCoordinates z)
    let L (w : X) (v : Y) := whittakerGiventalLink a (whittakerLogCoordinates w) (whittakerLogCoordinates v)
    let H := whittakerRightBoundaryInner n a r
    whittakerMixedBoundaryRemainder (n := n+1) ell b r =
      (∏ i : Fin (n+2), Complex.Gamma (ell i.castSucc+a))*
        ∫ h : ℝ, ∫ u : Y, Complex.exp (p*((h-log (S h):ℝ):ℂ))*
          grskComplexWhittakerIntegral ρ (fun i ↦ -U h u i)*
            (∫ w : X, Q w (U h u)*(∫ v : Y, L w v*H v)) := by
  intro a p ρ Y X S U Q L H
  let W (x : X) := grskComplexWhittakerIntegral ρ (fun i ↦ -x i)
  let B (s : ℝ) (x : X) := whittakerTerminalLaplace s (whittakerLogCoordinates x)
  let L₀ (k : ℂ) (x : X) (v : Y) := whittakerGiventalLink k (whittakerLogCoordinates x) (whittakerLogCoordinates v)
  let R (w : X) := ∫ v : Y, L w v*H v
  let c := ∏ i : Fin (n+2), Complex.Gamma (ell i.castSucc+a)
  have ha : ((2*b:ℝ):ℂ) = a := by unfold a; push_cast; ring
  have hs (h : ℝ) : 0 < S h := add_pos hr (exp_pos _)
  have hρ (i : Fin (n+2)) : (ρ i).re < 0 := by
    simp only [ρ,Complex.sub_re,Complex.neg_re]
    rw [← ha,Complex.ofReal_re]
    linarith [hell i.castSucc]
  have hp : 2*b < p.re := by
    unfold p
    rw [Complex.add_re,← ha,Complex.ofReal_re]
    linarith [hell (Fin.last (n+2))]
  have hΓ : (∏ i : Fin (n+2), Complex.Gamma (-ρ i)) = c := by
    unfold c
    apply prod_congr rfl
    intro i _
    congr 1
    unfold ρ
    ring
  have hLeft (h : ℝ) (u : Y) : (∫ x : X, B (S h) x*W x*L₀ 0 x u) = c*W (U h u) := by
    have hl := integral_whittakerTerminalGivental_zero_grskWhittaker ρ hρ (hs h) u
    rw [hΓ] at hl
    change (∫ x : X, B (S h) x*L₀ 0 x u*W x) = _ at hl
    have he (x : X) : B (S h) x*W x*L₀ 0 x u = B (S h) x*L₀ 0 x u*W x := by ring
    simp_rw [he]
    exact hl
  have hRight (h : ℝ) (u : Y) : (∫ x : X, B (S h) x*R x*L₀ (-p) x u) =
      Complex.exp (-p*(log (S h):ℂ))*(∫ w : X, Q w (U h u)*R w) := by
    have hl := integral_whittakerTerminalGivental_rightBoundary p (show 0 < 2*b by positivity)
      (hs h) hr.le hp u
    rw [ha] at hl
    change (∫ x : X, B (S h) x*L₀ (-p) x u*R x) = _ at hl
    have he (x : X) : B (S h) x*R x*L₀ (-p) x u = B (S h) x*L₀ (-p) x u*R x := by ring
    simp_rw [he]
    exact hl
  rw [whittakerMixedBoundaryRemainder_eq_commonRatePairing ell hb hr hell]
  change (∫ h : ℝ, ∫ u : Y, Complex.exp (p*(h:ℂ)) *
    (∫ x : X, B (S h) x*W x*L₀ 0 x u)*(∫ x : X, B (S h) x*R x*L₀ (-p) x u)) = _
  simp_rw [hLeft,hRight]
  have hE (h : ℝ) (u : Y) : Complex.exp (p*(h:ℂ))*(c*W (U h u))*
        (Complex.exp (-p*(log (S h):ℂ))*(∫ w : X, Q w (U h u)*R w)) =
      c*(Complex.exp (p*((h-log (S h):ℝ):ℂ))*W (U h u)*(∫ w : X, Q w (U h u)*R w)) := by
    have he : Complex.exp (p*(h:ℂ))*Complex.exp (-p*(log (S h):ℂ)) =
        Complex.exp (p*((h-log (S h):ℝ):ℂ)) := by
      rw [← Complex.exp_add,Complex.ofReal_sub]
      congr 1
      ring
    rw [← he]
    ring
  simp_rw [hE,integral_const_mul]
  rfl

/-- Equivalently the entire effect of the auxiliary rate is a shift of
the last positive argument of the old Whittaker function. -/
theorem whittakerMixedBoundaryRemainder_eq_shiftedWhittaker {n : ℕ} (ell : Fin (n+3) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    let a := 2*(b:ℂ)
    let p := ell (Fin.last (n+2))+a
    let ρ (i : Fin (n+2)) := -ell i.castSucc-a
    let Y := Fin (n+1) → ℝ
    let X := Fin (n+2) → ℝ
    let U (h : ℝ) (u : Y) := Fin.snoc (α := fun _ ↦ ℝ) u h
    let Q (w z : X) := whittakerBaxterKernel p (whittakerLogCoordinates w) (whittakerLogCoordinates z)
    whittakerMixedBoundaryRemainder (n := n+1) ell b r =
      (∏ i : Fin (n+2), Complex.Gamma (ell i.castSucc+a))*
        ∫ h : ℝ, ∫ u : Y, grskComplexWhittakerIntegral ρ (fun i ↦ -U (log (r+exp h)) u i)*
          (∫ w : X, Q w (U h u)*whittakerRightTrapezoidProfile (n+1) a r w) := by
  intro a p ρ Y X U Q
  let S (h : ℝ) := r+exp h
  let E (h : ℝ) := Complex.exp (p*((h-log (S h):ℝ):ℂ))
  let W (x : X) := grskComplexWhittakerIntegral ρ (fun i ↦ -x i)
  let L (w : X) (v : Y) := whittakerGiventalLink a (whittakerLogCoordinates w) (whittakerLogCoordinates v)
  let H := whittakerRightBoundaryInner n a r
  let R (w : X) := ∫ v : Y, L w v*H v
  let P := whittakerRightTrapezoidProfile (n+1) a r
  rw [whittakerMixedBoundaryRemainder_eq_pinnedRate ell hb hr hell]
  have hInt (h : ℝ) (u : Y) : E h*W (U (log (S h)) u)*(∫ w : X, Q w (U (log (S h)) u)*R w) =
      W (U (log (S h)) u)*(∫ w : X, Q w (U h u)*P w) := by
    rw [mul_assoc,mul_left_comm (E h) (W (U (log (S h)) u)),← integral_const_mul]
    congr 1
    apply integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hh := whittakerBaxter_shift_terminal_output p hr.le h u w
    change E h*Q w (U (log (S h)) u) = whittakerTerminalLaplace r (whittakerLogCoordinates w)*Q w (U h u) at hh
    rw [← mul_assoc,hh]
    have hP : P w = whittakerTerminalLaplace r (whittakerLogCoordinates w)*R w := rfl
    rw [hP]
    ring
  change (∏ i : Fin (n+2), Complex.Gamma (ell i.castSucc+a))*
    (∫ h : ℝ, ∫ u : Y, E h*W (U (log (S h)) u)*(∫ w : X, Q w (U (log (S h)) u)*R w)) = _
  simp_rw [hInt]
  rfl

end HalfSpaceKPZ.Polymer
