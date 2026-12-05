module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterBoundary

/-! # Odd-orthogonal Givental coordinates for the right trapezoid boundary -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- The positive vector represented by logarithmic coordinates. -/
@[expose] def whittakerLogCoordinates {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.exp (x i)

/-- The boundary potential at the final entry of a positive row. -/
@[expose] def whittakerTerminalLaplace {n : ℕ} (r : ℝ) (x : Fin (n+1) → ℝ) : ℂ :=
  Complex.exp ((-r/x (Fin.last n):ℝ):ℂ)

/-- The product character of a row in logarithmic coordinates. -/
@[expose] def whittakerLogCharacter {n : ℕ} (a : ℂ) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (a*((∑ i, x i):ℝ))

/-- The right trapezoid boundary, with one boundary row per rank. -/
@[expose] def whittakerRightTrapezoidProfile :
    (n : ℕ) → ℂ → ℝ → (Fin (n+1) → ℝ) → ℂ
  | 0,a,r,x => whittakerTerminalLaplace r (whittakerLogCoordinates x) * whittakerLogCharacter a x
  | n+1,a,r,x => whittakerTerminalLaplace r (whittakerLogCoordinates x) *
      ∫ v : Fin (n+1) → ℝ, whittakerGiventalLink a (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
        ∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel 0 (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
          whittakerRightTrapezoidProfile n a r w

/-- Move the product character from the rank links to the same-width links. -/
@[expose] def whittakerNormalizedRightBoundary :
    (n : ℕ) → ℂ → ℝ → (Fin (n+1) → ℝ) → ℂ
  | 0,_,r,x => whittakerTerminalLaplace r (whittakerLogCoordinates x)
  | n+1,a,r,x => whittakerTerminalLaplace r (whittakerLogCoordinates x) *
      ∫ v : Fin (n+1) → ℝ, whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
        ∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel a (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
          whittakerNormalizedRightBoundary n a r w

private theorem whittakerGiventalLink_log_gauge {n : ℕ} (a : ℂ) (x : Fin (n+1) → ℝ) (v : Fin n → ℝ) :
    whittakerGiventalLink a (whittakerLogCoordinates x) (whittakerLogCoordinates v) =
      whittakerLogCharacter a x * whittakerLogCharacter (-a) v *
        whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates v) := by
  simp only [whittakerLogCharacter,whittakerGiventalLink,whittakerLogCoordinates,Real.log_exp,
    Complex.ofReal_sub,zero_mul,zero_sub,← Complex.exp_add]
  congr 1
  ring

private theorem whittakerBaxterKernel_log_gauge {n : ℕ} (a : ℂ) (v w : Fin n → ℝ) :
    whittakerBaxterKernel a (whittakerLogCoordinates v) (whittakerLogCoordinates w) =
      whittakerLogCharacter (-a) v * whittakerLogCharacter a w *
        whittakerBaxterKernel 0 (whittakerLogCoordinates v) (whittakerLogCoordinates w) := by
  simp only [whittakerLogCharacter,whittakerBaxterKernel,whittakerLogCoordinates,Real.log_exp,
    Complex.ofReal_sub,zero_mul,zero_sub,← Complex.exp_add]
  congr 1
  ring

theorem whittakerRightTrapezoidProfile_eq_character (n : ℕ) (a : ℂ) (r : ℝ)
    (x : Fin (n+1) → ℝ) :
    whittakerRightTrapezoidProfile n a r x =
      whittakerLogCharacter a x * whittakerNormalizedRightBoundary n a r x := by
  induction n with
  | zero =>
    simp only [whittakerRightTrapezoidProfile,whittakerNormalizedRightBoundary,mul_comm]
  | succ n ih =>
    simp only [whittakerRightTrapezoidProfile,whittakerNormalizedRightBoundary]
    simp_rw [ih]
    have hI (v : Fin (n+1) → ℝ) :
        whittakerLogCharacter (-a) v *
            (∫ w : Fin (n+1) → ℝ,
              whittakerBaxterKernel 0 (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
                (whittakerLogCharacter a w * whittakerNormalizedRightBoundary n a r w)) =
          ∫ w : Fin (n+1) → ℝ,
            whittakerBaxterKernel a (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
              whittakerNormalizedRightBoundary n a r w := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun w ↦ ?_
      change _ = whittakerBaxterKernel a (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
        whittakerNormalizedRightBoundary n a r w
      rw [whittakerBaxterKernel_log_gauge a v w]
      ring
    simp_rw [whittakerGiventalLink_log_gauge a x]
    have hI₂ (v : Fin (n+1) → ℝ) :
        (whittakerLogCharacter a x*whittakerLogCharacter (-a) v*
          whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates v)) *
          (∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel 0
            (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
              (whittakerLogCharacter a w*whittakerNormalizedRightBoundary n a r w)) =
        whittakerLogCharacter a x *
          (whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates v)*
            ∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel a
              (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
                whittakerNormalizedRightBoundary n a r w) := by
      rw [← hI]
      ring
    simp_rw [hI₂,integral_const_mul]
    ring

/-- The odd-orthogonal boundary in the equal-parameter case.
The final same-width link puts the type character on the intermediate row. -/
@[expose] def whittakerOddOrthogonalBoundary (n : ℕ) (b : ℂ) (r : ℝ)
    (x : Fin (n+1) → ℝ) : ℂ :=
  whittakerLogCharacter b x *
    ∫ z : Fin (n+1) → ℝ, whittakerBaxterKernel (2*b) (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
      whittakerNormalizedRightBoundary n (2*b) r z

private theorem character_mul_baxter {n : ℕ} (b : ℂ) (x z : Fin n → ℝ) :
    whittakerLogCharacter b x *
      whittakerBaxterKernel (2*b) (whittakerLogCoordinates x) (whittakerLogCoordinates z) =
        whittakerLogCharacter (2*b) z * whittakerLogCharacter (-b) x *
          whittakerBaxterKernel 0 (whittakerLogCoordinates x) (whittakerLogCoordinates z) := by
  rw [whittakerBaxterKernel_log_gauge]
  simp only [whittakerLogCharacter,← Complex.exp_add,← mul_assoc]
  congr 1
  congr 1
  ring

/-- The rank-one orthogonal boundary consists of one auxiliary coordinate.
Its spectral character has twice the coefficient there. -/
theorem whittakerOddOrthogonalBoundary_zero_eq (b : ℂ) (r : ℝ) (x : Fin 1 → ℝ) :
    whittakerOddOrthogonalBoundary 0 b r x =
      ∫ z : Fin 1 → ℝ, whittakerLogCharacter (2*b) z * whittakerLogCharacter (-b) x *
        whittakerBaxterKernel 0 (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
        whittakerTerminalLaplace r (whittakerLogCoordinates z) := by
  unfold whittakerOddOrthogonalBoundary whittakerNormalizedRightBoundary
  rw [← integral_const_mul]
  simp only [← mul_assoc,character_mul_baxter]

/-- The rank step has character b times twice the intermediate log sum
minus the two outer log sums. -/
theorem whittakerOddOrthogonalBoundary_succ_eq (n : ℕ) (b : ℂ) (r : ℝ)
    (x : Fin (n+2) → ℝ) :
    whittakerOddOrthogonalBoundary (n+1) b r x =
      ∫ z : Fin (n+2) → ℝ,
        whittakerLogCharacter (2*b) z * whittakerLogCharacter (-b) x *
          whittakerBaxterKernel 0 (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
          whittakerTerminalLaplace r (whittakerLogCoordinates z) *
          ∫ y : Fin (n+1) → ℝ, whittakerLogCharacter (-b) y *
            whittakerGiventalLink 0 (whittakerLogCoordinates z) (whittakerLogCoordinates y) *
            whittakerOddOrthogonalBoundary n b r y := by
  unfold whittakerOddOrthogonalBoundary
  conv_lhs => rw [← integral_const_mul]
  simp only [whittakerNormalizedRightBoundary]
  apply integral_congr_ae
  refine ae_of_all _ fun z ↦ ?_
  have hI (y : Fin (n+1) → ℝ) :
      whittakerLogCharacter (-b) y * whittakerGiventalLink 0
        (whittakerLogCoordinates z) (whittakerLogCoordinates y) *
        (whittakerLogCharacter b y *
          ∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel (2*b)
            (whittakerLogCoordinates y) (whittakerLogCoordinates w) *
              whittakerNormalizedRightBoundary n (2*b) r w) =
      whittakerGiventalLink 0 (whittakerLogCoordinates z) (whittakerLogCoordinates y) *
        ∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel (2*b)
          (whittakerLogCoordinates y) (whittakerLogCoordinates w) *
            whittakerNormalizedRightBoundary n (2*b) r w := by
    have hCancel : whittakerLogCharacter (-b) y * whittakerLogCharacter b y = 1 := by
      simp only [whittakerLogCharacter,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
    calc
      _ = (whittakerLogCharacter (-b) y * whittakerLogCharacter b y) *
          (whittakerGiventalLink 0 (whittakerLogCoordinates z) (whittakerLogCoordinates y) *
            ∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel (2*b)
              (whittakerLogCoordinates y) (whittakerLogCoordinates w) *
                whittakerNormalizedRightBoundary n (2*b) r w) := by ring
      _ = _ := by rw [hCancel,one_mul]
  simp_rw [hI,← mul_assoc,character_mul_baxter]

end HalfSpaceKPZ.Polymer
