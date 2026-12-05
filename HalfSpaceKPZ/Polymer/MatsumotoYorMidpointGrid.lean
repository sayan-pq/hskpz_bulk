module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Exact midpoint discretization of the Matsumoto–Yor shift -/

noncomputable section
public section

open Real

namespace HalfSpaceKPZ.Polymer

/-- The midpoint exponential mass attaches one driving value to each
endpoint of an interval. -/
@[expose] def matsumotoYorMidpointMass (d p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, d i * exp (p i + p (i+1))

/-- The midpoint shift uses the same logarithmic shift as the continuous
path transform. -/
@[expose] def matsumotoYorMidpointShift (d p : ℕ → ℝ) (c : ℝ) (i : ℕ) : ℝ :=
  p i - log (1 + c*matsumotoYorMidpointMass d p i)

theorem matsumotoYorMidpointMass_succ (d p : ℕ → ℝ) (n : ℕ) :
    matsumotoYorMidpointMass d p (n+1) =
      matsumotoYorMidpointMass d p n + d n*exp (p n+p (n+1)) :=
  Finset.sum_range_succ _ _

theorem matsumotoYorMidpointMass_nonneg (d p : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) :
    0 ≤ matsumotoYorMidpointMass d p n := by
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (exp_pos _).le

/-- The midpoint shift changes the mass by the exact fractional-linear map
at every grid endpoint. -/
theorem matsumotoYorMidpointMass_shift (d p : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (h : ∀ i ≤ n, 0 < 1 + c*matsumotoYorMidpointMass d p i) :
    matsumotoYorMidpointMass d (matsumotoYorMidpointShift d p c) n =
      matsumotoYorMidpointMass d p n / (1 + c*matsumotoYorMidpointMass d p n) := by
  induction n with
  | zero => simp [matsumotoYorMidpointMass]
  | succ n ih =>
    let A := matsumotoYorMidpointMass d p n
    let B := matsumotoYorMidpointMass d p (n+1)
    have hA : 0 < 1+c*A := h n (Nat.le_succ n)
    have hB : 0 < 1+c*B := h (n+1) le_rfl
    have hB' : B = A+d n*exp (p n+p (n+1)) := matsumotoYorMidpointMass_succ d p n
    rw [matsumotoYorMidpointMass_succ,ih (fun i hi ↦ h i (hi.trans (Nat.le_succ n)))]
    change A/(1+c*A)+d n*exp (matsumotoYorMidpointShift d p c n+
      matsumotoYorMidpointShift d p c (n+1)) = B/(1+c*B)
    have hExp : exp (matsumotoYorMidpointShift d p c n+matsumotoYorMidpointShift d p c (n+1)) =
        exp (p n+p (n+1))/((1+c*A)*(1+c*B)) := by
      change exp ((p n-log (1+c*A))+(p (n+1)-log (1+c*B))) = _
      rw [show (p n-log (1+c*A))+(p (n+1)-log (1+c*B)) =
        (p n+p (n+1))-log (1+c*A)-log (1+c*B) by ring,
        exp_sub,exp_sub,exp_log hA,exp_log hB]
      field_simp
    rw [hExp]
    apply mul_right_cancel₀ (mul_ne_zero hA.ne' hB.ne')
    have hLeft : (A/(1+c*A)+d n*(exp (p n+p (n+1))/((1+c*A)*(1+c*B))))*
        ((1+c*A)*(1+c*B)) = A*(1+c*B)+d n*exp (p n+p (n+1)) := by
      field_simp [show 1+A*c ≠ 0 by simpa only [mul_comm A c] using hA.ne']
    have hRight : B/(1+c*B) * ((1+c*A)*(1+c*B)) = B*(1+c*A) := by
      field_simp [show 1+B*c ≠ 0 by simpa only [mul_comm B c] using hB.ne']
    rw [hLeft,hRight,hB']
    ring

/-- The positive and negative midpoint shifts are inverse under the exact
stopped positivity condition. -/
theorem matsumotoYorMidpointShift_inverse (d p : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (h : ∀ i ≤ n, 0 < 1 + c*matsumotoYorMidpointMass d p i) :
    matsumotoYorMidpointShift d (matsumotoYorMidpointShift d p c) (-c) n = p n := by
  let A := matsumotoYorMidpointMass d p n
  have hA : 0 < 1+c*A := h n le_rfl
  have hInv : 1 + -c * (A / (1+c*A)) = (1+c*A)⁻¹ := by
    field_simp [hA.ne']
    ring
  change p n-log (1+c*A)-log
    (1 + -c * matsumotoYorMidpointMass d (matsumotoYorMidpointShift d p c) n) = p n
  rw [matsumotoYorMidpointMass_shift d p c n h]
  change p n-log (1+c*A)-log (1 + -c * (A/(1+c*A))) = p n
  rw [hInv,log_inv]
  ring

end HalfSpaceKPZ.Polymer
