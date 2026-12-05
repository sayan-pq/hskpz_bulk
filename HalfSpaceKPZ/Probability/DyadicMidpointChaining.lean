module

public import HalfSpaceKPZ.Probability.DyadicHolderChaining

/-! # Dyadic chaining from deviations from endpoint interpolation -/

noncomputable section
public section

open Real Set

namespace HalfSpaceKPZ

/-- Difference between a dyadic cell midpoint and its endpoint chord. -/
@[expose] def dyadicMidpointChordDefect (f : ℝ → ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  f (dyadicGridPoint (n+1) (2*k+1)) -
    (f (dyadicGridPoint n k)+f (dyadicGridPoint n (k+1)))/2

private theorem dyadicMidpointChaining_double (n : ℕ) (k : ℤ) :
    dyadicGridPoint (n+1) (2*k) = dyadicGridPoint n k := by
  unfold dyadicGridPoint
  push_cast
  rw [pow_succ]
  ring_nf

private theorem abs_left_half_le (a b m E D : ℝ) (h : |b-a| ≤ E) (hm : |m-(a+b)/2| ≤ D) :
    |m-a| ≤ E/2+D := by
  have ha : |(b-a)/2| ≤ E/2 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  calc
    |m-a| = |(b-a)/2+(m-(a+b)/2)| := by congr 1; ring
    _ ≤ |(b-a)/2|+|m-(a+b)/2| := abs_add_le _ _
    _ ≤ E/2+D := add_le_add ha hm

private theorem abs_right_half_le (a b m E D : ℝ) (h : |b-a| ≤ E) (hm : |m-(a+b)/2| ≤ D) :
    |b-m| ≤ E/2+D := by
  have ha : |(b-a)/2| ≤ E/2 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  calc
    |b-m| = |(b-a)/2+(-(m-(a+b)/2))| := by congr 1; ring
    _ ≤ |(b-a)/2|+|(-(m-(a+b)/2))| := abs_add_le _ _
    _ ≤ E/2+D := add_le_add ha (by rwa [abs_neg])

/-- Bounds on dyadic midpoint deviations control all dyadic neighboring
increments by iterating the two half-cell inequalities. -/
theorem dyadic_edges_le_of_chordDefect_le (f : ℝ → ℝ) {A B r : ℝ} (hr : 0 ≤ r)
    (hAB : B ≤ A*(r-1/2)) (hBase : dist (f 1) (f 0) ≤ A)
    (hMid : ∀ (n : ℕ) (k : ℤ), 0 ≤ k → k < ((2^n:ℕ):ℤ) →
      |dyadicMidpointChordDefect f n k| ≤ B*r^n) :
    ∀ (n : ℕ) (k : ℤ), 0 ≤ k → k < ((2^n:ℕ):ℤ) →
      dist (f (dyadicGridPoint n (k+1))) (f (dyadicGridPoint n k)) ≤ A*r^n := by
  intro n
  induction n with
  | zero =>
    intro k h₀ hk
    have e : k = 0 := by norm_num at hk; omega
    subst k
    simpa only [dyadicGridPoint,pow_zero,Int.cast_one,Int.cast_zero,zero_add,div_one,mul_one] using hBase
  | succ n ih =>
    intro k h₀ hk
    let j := k/2
    have hPow : ((2^(n+1):ℕ):ℤ) = 2*((2^n:ℕ):ℤ) := by
      exact_mod_cast (show (2:ℕ)^(n+1) = 2*2^n by rw [pow_succ,mul_comm])
    rw [hPow] at hk
    have hj₀ : 0 ≤ j := by dsimp [j]; omega
    have h_j : j < ((2^n:ℕ):ℤ) := by
      dsimp only [j]
      omega
    have h' := ih j hj₀ h_j
    rw [Real.dist_eq] at h'
    have hm := hMid n j hj₀ h_j
    have hR : (A*r^n)/2+B*r^n ≤ A*r^(n+1) := by
      have h := mul_le_mul_of_nonneg_right hAB (pow_nonneg hr n)
      rw [pow_succ]
      nlinarith only [h]
    have e : k = 2*j ∨ k = 2*j+1 := by dsimp [j]; omega
    rcases e with e|e
    · have ht : k+1 = 2*j+1 := by omega
      rw [ht,e,dyadicMidpointChaining_double,Real.dist_eq]
      exact (abs_left_half_le _ _ _ _ _ h' hm).trans hR
    · have ht : k+1 = 2*(j+1) := by omega
      rw [ht,e,dyadicMidpointChaining_double,Real.dist_eq]
      exact (abs_right_half_le _ _ _ _ _ h' hm).trans hR

/-- Midpoint chord defects with geometric decay give an explicit compact Hölder bound. -/
theorem dyadic_holder_bound_of_chordDefect_le (f : ℝ → ℝ) (hf : Continuous f) {A B α r : ℝ}
    (hA : 0 ≤ A) (hα : 0 < α) (hr : 0 < r) (hr₁ : r < 1) (hrα : r ≤ (1/2:ℝ)^α)
    (hAB : B ≤ A*(r-1/2)) (hBase : dist (f 1) (f 0) ≤ A)
    (hMid : ∀ (n : ℕ) (k : ℤ), 0 ≤ k → k < ((2^n:ℕ):ℤ) →
      |dyadicMidpointChordDefect f n k| ≤ B*r^n) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (f s) (f t) ≤ ((A+2*(A*r)/(1-r))*(2:ℝ)^α)*dist s t^α :=
  dyadic_holder_bound_of_continuous f hf hA hα hr hr₁ hrα
    (dyadic_edges_le_of_chordDefect_le f hr.le hAB hBase hMid)

end HalfSpaceKPZ
