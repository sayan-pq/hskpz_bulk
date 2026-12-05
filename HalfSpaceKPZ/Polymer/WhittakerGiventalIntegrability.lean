module

public import HalfSpaceKPZ.Polymer.WhittakerGiventalPatternBounds

/-! # Absolute integrability of logarithmic Givental patterns -/

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private theorem abs_log_grskDiagonalProduct_le {n : ℕ} (T : GRSKRectangle (n+1) (n+1))
    {A : ℝ} (hA : 0 ≤ A) (hD : ∀ i, |log (T (i,i)).val| ≤ A)
    (j : Fin (n+1)) {k : ℕ} (hk : k ≤ n+1) :
    |log (grskDiagonalProduct T (Fin.last n) j k)| ≤
      ((n:ℝ)+1)*(A+(n:ℝ)*log (1+grskLowerEnergy T)) := by
  let R := A+(n:ℝ)*log (1+grskLowerEnergy T)
  have hR : 0 ≤ R := add_nonneg hA (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by
    linarith [grskLowerEnergy_nonneg T])))
  have hBound (r : ℕ) : |log (T (grskDiagonalCell (Fin.last n) j r)).val| ≤ R := by
    have h : (grskDiagonalCell (Fin.last n) j r).2 ≤ (grskDiagonalCell (Fin.last n) j r).1 := by
      change j.val-r ≤ n-r
      exact Nat.sub_le_sub_right (Nat.le_of_lt_succ j.isLt) r
    exact abs_log_grskLower_entry_le T hA hD ⟨_,h⟩
  unfold grskDiagonalProduct
  rw [Real.log_prod (fun r _ ↦ (T _).property.ne')]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r _ ↦ hBound r)).trans ?_)
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hR

private theorem abs_log_grskColumnType_le {n : ℕ} (T : GRSKRectangle (n+1) (n+1))
    {A : ℝ} (hA : 0 ≤ A) (hD : ∀ i, |log (T (i,i)).val| ≤ A) (j : Fin (n+1)) :
    |log (grskColumnType T j)| ≤ 2*((n:ℝ)+1)*(A+(n:ℝ)*log (1+grskLowerEnergy T)) := by
  have hp (i : Fin (n+1)) (k : ℕ) : 0 < grskDiagonalProduct T (Fin.last n) i k :=
    prod_pos fun p _ ↦ (T _).property
  have hBound (i : Fin (n+1)) :
      |log (grskDiagonalProduct T (Fin.last n) i (min n i.val+1))| ≤
        ((n:ℝ)+1)*(A+(n:ℝ)*log (1+grskLowerEnergy T)) :=
    abs_log_grskDiagonalProduct_le T hA hD i (Nat.add_le_add_right (min_le_left _ _) 1)
  unfold grskColumnType
  split_ifs with hi
  · rw [div_one]
    have hR : 0 ≤ A+(n:ℝ)*log (1+grskLowerEnergy T) := add_nonneg hA (mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by linarith [grskLowerEnergy_nonneg T])))
    exact (hBound j).trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hR])
  · rw [Real.log_div (hp _ _).ne' (hp _ _).ne']
    have h := abs_sub_le (log (grskDiagonalProduct T (Fin.last n) j (min n j.val+1))) 0
      (log (grskDiagonalProduct T (Fin.last n) (previousIndex j) (min n (previousIndex j).val+1)))
    simp only [sub_zero,zero_sub,abs_neg] at h
    exact h.trans (by linarith [hBound j,hBound (previousIndex j)])

/-- The real part of any complex Whittaker exponent is bounded by an
affine logarithmic correction to the negative triangular energy. -/
theorem re_grskComplexSpectralPatternExponent_le {n : ℕ} (β : Fin (n+1) → ℂ)
    (T : GRSKRectangle (n+1) (n+1)) {A : ℝ} (hA : 0 ≤ A) (hD : ∀ i, |log (T (i,i)).val| ≤ A) :
    (grskComplexSpectralPatternExponent β T).re ≤ -grskLowerEnergy T +
      (2*((n:ℝ)+1)*(∑ i, |(β i).re|))*(A+(n:ℝ)*log (1+grskLowerEnergy T)) := by
  have hSum : -(∑ i, (β i).re*log (grskColumnType T i)) ≤
      (2*((n:ℝ)+1)*(∑ i, |(β i).re|))*(A+(n:ℝ)*log (1+grskLowerEnergy T)) := by
    simp_rw [← sum_neg_distrib]
    calc
      _ ≤ ∑ i, |(β i).re| * (2*((n:ℝ)+1)*(A+(n:ℝ)*log (1+grskLowerEnergy T))) := by
        apply sum_le_sum
        intro i _
        exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr; exact abs_log_grskColumnType_le T hA hD i)
      _ = _ := by rw [← sum_mul]; ring
  unfold grskComplexSpectralPatternExponent
  simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  linarith

theorem mul_log_one_add_le_half {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) :
    D*log (1+E) ≤ D*log (1+2*D)+E/2 := by
  let K := 1+2*D
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₁ : 1 ≤ K := by dsimp [K]; linarith
  have h₁ : log (1+E) ≤ log K+E/K := by
    have h := log_le_sub_one_of_pos (show 0 < (1+E)/K by positivity)
    rw [log_div (by positivity : 1+E ≠ 0) hK.ne',add_div] at h
    have hle := (div_le_one hK).mpr hK₁
    linarith
  refine (mul_le_mul_of_nonneg_left h₁ hD).trans ?_
  rw [mul_add,add_le_add_iff_left]
  have hDK : D/K ≤ 1/2 := by
    rw [div_le_iff₀ hK]
    dsimp [K]
    linarith
  calc
    _ = (D/K)*E := by ring
    _ ≤ (1/2)*E := mul_le_mul_of_nonneg_right hDK hE
    _ = _ := by ring


/-- A lower bound on the total and an upper bound on the terminal coordinate
give a common absolute envelope in every log-coordinate of the pattern. -/
theorem exists_whittakerGiventalPattern_bound_of_cap {n : ℕ} {A D : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) : ∃ C : ℝ, 0 < C ∧
    ∀ (β : Fin (n+1) → ℂ), 2*((n:ℝ)+1)*(∑ i, |(β i).re|) ≤ D →
    ∀ (d : GRSKAnchorDiag (n+1)) (q : GRSKAnchorOff (n+1)),
      -A ≤ ∑ i, d i → d (Fin.last n) ≤ A →
      ‖grskComplexSpectralAnchorWeight β (d,q)‖ ≤
        C * (∏ i, exp (-|d i|)) * ∏ p, exp (-|q p|) := by
  let N : ℝ := (n:ℝ)+1
  let P : ℝ := Fintype.card (GRSKStrictLowerIndex (n+1))
  let B := (D+N+P)*N*A
  let r := (D+N+P)*N*2*(n:ℝ)+(D+P)*n
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  refine ⟨exp (B+r*log (1+2*r)), exp_pos _, ?_⟩
  intro β hβ d q hSum hLast
  let T := grskExpandAnchorPattern (d,q)
  let y (i : Fin n) := log ((grskDeleteOuterDiagonal T) (i,i)).val
  let E := grskLowerEnergy T
  let L := log (1+E)
  let R := N*(A+2*(n:ℝ)*L)
  have hE : 0 ≤ E := grskLowerEnergy_nonneg _
  have hL : 0 ≤ L := log_nonneg (by linarith)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hDiag (i : Fin (n+1)) : log (T (i,i)).val = d i := by
    rw [show T = grskExpandAnchorPattern (d,q) from rfl, grskExpandAnchorPattern_diag, log_exp]
  have hLink := grskGiventalLogEnergy_le_grskLowerEnergy T
  have hLink' : grskGiventalLogEnergy d y ≤ E := by simpa only [hDiag] using hLink
  have hLinkPos : 0 ≤ grskGiventalLogEnergy d y := by
    unfold grskGiventalLogEnergy
    positivity
  have hLinkL : log (1+grskGiventalLogEnergy d y) ≤ L :=
    log_le_log (by linarith) (add_le_add_right hLink' 1)
  have hd (i : Fin (n+1)) : |d i| ≤ R :=
    ((abs_le_grskGiventalLogEnergy_of_cap d y hA hSum hLast).1 i).trans (by dsimp only [R,N]; gcongr)
  have hLd (i : Fin (n+1)) : |log (T (i,i)).val| ≤ R := by rw [hDiag]; exact hd i
  have hq (p : GRSKStrictLowerIndex (n+1)) : |q p| ≤ R+(n:ℝ)*L := by
    have h := abs_log_grskLower_entry_le T hR hLd ⟨p.val,p.property.le⟩
    change |log ((grskExpandAnchorPattern (d,q)) p.val).val| ≤ _ at h
    rw [grskExpandAnchorPattern_strict (d,q) p, log_exp] at h
    exact h
  have hdSum : (∑ i, |d i|) ≤ N*R := by
    simpa only [N,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_succ] using
      (sum_le_sum (s := (univ : Finset (Fin (n+1)))) fun i _ ↦ hd i)
  have hqSum : (∑ p, |q p|) ≤ P*(R+(n:ℝ)*L) := by
    simpa only [P,sum_const,nsmul_eq_mul,card_univ] using
      (sum_le_sum (s := (univ : Finset (GRSKStrictLowerIndex (n+1)))) fun p _ ↦ hq p)
  have hExp : (grskComplexSpectralPatternExponent β T).re ≤ -E+D*(R+(n:ℝ)*L) :=
    (re_grskComplexSpectralPatternExponent_le β T hR hLd).trans (by gcongr)
  have hBoth : (grskComplexSpectralPatternExponent β T).re + (∑ i, |d i|) + (∑ p, |q p|) ≤
      -E+B+r*L := by
    refine (add_le_add (add_le_add hExp hdSum) hqSum).trans_eq ?_
    dsimp only [B,r,R]
    ring
  have hLog := mul_log_one_add_le_half hr hE
  change r*L ≤ _ at hLog
  change ‖Complex.exp (grskComplexSpectralPatternExponent β T)‖ ≤ _
  rw [Complex.norm_exp, ← exp_sum, ← exp_sum, ← exp_add, ← exp_add, sum_neg_distrib,
    sum_neg_distrib]
  exact exp_le_exp.mpr (by linarith only [hBoth,hLog,hE])


end HalfSpaceKPZ.Polymer
