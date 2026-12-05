module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceFactorials

/-! # Centered Whittaker energy for arbitrary-width entrances -/

noncomputable section
public section

open Real
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- Center one width `n+1` row at its factorial narrow-wedge scale. -/
@[expose] def oyEntranceCenteredRow (n : ℕ) (t : ℝ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  ((n:ℝ)-2*i.val)*log t+log ((i.val.factorial : ℝ)/((n-i.val).factorial : ℝ))+x i

/-- Exact rank link after centering both rows and multiplying by time. -/
@[expose] def oyEntranceRankEnergy (n : ℕ) (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) : ℝ :=
  ∑ i : Fin (n+1), ((↑(n+1-i.val : ℕ):ℝ)*exp (y i-x i.castSucc)+
    (i.val+1:ℝ)*exp (x i.succ-y i))

private theorem log_factorial_link_left (n : ℕ) (i : Fin (n+1)) :
    log ((i.val.factorial:ℝ)/((n-i.val).factorial:ℝ))-
      log ((i.val.factorial:ℝ)/((n+1-i.val).factorial:ℝ)) = log ((↑(n+1-i.val : ℕ):ℝ)) := by
  have hi := i.isLt
  have he : n+1-i.val = n-i.val+1 := by omega
  rw [← log_div (by positivity) (by positivity)]
  congr 1
  conv_lhs => rw [he,Nat.factorial_succ,Nat.cast_mul]
  rw [he]
  field_simp

private theorem log_factorial_link_right (n : ℕ) (i : Fin (n+1)) :
    log (((i.val+1).factorial:ℝ)/((n+1-(i.val+1)).factorial:ℝ))-
      log ((i.val.factorial:ℝ)/((n-i.val).factorial:ℝ)) = log (i.val+1:ℝ) := by
  rw [← log_div (by positivity) (by positivity),show n+1-(i.val+1) = n-i.val by omega]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem oyEntranceRankEnergy_eq_whittaker (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    t*whittakerGiventalLogEnergy (oyEntranceCenteredRow (n+1) t x) (oyEntranceCenteredRow n t y) =
      oyEntranceRankEnergy n x y := by
  have hScale (a z : ℝ) (ha : 0 < a) : t*exp (z+log a-log t) = a*exp z := by
    rw [exp_sub,exp_add,exp_log ht,exp_log ha]
    field_simp
  unfold whittakerGiventalLogEnergy oyEntranceRankEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add]
  congr 1
  · have h : oyEntranceCenteredRow n t y i-oyEntranceCenteredRow (n+1) t x i.castSucc =
        y i-x i.castSucc+log ((↑(n+1-i.val : ℕ):ℝ))-log t := by
      simp only [oyEntranceCenteredRow,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      have he := log_factorial_link_left n i
      ring_nf at he ⊢
      linarith only [he]
    rw [h]
    exact hScale _ _ (by exact_mod_cast Nat.sub_pos_of_lt i.isLt)
  · have h : oyEntranceCenteredRow (n+1) t x i.succ-oyEntranceCenteredRow n t y i =
        x i.succ-y i+log (i.val+1:ℝ)-log t := by
      simp only [oyEntranceCenteredRow,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      have he := log_factorial_link_right n i
      ring_nf at he ⊢
      linarith only [he]
    rw [h]
    exact hScale _ _ (by positivity)

theorem continuous_oyEntranceRankEnergy (n : ℕ) : Continuous (fun p :
    (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) ↦ oyEntranceRankEnergy n p.1 p.2) := by
  unfold oyEntranceRankEnergy
  fun_prop

/-- First-order coefficient contributed by all lower rows to a given
top offset. -/
@[expose] def oyEntranceRowForce (n : ℕ) (x : Fin (n+1) → ℝ) : ℝ :=
  ∑ i, (2*i.val-(n:ℝ))*x i

/-- The linear terms of the adjacent-row energies telescope in the
triangle because the two coefficients meeting each internal coordinate
cancel with those from the succeeding lower row. -/
theorem oyEntranceRankEnergy_linear_telescope (n : ℕ) (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    (∑ i : Fin (n+1), ((↑(n+1-i.val : ℕ):ℝ)*(y i-x i.castSucc)+(i.val+1:ℝ)*(x i.succ-y i))) +
      oyEntranceRowForce n y = oyEntranceRowForce (n+1) x := by
  have hi (i : Fin (n+1)) : (↑(n+1-i.val : ℕ):ℝ) = (n:ℝ)+1-i.val := by
    rw [Nat.cast_sub i.isLt.le,Nat.cast_add,Nat.cast_one]
  simp_rw [hi]
  unfold oyEntranceRowForce
  have hX (i : Fin (n+1)) : ((n:ℝ)+1-i.val)*(y i-x i.castSucc)+(i.val+1)*(x i.succ-y i) +
      (2*i.val-n)*y i = (i.val+1)*x i.succ-((n:ℝ)+1-i.val)*x i.castSucc := by ring
  rw [← Finset.sum_add_distrib]
  simp_rw [hX,Finset.sum_sub_distrib]
  have h₁ : (∑ i : Fin (n+1), (i.val+1:ℝ)*x i.succ) = ∑ i : Fin (n+2), (i.val:ℝ)*x i := by
    rw [Fin.sum_univ_succ (fun i : Fin (n+2) ↦ (i.val:ℝ)*x i)]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,zero_add,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  have h₂ : (∑ i : Fin (n+1), ((n:ℝ)+1-i.val)*x i.castSucc) =
      ∑ i : Fin (n+2), ((n:ℝ)+1-i.val)*x i := by
    rw [Fin.sum_univ_castSucc (fun i : Fin (n+2) ↦ ((n:ℝ)+1-i.val)*x i)]
    simp only [Fin.val_last,Nat.cast_add,Nat.cast_one,sub_self,zero_mul,add_zero,Fin.val_castSucc]
  rw [h₁,h₂,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

end HalfSpaceKPZ.Polymer
