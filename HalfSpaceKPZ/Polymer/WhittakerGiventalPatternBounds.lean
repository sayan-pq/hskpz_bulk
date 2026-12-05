module

public import HalfSpaceKPZ.Polymer.WhittakerGiventalCoercivity
public import HalfSpaceKPZ.Polymer.WhittakerGiventalCoordinates

/-! # Bounds on all logarithmic coordinates of a Givental pattern -/

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

theorem grskLowerEnergy_nonneg {n : ℕ} (T : GRSKRectangle n n) : 0 ≤ grskLowerEnergy T := by
  unfold grskLowerEnergy
  refine sum_nonneg fun p _ ↦ div_nonneg ?_ (T p).property.le
  unfold grskLowerIncoming
  exact add_nonneg (ite_nonneg (T _).property.le le_rfl) (ite_nonneg (T _).property.le le_rfl)

/-- The native gRSK diagonal order in logarithmic coordinates. -/
@[expose] noncomputable def grskGiventalLogEnergy {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (exp (x i.castSucc-y i)+exp (y i-x i.succ))

/-- The native gRSK orientation has the same rank-link energy after
negating the log coordinates. -/
theorem grskGiventalLogEnergy_eq_neg {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    grskGiventalLogEnergy x y = whittakerGiventalLogEnergy (fun i ↦ -x i) (fun i ↦ -y i) := by
  unfold grskGiventalLogEnergy whittakerGiventalLogEnergy
  exact sum_congr rfl fun i _ ↦ by simp only [neg_sub_neg]

/-- A lower bound on the total and an upper bound on the southeast
coordinate give logarithmic coordinate bounds in the native orientation. -/
theorem abs_le_grskGiventalLogEnergy_of_cap {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hSum : -A ≤ ∑ i, x i) (hLast : x (Fin.last n) ≤ A) :
    let L := log (1+grskGiventalLogEnergy x y)
    let C := ((n:ℝ)+1)*(A+2*(n:ℝ)*L)
    (∀ i, |x i| ≤ C) ∧ (∀ i, |y i| ≤ C+L) := by
  have h := abs_le_whittakerGiventalLogEnergy_of_cap (fun i ↦ -x i) (fun i ↦ -y i) hA
    (by rw [sum_neg_distrib]; linarith) (neg_le_neg hLast)
  simpa only [abs_neg,← grskGiventalLogEnergy_eq_neg] using h

private theorem grskGiventalLogEnergy_eq_rank_step {m : ℕ} (T : GRSKRectangle (m+1) (m+1)) :
    grskGiventalLogEnergy (fun i ↦ log (T (i,i)).val) (fun i ↦ log ((grskDeleteOuterDiagonal T) (i,i)).val) =
      ∑ i : Fin m, ((T (i.castSucc,i.castSucc)).val/(T (i.succ,i.castSucc)).val+
        (T (i.succ,i.castSucc)).val/(T (i.succ,i.succ)).val) := by
  simp only [grskGiventalLogEnergy,grskDeleteOuterDiagonal,Real.exp_sub,Real.exp_log (T _).property]

private theorem grskLowerEnergy_dropFirstRow_le {m : ℕ} (T : GRSKRectangle (m+1) (m+1)) :
    grskLowerEnergy (grskDeleteOuterDiagonal T) ≤ grskLowerEnergy T := by
  rw [grskLowerEnergy_deleteOuterDiagonal]
  exact le_add_of_nonneg_right <| sum_nonneg fun i _ ↦
    add_nonneg (div_nonneg (T _).property.le (T _).property.le)
      (div_nonneg (T _).property.le (T _).property.le)

theorem grskGiventalLogEnergy_le_grskLowerEnergy {m : ℕ} (T : GRSKRectangle (m+1) (m+1)) :
    grskGiventalLogEnergy (fun i ↦ log (T (i,i)).val) (fun i ↦ log ((grskDeleteOuterDiagonal T) (i,i)).val) ≤
      grskLowerEnergy T := by
  rw [grskGiventalLogEnergy_eq_rank_step,grskLowerEnergy_deleteOuterDiagonal]
  exact le_add_of_nonneg_left (grskLowerEnergy_nonneg _)

/-- If the largest diagonal is bounded, every entry of the lower pattern
is bounded by that diagonal and a logarithmic term in its total energy. -/
theorem abs_log_grskLower_entry_le {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) {A : ℝ} (hA : 0 ≤ A)
    (hDiag : ∀ i, |log (T (i,i)).val| ≤ A) (p : GRSKLowerIndex (n+1)) :
    |log (T p.val).val| ≤ A+(n:ℝ)*log (1+grskLowerEnergy T) := by
  induction n generalizing A with
  | zero =>
    have hp : p.val.2 = p.val.1 := Fin.ext (by
      have h₁ := p.val.1.isLt
      have h₂ := p.val.2.isLt
      omega)
    have hP : p.val = (p.val.1,p.val.1) := Prod.ext rfl hp
    rw [hP,Nat.cast_zero,zero_mul,add_zero]
    exact hDiag p.val.1
  | succ n ih =>
    let S := grskDeleteOuterDiagonal T
    let L := log (1+grskLowerEnergy T)
    have hL : 0 ≤ L := Real.log_nonneg (by linarith [grskLowerEnergy_nonneg T])
    rcases lt_or_eq_of_le p.property with hp | hp
    · have hV : ∀ i, |log (S (i,i)).val| ≤ A+L := by
        intro i
        let x (j : Fin (n+2)) := log (T (j,j)).val
        let y (j : Fin (n+1)) := log (S (j,j)).val
        have hInter := whittakerGiventalLogEnergy_interlace (fun j ↦ -x j) (fun j ↦ -y j) i
        simp only [← grskGiventalLogEnergy_eq_neg] at hInter
        have hExp : 0 < 1+grskGiventalLogEnergy x y := by
          rw [grskGiventalLogEnergy_eq_neg]
          linarith [whittakerGiventalLogEnergy_nonneg (fun j ↦ -x j) (fun j ↦ -y j)]
        have hp : log (1+grskGiventalLogEnergy x y) ≤ L :=
          log_le_log hExp (add_le_add_right (grskGiventalLogEnergy_le_grskLowerEnergy T) 1)
        exact abs_le.mpr ⟨by linarith [hInter.2,(abs_le.mp (hDiag i.castSucc)).1],
          by linarith [hInter.1,(abs_le.mp (hDiag i.succ)).2]⟩
      let p' := (grskStrictLowerShiftEquiv (n+1)).symm ⟨p.val,hp⟩
      have hp' : (grskStrictLowerShiftEquiv (n+1) p').val = p.val :=
        congrArg Subtype.val ((grskStrictLowerShiftEquiv (n+1)).apply_symm_apply ⟨p.val,hp⟩)
      have hP : T p.val = S p'.val := by rw [← hp']; rfl
      rw [hP]
      have hRec := ih S (show 0 ≤ A+L by positivity) hV p'
      have hEL : log (1+grskLowerEnergy S) ≤ L :=
        log_le_log (by linarith [grskLowerEnergy_nonneg S])
          (add_le_add_right (grskLowerEnergy_dropFirstRow_le T) 1)
      refine hRec.trans ?_
      change A+L+(n:ℝ)*log (1+grskLowerEnergy S) ≤ A+(n.succ:ℝ)*L
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left hEL (Nat.cast_nonneg (α := ℝ) n)]
    · have hP : p.val = (p.val.1,p.val.1) := Prod.ext rfl hp
      rw [hP]
      exact (hDiag p.val.1).trans (le_add_of_nonneg_right (by positivity))

end HalfSpaceKPZ.Polymer
