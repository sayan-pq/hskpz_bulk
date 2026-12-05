module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceEnergy

/-! # Arbitrary-width centered Whittaker triangles -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The `n` hidden rows beneath a top row of width `n+1`. -/
abbrev OYEntranceTriangle (n : ℕ) := (j : Fin n) → Fin (j.val+1) → ℝ

/-- The row immediately below the top of a nonempty triangle. -/
@[expose] def oyEntranceTriangleLast {n : ℕ} (p : OYEntranceTriangle (n+1)) : Fin (n+1) → ℝ :=
  p (Fin.last n)

/-- The hidden rows below the last row. -/
@[expose] def oyEntranceTrianglePrefix {n : ℕ} (p : OYEntranceTriangle (n+1)) : OYEntranceTriangle n :=
  fun j ↦ p j.castSucc

theorem continuous_oyEntranceTriangleLast (n : ℕ) :
    Continuous (oyEntranceTriangleLast (n := n)) := continuous_apply _

theorem continuous_oyEntranceTrianglePrefix (n : ℕ) :
    Continuous (oyEntranceTrianglePrefix (n := n)) := continuous_pi fun j ↦ continuous_apply j.castSucc

/-- Sum of all scaled adjacent-row energies from a fixed top row. -/
@[expose] def oyEntranceTriangleEnergy : (n : ℕ) → (Fin (n+1) → ℝ) → OYEntranceTriangle n → ℝ
  | 0, _, _ => 0
  | n+1, x, p => oyEntranceRankEnergy n x (oyEntranceTriangleLast p)+
      oyEntranceTriangleEnergy n (oyEntranceTriangleLast p) (oyEntranceTrianglePrefix p)

theorem continuous_oyEntranceTriangleEnergy (n : ℕ) : Continuous (fun p :
    (Fin (n+1) → ℝ) × OYEntranceTriangle n ↦ oyEntranceTriangleEnergy n p.1 p.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      exact ((continuous_oyEntranceRankEnergy n).comp (continuous_fst.prodMk
        ((continuous_oyEntranceTriangleLast n).comp continuous_snd))).add
        (ih.comp (((continuous_oyEntranceTriangleLast n).comp continuous_snd).prodMk
          ((continuous_oyEntranceTrianglePrefix n).comp continuous_snd)))

theorem oyEntranceRankEnergy_nonneg (n : ℕ) (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    0 ≤ oyEntranceRankEnergy n x y := Finset.sum_nonneg fun i _ ↦ by positivity

theorem oyEntranceTriangleEnergy_nonneg (n : ℕ) (x : Fin (n+1) → ℝ) (p : OYEntranceTriangle n) :
    0 ≤ oyEntranceTriangleEnergy n x p := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (oyEntranceRankEnergy_nonneg ..) (ih _ _)

private def remainder (x : ℝ) : ℝ := exp x-x-1

private theorem remainder_nonneg (x : ℝ) : 0 ≤ remainder x := by
  unfold remainder
  linarith [add_one_le_exp x]

private theorem remainder_eq_zero_iff (x : ℝ) : remainder x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    unfold remainder at h
    linarith [add_one_lt_exp hx]
  · rintro rfl
    simp [remainder]

private def rankRemainder (n : ℕ) (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) : ℝ :=
  ∑ i : Fin (n+1), ((↑(n+1-i.val : ℕ):ℝ)*remainder (y i-x i.castSucc)+
    (i.val+1:ℝ)*remainder (x i.succ-y i))

private theorem rankRemainder_nonneg (n : ℕ) (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    0 ≤ rankRemainder n x y := by
  apply Finset.sum_nonneg fun i _ ↦ ?_
  exact add_nonneg (mul_nonneg (by positivity) (remainder_nonneg _))
    (mul_nonneg (by positivity) (remainder_nonneg _))

private theorem eq_of_rankRemainder_zero (n : ℕ) (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ)
    (h : rankRemainder n x y = 0) (i : Fin (n+1)) : y i = x i.castSucc := by
  have hR : 0 ≤ remainder (x i.succ-y i) := remainder_nonneg _
  have hL : 0 < (↑(n+1-i.val : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  let f (j : Fin (n+1)) := (↑(n+1-j.val : ℕ):ℝ)*remainder (y j-x j.castSucc)+
    (j.val+1:ℝ)*remainder (x j.succ-y j)
  have hTerm : (↑(n+1-i.val : ℕ):ℝ)*remainder (y i-x i.castSucc)+(i.val+1:ℝ)*remainder (x i.succ-y i) ≤
      rankRemainder n x y := by
    change f i ≤ ∑ j, f j
    apply Finset.single_le_sum (f := f) (fun j _ ↦ ?_) (Finset.mem_univ i)
    dsimp only [f]
    exact add_nonneg (mul_nonneg (by positivity) (remainder_nonneg _))
      (mul_nonneg (by positivity) (remainder_nonneg _))
  have hZero : remainder (y i-x i.castSucc) = 0 := by
    by_contra! hN
    have hP : 0 < remainder (y i-x i.castSucc) :=
      lt_of_le_of_ne (remainder_nonneg _) (Ne.symm hN)
    have hI : 0 ≤ (i.val+1:ℝ) := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hPos := add_pos_of_pos_of_nonneg (mul_pos hL hP) (mul_nonneg hI hR)
    exact (not_le_of_gt hPos) (hTerm.trans_eq h)
  exact sub_eq_zero.mp ((remainder_eq_zero_iff _).mp hZero)

private def triangleRemainder : (n : ℕ) → (Fin (n+1) → ℝ) → OYEntranceTriangle n → ℝ
  | 0, _, _ => 0
  | n+1, x, p => rankRemainder n x (oyEntranceTriangleLast p)+
      triangleRemainder n (oyEntranceTriangleLast p) (oyEntranceTrianglePrefix p)

private theorem triangleRemainder_nonneg (n : ℕ) (x : Fin (n+1) → ℝ) (p : OYEntranceTriangle n) :
    0 ≤ triangleRemainder n x p := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (rankRemainder_nonneg ..) (ih _ _)

private theorem oyEntranceTriangle_ext {n : ℕ} {p q : OYEntranceTriangle (n+1)}
    (hLast : oyEntranceTriangleLast p = oyEntranceTriangleLast q)
    (hPrefix : oyEntranceTrianglePrefix p = oyEntranceTrianglePrefix q) : p = q := by
  funext i
  exact Fin.lastCases hLast (fun j ↦ congrFun hPrefix j) i

private theorem eq_zero_of_triangleRemainder_zero (n : ℕ) (p : OYEntranceTriangle n)
    (h : triangleRemainder n 0 p = 0) : p = 0 := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
      let y := oyEntranceTriangleLast p
      let q := oyEntranceTrianglePrefix p
      change rankRemainder n 0 y+triangleRemainder n y q = 0 at h
      have hL : rankRemainder n 0 y = 0 := by linarith [rankRemainder_nonneg n 0 y,triangleRemainder_nonneg n y q]
      have hy : y = 0 := funext fun i ↦ eq_of_rankRemainder_zero n 0 y hL i
      have hQ : triangleRemainder n 0 q = 0 := by
        rw [hL,zero_add,hy] at h
        exact h
      exact oyEntranceTriangle_ext hy (ih q hQ)

private theorem oyEntranceRankEnergy_decompose (n : ℕ) (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    oyEntranceRankEnergy n x y = oyEntranceRankEnergy n 0 0+
      (∑ i : Fin (n+1), ((↑(n+1-i.val : ℕ):ℝ)*(y i-x i.castSucc)+(i.val+1:ℝ)*(x i.succ-y i)))+
      rankRemainder n x y := by
  unfold oyEntranceRankEnergy rankRemainder
  simp only [Pi.zero_apply,sub_self,exp_zero,mul_one,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl fun _ _ ↦ ?_
  unfold remainder
  ring

private theorem oyEntranceTriangleEnergy_decompose (n : ℕ) (x : Fin (n+1) → ℝ) (p : OYEntranceTriangle n) :
    oyEntranceTriangleEnergy n x p = oyEntranceTriangleEnergy n 0 0 +
      oyEntranceRowForce n x+triangleRemainder n x p := by
  induction n with
  | zero => simp [oyEntranceTriangleEnergy,oyEntranceRowForce,triangleRemainder]
  | succ n ih =>
      let y := oyEntranceTriangleLast p
      let q := oyEntranceTrianglePrefix p
      change oyEntranceRankEnergy n x y+oyEntranceTriangleEnergy n y q =
        oyEntranceRankEnergy n 0 0+oyEntranceTriangleEnergy n 0 0+oyEntranceRowForce (n+1) x+
          (rankRemainder n x y+triangleRemainder n y q)
      rw [oyEntranceRankEnergy_decompose,ih]
      linarith only [oyEntranceRankEnergy_linear_telescope n x y]

/-- The centered Whittaker energy has its unique minimum at the
deterministic entrance triangle. -/
theorem oyEntranceTriangleEnergy_minimum (n : ℕ) (p : OYEntranceTriangle n) :
    oyEntranceTriangleEnergy n 0 0 ≤ oyEntranceTriangleEnergy n 0 p := by
  rw [oyEntranceTriangleEnergy_decompose n 0 p]
  simp only [oyEntranceRowForce,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  linarith [triangleRemainder_nonneg n 0 p]

theorem eq_zero_of_oyEntranceTriangleEnergy_minimum (n : ℕ) (p : OYEntranceTriangle n)
    (hp : oyEntranceTriangleEnergy n 0 p = oyEntranceTriangleEnergy n 0 0) : p = 0 := by
  apply eq_zero_of_triangleRemainder_zero n p
  rw [oyEntranceTriangleEnergy_decompose n 0 p] at hp
  simp only [oyEntranceRowForce,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at hp
  linarith

end HalfSpaceKPZ.Polymer
