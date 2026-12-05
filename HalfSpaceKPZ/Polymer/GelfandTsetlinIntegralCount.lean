module

public import HalfSpaceKPZ.Polymer.GelfandTsetlinInterlacingIntegral
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Counting interlacing arrays with strictly increasing particle coordinates -/

noncomputable section
public section

open Finset Matrix Polynomial
open scoped Matrix

namespace HalfSpaceKPZ.Polymer

private theorem descPochhammer_forward_difference (m : ℕ) (z : ℝ) :
    (descPochhammer ℝ (m+1)).eval (z+1) - (descPochhammer ℝ (m+1)).eval z =
      ((m:ℝ)+1)*(descPochhammer ℝ m).eval z := by
  conv_lhs => enter [1]; rw [descPochhammer_succ_left]
  rw [eval_mul,eval_comp,eval_sub,eval_X,eval_one,add_sub_cancel_right,
    descPochhammer_succ_eval]
  ring

private theorem sum_descPochhammer_Ico (m : ℕ) {a b : ℤ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, (descPochhammer ℝ m).eval (j:ℝ)) =
      ((descPochhammer ℝ (m+1)).eval (b:ℝ)-(descPochhammer ℝ (m+1)).eval (a:ℝ)) /
        ((m:ℝ)+1) := by
  let f (t : ℤ) := (descPochhammer ℝ (m+1)).eval (t:ℝ)
  have hf (t : ℤ) :
      ((m:ℝ)+1)*(descPochhammer ℝ m).eval (t:ℝ) = f (t+1)-f t := by
    simpa only [f,Int.cast_add,Int.cast_one] using (descPochhammer_forward_difference m (t:ℝ)).symm
  apply (eq_div_iff (by positivity : ((m:ℝ)+1) ≠ 0)).mpr
  rw [mul_comm,Finset.mul_sum]
  simp_rw [hf,Int.Ico_eq_finset_map,Finset.sum_map]
  change (∑ j ∈ Finset.range (b-a).toNat, (f (a+(j:ℤ)+1)-f (a+j))) = f b-f a
  have hSum := Finset.sum_range_sub (fun j : ℕ ↦ f (a+(j:ℤ))) (b-a).toNat
  have hEnd : a+(b-a) = b := by omega
  simpa only [Nat.cast_succ,← add_assoc,Int.toNat_of_nonneg (sub_nonneg.mpr hab),hEnd,
    Nat.cast_zero,add_zero] using hSum

/-- Integer points in the adjacent half-open particle intervals. These are the
ordinary weakly interlacing rows after the staircase coordinate change. -/
def gelfandTsetlinIntegralRow {n : ℕ} (x : Fin (n+1) → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun i ↦ Finset.Ico (x i.castSucc) (x i.succ))

theorem mem_gelfandTsetlinIntegralRow {n : ℕ} {x : Fin (n+1) → ℤ} {y : Fin n → ℤ} :
    y ∈ gelfandTsetlinIntegralRow x ↔ ∀ i, x i.castSucc ≤ y i ∧ y i < x i.succ := by
  simp [gelfandTsetlinIntegralRow,Fintype.mem_piFinset]

theorem strictMono_of_mem_gelfandTsetlinIntegralRow {n : ℕ} {x : Fin (n+1) → ℤ}
    {y : Fin n → ℤ} (hy : y ∈ gelfandTsetlinIntegralRow x) : StrictMono y := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h₁ := (mem_gelfandTsetlinIntegralRow.mp hy) i.castSucc
    have h₂ := (mem_gelfandTsetlinIntegralRow.mp hy) i.succ
    have he := congrArg x (Fin.succ_castSucc i)
    exact h₁.2.trans_le (he.symm ▸ h₂.1)

private theorem det_descPochhammer {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ (descPochhammer ℝ j.val).eval (x i)).det =
      (Matrix.vandermonde x).det :=
  (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun i ↦ descPochhammer ℝ i.val) (fun i ↦ descPochhammer_natDegree ℝ i.val)
    (fun i ↦ monic_descPochhammer ℝ i.val)).symm

private theorem sum_det_descPochhammer {n : ℕ} (a b : Fin n → ℤ) :
    (∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Ico (a i) (b i)),
      (Matrix.of fun i j : Fin n ↦ (descPochhammer ℝ j.val).eval (y i:ℝ)).det) =
      (Matrix.of fun i j : Fin n ↦ ∑ z ∈ Finset.Ico (a i) (b i),
        (descPochhammer ℝ j.val).eval (z:ℝ)).det := by
  classical
  simp_rw [← det_transpose (Matrix.of _),det_apply',transpose_apply,of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum,Finset.prod_univ_sum]

/-- Summing the lower Vandermonde over one integral row gives the upper
Vandermonde divided by the factorial of the lower rank. -/
theorem sum_interlacing_integral_vandermonde {n : ℕ} {x : Fin (n+1) → ℤ} (hx : StrictMono x) :
    (∑ y ∈ gelfandTsetlinIntegralRow x,
      (Matrix.vandermonde (fun i ↦ (y i:ℝ))).det) =
      (Matrix.vandermonde (fun i ↦ (x i:ℝ))).det / (n.factorial:ℝ) := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of fun i j ↦ (descPochhammer ℝ j.val).eval (x i:ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ A i.succ j.succ-A i.castSucc j.succ
  let d (j : Fin n) : ℝ := ((j.val:ℝ)+1)⁻¹
  have hDet : D.det = (Matrix.vandermonde (fun i ↦ (x i:ℝ))).det := by
    change (Matrix.of (fun i j : Fin n ↦ A i.succ j.succ-A i.castSucc j.succ)).det = _
    rw [det_successorDifferences_of_firstColumn_one A (by intro i; simp [A])]
    exact det_descPochhammer _
  have hSum : (∑ y ∈ gelfandTsetlinIntegralRow x, (Matrix.vandermonde (fun i ↦ (y i:ℝ))).det) =
      ∑ y ∈ gelfandTsetlinIntegralRow x,
        (Matrix.of fun i j : Fin n ↦ (descPochhammer ℝ j.val).eval (y i:ℝ)).det :=
    Finset.sum_congr rfl (fun y _ ↦ (det_descPochhammer (fun i ↦ (y i:ℝ))).symm)
  rw [hSum,gelfandTsetlinIntegralRow,sum_det_descPochhammer]
  have he : (Matrix.of fun i j : Fin n ↦ ∑ z ∈ Finset.Ico (x i.castSucc) (x i.succ),
      (descPochhammer ℝ j.val).eval (z:ℝ)) = D*diagonal d := by
    ext i j
    rw [of_apply,mul_diagonal,sum_descPochhammer_Ico _ (hx Fin.castSucc_lt_succ).le]
    rw [div_eq_mul_inv]
    rfl
  rw [he,det_mul,det_diagonal,hDet]
  have hProd : (∏ j : Fin n, ((j.val:ℝ)+1)) = (n.factorial:ℝ) := by
    exact_mod_cast ((Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ j+1) n).trans
      (Finset.prod_range_add_one_eq_factorial n))
  change _ * (∏ j : Fin n, ((j.val:ℝ)+1)⁻¹) = _
  rw [Finset.prod_inv_distrib,hProd,div_eq_mul_inv]

/-- Count the hidden integer arrays below one strictly increasing particle row. -/
@[expose] def gelfandTsetlinIntegralFiberCount : (n : ℕ) → (Fin (n+1) → ℤ) → ℕ
  | 0, _ => 1
  | n+1, x => ∑ y ∈ gelfandTsetlinIntegralRow x, gelfandTsetlinIntegralFiberCount n y

/-- The staircase-shifted Vandermonde is the exact integer fiber cardinality. -/
theorem gelfandTsetlinIntegralFiberCount_eq_vandermonde {n : ℕ} {x : Fin (n+1) → ℤ} (hx : StrictMono x) :
    (gelfandTsetlinIntegralFiberCount n x:ℝ) =
      (Matrix.vandermonde (fun i ↦ (x i:ℝ))).det /
        (∏ j ∈ Finset.range (n+1), (j.factorial:ℝ)) := by
  induction n with
  | zero => simp [gelfandTsetlinIntegralFiberCount,Matrix.vandermonde]
  | succ n ih =>
    change (↑(∑ y ∈ gelfandTsetlinIntegralRow x, gelfandTsetlinIntegralFiberCount n y):ℝ) = _
    have hProd : (∏ j ∈ Finset.range (n+1+1), (j.factorial:ℝ)) =
        (∏ j ∈ Finset.range (n+1), (j.factorial:ℝ))*((n+1).factorial:ℝ) :=
      Finset.prod_range_succ _ _
    rw [Nat.cast_sum,Finset.sum_congr rfl (fun y hy ↦ ih (strictMono_of_mem_gelfandTsetlinIntegralRow hy)),
      ← Finset.sum_div,sum_interlacing_integral_vandermonde hx,hProd,div_div,mul_comm (↑(n+1).factorial:ℝ)]

end HalfSpaceKPZ.Polymer
