module

public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingDet
public import HalfSpaceKPZ.Polymer.GeometricRSKMinors
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Givental insertion rates from consecutive jump minors -/

noncomputable section
public section

open MeasureTheory
open scoped Matrix

namespace HalfSpaceKPZ.Polymer

private def weightedJumpConsecutiveMatrix (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (m e : ℕ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ oyWeightedJumpKernel g s i.val (e+j.val) t

/-- The minor of the weighted jump kernel from its first `m` levels
to `m` consecutive levels starting at `e`. -/
def oyGiventalJumpMinor (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (m e : ℕ) (t : ℝ) : ℝ :=
  (weightedJumpConsecutiveMatrix g s m e t).det

theorem oyGiventalJumpMinor_eq_det (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (m e : ℕ) (t : ℝ) :
    oyGiventalJumpMinor g s m e t =
      (Matrix.of fun i j : Fin m ↦ oyWeightedJumpKernel g s i.val (e+j.val) t).det := by
  unfold oyGiventalJumpMinor weightedJumpConsecutiveMatrix
  rfl

@[simp] theorem oyGiventalJumpMinor_zero (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (e : ℕ) (t : ℝ) :
    oyGiventalJumpMinor g s 0 e t = 1 := by rw [oyGiventalJumpMinor_eq_det,Matrix.det_fin_zero]

@[simp] theorem oyGiventalJumpMinor_one (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (e : ℕ) (t : ℝ) :
    oyGiventalJumpMinor g s 1 e t = oyWeightedJumpKernel g s 0 e t := by
  rw [oyGiventalJumpMinor_eq_det,Matrix.det_fin_one]
  simp only [Matrix.of_apply,Fin.val_zero,Nat.add_zero]

private def previousFirstColumnMinor (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (m e : ℕ) (t : ℝ) : ℝ :=
  ((weightedJumpConsecutiveMatrix g s (m+1) (e+1) t).updateCol 0
    (fun i ↦ oyWeightedJumpKernel g s i.val e t)).det

private theorem hasDerivAt_oyGiventalJumpMinor_succ (g : ℕ → C(ℝ,ℝ)) (s t : ℝ) (m e : ℕ) :
    HasDerivAt (oyGiventalJumpMinor g s (m+1) (e+1)) (g e t*previousFirstColumnMinor g s m e t) t := by
  let A := weightedJumpConsecutiveMatrix g s (m+1) (e+1)
  let D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of fun i j ↦
    g (e+j.val) t*oyWeightedJumpKernel g s i.val (e+j.val) t
  have hD (i j : Fin (m+1)) : HasDerivAt (fun u ↦ A u i j) (D i j) t := by
    have hj : e+1+j.val = e+j.val+1 := by omega
    have h := hasDerivAt_oyWeightedJumpKernel g s i.val (e+1+j.val) t
    simpa only [A,D,weightedJumpConsecutiveMatrix,Matrix.of_apply,hj,Nat.zero_lt_succ,
      ite_true,Nat.add_sub_cancel] using h
  have h := hasDerivAt_det_columns A D t hD
  have hReplace₀ : (A t).updateCol 0 (fun i ↦ D i 0) =
      (A t).updateCol 0 (g e t • fun i ↦ oyWeightedJumpKernel g s i.val e t) := by
    rfl
  have hReplace₁ (j : Fin m) : (A t).updateCol j.succ (fun i ↦ D i j.succ) =
      (A t).updateCol j.succ (g (e+j.succ.val) t • fun i ↦ A t i j.castSucc) := by
    congr 1
    funext i
    simp only [D,A,weightedJumpConsecutiveMatrix,Matrix.of_apply,Fin.val_succ,Fin.val_castSucc,
      Pi.smul_apply,smul_eq_mul]
    rw [show e+(j.val+1) = e+1+j.val by omega]
  have hZero (j : Fin m) : ((A t).updateCol j.succ (fun i ↦ D i j.succ)).det = 0 := by
    rw [hReplace₁,Matrix.det_updateCol_smul]
    have hij : j.succ ≠ j.castSucc := (Fin.ne_of_lt Fin.castSucc_lt_succ).symm
    have hDet : ((A t).updateCol j.succ (fun i ↦ A t i j.castSucc)).det = 0 := by
      apply Matrix.det_zero_of_column_eq hij
      intro i
      rw [Matrix.updateCol_self,Matrix.updateCol_ne hij.symm]
    rw [hDet,mul_zero]
  rw [Fin.sum_univ_succ,hReplace₀,Matrix.det_updateCol_smul,Finset.sum_eq_zero (fun j _ ↦ hZero j),add_zero] at h
  exact h

private theorem oyGiventalJumpMinor_plucker (g : ℕ → C(ℝ,ℝ)) (s t : ℝ) (n e : ℕ) :
    previousFirstColumnMinor g s (n+1) e t * oyGiventalJumpMinor g s (n+1) (e+1) t =
      oyGiventalJumpMinor g s (n+2) (e+1) t * previousFirstColumnMinor g s n e t +
      oyGiventalJumpMinor g s (n+2) e t * oyGiventalJumpMinor g s (n+1) (e+2) t := by
  let col (j : ℕ) (i : Fin (n+2)) := oyWeightedJumpKernel g s i.val j t
  let a := col e
  let b := col (e+1)
  let c := col (e+(n+2))
  let U (j : Fin n) := col (e+2+j.val)
  have hA (d : ℕ) (hd : d = e ∨ d = e+1) :
      (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n+2) → ℝ) (col d) (Fin.snoc U c))).det =
        (if d = e then previousFirstColumnMinor g s (n+1) e t
          else oyGiventalJumpMinor g s (n+2) (e+1) t) := by
    let A := weightedJumpConsecutiveMatrix g s (n+2) (e+1) t
    let B := A.updateCol 0 (col d)
    have hB : (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n+2) → ℝ) (col d) (Fin.snoc U c)))ᵀ = B := by
      ext i j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [Matrix.transpose_apply,Matrix.of_apply,Fin.cons_zero,B,Matrix.updateCol_self]
      · have hne : k.succ ≠ (0:Fin (n+2)) := Fin.succ_ne_zero _
        simp only [Matrix.transpose_apply,Matrix.of_apply,Fin.cons_succ,B,Matrix.updateCol_ne hne,
          A,weightedJumpConsecutiveMatrix,col]
        refine Fin.lastCases ?_ (fun ℓ ↦ ?_) k
        · simp only [Fin.snoc_last,c,col,Fin.val_succ,Fin.val_last]
          congr 1
          omega
        · simp only [Fin.snoc_castSucc,U,col,Fin.val_succ,Fin.val_castSucc]
          congr 1
          omega
    rw [← Matrix.det_transpose,hB]
    rcases hd with hd | hd
    · subst d
      rw [ite_eq_left rfl]
      rfl
    · subst d
      rw [ite_eq_right (by omega : e+1 ≠ e)]
      have hSame : B = A := by
        ext i j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp only [B,Matrix.updateCol_self,col,A,weightedJumpConsecutiveMatrix,Matrix.of_apply,
            Fin.val_zero,Nat.add_zero]
        · simp only [B,Matrix.updateCol_ne (Fin.succ_ne_zero k)]
      rw [hSame]
      rfl
  have hB (d : ℕ) (hd : d = e ∨ d = e+1) : projectedTailDet U (col d) =
      (if d = e then previousFirstColumnMinor g s n e t else oyGiventalJumpMinor g s (n+1) (e+1) t) := by
    let A := weightedJumpConsecutiveMatrix g s (n+1) (e+1) t
    let B := A.updateCol 0 (fun i ↦ col d i.castSucc)
    have hB : (Matrix.of (fun i j : Fin (n+1) ↦
        Fin.cons (α := fun _ ↦ Fin (n+2) → ℝ) (col d) U i j.castSucc))ᵀ = B := by
      ext i j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [Matrix.transpose_apply,Matrix.of_apply,Fin.cons_zero,B,Matrix.updateCol_self]
      · simp only [Matrix.transpose_apply,Matrix.of_apply,Fin.cons_succ,B,
          Matrix.updateCol_ne (Fin.succ_ne_zero k),A,weightedJumpConsecutiveMatrix,U,col,
          Fin.val_succ,Fin.val_castSucc]
        congr 1
        omega
    rw [projectedTailDet,← Matrix.det_transpose,hB]
    rcases hd with hd | hd
    · subst d
      rw [ite_eq_left rfl]
      rfl
    · subst d
      rw [ite_eq_right (by omega : e+1 ≠ e)]
      have hSame : B = A := by
        ext i j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp only [B,Matrix.updateCol_self,col,A,weightedJumpConsecutiveMatrix,Matrix.of_apply,
            Fin.val_zero,Fin.val_castSucc,Nat.add_zero]
        · simp only [B,Matrix.updateCol_ne (Fin.succ_ne_zero k)]
      rw [hSame]
      rfl
  have hOld : detConsRows U a b = oyGiventalJumpMinor g s (n+2) e t := by
    let M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ := Fin.cons a (Fin.cons b U)
    change M.det = (weightedJumpConsecutiveMatrix g s (n+2) e t).det
    rw [← Matrix.det_transpose M]
    apply congrArg Matrix.det
    ext i j
    change Fin.cons (α := fun _ ↦ Fin (n+2) → ℝ) a (Fin.cons b U) j i =
      oyWeightedJumpKernel g s i.val (e+j.val) t
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [Fin.cons_zero,a,col,Fin.val_zero,Nat.add_zero]
    · refine Fin.cases ?_ (fun ℓ ↦ ?_) k
      · simp only [Fin.cons_succ,Fin.cons_zero,b,col,Fin.val_succ,Fin.val_zero,Nat.zero_add]
      · simp only [Fin.cons_succ,U,col,Fin.val_succ]
        congr 1
        omega
  have hNew : (Matrix.of (fun i j : Fin (n+1) ↦
      Fin.snoc (α := fun _ ↦ Fin (n+2) → ℝ) U c i j.castSucc)).det =
      oyGiventalJumpMinor g s (n+1) (e+2) t := by
    let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of
      (fun i j ↦ Fin.snoc (α := fun _ ↦ Fin (n+2) → ℝ) U c i j.castSucc)
    change M.det = (weightedJumpConsecutiveMatrix g s (n+1) (e+2) t).det
    rw [← Matrix.det_transpose M]
    apply congrArg Matrix.det
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [M,Matrix.transpose_apply,Matrix.of_apply,Fin.snoc_last,c,col,
        weightedJumpConsecutiveMatrix,Fin.val_last,Fin.val_castSucc]
      congr 1
      omega
    · simp only [M,Matrix.transpose_apply,Matrix.of_apply,Fin.snoc_castSucc,U,col,
        weightedJumpConsecutiveMatrix,Fin.val_castSucc]
  have h := det_greene_normalized U a b c
  rw [show a = col e from rfl,show b = col (e+1) from rfl,
    hA e (Or.inl rfl),hA (e+1) (Or.inr rfl),hB e (Or.inl rfl),hB (e+1) (Or.inr rfl),
    hOld,hNew] at h
  simpa only [ite_eq_left rfl,ite_true,ite_eq_right (by omega : e+1 ≠ e)] using h

/-- The general Jacobi rate equation for two successive OY row
lengths. Only the first column can contribute to the derivative. -/
theorem hasDerivAt_oyGiventalJumpMinor_ratio (g : ℕ → C(ℝ,ℝ)) (s t : ℝ) (n e : ℕ)
    (h : oyGiventalJumpMinor g s (n+1) (e+1) t ≠ 0) :
    HasDerivAt (fun q ↦ oyGiventalJumpMinor g s (n+2) (e+1) q /
      oyGiventalJumpMinor g s (n+1) (e+1) q)
      (g e t*oyGiventalJumpMinor g s (n+2) e t*oyGiventalJumpMinor g s (n+1) (e+2) t /
        (oyGiventalJumpMinor g s (n+1) (e+1) t)^2) t := by
  have hD := (hasDerivAt_oyGiventalJumpMinor_succ g s t (n+1) e).div
    (hasDerivAt_oyGiventalJumpMinor_succ g s t n e) h
  convert hD using 1
  congr 1
  have hP := oyGiventalJumpMinor_plucker g s t n e
  linear_combination -(g e t)*hP

theorem hasDerivAt_oyGiventalJumpMinor_ratio_of_succ (g : ℕ → C(ℝ,ℝ)) (s t : ℝ) (m e : ℕ)
    (h : oyGiventalJumpMinor g s m (e+1) t ≠ 0) :
    HasDerivAt (fun q ↦ oyGiventalJumpMinor g s (m+1) (e+1) q /
      oyGiventalJumpMinor g s m (e+1) q)
      (g e t*oyGiventalJumpMinor g s (m+1) e t*oyGiventalJumpMinor g s m (e+2) t /
        (oyGiventalJumpMinor g s m (e+1) t)^2) t := by
  cases m with
  | zero =>
    have hD := hasDerivAt_oyWeightedJumpKernel g s 0 (e+1) t
    simpa only [Nat.zero_add,oyGiventalJumpMinor_one,oyGiventalJumpMinor_zero,mul_one,one_pow,div_one,
      Nat.zero_lt_succ,ite_true,Nat.add_sub_cancel] using hD
  | succ m => exact hasDerivAt_oyGiventalJumpMinor_ratio g s t m e h

end HalfSpaceKPZ.Polymer
