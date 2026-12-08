import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating one site of an extended-kernel determinant

The extra site may be at any of the observation times. The trace of
the inserted diagonal gives the total particle number. The integrated
off-diagonal terms give the number of retained sites at that time.
-/

namespace AggarwalHuang

open Matrix MeasureTheory

noncomputable section

private theorem det_replace_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    (A.updateRow i v).det = ∑ j, v j * A.adjugate j i := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec Aᵀ v) i
  simp only [Matrix.cramer_apply,Matrix.updateCol_transpose,Matrix.det_transpose,
    ← Matrix.adjugate_transpose,Matrix.mulVec,Matrix.transpose_apply,dotProduct] at h
  simpa only [mul_comm] using h

private theorem det_border {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : ι → ℝ) (c : ℝ) :
    (fromBlocks A (Matrix.replicateCol PUnit u) (Matrix.replicateRow PUnit v)
      (Matrix.of fun (_ _ : PUnit) => c)).det =
        c*A.det - ∑ i, ∑ j, u i * v j * A.adjugate j i := by
  let B : Matrix (ι ⊕ PUnit) (ι ⊕ PUnit) ℝ :=
    fromBlocks A (Matrix.replicateCol PUnit u) (Matrix.replicateRow PUnit v)
      (Matrix.of fun _ _ => c)
  let e : ι ⊕ PUnit := Sum.inr PUnit.unit
  have hLast : B.adjugate e e = A.det := by
    rw [Matrix.adjugate_apply]
    have h : B.updateRow e (Pi.single e 1) =
        fromBlocks A (Matrix.replicateCol PUnit u) 0 1 := by
      ext (i|i) (j|j)
      · simp [B,e]
      · simp [B,e]
      · cases i
        simp [B,e]
      · cases i; cases j
        simp [B,e]
    rw [h,Matrix.det_fromBlocks_zero₂₁,det_one,mul_one]
  have hLeft (i : ι) : B.adjugate e (Sum.inl i) = -(A.updateRow i v).det := by
    rw [Matrix.adjugate_apply]
    let C := B.updateRow (Sum.inl i) (Pi.single e 1)
    let p : Equiv.Perm (ι ⊕ PUnit) := Equiv.swap (Sum.inl i) e
    have h : C.submatrix p id =
        fromBlocks (A.updateRow i v) (Matrix.of fun j (_ : PUnit) =>
          if j = i then c else u j) 0 1 := by
      ext (j|j) (k|k)
      · by_cases hj : j = i
        · subst j
          simp [C,p,e,B]
        · have h₁ : Sum.inl j ≠ (Sum.inl i : ι ⊕ PUnit) := fun h => hj (Sum.inl.inj h)
          have hp : p (Sum.inl j) = Sum.inl j := Equiv.swap_apply_of_ne_of_ne h₁ (by simp [e])
          simp [C,p,h₁,e,B,hj,Matrix.submatrix_apply,hp]
      · cases k
        by_cases hj : j = i
        · subst j
          simp [C,p,e,B]
        · have h₁ : Sum.inl j ≠ (Sum.inl i : ι ⊕ PUnit) := fun h => hj (Sum.inl.inj h)
          have hp : p (Sum.inl j) = Sum.inl j := Equiv.swap_apply_of_ne_of_ne h₁ (by simp [e])
          simp [C,p,h₁,e,B,hj,Matrix.submatrix_apply,hp]
      · cases j
        simp [C,p,e,B]
      · cases j; cases k
        simp [C,p,e,B]
    have hD := Matrix.det_permute p C
    rw [h,Matrix.det_fromBlocks_zero₂₁,det_one,mul_one] at hD
    have hs : Equiv.Perm.sign p = -1 := Equiv.Perm.sign_swap (by simp [e])
    rw [hs] at hD
    norm_num at hD
    change C.det = _
    linarith only [hD]
  change B.det = _
  rw [Matrix.det_eq_sum_mul_adjugate_col B e,Fintype.sum_sum_type]
  have hr : (∑ j : PUnit, B (Sum.inr j) e * B.adjugate e (Sum.inr j)) = c*A.det := by
    simp [B,e,hLast]
  rw [hr]
  simp only [hLeft,det_replace_row]
  simp only [B,e,Matrix.fromBlocks_apply₁₂,Matrix.replicateCol_apply,mul_neg,
    Finset.mul_sum,Finset.sum_neg_distrib]
  ring

theorem integrable_det_border_of_kernel_products {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (A : Matrix ι ι ℝ)
    (u v : ι → Ω → ℝ) (d : Ω → ℝ) (hd : Integrable d μ)
    (huv : ∀ i j, Integrable (fun x => u i x*v j x) μ) :
    Integrable (fun x => (fromBlocks A (replicateCol PUnit (fun i => u i x))
      (replicateRow PUnit (fun i => v i x)) (Matrix.of fun (_ _ : PUnit) => d x)).det) μ := by
  simp_rw [det_border]
  exact (hd.mul_const _).sub (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (huv i j).mul_const _)

/-- Integrate a bordered determinant when each kernel composition is
the retained entry multiplied by a difference of row and column weights. -/
theorem integral_det_border_of_kernel_composition {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (A : Matrix ι ι ℝ)
    (u v : ι → Ω → ℝ) (d : Ω → ℝ) (a b : ι → ℝ)
    (hd : Integrable d μ) (huv : ∀ i j, Integrable (fun x => u i x*v j x) μ)
    (hc : ∀ i j, (∫ x, u i x*v j x ∂μ) = (a i-b j)*A i j) :
    (∫ x, (fromBlocks A (replicateCol PUnit (fun i => u i x))
      (replicateRow PUnit (fun i => v i x)) (Matrix.of fun (_ _ : PUnit) => d x)).det ∂μ) =
        ((∫ x, d x ∂μ) - ((∑ i, a i)-(∑ j, b j)))*A.det := by
  have huv' (i j : ι) :
      Integrable (fun x => u i x*v j x*A.adjugate j i) μ := (huv i j).mul_const _
  simp_rw [det_border]
  rw [integral_sub (hd.mul_const _) (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => huv' i j),integral_mul_const]
  simp_rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => huv' i j),
    integral_finsetSum _ (fun j _ => huv' _ j),integral_mul_const,hc]
  have h (i j : ι) :
      (a i-b j)*A i j*A.adjugate j i =
        a i*(A i j*A.adjugate j i)-b j*(A i j*A.adjugate j i) := by ring
  simp_rw [h,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => b j * (A i j*A.adjugate j i))]
  simp_rw [← Finset.mul_sum,← Matrix.det_eq_sum_mul_adjugate_row,
    ← Matrix.det_eq_sum_mul_adjugate_col,← Finset.sum_mul]
  ring

end

end AggarwalHuang
