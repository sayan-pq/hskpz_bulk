import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integral of a pair of evaluation determinants

Integrating against independent coordinates multiplies the matrix of
one-coordinate pairings, with one term per permutation.
-/

namespace SixVertexJams.Dyson

open Matrix MeasureTheory Finset Equiv
open scoped BigOperators

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private def productTerm (f g : ι → Ω → ℝ) (σ τ : Equiv.Perm ι) (z : ι → Ω) : ℝ :=
  (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
    ∏ i, f (σ i) (z i) * g (τ i) (z i)

theorem integrable_evalDet_mul_evalDet (f g : ι → Ω → ℝ) (μ : Measure Ω) [SigmaFinite μ]
    (h : ∀ i j, Integrable (fun z => f i z * g j z) μ) :
    Integrable (fun z : ι → Ω =>
      Matrix.det (Matrix.of fun i j => f i (z j)) *
      Matrix.det (Matrix.of fun i j => g i (z j))) (Measure.pi fun _ => μ) := by
  have he (z : ι → Ω) :
      Matrix.det (Matrix.of fun i j => f i (z j)) *
        Matrix.det (Matrix.of fun i j => g i (z j)) =
        ∑ τ : Equiv.Perm ι, ∑ σ : Equiv.Perm ι, productTerm f g σ τ z := by
    simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    rw [productTerm, Finset.prod_mul_distrib]
    ring
  simp_rw [he]
  refine integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun σ _ => ?_
  unfold productTerm
  exact (Integrable.fintype_prod (fun i => h (σ i) (τ i))).const_mul _

theorem integral_evalDet_mul_evalDet (f g : ι → Ω → ℝ) (μ : Measure Ω) [SigmaFinite μ]
    (h : ∀ i j, Integrable (fun z => f i z * g j z) μ) :
    (∫ z : ι → Ω, Matrix.det (Matrix.of fun i j => f i (z j)) *
      Matrix.det (Matrix.of fun i j => g i (z j)) ∂Measure.pi (fun _ => μ)) =
    ((Fintype.card ι).factorial : ℝ) * Matrix.det (Matrix.of fun i j => ∫ z, f i z * g j z ∂μ) := by
  have he (z : ι → Ω) :
      Matrix.det (Matrix.of fun i j => f i (z j)) *
        Matrix.det (Matrix.of fun i j => g i (z j)) =
        ∑ τ : Equiv.Perm ι, ∑ σ : Equiv.Perm ι, productTerm f g σ τ z := by
    simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    rw [productTerm, Finset.prod_mul_distrib]
    ring
  have hI (τ σ : Equiv.Perm ι) :
      Integrable (productTerm f g σ τ) (Measure.pi fun _ => μ) := by
    unfold productTerm
    exact (Integrable.fintype_prod (fun i => h (σ i) (τ i))).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun τ _ => integrable_finsetSum _ (fun σ _ => hI τ σ))]
  simp_rw [integral_finsetSum _ (fun σ _ => hI _ σ)]
  let A : Matrix ι ι ℝ := Matrix.of fun i j => ∫ z, f i z * g j z ∂μ
  have hEach (τ σ : Equiv.Perm ι) :
      (∫ z, productTerm f g σ τ z ∂Measure.pi (fun _ => μ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ i, A (σ i) (τ i) := by
    unfold productTerm
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i z => f (σ i) z * g (τ i) z)]
    rfl
  simp_rw [hEach]
  have hInner (τ : Equiv.Perm ι) :
      (∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ i, A (σ i) (τ i)) = A.det := by
    let s : ℝ := (Equiv.Perm.sign τ : ℤ)
    have hs : s * s = 1 := by
      unfold s
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;> simp [e]
    calc
      _ = s * (A.submatrix id τ).det := by
        rw [Matrix.det_apply', Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        simp only [Matrix.submatrix_apply, id_eq]
        unfold s
        ring
      _ = _ := by rw [Matrix.det_permute', ← mul_assoc, hs, one_mul]
  simp_rw [hInner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end

end SixVertexJams.Dyson
