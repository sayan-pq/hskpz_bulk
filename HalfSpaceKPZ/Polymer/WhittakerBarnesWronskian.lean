module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Abel's identity for the Barnes moment determinant -/

public section

open Finset Matrix

namespace HalfSpaceKPZ.Polymer

private noncomputable def detMultilinear {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ ι → ℂ) ℂ :=
  let D : ContinuousMultilinearMap ℂ (fun _ : ι ↦ ι → ℂ) ℂ :=
    { Matrix.detRowAlternating.toMultilinearMap with
      cont := by
        change Continuous (fun A : ι → ι → ℂ ↦ Matrix.det A)
        have h : (fun A : ι → ι → ℂ ↦ Matrix.det A) = (fun A ↦
            ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i) := by
          funext A
          exact Matrix.det_apply' A
        rw [h]
        fun_prop }
  D.restrictScalars ℝ

/-- The determinant of a matrix of differentiable rows obeys the row-replacement rule. -/
theorem hasDerivAt_rowDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (D i j) t) :
    HasDerivAt (fun s ↦ (M s).det) (∑ i, ((M t).updateRow i (D i)).det) t := by
  have hRow (i : ι) : HasDerivAt (fun s ↦ M s i) (D i) t := hasDerivAt_pi.mpr (hM i)
  have h := (HasFDerivAt.multilinear_comp (f := detMultilinear) (fun i ↦ (hRow i).hasFDerivAt)).hasDerivAt
  convert h using 1
  · rfl
  · simp [ContinuousMultilinearMap.toContinuousLinearMap_apply,detMultilinear,Matrix.updateRow]
    rfl

/-- The determinant of a matrix solution of `M′ = A M` has derivative
`tr A` times the same determinant, even at a singular matrix. -/
theorem hasDerivAt_det_mulSystem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) ((A*M t) i j) t) :
    HasDerivAt (fun s ↦ (M s).det) ((∑ i, A i i)*(M t).det) t := by
  have h := hasDerivAt_rowDet hM
  have hRow (i : ι) : (A*M t) i = ∑ j, A i j • (M t) j := by
    funext k
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simpa only [hRow,Matrix.det_updateRow_sum,smul_eq_mul,Finset.sum_mul] using h

/-- Abel's identity with the antiderivative of the trace specified. -/
theorem exists_det_eq_exp_of_mulSystem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M A : ℝ → Matrix ι ι ℂ} {φ : ℝ → ℂ}
    (hM : ∀ t i j, HasDerivAt (fun s ↦ M s i j) ((A t*M t) i j) t)
    (hφ : ∀ t, HasDerivAt φ (∑ i, A t i i) t) :
    ∃ c : ℂ, ∀ t, (M t).det = c*Complex.exp (φ t) := by
  let G (t : ℝ) := (M t).det*Complex.exp (-φ t)
  have hd (t : ℝ) : HasDerivAt G 0 t := by
    have hE := (Complex.hasDerivAt_exp (-φ t)).scomp t (hφ t).neg
    have h := (hasDerivAt_det_mulSystem (hM t)).mul hE
    convert h using 1
    · rfl
    · simp only [Function.comp_apply,Pi.neg_apply,smul_eq_mul]
      ring
  refine ⟨G 0, fun t ↦ ?_⟩
  rw [← is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0]
  simp only [G,mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

end HalfSpaceKPZ.Polymer
