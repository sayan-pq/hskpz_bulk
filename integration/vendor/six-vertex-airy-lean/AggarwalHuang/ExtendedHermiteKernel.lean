import AggarwalHuang.HermiteMehler
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The extended Hermite kernel and its two-slice determinant

This kernel is written relative to the stationary Gaussian measure.
The normalized Hermite basis and the scalar Mehler identity identify
both branches of its time-ordered spectral expansion.
-/

namespace AggarwalHuang

open Matrix Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

def hermiteTimeProjection (n : ℕ) (δ x y : ℝ) : ℝ :=
  ∑ k : Fin n, Real.exp ((k.val:ℝ)*δ) * gaussianHermite k.val x * gaussianHermite k.val y

/-- The forward Mehler transition is subtracted when the row time
precedes the column time. -/
def extendedHermiteKernel (n : ℕ) (s x t y : ℝ) : ℝ :=
  hermiteTimeProjection n (s-t) x y -
    if s < t then mehlerKernel (Real.exp (s-t)) x y else 0

@[simp]
theorem extendedHermiteKernel_sameTime (n : ℕ) (t x y : ℝ) :
    extendedHermiteKernel n t x t y = gaussianHermiteKernel n x y := by
  simp [extendedHermiteKernel,hermiteTimeProjection,gaussianHermiteKernel]

theorem extendedHermiteKernel_forward {s t : ℝ} (hst : s < t) (n : ℕ) (x y : ℝ) :
    extendedHermiteKernel n s x t y =
      -(∑' j : ℕ, Real.exp (((j+n:ℕ):ℝ)*(s-t)) *
        gaussianHermite (j+n) x * gaussianHermite (j+n) y) := by
  have hρ : |Real.exp (s-t)| < 1 := by
    rw [Real.abs_exp]
    exact Real.exp_lt_one_iff.mpr (sub_neg.mpr hst)
  have h := (hasSum_gaussianHermite_eq_mehlerKernel hρ x y).summable.sum_add_tsum_nat_add n
  rw [(hasSum_gaussianHermite_eq_mehlerKernel hρ x y).tsum_eq,
    ← Fin.sum_univ_eq_sum_range] at h
  simp_rw [← Real.exp_nat_mul] at h
  rw [extendedHermiteKernel,if_pos hst,hermiteTimeProjection,← h]
  ring

/-- Determinant of a two-slice projection after subtracting a directed
transition. The identity holds for arbitrary square evaluation matrices. -/
theorem det_twoSlice_projection_sub_transition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B D P : Matrix ι ι ℝ) [Invertible D] :
    (fromBlocks (Aᵀ*A) (Aᵀ*D*B-P) (Bᵀ*⅟D*A) (Bᵀ*B)).det =
      A.det * B.det * (⅟D).det * P.det := by
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 Aᵀ 0 (Bᵀ*⅟D)
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks A (D*B) 0 1
  let W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 0 (-P) 1 0
  have hW : W.det = P.det := by
    let T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 1 0 1
    have hDetT : T.det = 1 := by
      change (fromBlocks (1 : Matrix ι ι ℝ) 1 0 1).det = 1
      simp only [det_fromBlocks_zero₂₁,det_one,mul_one]
    have hWT : W*T = fromBlocks 0 (-P) 1 1 := by
      simp [W,T,fromBlocks_multiply]
    have h := congrArg Matrix.det hWT
    rw [det_mul,hDetT,mul_one,det_fromBlocks_one₂₂] at h
    simpa using h
  have hFactor : fromBlocks (Aᵀ*A) (Aᵀ*D*B-P) (Bᵀ*⅟D*A) (Bᵀ*B) = L*(W*R) := by
    simp [L,W,R,fromBlocks_multiply,Matrix.mul_assoc,sub_eq_add_neg,add_comm]
  rw [hFactor,det_mul,det_mul,hW]
  have hL : L.det = B.det*(⅟D).det := by
    change (fromBlocks 1 Aᵀ 0 (Bᵀ*⅟D)).det = _
    rw [det_fromBlocks_zero₂₁,det_one,one_mul,det_mul,det_transpose]
  have hR : R.det = A.det := by
    change (fromBlocks A (D*B) 0 1).det = _
    rw [det_fromBlocks_zero₂₁,det_one,mul_one]
  rw [hL,hR]
  ring

end

end AggarwalHuang
