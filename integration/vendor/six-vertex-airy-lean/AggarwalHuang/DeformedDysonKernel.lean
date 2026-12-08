import SixVertexJams.DysonMotionMeasure
import SixVertexJams.GaussianPolynomialMoments
import SixVertexJams.HeatConvolution
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A finite correlation kernel for Dyson motion from distinct particles

The Gaussian moment matrix is an ordinary Vandermonde matrix times
a unit upper triangular coefficient matrix. Its inverse turns the
Dyson transition density into a determinant of a finite-rank kernel.
-/

namespace AggarwalHuang

open Filter Matrix MeasureTheory ProbabilityTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BigOperators NNReal

noncomputable section

theorem integrable_gaussianPower (a : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun z : ℝ => z^k) (gaussianReal a v) := by
  have h : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal a v)) := by simp
  simpa only [id_eq,zero_mul,Real.exp_zero,mul_one] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet h k

def centeredGaussianMoment (v : ℝ≥0) (k : ℕ) : ℝ :=
  ∫ z, (z:ℝ)^k ∂gaussianReal 0 v

private theorem gaussianPower_shift (a : ℝ) (v : ℝ≥0) (j : ℕ) :
    (∫ z, (z:ℝ)^j ∂gaussianReal a v) =
      ∑ k ∈ Finset.range (j+1), a^k*(j.choose k:ℝ)*centeredGaussianMoment v (j-k) := by
  have hMap := gaussianReal_map_add_const (μ := (0:ℝ)) (v := v) a
  rw [zero_add] at hMap
  have hAdd : Measurable (fun z : ℝ => z+a) := measurable_id'.add_const _
  have hPow : Measurable (fun z : ℝ => z^j) := measurable_id'.pow_const _
  rw [← hMap, integral_map hAdd.aemeasurable hPow.aestronglyMeasurable]
  have hPoly (z : ℝ) : (z+a)^j =
      ∑ k ∈ Finset.range (j+1), (a^k*(j.choose k:ℝ))*z^(j-k) := by
    rw [add_comm z a,add_pow]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hPoly]
  rw [integral_finsetSum _ (fun k _ => (integrable_gaussianPower 0 v (j-k)).const_mul _)]
  simp_rw [integral_const_mul,centeredGaussianMoment]

def dysonMomentMatrix {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ z, (z:ℝ)^j.val ∂gaussianReal (x i) t.toNNReal

private def dysonMomentCoefficients (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (j.val.choose i.val:ℝ)*centeredGaussianMoment t.toNNReal (j.val-i.val)

theorem dysonMomentMatrix_eq_vandermonde_mul {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    dysonMomentMatrix t x = vandermonde x * dysonMomentCoefficients n t := by
  ext i j
  rw [dysonMomentMatrix,gaussianPower_shift,Matrix.mul_apply]
  simp only [dysonMomentCoefficients,vandermonde_apply,← mul_assoc]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => x i^k*(j.val.choose k:ℝ)*centeredGaussianMoment t.toNNReal (j.val-k)) n]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro k hk hK
  have hkj : j.val < k := by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hK
  simp [Nat.choose_eq_zero_of_lt hkj]

theorem det_dysonMomentMatrix {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    (dysonMomentMatrix t x).det = (vandermonde x).det := by
  have hTri : (dysonMomentCoefficients n t).BlockTriangular id := by
    intro i j hij
    have h : j.val < i.val := hij
    simp [dysonMomentCoefficients,Nat.choose_eq_zero_of_lt h]
  have hOne (i : Fin n) : dysonMomentCoefficients n t i i = 1 := by
    simp [dysonMomentCoefficients,centeredGaussianMoment]
  rw [dysonMomentMatrix_eq_vandermonde_mul,det_mul,det_of_upperTriangular hTri]
  simp [hOne]

def dysonDeformedKernel {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (y z : ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i : Fin n, y^j.val*(dysonMomentMatrix t x)⁻¹ j i*
    heatDensity t (z-x i)

theorem dysonDeformedKernel_eval_matrix {n : ℕ} (t : ℝ) (x z : Fin n → ℝ) :
    (Matrix.of fun i j => dysonDeformedKernel t x (z i) (z j)) =
      vandermonde z * (dysonMomentMatrix t x)⁻¹ * heatMatrix t x z := by
  ext i j
  simp [dysonDeformedKernel,Matrix.mul_apply,Finset.sum_mul,vandermonde_apply,heatMatrix]
  rw [Finset.sum_comm]

/-- The full ordered snapshot density of deformed Dyson motion. -/
theorem dysonMotion_strictDensity_eq_deformed_det {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x z : Fin n → ℝ} (hx : StrictMono x) (hz : StrictMono z) :
    chamberHeatDensity t x z =
      (Matrix.of fun i j => dysonDeformedKernel t x (z i) (z j)).det := by
  have hX := det_vandermonde_ne_zero_iff.mpr hx.injective
  have hZ := det_vandermonde_ne_zero_iff.mpr hz.injective
  rw [chamberHeatDensity,normalizedHeatKernel_eq_det_div ht.ne' hx hz,
    dysonDeformedKernel_eval_matrix,det_mul,det_mul,det_nonsing_inv,
    det_dysonMomentMatrix,Ring.inverse_eq_inv]
  field_simp [hX,hZ]

end

end AggarwalHuang
