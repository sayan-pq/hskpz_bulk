import AggarwalHuang.DeformedDysonKernel
import AggarwalHuang.DeterminantDeletion

/-!
# Biorthogonality and one-site integration for the deformed kernel
-/

namespace AggarwalHuang

open Matrix MeasureTheory ProbabilityTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BigOperators NNReal ENNReal

noncomputable section

def dysonDualPolynomial {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  ∑ j : Fin n, y^j.val*(dysonMomentMatrix t x)⁻¹ j i

theorem dysonDeformedKernel_eq_dual_sum {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (y z : ℝ) :
    dysonDeformedKernel t x y z =
      ∑ i : Fin n, dysonDualPolynomial t x i y * heatDensity t (z-x i) := by
  simp only [dysonDeformedKernel,dysonDualPolynomial,Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem integrable_heatDensity_pow {t : ℝ} (ht : 0 < t) (a : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ => heatDensity t (z-a)*z^k) volume := by
  have hV : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have h := integrable_gaussianPower a t.toNNReal k
  rw [gaussianReal_of_var_ne_zero _ hV] at h
  have hI := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF a t.toNNReal)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp h
  simpa only [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul,
    shiftedHeatDensity_eq_pdf ht.le] using hI

theorem integrable_heatDensity_mul_dysonDual {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (i j : Fin n) :
    Integrable (fun y : ℝ => heatDensity t (y-x i)*dysonDualPolynomial t x j y) volume := by
  simp only [dysonDualPolynomial,Finset.mul_sum,← mul_assoc]
  exact integrable_finsetSum _ fun k _ => (integrable_heatDensity_pow ht (x i) k.val).mul_const _

theorem dysonDeformed_biorthogonal {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (i j : Fin n) :
    (∫ y, heatDensity t (y-x i)*dysonDualPolynomial t x j y) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have hV : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have hM : IsUnit (dysonMomentMatrix t x).det := by
    rw [det_dysonMomentMatrix]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx.injective)
  have hEval (k : Fin n) :
      (∫ y, heatDensity t (y-x i)*y^k.val) = dysonMomentMatrix t x i k := by
    unfold dysonMomentMatrix
    rw [integral_gaussianReal_eq_integral_smul hV]
    simp_rw [smul_eq_mul,shiftedHeatDensity_eq_pdf ht.le]
  simp only [dysonDualPolynomial,Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (integrable_heatDensity_pow ht (x i) k.val).mul_const _)]
  simp_rw [integral_mul_const,hEval]
  change (dysonMomentMatrix t x * (dysonMomentMatrix t x)⁻¹) i j = _
  rw [mul_nonsing_inv _ hM]

private theorem dysonDeformedKernel_product_expand {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (a b : ℝ) :
    (fun y => dysonDeformedKernel t x a y * dysonDeformedKernel t x y b) =
      fun y => ∑ i : Fin n, ∑ j : Fin n,
        (heatDensity t (y-x i)*dysonDualPolynomial t x j y)*
          (dysonDualPolynomial t x i a * heatDensity t (b-x j)) := by
  funext y
  simp only [dysonDeformedKernel_eq_dual_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dysonDeformedKernel_convolution {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (a b : ℝ) :
    Integrable (fun y => dysonDeformedKernel t x a y*dysonDeformedKernel t x y b) volume ∧
    (∫ y, dysonDeformedKernel t x a y*dysonDeformedKernel t x y b) = dysonDeformedKernel t x a b := by
  simp only [dysonDeformedKernel_product_expand t x a b]
  have h (i j : Fin n) : Integrable (fun y : ℝ =>
      (heatDensity t (y-x i)*dysonDualPolynomial t x j y)*
        (dysonDualPolynomial t x i a*heatDensity t (b-x j))) volume :=
    (integrable_heatDensity_mul_dysonDual ht x i j).mul_const _
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j),?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  simp_rw [integral_finsetSum _ (fun j _ => h _ j),integral_mul_const,dysonDeformed_biorthogonal ht hx]
  simp [dysonDeformedKernel_eq_dual_sum,Matrix.one_apply]

theorem dysonDeformedKernel_trace {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) :
    Integrable (fun y => dysonDeformedKernel t x y y) volume ∧
      (∫ y, dysonDeformedKernel t x y y) = (n:ℝ) := by
  have h (i : Fin n) : Integrable (fun y => dysonDualPolynomial t x i y *
      heatDensity t (y-x i)) volume := by
    simpa only [mul_comm] using integrable_heatDensity_mul_dysonDual ht x i i
  simp only [dysonDeformedKernel_eq_dual_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => h i),?_⟩
  rw [integral_finsetSum _ (fun i _ => h i)]
  simp_rw [mul_comm (dysonDualPolynomial t x _ _),dysonDeformed_biorthogonal ht hx]
  simp

/-- Integrating out a coordinate of the deformed determinant reduces
its size by one, with the usual multiplicity of an unlabelled site. -/
theorem integral_dysonDeformedKernel_delete {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) (z : ι → ℝ) :
    let p (y : ℝ) : ι ⊕ PUnit.{1} → ℝ := Sum.elim z (fun _ => y)
    (∫ y, (Matrix.of fun i j => dysonDeformedKernel t x (p y i) (p y j)).det) =
      ((n:ℝ)-Fintype.card ι)*(Matrix.of fun i j => dysonDeformedKernel t x (z i) (z j)).det := by
  intro p
  let K := dysonDeformedKernel t x
  let A := Matrix.of fun i j => K (z i) (z j)
  have hEq (y : ℝ) :
      (Matrix.of fun i j => K (p y i) (p y j)) =
        fromBlocks A (replicateCol PUnit (fun i => K (z i) y))
          (replicateRow PUnit (fun i => K y (z i))) (Matrix.of fun (_ _ : PUnit) => K y y) := by
    ext i j
    cases i <;> cases j <;> rfl
  change (∫ y, (Matrix.of fun i j => K (p y i) (p y j)).det) = _*A.det
  simp_rw [hEq]
  have heq : (n:ℝ)-Fintype.card ι =
      (∫ y, K y y)-((∑ _ : ι, (1:ℝ))-(∑ _ : ι, (0:ℝ))) := by
    have hTrace : (∫ y, K y y) = (n:ℝ) := (dysonDeformedKernel_trace ht hx).2
    simp [hTrace]
  rw [heq]
  exact integral_det_border_of_kernel_composition volume A
    (fun i y => K (z i) y) (fun i y => K y (z i)) (fun y => K y y)
    (fun _ => 1) (fun _ => 0) (dysonDeformedKernel_trace ht hx).1
    (fun i j => (dysonDeformedKernel_convolution ht hx (z i) (z j)).1)
    (fun i j => by simpa [A,K] using (dysonDeformedKernel_convolution ht hx (z i) (z j)).2)

end

end AggarwalHuang
