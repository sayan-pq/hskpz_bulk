import AggarwalHuang.DeformedDysonWeightedCount

/-!
# Integrating the deformed Dyson determinant over products of a measurable region
-/

namespace AggarwalHuang

open Filter Set MeasureTheory Matrix
open SixVertexJams.Dyson

noncomputable section

private def deformedRegionDetTerm {n k : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (f : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) (y : Fin k → ℝ) : ℝ :=
  (Equiv.Perm.sign σ : ℤ) * ∏ i,
    heatDensity t (y i-x (f i))*dysonDualPolynomial t x (f (σ.symm i)) (y i)

private theorem dysonDeformedKernel_det_eq_sum {n k : ℕ} (t : ℝ) (x : Fin n → ℝ) (y : Fin k → ℝ) :
    (Matrix.of (fun i j : Fin k => dysonDeformedKernel t x (y i) (y j))).det =
      ∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k), deformedRegionDetTerm t x f σ y := by
  classical
  simp only [Matrix.det_apply',Matrix.of_apply,dysonDeformedKernel_eq_dual_sum,
    Finset.prod_univ_sum,Finset.mul_sum,Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro σ _
  unfold deformedRegionDetTerm
  simp only [Finset.prod_mul_distrib]
  have h := Equiv.prod_comp (σ : Fin k ≃ Fin k)
    (fun i => dysonDualPolynomial t x (f (σ.symm i)) (y i))
  simp only [Equiv.symm_apply_apply] at h
  rw [h,mul_comm (∏ i, dysonDualPolynomial t x (f (σ.symm i)) (y i))]

private theorem integrable_deformedRegionDetTerm_mul_prod {n k : ℕ} {t : ℝ}
    (x : Fin n → ℝ) (μ : Measure ℝ) [SigmaFinite μ] (g : ℝ → ℝ)
    (h : ∀ i j : Fin n, Integrable (fun y => (heatDensity t (y-x i)*dysonDualPolynomial t x j y)*g y) μ)
    (f : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    Integrable (fun y : Fin k → ℝ => deformedRegionDetTerm t x f σ y * ∏ i, g (y i))
      (Measure.pi fun _ : Fin k => μ) := by
  have hI := (Integrable.fintype_prod (fun i => h (f i) (f (σ.symm i)))).const_mul
    (((Equiv.Perm.sign σ : ℤ) : ℝ))
  simpa only [Finset.prod_mul_distrib,← mul_assoc,deformedRegionDetTerm] using hI

theorem integrable_dysonDeformedDet_mul_prod {n k : ℕ} {t : ℝ}
    (x : Fin n → ℝ) (μ : Measure ℝ) [SigmaFinite μ] (g : ℝ → ℝ)
    (h : ∀ i j : Fin n, Integrable (fun y => (heatDensity t (y-x i)*dysonDualPolynomial t x j y)*g y) μ) :
    Integrable (fun y : Fin k → ℝ =>
      (Matrix.of (fun i j : Fin k => dysonDeformedKernel t x (y i) (y j))).det * ∏ i, g (y i))
      (Measure.pi fun _ : Fin k => μ) := by
  simp_rw [dysonDeformedKernel_det_eq_sum,Finset.sum_mul]
  exact integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun σ _ =>
    integrable_deformedRegionDetTerm_mul_prod x μ g h f σ

theorem integrable_dysonDeformedRegionDet {n k : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (S : Set ℝ) :
    Integrable (fun y : Fin k → ℝ => (Matrix.of (fun i j : Fin k => dysonDeformedKernel t x (y i) (y j))).det)
      (Measure.pi fun _ : Fin k => (volume : Measure ℝ).restrict S) := by
  simpa only [Finset.prod_const_one,mul_one] using
    integrable_dysonDeformedDet_mul_prod (k := k) (t := t) x (volume.restrict S) (fun _ => 1)
      (fun i j => by simpa only [mul_one] using (integrable_heatDensity_mul_dysonDual ht x i j).restrict)

set_option maxHeartbeats 800000 in
/-- Finite-rank determinant integration against a product of one-variable weights. -/
theorem integral_dysonDeformedDet_mul_prod_eq_sum_submatrixDet {n k : ℕ} {t : ℝ}
    (x : Fin n → ℝ) (μ : Measure ℝ) [SigmaFinite μ] (g : ℝ → ℝ)
    (h : ∀ i j : Fin n, Integrable (fun y => (heatDensity t (y-x i)*dysonDualPolynomial t x j y)*g y) μ) :
    let C := Matrix.of (fun i j : Fin n =>
      ∫ y, (heatDensity t (y-x i)*dysonDualPolynomial t x j y)*g y ∂μ)
    (∫ y : Fin k → ℝ,
      (Matrix.of (fun i j : Fin k => dysonDeformedKernel t x (y i) (y j))).det * (∏ i, g (y i))
        ∂Measure.pi (fun _ : Fin k => μ)) = ∑ f : Fin k → Fin n, (C.submatrix f f).det := by
  classical
  intro C
  simp_rw [dysonDeformedKernel_det_eq_sum,Finset.sum_mul]
  rw [integral_finsetSum _ (fun f _ => integrable_finsetSum _ fun σ _ =>
    integrable_deformedRegionDetTerm_mul_prod x μ g h f σ)]
  apply Finset.sum_congr rfl
  intro f _
  rw [integral_finsetSum _ (fun σ _ => integrable_deformedRegionDetTerm_mul_prod x μ g h f σ),Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  let A (i : Fin k) (y : ℝ) := (heatDensity t (y-x (f i))*dysonDualPolynomial t x (f (σ.symm i)) y)*g y
  have he (y : Fin k → ℝ) : deformedRegionDetTerm t x f σ y * (∏ i, g (y i)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, A i (y i)) := by
    simp only [deformedRegionDetTerm,A,Finset.prod_mul_distrib,← mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,integral_fintype_prod_eq_prod A]
  simp only [Matrix.submatrix_apply]
  congr 1
  change (∏ i : Fin k, C (f i) (f (σ.symm i))) = _
  simpa only [Equiv.symm_apply_apply] using ((Equiv.prod_comp (σ : Fin k ≃ Fin k) fun i =>
    C (f i) (f (σ.symm i)))).symm

/-- All integrated factorial correlations of the finite rank kernel are the tuple minors of
its measurable-set compression. The identity applies also to orders exceeding the rank. -/
theorem integral_dysonDeformedRegionDet_eq_sum_submatrixDet {n k : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (S : Set ℝ) :
    (∫ y : Fin k → ℝ, (Matrix.of (fun i j : Fin k => dysonDeformedKernel t x (y i) (y j))).det
      ∂Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict S)) =
      ∑ f : Fin k → Fin n, ((dysonRegionCompression t x S).submatrix f f).det := by
  simpa only [Finset.prod_const_one,mul_one,dysonRegionCompression] using
    integral_dysonDeformedDet_mul_prod_eq_sum_submatrixDet (k := k) (t := t) x (volume.restrict S) (fun _ => 1)
      (fun i j => by simpa only [mul_one] using (integrable_heatDensity_mul_dysonDual ht x i j).restrict)

end
end AggarwalHuang
