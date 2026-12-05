module

public import HalfSpaceKPZ.Polymer.HermiteGaussianOrthogonality
public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckVandermonde
public import HalfSpaceKPZ.Polymer.FredholmFiniteGram

/-! # The finite Hermite ensemble's gap probability -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- The determinant of the first Hermite modes evaluated on a labelled configuration. -/
@[expose] def hermiteDet {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n ↦ gaussianHermiteFunction i.val (x j)).det

@[fun_prop] theorem continuous_hermiteDet {n : ℕ} : Continuous (hermiteDet (n := n)) := by
  unfold hermiteDet
  exact (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by fun_prop).matrix_det

theorem hermiteDet_eq_vandermonde {n : ℕ} (x : Fin n → ℝ) :
    hermiteDet x = (∏ i : Fin n, (√(i.val.factorial : ℝ))⁻¹) *
      ((∏ j, √(heatKernel 1 (x j))) * (Matrix.vandermonde x).det) := by
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (hermitePolynomial i.val).eval (x j)
  let q (j : Fin n) := √(heatKernel 1 (x j))
  let c (i : Fin n) := (√(i.val.factorial : ℝ))⁻¹
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ q j * H i j
  have he : hermiteDet x = (Matrix.of fun i j ↦ c i * A i j).det := by
    unfold hermiteDet
    congr 1
    ext i j
    simp only [Matrix.of_apply, gaussianHermiteFunction, H, q, c, A, div_eq_mul_inv]
    ring
  have hH : H.det = (Matrix.vandermonde x).det := by
    rw [← Matrix.det_transpose H]
    exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
      (fun i ↦ hermitePolynomial i.val) (fun i ↦ hermitePolynomial_natDegree i.val)
      (fun i ↦ hermitePolynomial_monic i.val)).symm
  rw [he, Matrix.det_mul_column c A, Matrix.det_mul_row q H, hH]

private theorem noncollidingOUStationaryWeight_eq_hermiteDet_sq {n : ℕ} (x : Fin n → ℝ) :
    noncollidingOUStationaryWeight x =
      (∏ i : Fin n, (i.val.factorial : ℝ)) * hermiteDet x ^ 2 := by
  have hq : (∏ j, √(heatKernel 1 (x j)))^2 = ∏ j : Fin n, heatKernel 1 (x j) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (heatKernel_nonneg 1 (x j))
  have hc : (∏ i : Fin n, (i.val.factorial : ℝ)) *
      (∏ i : Fin n, (√(i.val.factorial : ℝ))⁻¹)^2 = 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    simp only [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (i.val.factorial : ℝ))]
    exact mul_inv_cancel₀ (by positivity)
  rw [hermiteDet_eq_vandermonde, mul_pow, mul_pow, hq]
  unfold noncollidingOUStationaryWeight
  rw [← mul_assoc, hc, one_mul, mul_comm]

private theorem integral_hermiteDet_sq {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (hi : ∀ i j : Fin n, Integrable (fun x ↦ gaussianHermiteFunction i.val x *
      gaussianHermiteFunction j.val x) μ) :
    (∫ x : Fin n → ℝ, hermiteDet x ^ 2 ∂Measure.pi (fun _ ↦ μ)) =
      (n.factorial : ℝ) * (finiteFeatureCovariance μ
        (fun i : Fin n ↦ gaussianHermiteFunction i.val)).det := by
  simpa only [hermiteDet, pow_two, Fintype.card_fin, finiteFeatureCovariance, mul_comm] using
    integral_det_mul_det_pi μ (fun i : Fin n ↦ gaussianHermiteFunction i.val)
      (fun i : Fin n ↦ gaussianHermiteFunction i.val) hi

theorem finiteFeatureCovariance_hermite_volume (n : ℕ) :
    finiteFeatureCovariance volume (fun i : Fin n ↦ gaussianHermiteFunction i.val) = 1 := by
  ext i j
  rw [finiteFeatureCovariance, Matrix.of_apply, integral_gaussianHermiteFunction_mul, Matrix.one_apply]
  simp only [Fin.val_inj]

/-- The exact finite Gaussian unitary eigenvalue weight normalization. -/
theorem integral_noncollidingOUStationaryWeight_eq_factorials (n : ℕ) :
    (∫ x, noncollidingOUStationaryWeight (n := n) x ∂Measure.pi (fun _ ↦ volume)) =
      (∏ i : Fin n, (i.val.factorial : ℝ)) * n.factorial := by
  simp_rw [noncollidingOUStationaryWeight_eq_hermiteDet_sq, integral_const_mul,
    integral_hermiteDet_sq volume (fun i j : Fin n ↦ integrable_gaussianHermiteFunction_mul i.val j.val),
    finiteFeatureCovariance_hermite_volume, Matrix.det_one, mul_one]

/-- The normalized starting density written in terms of the Hermite modes. -/
theorem noncollidingOUStationaryWeight_div_integral_eq_hermiteDet_sq {n : ℕ} (x : Fin n → ℝ) :
    noncollidingOUStationaryWeight x /
      (∫ z, noncollidingOUStationaryWeight (n := n) z ∂Measure.pi (fun _ ↦ volume)) =
      hermiteDet x ^ 2 / (n.factorial : ℝ) := by
  rw [noncollidingOUStationaryWeight_eq_hermiteDet_sq, integral_noncollidingOUStationaryWeight_eq_factorials,
    mul_div_mul_left _ _ (by positivity)]

end HalfSpaceKPZ.Polymer
