module

public import HalfSpaceKPZ.Polymer.FredholmRegionLimit

/-! # Invariance of Fredholm determinants under scalar conjugation -/

noncomputable section

public section

open Filter MeasureTheory Matrix Set

namespace HalfSpaceKPZ.Polymer

/-- Conjugation by a pointwise nonzero scalar preserves every Fredholm coefficient. -/
theorem fredholmTerm_conjugate {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (w : X → ℝ) (hw : ∀ x, w x ≠ 0) (n : ℕ) :
    fredholmTerm μ (fun x y ↦ w x * K x y * (w y)⁻¹) n = fredholmTerm μ K n := by
  unfold fredholmTerm
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j ↦ K (z i) (z j))
  have he : Matrix.of (fun i j ↦ w (z i) * K (z i) (z j) * (w (z j))⁻¹) =
      diagonal (fun i ↦ w (z i)) * D * diagonal (fun j ↦ (w (z j))⁻¹) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, D]
  change (Matrix.of (fun i j ↦ w (z i) * K (z i) (z j) * (w (z j))⁻¹)).det = D.det
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  calc
    _ = D.det * (∏ i : Fin n, w (z i) * (w (z i))⁻¹) := by rw [Finset.prod_mul_distrib]; ring
    _ = D.det := by simp only [mul_inv_cancel₀ (hw _), Finset.prod_const_one, mul_one]

/-- Scalar conjugation leaves the Fredholm series itself unchanged. -/
theorem gramFredholmDet_conjugate {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (w : X → ℝ) (hw : ∀ x, w x ≠ 0) :
    gramFredholmDet μ (fun x y ↦ w x * K x y * (w y)⁻¹) = gramFredholmDet μ K := by
  unfold gramFredholmDet
  exact tsum_congr (fredholmTerm_conjugate μ K w hw)

/-- A positive constant change in the observation measure can be moved
into the kernel, where it contributes one factor per determinant row. -/
theorem gramFredholmDet_smul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {c : ℝ} (hc : 0 < c) (K : X → X → ℝ) :
    gramFredholmDet (ENNReal.ofReal c • μ) K = gramFredholmDet μ (fun x y ↦ c * K x y) := by
  unfold gramFredholmDet
  refine tsum_congr fun n ↦ ?_
  let _ : SigmaFinite (ENNReal.ofReal c • μ) := SMul.sigmaFinite c.toNNReal
  have hPi : Measure.pi (fun _ : Fin n ↦ ENNReal.ofReal c • μ) =
      (ENNReal.ofReal c)^n • Measure.pi (fun _ : Fin n ↦ μ) := by
    apply Measure.pi_eq
    intro s _
    simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold fredholmTerm
  rw [hPi, integral_smul_measure]
  congr 1
  rw [← ENNReal.ofReal_pow hc.le, ENNReal.toReal_ofReal (pow_nonneg hc.le _),
    smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  change c^n * (Matrix.of (fun i j : Fin n ↦ K (z i) (z j))).det =
    (Matrix.of (fun i j : Fin n ↦ c * K (z i) (z j))).det
  rw [show Matrix.of (fun i j : Fin n ↦ c * K (z i) (z j)) =
      c • Matrix.of (fun i j : Fin n ↦ K (z i) (z j)) by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]]
  simpa only [Fintype.card_fin] using
    (Matrix.det_smul (c := c) (A := Matrix.of (fun i j : Fin n ↦ K (z i) (z j)))).symm

end HalfSpaceKPZ.Polymer
