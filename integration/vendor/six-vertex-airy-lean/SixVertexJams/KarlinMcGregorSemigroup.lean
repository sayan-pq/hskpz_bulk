import SixVertexJams.HeatConvolution
import SixVertexJams.DeterminantIntegral
import SixVertexJams.WeylChamberIntegral

/-!
# Convolution of the Karlin–McGregor determinants
-/

namespace SixVertexJams.Dyson

open Matrix Set Finset MeasureTheory Equiv
open scoped BigOperators ENNReal

noncomputable section

theorem integrable_heatDet_product {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : Fin n → ℝ) :
    Integrable (fun z => (heatMatrix s x z).det * (heatMatrix t z y).det) volume := by
  let f (i : Fin n) (z : ℝ) := heatDensity s (z - x i)
  let g (i : Fin n) (z : ℝ) := heatDensity t (y i - z)
  have h := integrable_evalDet_mul_evalDet f g volume
    (fun i j => integrable_heatDensity_mul s t (x i) (y j) hs ht)
  convert h using 1
  funext z
  change (heatMatrix s x z).det * (heatMatrix t z y).det =
    (heatMatrix s x z).det * (heatMatrix t z y).transpose.det
  rw [Matrix.det_transpose]

theorem integral_heatDet_product {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : Fin n → ℝ) :
    (∫ z, (heatMatrix s x z).det * (heatMatrix t z y).det) =
      (n.factorial : ℝ) * (heatMatrix (s + t) x y).det := by
  let f (i : Fin n) (z : ℝ) := heatDensity s (z - x i)
  let g (i : Fin n) (z : ℝ) := heatDensity t (y i - z)
  have h := integral_evalDet_mul_evalDet f g volume
    (fun i j => integrable_heatDensity_mul s t (x i) (y j) hs ht)
  have he (z : Fin n → ℝ) :
      (heatMatrix s x z).det * (heatMatrix t z y).det =
      Matrix.det (Matrix.of fun i j => f i (z j)) * Matrix.det (Matrix.of fun i j => g i (z j)) := by
    change _ = (heatMatrix s x z).det * (heatMatrix t z y).transpose.det
    rw [Matrix.det_transpose]
  have hM : (Matrix.of fun i j => ∫ z, f i z * g j z) = heatMatrix (s + t) x y := by
    ext i j
    exact integral_heatDensity_mul s t (x i) (y j) hs ht
  simpa only [he, hM, Fintype.card_fin, volume_pi] using! h

private theorem heatDet_product_perm {n : ℕ} (s t : ℝ) (x y z : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (heatMatrix s x (z ∘ σ)).det * (heatMatrix t (z ∘ σ) y).det =
      (heatMatrix s x z).det * (heatMatrix t z y).det := by
  change ((heatMatrix s x z).submatrix id σ).det * ((heatMatrix t z y).submatrix σ id).det = _
  rw [Matrix.det_permute', Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Heat convolution on increasing configurations has no factorial factor. -/
theorem integral_strictChamber_heatDet_product {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : Fin n → ℝ) :
    (∫ z in strictChamber n, (heatMatrix s x z).det * (heatMatrix t z y).det) =
      (heatMatrix (s + t) x y).det := by
  have h := integral_eq_factorial_mul_integral_strictChamber
    (fun z => (heatMatrix s x z).det * (heatMatrix t z y).det)
    (integrable_heatDet_product hs ht x y) (fun σ z => heatDet_product_perm s t x y z σ) (by
      intro z hz
      unfold Function.Injective at hz
      push_neg at hz
      obtain ⟨i, j, he, hne⟩ := hz
      have hZ := Matrix.det_zero_of_column_eq (M := heatMatrix s x z) hne (fun k => by
        change heatDensity s (z i - x k) = heatDensity s (z j - x k)
        rw [he])
      change (heatMatrix s x z).det * (heatMatrix t z y).det = 0
      rw [hZ, zero_mul])
  rw [integral_heatDet_product hs ht x y] at h
  exact (mul_left_cancel₀ (by positivity : (n.factorial : ℝ) ≠ 0) h).symm

/-- The normalized kernel composes against squared Vandermonde measure
in the interior of the endpoint chambers. -/
theorem integral_strictChamber_normalizedHeatKernel {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    (∫ z in strictChamber n,
      normalizedHeatKernel s x z * normalizedHeatKernel t z y * (Matrix.vandermonde z).det ^ 2) =
      normalizedHeatKernel (s + t) x y := by
  have hNon : (Matrix.vandermonde x).det * (Matrix.vandermonde y).det ≠ 0 :=
    mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hy.injective)
  have hE (z : Fin n → ℝ) :
      (heatMatrix s x z).det * (heatMatrix t z y).det =
      ((Matrix.vandermonde x).det * (Matrix.vandermonde y).det) *
        (normalizedHeatKernel s x z * normalizedHeatKernel t z y * (Matrix.vandermonde z).det ^ 2) := by
    rw [det_heatMatrix_eq_vandermonde hs.ne', det_heatMatrix_eq_vandermonde ht.ne']
    ring
  have h := integral_strictChamber_heatDet_product hs ht x y
  simp only [hE, integral_const_mul, det_heatMatrix_eq_vandermonde (add_pos hs ht).ne'] at h
  exact mul_left_cancel₀ hNon h

end

end SixVertexJams.Dyson
