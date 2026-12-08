import AggarwalHuang.DeformedDysonProjection
import AggarwalHuang.GaussianInverseHeat
import Mathlib.LinearAlgebra.Lagrange

/-!
# The Lagrange representation of the deformed Dyson kernel

Inverse Gaussian convolution turns each Lagrange polynomial for the
initial particles into a dual function for the transition kernel.
-/

namespace AggarwalHuang

open Complex Matrix MeasureTheory Polynomial ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BigOperators NNReal

noncomputable section

private theorem gaussianInverseMonomial_natDegree_le (t : ℝ) (j : ℕ) :
    (gaussianInverseMonomial t j).natDegree ≤ j := by
  unfold gaussianInverseMonomial
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  rw [realHermite_natDegree]
  exact mul_le_of_le_one_right (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le)

private theorem eval_eq_fin_coeff_sum {F : Type*} [CommSemiring F]
    {n : ℕ} {p : Polynomial F} (hn : p.natDegree < n) (y : F) :
    p.eval y = ∑ j : Fin n, p.coeff j.val*y^j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j*y^j) n]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hn]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

private def inverseGaussianCoefficients (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (gaussianInverseMonomial t j.val).coeff i.val

private theorem dysonMomentMatrix_mul_inverseGaussianCoefficients {n : ℕ} {t : ℝ}
    (ht : 0 < t) (x : Fin n → ℝ) :
    dysonMomentMatrix t x * inverseGaussianCoefficients n t = vandermonde x := by
  ext i j
  rw [Matrix.mul_apply,vandermonde_apply]
  change ∑ k : Fin n, (∫ y, y^k.val ∂gaussianReal (x i) t.toNNReal) *
    (gaussianInverseMonomial t j.val).coeff k.val = _
  let p := gaussianInverseMonomial t j.val
  have hDeg : p.natDegree < n := (gaussianInverseMonomial_natDegree_le t j.val).trans_lt j.isLt
  rw [← integral_gaussianInverseMonomial ht j.val (x i)]
  change _ = ∫ y, p.eval y ∂gaussianReal (x i) t.toNNReal
  simp_rw [eval_eq_fin_coeff_sum hDeg]
  rw [integral_finsetSum _ (fun k _ =>
    (integrable_gaussianPower (x i) t.toNNReal k.val).const_mul (p.coeff k.val))]
  simp_rw [integral_const_mul,mul_comm (p.coeff _)]
  rfl

def dysonLagrangePolynomial {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Polynomial ℝ :=
  Lagrange.basis Finset.univ x i

private theorem dysonLagrangePolynomial_natDegree_lt {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) : (dysonLagrangePolynomial x i).natDegree < n := by
  rw [dysonLagrangePolynomial,Lagrange.natDegree_basis hx.injOn (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin]
  exact Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.zero_lt_one

private def lagrangeCoefficientMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (dysonLagrangePolynomial x j).coeff i.val

private theorem vandermonde_mul_lagrangeCoefficientMatrix {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    vandermonde x * lagrangeCoefficientMatrix x = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [lagrangeCoefficientMatrix,vandermonde_apply,mul_comm ((x _)^_)]
  rw [← eval_eq_fin_coeff_sum (dysonLagrangePolynomial_natDegree_lt hx j)]
  by_cases hij : i = j
  · subst j
    simp [dysonLagrangePolynomial,Lagrange.eval_basis_self hx.injOn (Finset.mem_univ i)]
  · rw [Matrix.one_apply_ne hij,dysonLagrangePolynomial,
      Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]

theorem dysonDualPolynomial_eq_inverseGaussianLagrange {n : ℕ} {t : ℝ}
    (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) (i : Fin n) (y : ℝ) :
    dysonDualPolynomial t x i y =
      ∑ j : Fin n, (dysonLagrangePolynomial x i).coeff j.val *
        (gaussianInverseMonomial t j.val).eval y := by
  let M := dysonMomentMatrix t x
  let H := inverseGaussianCoefficients n t
  let L := lagrangeCoefficientMatrix x
  have hM : IsUnit M.det := by
    change IsUnit (dysonMomentMatrix t x).det
    rw [det_dysonMomentMatrix]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx.injective)
  have hML : M*(H*L) = 1 := by
    rw [← Matrix.mul_assoc,dysonMomentMatrix_mul_inverseGaussianCoefficients ht,
      vandermonde_mul_lagrangeCoefficientMatrix hx.injective]
  have hInv : M⁻¹ = H*L := by
    calc
      _ = M⁻¹*(M*(H*L)) := by rw [hML,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,nonsing_inv_mul _ hM,Matrix.one_mul]
  unfold dysonDualPolynomial
  change ∑ k : Fin n, y^k.val*M⁻¹ k i = _
  rw [hInv]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_eq_fin_coeff_sum ((gaussianInverseMonomial_natDegree_le t j.val).trans_lt j.isLt),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change y^k.val*((gaussianInverseMonomial t j.val).coeff k.val *
    (dysonLagrangePolynomial x i).coeff j.val) = _
  ring

private theorem integrable_shift_imaginary_gaussian_monomial (s y : ℝ) (j : ℕ) :
    Integrable (fun z : ℝ => ((y:ℂ)+I*((s*z:ℝ):ℂ))^j) (gaussianReal 0 1) := by
  let p : Polynomial ℂ := (C (y:ℂ)+C (I*(s:ℂ))*X)^j
  convert integrable_eval_complex_gaussian p using 1
  funext z
  push_cast
  simp only [p,eval_pow,eval_add,eval_mul,eval_C,eval_X]
  ring

theorem dysonDualPolynomial_eq_complex_gaussian {n : ℕ} {t : ℝ}
    (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) (i : Fin n) (y : ℝ) :
    (dysonDualPolynomial t x i y : ℂ) =
      ∫ z : ℝ, ((dysonLagrangePolynomial x i).map Complex.ofRealHom).eval
        ((y:ℂ)+I*((Real.sqrt t*z:ℝ):ℂ)) ∂gaussianReal 0 1 := by
  let p := dysonLagrangePolynomial x i
  have hp : (p.map Complex.ofRealHom).natDegree < n :=
    natDegree_map_le.trans_lt (dysonLagrangePolynomial_natDegree_lt hx.injective i)
  change _ = ∫ z : ℝ, (p.map Complex.ofRealHom).eval
    ((y:ℂ)+I*((Real.sqrt t*z:ℝ):ℂ)) ∂gaussianReal 0 1
  simp_rw [eval_eq_fin_coeff_sum hp]
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_shift_imaginary_gaussian_monomial (Real.sqrt t) y j.val).const_mul _)]
  simp_rw [integral_const_mul,integral_imaginary_gaussian_monomial ht,coeff_map,
    dysonDualPolynomial_eq_inverseGaussianLagrange ht hx]
  push_cast
  rfl

theorem dysonDeformedKernel_eq_complex_gaussian {n : ℕ} {t : ℝ}
    (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) (y z : ℝ) :
    (dysonDeformedKernel t x y z : ℂ) =
      ∑ i : Fin n, (∫ w : ℝ, ((dysonLagrangePolynomial x i).map Complex.ofRealHom).eval
        ((y:ℂ)+I*((Real.sqrt t*w:ℝ):ℂ)) ∂gaussianReal 0 1) *
        (heatDensity t (z-x i):ℂ) := by
  rw [dysonDeformedKernel_eq_dual_sum]
  push_cast
  simp_rw [dysonDualPolynomial_eq_complex_gaussian ht hx]
  simp only [Complex.ofReal_mul]

end

end AggarwalHuang
