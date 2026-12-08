import SixVertexJams.VandermondeHarmonic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace SixVertexJams.Dyson

open MvPolynomial Brownian Matrix Finset
open scoped BigOperators

noncomputable section

def vandermondePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p : Fin n × Fin n => p.1 < p.2

theorem mem_vandermondePairs {n : ℕ} (p : Fin n × Fin n) :
    p ∈ vandermondePairs n ↔ p.1 < p.2 := by simp [vandermondePairs]

theorem sum_vandermondePairs_eq_subtype_sum {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin n × Fin n → A) :
    (∑ p ∈ vandermondePairs n, f p) = ∑ p : {ij : Fin n × Fin n // ij.1 < ij.2}, f p.val := by
  rw [vandermondePairs, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

theorem vandermondePolynomial_eq_prod (n : ℕ) :
    vandermondePolynomial n = ∏ p ∈ vandermondePairs n, ((X p.2 : MvPolynomial (Fin n) ℝ) - X p.1) := by
  rw [vandermondePolynomial, Matrix.det_vandermonde]
  symm
  exact Finset.prod_finset_product' (vandermondePairs n) univ (fun i => Ioi i)
    (fun p => by simp [mem_vandermondePairs]) (f := fun i j => X j - X i)

private theorem pderiv_finsetProd {ι α : Type*} [DecidableEq α] (r : ι)
    (s : Finset α) (F : α → MvPolynomial ι ℝ) :
    pderiv r (∏ a ∈ s, F a) = ∑ a ∈ s, pderiv r (F a) * ∏ b ∈ s.erase a, F b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have he₀ : (insert a s).erase a = s := by
      ext b
      by_cases hb : b = a
      · subst b
        simp [ha]
      · simp [hb]
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha, he₀]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    have he : (insert a s).erase b = insert a (s.erase b) := by
      ext c
      by_cases hc : c = a
      · subst c
        simp [Ne.symm hba]
      · simp [hc]
    rw [he, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

theorem eval_pderiv_vandermondePolynomial {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (r : Fin n) :
    eval x (pderiv r (vandermondePolynomial n)) =
      ∑ p ∈ vandermondePairs n, ((if r = p.2 then (1 : ℝ) else 0) - (if r = p.1 then 1 else 0)) *
        ((Matrix.vandermonde x).det / (x p.2 - x p.1)) := by
  conv_lhs => rw [vandermondePolynomial_eq_prod, pderiv_finsetProd]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_mul]
  congr 1
  · rw [map_sub (pderiv (R := ℝ) r), map_sub]
    simp [pderiv_X, Pi.single_apply, eq_comm]
  · have hNe : x p.2 - x p.1 ≠ 0 :=
      sub_ne_zero.mpr (fun he => (ne_of_gt ((mem_vandermondePairs p).mp hp)) (hx he))
    simp only [map_prod, map_sub, eval_X]
    apply (eq_div_iff hNe).2
    rw [Finset.prod_erase_mul _ _ hp]
    have h := congrArg (eval x) (vandermondePolynomial_eq_prod n)
    simp only [eval_vandermondePolynomial, map_prod, map_sub, eval_X] at h
    exact h.symm

theorem polynomialLaplacian_mul {ι : Type*} [Fintype ι] (f g : MvPolynomial ι ℝ) :
    polynomialLaplacian (f * g) =
      polynomialLaplacian f * g + 2 * (∑ i : ι, pderiv i f * pderiv i g) + f * polynomialLaplacian g := by
  simp only [polynomialLaplacian_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul, map_add]
  ring

private theorem vandermonde_gradient_contraction {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (g : Fin n → ℝ) :
    (∑ i : Fin n, eval x (pderiv i (vandermondePolynomial n)) * g i) =
      ∑ p ∈ vandermondePairs n, ((Matrix.vandermonde x).det / (x p.2 - x p.1)) * (g p.2 - g p.1) := by
  simp only [eval_pderiv_vandermondePolynomial x hx, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  let c := (Matrix.vandermonde x).det / (x p.2 - x p.1)
  change (∑ i : Fin n, ((if i = p.2 then (1 : ℝ) else 0) - (if i = p.1 then 1 else 0)) * c * g i) =
    c * (g p.2 - g p.1)
  calc
    _ = c * ∑ i : Fin n, ((if i = p.2 then (1 : ℝ) else 0) - (if i = p.1 then 1 else 0)) * g i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The radial product identity used in the Hermitian bridge generator calculation. -/
theorem eval_polynomialLaplacian_vandermonde_mul {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (f : MvPolynomial (Fin n) ℝ) :
    eval x (polynomialLaplacian (vandermondePolynomial n * f)) =
      (Matrix.vandermonde x).det * eval x (polynomialLaplacian f) +
      2 * ∑ p ∈ vandermondePairs n, ((Matrix.vandermonde x).det / (x p.2 - x p.1)) *
        (eval x (pderiv p.2 f) - eval x (pderiv p.1 f)) := by
  rw [polynomialLaplacian_mul, polynomialLaplacian_vandermondePolynomial, zero_mul, zero_add]
  simp only [map_add, map_mul, map_ofNat, eval_vandermondePolynomial, map_sum]
  rw [vandermonde_gradient_contraction x hx]
  ring

end

end SixVertexJams.Dyson
