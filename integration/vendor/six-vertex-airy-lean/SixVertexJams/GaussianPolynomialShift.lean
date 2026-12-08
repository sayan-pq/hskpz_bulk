import SixVertexJams.GaussianShiftMoments
import SixVertexJams.PolynomialLaplacian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Polynomial heat evolution in finitely many real coordinates
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def standardGaussianVectorMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

instance : IsProbabilityMeasure (standardGaussianVectorMeasure ι) := by
  unfold standardGaussianVectorMeasure
  infer_instance

def gaussianPolynomialShift (p : MvPolynomial ι ℝ) (x : ι → ℝ) (r : ℝ) : ℝ :=
  ∫ z, MvPolynomial.eval (fun i => x i + r * z i) p ∂standardGaussianVectorMeasure ι

private theorem eval_monomial_eq_prod (d : ι →₀ ℕ) (c : ℝ) (z : ι → ℝ) :
    MvPolynomial.eval z (monomial d c) = c * ∏ i : ι, z i ^ d i := by
  rw [eval_monomial, Finsupp.prod_fintype]
  intro i
  exact pow_zero _

theorem integrable_eval_gaussianShift (p : MvPolynomial ι ℝ) (x : ι → ℝ) (r : ℝ) :
    Integrable (fun z : ι → ℝ => MvPolynomial.eval (fun i => x i + r * z i) p)
      (standardGaussianVectorMeasure ι) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp only [eval_monomial_eq_prod]
    exact (Integrable.fintype_prod (fun i => integrable_shiftedNormalMoment (d i) (x i) r)).const_mul c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

@[simp] theorem gaussianPolynomialShift_zero (x : ι → ℝ) (r : ℝ) :
    gaussianPolynomialShift (0 : MvPolynomial ι ℝ) x r = 0 := by
  simp [gaussianPolynomialShift]

@[simp] theorem gaussianPolynomialShift_zero_scale (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    gaussianPolynomialShift p x 0 = MvPolynomial.eval x p := by
  simp [gaussianPolynomialShift]

theorem gaussianPolynomialShift_add (p q : MvPolynomial ι ℝ) (x : ι → ℝ) (r : ℝ) :
    gaussianPolynomialShift (p + q) x r =
      gaussianPolynomialShift p x r + gaussianPolynomialShift q x r := by
  simp only [gaussianPolynomialShift, map_add]
  exact integral_add (integrable_eval_gaussianShift p x r) (integrable_eval_gaussianShift q x r)

theorem gaussianPolynomialShift_sum {κ : Type*} (s : Finset κ) (p : κ → MvPolynomial ι ℝ)
    (x : ι → ℝ) (r : ℝ) :
    gaussianPolynomialShift (∑ i ∈ s, p i) x r =
      ∑ i ∈ s, gaussianPolynomialShift (p i) x r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp only [Finset.sum_insert hi, gaussianPolynomialShift_add, ih]

theorem gaussianPolynomialShift_monomial (d : ι →₀ ℕ) (c : ℝ) (x : ι → ℝ) (r : ℝ) :
    gaussianPolynomialShift (monomial d c) x r = c * ∏ i, shiftedNormalMoment (d i) (x i) r := by
  simp only [gaussianPolynomialShift, eval_monomial_eq_prod, integral_const_mul,
    standardGaussianVectorMeasure, shiftedNormalMoment]
  congr 1
  exact integral_fintype_prod_eq_prod (μ := fun _ : ι => gaussianReal 0 1)
    (fun i z => (x i + r * z) ^ d i)

private theorem pderiv_twice_monomial [DecidableEq ι] (d : ι →₀ ℕ) (c : ℝ) (i : ι) :
    pderiv i (pderiv i (monomial d c)) =
      monomial (d - Finsupp.single i 2) (c * (d i : ℝ) * ((d i - 1 : ℕ) : ℝ)) := by
  classical
  rw [pderiv_monomial, pderiv_monomial]
  have hd : d - Finsupp.single i 1 - Finsupp.single i 1 = d - Finsupp.single i 2 := by
    ext j
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h : i = j <;> simp [h] <;> omega
  rw [hd]
  simp

private theorem shiftedNormalMoment_prod_sub_single [DecidableEq ι] (d : ι →₀ ℕ) (x : ι → ℝ) (r : ℝ) (i : ι) :
    (∏ j : ι, shiftedNormalMoment (((d - Finsupp.single i 2 : ι →₀ ℕ)) j) (x j) r) =
      (∏ j ∈ Finset.univ.erase i, shiftedNormalMoment (d j) (x j) r) *
        shiftedNormalMoment (d i - 2) (x i) r := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, tsub_zero]
  · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]

/-- The Gaussian polynomial expectation satisfies the heat equation in the
noise scale. This proof uses exact scalar moments and independence. -/
theorem hasDerivAt_gaussianPolynomialShift (p : MvPolynomial ι ℝ) (x : ι → ℝ) (r : ℝ) :
    HasDerivAt (gaussianPolynomialShift p x)
      (r * gaussianPolynomialShift (polynomialLaplacian p) x r) r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hp : gaussianPolynomialShift (monomial d c) x =
        fun t => c * ∏ i, shiftedNormalMoment (d i) (x i) t :=
      funext (gaussianPolynomialShift_monomial d c x)
    rw [hp, polynomialLaplacian_apply, gaussianPolynomialShift_sum]
    have h := (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι))
      (fun i _ => hasDerivAt_shiftedNormalMoment (d i) (x i) r)).const_mul c
    refine h.congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pderiv_twice_monomial d c i, gaussianPolynomialShift_monomial, shiftedNormalMoment_prod_sub_single d x r i,
      smul_eq_mul]
    ring
  | add p q hp hq =>
    have he : gaussianPolynomialShift (p + q) x = fun t =>
        gaussianPolynomialShift p x t + gaussianPolynomialShift q x t :=
      funext (gaussianPolynomialShift_add p q x)
    rw [he, map_add, gaussianPolynomialShift_add, mul_add]
    exact hp.add hq

end

end SixVertexJams.Brownian
