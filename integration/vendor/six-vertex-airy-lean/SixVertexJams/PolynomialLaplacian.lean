import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Real.Basic

namespace SixVertexJams.Brownian

open MvPolynomial
open scoped BigOperators

noncomputable section

/-- The Euclidean Laplacian on a polynomial in finitely many real coordinates. -/
def polynomialLaplacian {ι : Type*} [Fintype ι] :
    MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  ∑ i : ι, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

@[simp] theorem polynomialLaplacian_apply {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    polynomialLaplacian p = ∑ i : ι, pderiv i (pderiv i p) := by
  simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

theorem totalDegree_pderiv_le {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) (i : ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, pderiv_monomial]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  by_cases hn : d i = 0
  · simp [hn]
  · have hSum : (d - Finsupp.single i 1).sum (fun _ e => e) + 1 = d.sum (fun _ e => e) := by
      have he := Finsupp.sub_add_single_one_cancel hn
      have hF : ∀ x : ι, (d - (Finsupp.single i 1 : ι →₀ ℕ)) x + Finsupp.single i 1 x = d x :=
        fun x => congrArg (fun p : ι →₀ ℕ => p x) he
      simp only [Finsupp.sum_fintype _ (fun (_ : ι) (e : ℕ) => e) (fun _ => rfl)]
      have heq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hF x)
      have hs : ∑ x : ι, (Finsupp.single i 1 : ι →₀ ℕ) x = 1 := by simp [Finsupp.single_apply]
      rw [Finset.sum_add_distrib, hs] at heq
      exact heq
    have hd' := MvPolynomial.le_totalDegree hd
    exact (totalDegree_monomial_le _ _).trans (by simpa only [Function.id_def] using
      (show (d - Finsupp.single i 1).sum (fun _ e => e) ≤ p.totalDegree - 1 by omega))

theorem totalDegree_polynomialLaplacian_le {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    (polynomialLaplacian p).totalDegree ≤ p.totalDegree - 2 := by
  rw [polynomialLaplacian_apply]
  apply totalDegree_finsetSum_le
  intro i _
  have h₁ := totalDegree_pderiv_le p i
  have h₂ := totalDegree_pderiv_le (pderiv i p) i
  omega

end

end SixVertexJams.Brownian
