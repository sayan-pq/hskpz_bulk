import SixVertexJams.Confluent
import SixVertexJams.MomentMeasure
import Mathlib.GroupTheory.Perm.Fin

/-!
# Confluent determinants and the moment measure

The mixed spectral derivatives in the confluent limits are the entries of
the moment Gram matrix and its Laplace borders.
-/

namespace SixVertexJams.Confluent

open Matrix Filter Set MeasureTheory ProbabilityTheory Spectral
open scoped Topology

noncomputable section

theorem zero_mem_strip (P : Parameters) : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩

theorem analyticAt_iteratedDeriv_kernel (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (k : ℕ) :
    AnalyticAt ℝ (iteratedDeriv k P.kernel) u := by
  have h : iteratedDeriv k (mgf id (momentMeasure P)) =ᶠ[𝓝 u] iteratedDeriv k P.kernel :=
    (isOpen_Ioo.eventually_mem hu).mono fun _ h =>
      Filter.EventuallyEq.iteratedDeriv_eq k
        ((isOpen_Ioo.eventually_mem h).mono fun _ h' => mgf_momentMeasure P h')
  exact (analyticAt_iteratedDeriv_mgf (mem_interior_integrableExpSet_momentMeasure P hu) k).congr h

theorem derivativeHankel_eq_gram (P : Parameters) (n : ℕ) :
    derivativeHankel (n := n) P.kernel = FramedHankel.gram (momentMeasure P) (n + 1) := by
  ext i j
  rw [derivativeHankel, iteratedDeriv_kernel_eq_moment P (zero_mem_strip P)]
  simp only [FramedHankel.gram, zero_mul, Real.exp_zero, mul_one, pow_add]

theorem kernelDerivatives_eq_monomialLaplace (P : Parameters) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (fun i : Fin n => iteratedDeriv i.val P.kernel u) =
      FramedHankel.monomialLaplace (momentMeasure P) n u := by
  funext i
  exact iteratedDeriv_kernel_eq_moment P hu i.val

theorem framedDerivativeHankel_eq_framed_gram (P : Parameters) (n : ℕ) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    framedDerivativeHankel n P.kernel ξ ζ =
      FramedHankel.framed (FramedHankel.gram (momentMeasure P) (n + 1))
        (FramedHankel.monomialLaplace (momentMeasure P) (n + 1) ξ)
        (FramedHankel.monomialLaplace (momentMeasure P) (n + 1) ζ) (P.kernel (ξ + ζ)) := by
  rw [framedDerivativeHankel, derivativeHankel_eq_gram,
    kernelDerivatives_eq_monomialLaplace P (n + 1) hξ,
    kernelDerivatives_eq_monomialLaplace P (n + 1) hζ]

theorem singleDerivativeHankel_eq_gram_updateRow (P : Parameters) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    singleDerivativeHankel n P.kernel ξ =
      ((FramedHankel.gram (momentMeasure P) (n + 2)).updateRow (Fin.last (n + 1))
        (FramedHankel.monomialLaplace (momentMeasure P) (n + 2) ξ)).submatrix
          (finRotate (n + 2)).symm id := by
  have hLast : (finRotate (n + 2)).symm 0 = Fin.last (n + 1) :=
    (finRotate (n + 2)).symm_apply_eq.mpr (finRotate_last (n := n + 1)).symm
  have hSucc (i : Fin (n + 1)) : (finRotate (n + 2)).symm i.succ = i.castSucc :=
    (finRotate (n + 2)).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [singleDerivativeHankel_zero, submatrix_apply, hLast, updateRow_self]
    exact iteratedDeriv_kernel_eq_moment P hξ j.val
  · rw [singleDerivativeHankel_succ, submatrix_apply, hSucc, updateRow_ne (Fin.castSucc_ne_last i)]
    exact congrFun (congrFun (derivativeHankel_eq_gram P (n + 1)) i.castSucc) j

theorem det_singleDerivativeHankel_eq_gram_updateRow (P : Parameters) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (singleDerivativeHankel n P.kernel ξ).det = (-1 : ℝ) ^ (n + 1) *
      ((FramedHankel.gram (momentMeasure P) (n + 2)).updateRow (Fin.last (n + 1))
        (FramedHankel.monomialLaplace (momentMeasure P) (n + 2) ξ)).det := by
  rw [singleDerivativeHankel_eq_gram_updateRow P n hξ, det_permute, Equiv.Perm.sign_symm,
    sign_finRotate]
  norm_cast

theorem integrable_monomial_product (P : Parameters) (i j : ℕ) :
    Integrable (fun x : ℝ => x ^ i * x ^ j) (momentMeasure P) := by
  simpa only [pow_add, zero_mul, Real.exp_zero, mul_one] using
    integrable_pow_mul_exp_momentMeasure P (zero_mem_strip P) (i + j)

end

end SixVertexJams.Confluent
