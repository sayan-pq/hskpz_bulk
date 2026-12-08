import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity of sorted Hermitian eigenvalues

The trace of the square bounds the sorted eigenvalues on bounded matrix
sets. In a convergent subsequence, the characteristic polynomial then
identifies every limiting ordered vector.
-/

namespace SixVertexJams.Dyson

open Matrix Polynomial Filter Set
open scoped Topology BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev HermitianMatrix (ι : Type*) := {A : Matrix ι ι ℂ // A.IsHermitian}

/-- The real eigenvalues in decreasing order, counted with multiplicity. -/
def sortedEigenvalues (A : HermitianMatrix ι) : Fin (Fintype.card ι) → ℝ :=
  A.property.eigenvalues₀

theorem sortedEigenvalues_antitone (A : HermitianMatrix ι) : Antitone (sortedEigenvalues A) :=
  A.property.eigenvalues₀_antitone

theorem charpoly_eq_sortedEigenvalues (A : HermitianMatrix ι) :
    A.val.charpoly = ∏ i, (X - C ((sortedEigenvalues A i : ℝ) : ℂ)) := by
  rw [A.property.charpoly_eq]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  symm
  apply Fintype.prod_equiv e
  intro i
  simp [sortedEigenvalues, Matrix.IsHermitian.eigenvalues, e]

private theorem trace_mul_self_eq_sum_sortedEigenvalues (A : HermitianMatrix ι) :
    (A.val * A.val).trace.re = ∑ i, (sortedEigenvalues A i) ^ 2 := by
  let U : Matrix ι ι ℂ := A.property.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (A.property.eigenvalues i : ℂ))
  have hA : A.val = U * D * star U := A.property.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hD : D * D = Matrix.diagonal (fun i => (A.property.eigenvalues i : ℂ) ^ 2) := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
  have hSq : A.val * A.val = U * (D * D) * star U := by
    rw [hA]
    calc
      _ = U * D * ((star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_assoc U]
  have hTrace : (U * (D * D) * star U).trace = (D * D).trace := by
    rw [Matrix.trace_mul_comm (U * (D * D)), ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hSq, hTrace, hD, Matrix.trace_diagonal, Complex.re_sum]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  symm
  apply Fintype.sum_equiv e
  intro i
  simp [sortedEigenvalues, Matrix.IsHermitian.eigenvalues, e]

theorem sq_sortedEigenvalues_le_trace_mul_self (A : HermitianMatrix ι)
    (i : Fin (Fintype.card ι)) :
    (sortedEigenvalues A i) ^ 2 ≤ (A.val * A.val).trace.re := by
  rw [trace_mul_self_eq_sum_sortedEigenvalues]
  exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem sortedVector_eq_of_prod_eq (A : HermitianMatrix ι) (v : Fin (Fintype.card ι) → ℝ)
    (hv : Antitone v) (hP : (∏ i, (X - C (v i : ℂ))) = A.val.charpoly) :
    v = sortedEigenvalues A := by
  apply List.ofFn_injective
  have hR := congrArg (fun p : ℂ[X] => (p.roots.map Complex.re).sort (· ≥ ·)) hP
  have hS : (A.val.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn (sortedEigenvalues A) :=
    A.property.sort_roots_charpoly_eq_eigenvalues₀
  change ((∏ i, (X - C (v i : ℂ))).roots.map Complex.re).sort (· ≥ ·) =
    (A.val.charpoly.roots.map Complex.re).sort (· ≥ ·) at hR
  rw [hS] at hR
  have hProd : (∏ i, (X - C (v i : ℂ))).roots =
      Multiset.map (fun i => (v i : ℂ)) (Finset.univ : Finset (Fin (Fintype.card ι))).val := by
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hProd] at hR
  simp_rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    Complex.ofReal_re, Multiset.coe_sort] at hR
  rw [List.mergeSort_of_pairwise] at hR
  · exact hR
  · exact List.pairwise_ofFn.mpr (fun i j hij => by simpa using hv hij.le)

/-- The real eigenvalues written in increasing order. -/
def increasingEigenvalues (A : HermitianMatrix ι) (i : Fin (Fintype.card ι)) : ℝ :=
  sortedEigenvalues A i.rev

theorem increasingVector_eq_of_prod_eq (A : HermitianMatrix ι) (v : Fin (Fintype.card ι) → ℝ)
    (hv : Monotone v) (hP : (∏ i, (X - C (v i : ℂ))) = A.val.charpoly) :
    v = increasingEigenvalues A := by
  let w := v ∘ Fin.rev
  have hw : Antitone w := fun _ _ h => hv (Fin.rev_le_rev.mpr h)
  have hProd : (∏ i, (X - C (w i : ℂ))) = A.val.charpoly := by
    rw [← hP]
    exact Fintype.prod_equiv Fin.revPerm _ _ fun i => rfl
  have h := sortedVector_eq_of_prod_eq A w hw hProd
  funext i
  simpa only [w, Function.comp_apply, Fin.rev_rev, increasingEigenvalues] using congrFun h i.rev

/-- Ordered eigenvalues vary continuously as the Hermitian matrix changes,
even when eigenvalues coincide. -/
theorem continuous_sortedEigenvalues : Continuous (sortedEigenvalues : HermitianMatrix ι →
    Fin (Fintype.card ι) → ℝ) := by
  letI : FirstCountableTopology (Matrix ι ι ℂ) := by
    change FirstCountableTopology (ι → ι → ℂ)
    infer_instance
  apply continuous_iff_seqContinuous.mpr
  intro B A hB
  apply tendsto_of_subseq_tendsto
  intro f hf
  let C (j : ℕ) := B (f j)
  have hC : Tendsto C atTop (𝓝 A) := hB.comp hf
  let R := Real.sqrt (|(A.val * A.val).trace.re| + 1)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let K := Metric.closedBall (0 : Fin (Fintype.card ι) → ℝ) R
  have hTr : Continuous (fun A : HermitianMatrix ι => (A.val * A.val).trace.re) :=
    Complex.continuous_re.comp ((continuous_subtype_val.mul continuous_subtype_val).matrix_trace)
  have hEv : ∀ᶠ j in atTop, ((C j).val * (C j).val).trace.re < R ^ 2 := by
    have hc := hTr.continuousAt.tendsto.comp hC
    have hLe : (A.val * A.val).trace.re < R ^ 2 := by
      change (A.val * A.val).trace.re < Real.sqrt (|(A.val * A.val).trace.re| + 1) ^ 2
      rw [Real.sq_sqrt (by positivity)]
      linarith only [le_abs_self ((A.val * A.val).trace.re)]
    exact hc (Iio_mem_nhds hLe)
  have hK : ∃ᶠ j in atTop, sortedEigenvalues (C j) ∈ K := by
    apply Eventually.frequently
    filter_upwards [hEv] with j hj
    change dist (sortedEigenvalues (C j)) 0 ≤ R
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro i
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hR.le, sq_abs]
    exact (sq_sortedEigenvalues_le_trace_mul_self (C j) i).trans hj.le
  obtain ⟨v, hv, g, hg, hV⟩ := (isCompact_closedBall (0 : Fin (Fintype.card ι) → ℝ) R).tendsto_subseq' hK
  have hC' : Tendsto (C ∘ g) atTop (𝓝 A) := hC.comp hg.tendsto_atTop
  have hvAM : Antitone v := by
    intro i j hij
    have hi := (continuous_apply i).continuousAt.tendsto.comp hV
    have hj := (continuous_apply j).continuousAt.tendsto.comp hV
    exact le_of_tendsto_of_tendsto hj hi (Eventually.of_forall fun k => sortedEigenvalues_antitone (C (g k)) hij)
  have he (z : ℂ) : (∏ i, (z - (v i : ℂ))) = A.val.charpoly.eval z := by
    let G (M : HermitianMatrix ι) := (Matrix.scalar ι z - M.val).det
    have hG : Continuous G := (continuous_const.sub continuous_subtype_val).matrix_det
    have hΓ := hG.continuousAt.tendsto.comp hC'
    have hProdT : Tendsto (fun k => ∏ i, (z - (sortedEigenvalues (C (g k)) i : ℂ))) atTop
        (𝓝 (∏ i, (z - (v i : ℂ)))) := by
      apply tendsto_finsetProd
      intro i _
      exact (((Complex.continuous_ofReal.comp (continuous_apply i)).continuousAt.tendsto).comp hV).const_sub z
    have hEq (k : ℕ) : G (C (g k)) = ∏ i, (z - (sortedEigenvalues (C (g k)) i : ℂ)) := by
      unfold G
      rw [← Matrix.eval_charpoly, charpoly_eq_sortedEigenvalues]
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hL := tendsto_nhds_unique hProdT (hΓ.congr hEq)
    rw [hL]
    exact (Matrix.eval_charpoly _ _).symm
  have hPoly : (∏ i, (X - Polynomial.C (v i : ℂ))) = A.val.charpoly := by
    apply Polynomial.funext
    intro z
    simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using he z
  have hvEq := sortedVector_eq_of_prod_eq A v hvAM hPoly
  exact ⟨g, hvEq ▸ hV⟩

end

end SixVertexJams.Dyson
