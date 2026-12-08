import AggarwalHuang.HeatMomentPencilRealRoots
import AggarwalHuang.DeformedDysonCountMoments
import Mathlib.Data.Real.Star

/-!
# Exponential concentration for the deformed Dyson half-line count
-/

namespace AggarwalHuang

open Set Matrix Polynomial MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem exists_realDiagonal_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hS : M.charpoly.Splits) :
    ∃ p : Fin n → ℝ, (∀ i, M.charpoly.IsRoot (p i)) ∧
      M.charpoly = (diagonal p).charpoly := by
  let R := M.charpoly.roots
  let L := R.toList
  have hC : L.length = n := by
    rw [show L.length = R.card from Multiset.length_toList R]
    exact (splits_iff_card_roots.mp hS).trans (by rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])
  let e : Fin n ≃ Fin L.length := finCongr hC.symm
  let p (i : Fin n) := L.get (e i)
  refine ⟨p,fun i => ?_,?_⟩
  · apply (mem_roots (Matrix.charpoly_monic M).ne_zero).mp
    apply Multiset.mem_toList.mp
    exact List.get_mem _ _
  · rw [hS.eq_prod_roots_of_monic (Matrix.charpoly_monic M),Matrix.charpoly_diagonal]
    have hP : (∏ i : Fin n, (X-C (p i))) = ∏ j : Fin L.length, (X-C (L.get j)) :=
      e.prod_comp (fun j => X-C (L.get j))
    rw [hP,← Fin.prod_ofFn]
    have hList : List.ofFn (fun j => X-C (L.get j)) = L.map (fun a => X-C a) := by
      change List.ofFn ((fun a : ℝ => X-C a) ∘ L.get) = _
      rw [← List.map_ofFn,List.ofFn_get]
    rw [hList]
    change (R.map (fun a => X-C a)).prod = (L.map (fun a => X-C a)).prod
    rw [← Multiset.prod_coe,← Multiset.map_coe,show (L : Multiset ℝ) = R from Multiset.coe_toList R]

theorem det_one_add_smul_eq_of_charpoly_eq {n : ℕ} {M D : Matrix (Fin n) (Fin n) ℝ}
    (h : M.charpoly=D.charpoly) (v : ℝ) :
    (1+v • M).det = (1+v • D).det := by
  by_cases hv : v=0
  · simp [hv]
  let u := -(v⁻¹)
  have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hv)
  have hA (C : Matrix (Fin n) (Fin n) ℝ) :
      Matrix.scalar _ u-C = u • (1+v • C) := by
    have hU : u*v = -1 := by simp [u,hv]
    rw [smul_add,smul_smul,hU,neg_one_smul,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,sub_eq_add_neg]
  have hC := congrArg (fun p : Polynomial ℝ => p.eval u) h
  simp only [Matrix.eval_charpoly,hA,Matrix.det_smul,Fintype.card_fin] at hC
  exact mul_left_cancel₀ (pow_ne_zero _ hu) hC

private def detOneAddPolynomial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n+1), C ((∑ f : Fin j → Fin n, (M.submatrix f f).det)/(j.factorial:ℝ))*X^j

private theorem eval_detOneAddPolynomial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : ℝ) :
    (detOneAddPolynomial M).eval v = (1+v • M).det := by
  rw [det_one_add_smul_eq_tupleDeterminants,Fintype.card_fin]
  simp only [detOneAddPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem coeff_detOneAddPolynomial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (hk : k ≤ n) : (detOneAddPolynomial M).coeff k =
      (∑ f : Fin k → Fin n, (M.submatrix f f).det)/(k.factorial:ℝ) := by
  rw [detOneAddPolynomial,finsetSum_coeff,Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [coeff_X_pow,Ne.symm hj]
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

theorem trace_and_sq_eq_of_charpoly_eq {n : ℕ} (hn : 2 ≤ n)
    {M D : Matrix (Fin n) (Fin n) ℝ} (h : M.charpoly=D.charpoly) :
    M.trace = D.trace ∧ (M*M).trace = (D*D).trace := by
  have hP : detOneAddPolynomial M = detOneAddPolynomial D := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro v _
    simp only [Set.mem_setOf_eq,eval_detOneAddPolynomial,det_one_add_smul_eq_of_charpoly_eq h]
  have h₁ := congrArg (fun p : Polynomial ℝ => p.coeff 1) hP
  simp only [coeff_detOneAddPolynomial _ (show 1 ≤ n by omega),sum_submatrixDet_one,Nat.factorial_one,
    Nat.cast_one,div_one] at h₁
  have h₂ := congrArg (fun p : Polynomial ℝ => p.coeff 2) hP
  simp only [coeff_detOneAddPolynomial _ hn,sum_submatrixDet_two,Nat.factorial_two,Nat.cast_ofNat,h₁] at h₂
  exact ⟨h₁,by linarith only [h₂]⟩

/-- A matrix with real spectrum in `[0,1]` has the same centered
determinant bound as its diagonal representative. -/
theorem centered_det_exp_bound_of_split {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hS : M.charpoly.Splits) (hR : ∀ a : ℝ, M.charpoly.IsRoot a → a ∈ Icc 0 1)
    (θ : ℝ) (hθ : |θ| ≤ 1) :
    Real.exp (-θ*M.trace)*(1+(Real.exp θ-1) • M).det ≤
      Real.exp (θ^2*(M.trace-(M*M).trace)) := by
  obtain ⟨p,hP,hC⟩ := exists_realDiagonal_charpoly M hS
  have hDiag : (diagonal p).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => (hR _ (hP i)).1)
  have hComp : (1-diagonal p).PosSemidef := by
    rw [← Matrix.diagonal_one']
    rw [show diagonal (1 : Fin n → ℝ)-diagonal p = Matrix.diagonal ((1 : Fin n → ℝ)-p) by
      exact Matrix.diagonal_sub (1 : Fin n → ℝ) p]
    exact Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (hR _ (hP i)).2)
  have hTr := trace_and_sq_eq_of_charpoly_eq hn hC
  rw [hTr.1,hTr.2,det_one_add_smul_eq_of_charpoly_eq hC]
  exact centered_det_exp_bound _ hDiag hComp θ hθ

/-- The centered exponential moment of the actual deformed count is
bounded using the trace defect of its finite half-line compression. -/
theorem centered_exp_gueCountAbove_deformed_bound {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s θ : ℝ) (hθ : |θ| ≤ 1) :
    let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
    let M := dysonCountCompression t x.val s
    let N (y : Fin n → ℝ) := (gueCountAbove s y : ℝ)-M.trace
    Integrable (fun y => Real.exp (θ*N y)) μ ∧
      (∫ y, Real.exp (θ*N y) ∂μ) ≤ Real.exp (θ^2*(M.trace-(M*M).trace)) := by
  intro μ M N
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hN : Measurable N :=
    ((Measurable.of_discrete (f := fun a : ℕ => (a : ℝ))).comp (measurable_gueCountAbove s)).sub_const _
  constructor
  · have hE : Measurable (fun y => Real.exp (θ*N y)) := Real.continuous_exp.measurable.comp (hN.const_mul _)
    apply (integrable_const (Real.exp (|θ| *((n:ℝ)+|M.trace|)))).mono' hE.aestronglyMeasurable
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hLe : (gueCountAbove s y : ℝ) ≤ n := by exact_mod_cast (show gueCountAbove s y ≤ n by
      simpa using gueCountAbove_le_card s y)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold N
    exact (abs_sub _ _).trans (add_le_add_left (by rwa [abs_of_nonneg (Nat.cast_nonneg _)]) _)
  · have hF : (fun y => Real.exp (θ*N y)) =
        fun y => Real.exp (-θ*M.trace)*Real.exp (θ*(gueCountAbove s y : ℝ)) := by
      funext y
      rw [← Real.exp_add]
      unfold N
      congr 1
      ring
    rw [hF,integral_const_mul,integral_exp_gueCountAbove_deformed ht]
    apply centered_det_exp_bound_of_split hn M (dysonCountCompression_splits ht x.property s) _ θ hθ
    intro a ha
    exact Ioo_subset_Icc_self (dysonCountCompression_real_root ht x.property s a ha).1

end
end AggarwalHuang
