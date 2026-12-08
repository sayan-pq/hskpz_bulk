import AggarwalHuang.HeatHalflinePencil
import AggarwalHuang.HeatLinearCombination
import AggarwalHuang.FiniteZeroSignFactor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Sign of the next polynomial moment at a half-line pencil root
-/

namespace AggarwalHuang

open Set Polynomial MeasureTheory

noncomputable section

private theorem integral_pos_off_finset {f : ℝ → ℝ} (hI : Integrable f volume)
    (hNon : ∀ z, 0 ≤ f z) (T : Finset ℝ) (hPos : ∀ z ∉ T, 0 < f z) :
    0 < ∫ z, f z := by
  rw [integral_pos_iff_support_of_nonneg hNon hI]
  have hZ : (volume : Measure ℝ) ((T : Set ℝ)ᶜ) = ⊤ := by
    rw [Set.compl_eq_univ_diff,measure_diff_null ((Finset.finite_toSet T).measure_zero volume),Real.volume_univ]
  refine (by rw [hZ]; exact ENNReal.zero_lt_top : 0 < (volume : Measure ℝ) ((T : Set ℝ)ᶜ)).trans_le
    (measure_mono ?_)
  intro z hz
  exact (hPos z hz).ne'

private theorem heatHalflinePencil_weight_mul_pos {s lam z : ℝ} (h : lam ∈ Ioo (0:ℝ) 1)
    (hz : z ≠ s) : 0 < heatHalflinePencilWeight s lam z*(z-s) := by
  rcases lt_or_gt_of_ne hz with hL | hR
  · unfold heatHalflinePencilWeight
    rw [if_neg (not_lt.mpr hL.le),zero_sub]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.1) (sub_neg.mpr hL)
  · unfold heatHalflinePencilWeight
    rw [if_pos hR]
    exact mul_pos (sub_pos.mpr h.2) (sub_pos.mpr hR)

private def finsetRootPolynomial (S : Finset ℝ) (s : ℝ) : Polynomial ℝ :=
  (X-C s)*∏ r ∈ S, (X-C r)

private theorem finsetRootPolynomial_monic (S : Finset ℝ) (s : ℝ) :
    (finsetRootPolynomial S s).Monic :=
  (monic_X_sub_C s).mul (monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r)

private theorem finsetRootPolynomial_natDegree (S : Finset ℝ) (s : ℝ) :
    (finsetRootPolynomial S s).natDegree = S.card+1 := by
  unfold finsetRootPolynomial
  rw [(monic_X_sub_C s).natDegree_mul (monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r),
    natDegree_X_sub_C]
  have h := natDegree_prod_of_monic (s := S) (f := fun r : ℝ => X-C r) (fun r _ => monic_X_sub_C r)
  simp only [natDegree_X_sub_C,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at h
  rw [h,Nat.add_comm]

private theorem finsetRootPolynomial_eval (S : Finset ℝ) (s z : ℝ) :
    (finsetRootPolynomial S s).eval z = (z-s)*∏ r ∈ S, (z-r) := by
  simp only [finsetRootPolynomial,eval_mul,eval_sub,eval_X,eval_C,eval_prod]

/-- For the normalized left null combination of the Gaussian moment
system, the next monomial has a positive signed moment. -/
theorem heatHalflinePencil_leftBorder_pos {m : ℕ} {t : ℝ} (ht : 0 < t)
    {x c : Fin (m+1) → ℝ} (hx : StrictMono x) (hc : c (Fin.last m)=1)
    (s lam : ℝ) (hlam : lam ∈ Ioo (0:ℝ) 1)
    (hI : ∀ p : Polynomial ℝ, Integrable
      (fun z => heatLinearCombination t x c z*(heatHalflinePencilWeight s lam z*p.eval z)) volume)
    (hZero : ∀ p : Polynomial ℝ, p.natDegree < m+1 →
      (∫ z, heatLinearCombination t x c z*(heatHalflinePencilWeight s lam z*p.eval z)) = 0) :
    0 < ∫ z, heatLinearCombination t x c z*(heatHalflinePencilWeight s lam z*z^(m+1)) := by
  classical
  let f := heatLinearCombination t x c
  let w := heatHalflinePencilWeight s lam
  have hc₀ : c ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at hc
    exact zero_ne_one hc
  obtain ⟨T,hT,hRoots⟩ := exists_finset_heatLinearCombination_zeros ht hx hc₀
  obtain ⟨S,hST,d,hd,hSign⟩ := exists_sign_factor_of_finite_zeros
    (continuous_heatLinearCombination t x c) T hRoots
  have hW (z : ℝ) : 0 ≤ w z*(z-s) := by
    by_cases hz : z=s
    · simp [hz]
    · exact (heatHalflinePencil_weight_mul_pos hlam hz).le
  let Q := finsetRootPolynomial S s
  have hPos : 0 < ∫ z, d*(f z*(w z*Q.eval z)) := by
    have hE (z : ℝ) :
      d*(f z*(w z*Q.eval z)) = (w z*(z-s))*(d*f z*∏ r ∈ S, (z-r)) := by
      rw [finsetRootPolynomial_eval]
      ring
    refine integral_pos_off_finset ((hI Q).const_mul d)
      (fun z => by rw [hE]; exact mul_nonneg (hW z) (hSign z).1) (insert s T) ?_
    intro z hz
    rw [hE]
    have hz' : z ≠ s ∧ z ∉ T := by simpa only [Finset.mem_insert,not_or] using hz
    exact mul_pos (heatHalflinePencil_weight_mul_pos hlam hz'.1) ((hSign z).2 hz'.2)
  have hS : S.card ≥ m := by
    by_contra! h
    have hDeg : Q.natDegree < m+1 := by rw [finsetRootPolynomial_natDegree]; omega
    rw [integral_const_mul,hZero Q hDeg,mul_zero] at hPos
    exact (lt_irrefl 0) hPos
  have hSTcard : S.card = T.card := le_antisymm (Finset.card_le_card hST) (by omega)
  have hS_eq : S=T := Finset.eq_of_subset_of_card_le hST hSTcard.ge
  have hTcard : T.card = m := by omega
  let a := T.orderEmbOfFin hTcard
  have hOrient (z : ℝ) (hz : z ∉ T) :
      ∃ d > 0, f z = d*(∏ r ∈ S, (z-r)) := by
    have ha (i : Fin m) : f (a i)=0 := (hRoots _).mpr (T.orderEmbOfFin_mem hTcard i)
    have hz' (i : Fin m) : z ≠ a i := fun h => hz (h ▸ T.orderEmbOfFin_mem hTcard i)
    obtain ⟨b,hb,hEq⟩ := heatLinearCombination_sign_of_all_roots ht hx hc a.strictMono ha hz'
    refine ⟨b,hb,?_⟩
    rw [hS_eq,← Finset.map_orderEmbOfFin_univ _ hTcard,Finset.prod_map]
    exact hEq
  have hQPos : 0 < ∫ z, f z*(w z*Q.eval z) := by
    refine integral_pos_off_finset (hI Q) (fun z => ?_) (insert s T) (fun z hz => ?_)
    · by_cases hz : z ∈ T
      · simp [(hRoots _).mpr hz,f]
      · obtain ⟨b,hb,hEq⟩ := hOrient z hz
        rw [hEq,finsetRootPolynomial_eval,show
          b*(∏ r ∈ S, (z-r))*(w z*((z-s)*∏ r ∈ S, (z-r))) =
            b*(w z*(z-s))*(∏ r ∈ S, (z-r))^2 by ring]
        exact mul_nonneg (mul_nonneg hb.le (hW z)) (sq_nonneg _)
    · have hz' : z ≠ s ∧ z ∉ T := by simpa only [Finset.mem_insert,not_or] using hz
      obtain ⟨b,hb,hEq⟩ := hOrient z hz'.2
      rw [hEq,finsetRootPolynomial_eval,show
        b*(∏ r ∈ S, (z-r))*(w z*((z-s)*∏ r ∈ S, (z-r))) =
          b*(w z*(z-s))*(∏ r ∈ S, (z-r))^2 by ring]
      have hn : (∏ r ∈ S, (z-r)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro r hr
        exact sub_ne_zero.mpr fun h => hz'.2 (h ▸ hST hr)
      exact mul_pos (mul_pos hb (heatHalflinePencil_weight_mul_pos hlam hz'.1)) (sq_pos_of_ne_zero hn)
  have hQ : IsMonicOfDegree Q (m+1) :=
    ⟨by rw [finsetRootPolynomial_natDegree]; omega,finsetRootPolynomial_monic S s⟩
  let P : Polynomial ℝ := X^(m+1)
  let R := Q-P
  have hDegR : R.natDegree < m+1 := hQ.natDegree_sub_lt (by omega) (by
    exact ⟨natDegree_X_pow _,monic_X_pow _⟩)
  have hR (z : ℝ) : f z*(w z*R.eval z) = f z*(w z*Q.eval z)-f z*(w z*P.eval z) := by
    rw [show R.eval z = Q.eval z-P.eval z from eval_sub Q P z]
    ring
  have hE := hZero R hDegR
  simp_rw [show (fun z => heatLinearCombination t x c z*(heatHalflinePencilWeight s lam z*R.eval z)) =
    (fun z => f z*(w z*Q.eval z)-f z*(w z*P.eval z)) from funext hR] at hE
  rw [integral_sub (hI Q) (hI P),sub_eq_zero] at hE
  rw [hE] at hQPos
  simpa only [P,eval_pow,eval_X] using hQPos

end
end AggarwalHuang
