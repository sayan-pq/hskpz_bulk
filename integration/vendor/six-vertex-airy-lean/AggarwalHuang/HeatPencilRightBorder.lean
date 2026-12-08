import AggarwalHuang.HeatHalflinePencil
import Mathlib.Algebra.Polynomial.Splits

/-!
# Sign of the next Gaussian moment at a half-line pencil root
-/

namespace AggarwalHuang

open Matrix Polynomial Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

private theorem heatDet_snoc_zero_of_eq {m : ℕ} (t : ℝ) (x : Fin (m+1) → ℝ) (a : Fin m → ℝ)
    (i : Fin m) :
    (heatMatrix t x (Fin.snoc a (a i))).det = 0 := by
  apply Matrix.det_zero_of_column_eq (Fin.castSucc_lt_last i).ne
  intro j
  simp only [heatMatrix,Fin.snoc_castSucc,Fin.snoc_last]

/-- A signed density with the indicated sign changes and vanishing
earlier moments has strictly positive next Gaussian moment. -/
theorem last_heatMoment_pos_of_sign_changes {m : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) {a : Fin m → ℝ} (ha : StrictMono a)
    (g : ℝ → ℝ)
    (hInt : ∀ i, Integrable (fun z => heatDensity t (z-x i)*g z) volume)
    (hZero : ∀ i : Fin m, (∫ z, heatDensity t (z-x i.castSucc)*g z) = 0)
    (hSign : ∀ z, 0 ≤ (∏ i, (z-a i))*g z)
    (hPos : 0 < (volume : Measure ℝ) {z | 0 < (∏ i, (z-a i))*g z}) :
    0 < ∫ z, heatDensity t (z-x (Fin.last m))*g z := by
  let D (z : ℝ) := (heatMatrix t x (Fin.snoc a z)).det*g z
  let c (i : Fin (m+1)) := (-1:ℝ)^((i:ℕ)+m)*
    ((heatMatrix t x (Fin.snoc a (0:ℝ))).submatrix i.succAbove Fin.castSucc).det
  have hD (z : ℝ) : D z = ∑ i, c i*(heatDensity t (z-x i)*g z) := by
    unfold D
    rw [Matrix.det_succ_column _ (Fin.last m),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.succAbove_last]
    have hMinor : (heatMatrix t x (Fin.snoc a z)).submatrix i.succAbove Fin.castSucc =
        (heatMatrix t x (Fin.snoc a (0:ℝ))).submatrix i.succAbove Fin.castSucc := by
      ext j k
      simp only [Matrix.submatrix_apply,heatMatrix,Fin.snoc_castSucc]
    rw [hMinor]
    simp only [heatMatrix,Fin.snoc_last,Fin.val_last,c]
    ring
  have hDInt : Integrable D volume := by
    rw [funext hD]
    exact integrable_finsetSum _ fun i _ => (hInt i).const_mul _
  have hDSign (z : ℝ) : 0 ≤ D z := by
    by_cases h : ∃ i, z=a i
    · obtain ⟨i,rfl⟩ := h
      simp only [D,heatDet_snoc_zero_of_eq,zero_mul,le_refl]
    · push_neg at h
      obtain ⟨b,hb,hEq⟩ := heatDet_snoc_sign_factorization ht hx ha h
      unfold D
      rw [hEq,mul_assoc]
      exact mul_nonneg hb.le (hSign z)
  have hDPos : 0 < ∫ z, D z := by
    rw [integral_pos_iff_support_of_nonneg hDSign hDInt]
    refine hPos.trans_le (measure_mono ?_)
    intro z hz
    have hNon : ∀ i, z ≠ a i := by
      intro i h
      have hz0 : (∏ j, (z-a j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr h)
      change 0 < (∏ j, (z-a j))*g z at hz
      rw [hz0,zero_mul] at hz
      exact (lt_irrefl 0) hz
    obtain ⟨b,hb,hEq⟩ := heatDet_snoc_sign_factorization ht hx ha hNon
    apply ne_of_gt
    unfold D
    rw [hEq,mul_assoc]
    exact mul_pos hb hz
  have hC : 0 < c (Fin.last m) := by
    have hEq :
        (heatMatrix t x (Fin.snoc a (0:ℝ))).submatrix (Fin.last m).succAbove Fin.castSucc =
          heatMatrix t (x ∘ Fin.castSucc) a := by
      ext i j
      simp only [Matrix.submatrix_apply,Fin.succAbove_last,heatMatrix,Fin.snoc_castSucc,
        Function.comp_apply]
    have hx' : StrictMono (x ∘ Fin.castSucc) := hx.comp Fin.strictMono_castSucc
    unfold c
    rw [hEq,Fin.val_last,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul,
      det_heatMatrix_eq_vandermonde ht.ne']
    exact mul_pos (mul_pos (det_vandermonde_pos hx') (det_vandermonde_pos ha))
      (normalizedHeatKernel_pos_of_strictMono ht _ _ hx' ha)
  have hE (i : Fin m) :
      c i.castSucc*(∫ z, heatDensity t (z-x i.castSucc)*g z) = 0 := by rw [hZero,mul_zero]
  simp_rw [hD,integral_finsetSum _ (fun i _ => (hInt i).const_mul _),integral_const_mul] at hDPos
  rw [Fin.sum_univ_castSucc] at hDPos
  simp only [hE,Finset.sum_const_zero,zero_add] at hDPos
  exact pos_of_mul_pos_right hDPos hC.le

/-- At an eigenparameter of a prefix moment pencil, the monic null
polynomial has positive moment against the next shifted Gaussian. -/
theorem heatHalflinePencil_rightBorder_pos {m : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin (m+2) → ℝ} (hx : StrictMono x) {p : Polynomial ℝ} (hp : p.Monic)
    (hDeg : p.natDegree < m+1) (s lam : ℝ)
    (hI : ∀ i, Integrable (fun z =>
      heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) volume)
    (hZero : ∀ i : Fin (m+1),
      (∫ z, heatDensity t (z-x i.castSucc)*(heatHalflinePencilWeight s lam z*p.eval z)) = 0) :
    0 < ∫ z, heatDensity t (z-x (Fin.last (m+1)))*(heatHalflinePencilWeight s lam z*p.eval z) := by
  classical
  let w := heatHalflinePencilWeight s lam
  let Q : Polynomial ℝ := (X-C s)*p
  have hx' : StrictMono (x ∘ Fin.castSucc) := hx.comp Fin.strictMono_castSucc
  obtain ⟨hLam,hD,hCard,hNd,hs⟩ := heatHalflinePencil_nullPolynomial_roots ht hx' hp.ne_zero
    hDeg s lam (fun i => hI i.castSucc) hZero
  have hQ : Q.Monic := (monic_X_sub_C s).mul hp
  have hQDeg : Q.natDegree = m+1 := by
    unfold Q
    rw [natDegree_mul (X_sub_C_ne_zero _) hp.ne_zero,natDegree_X_sub_C]
    omega
  have hQR : Q.roots = {s}+p.roots := by unfold Q; rw [roots_mul hQ.ne_zero,roots_X_sub_C]
  have hQNd : Q.roots.Nodup := by
    rw [hQR,Multiset.nodup_add]
    refine ⟨by simp,hNd,?_⟩
    apply Multiset.disjoint_left.mpr
    intro z hz hpz
    have hz' := Multiset.mem_singleton.mp hz
    exact hs ((mem_roots hp.ne_zero).1 (hz' ▸ hpz))
  have hQCard : Q.roots.card = Q.natDegree := by
    rw [hQR,Multiset.card_add,Multiset.card_singleton,hCard,hQDeg]
    omega
  have hFCard : Q.roots.toFinset.card = m+1 := by
    rw [Multiset.toFinset_card_of_nodup hQNd,hQCard,hQDeg]
  let a := Q.roots.toFinset.orderEmbOfFin hFCard
  have hProd (z : ℝ) : (∏ i, (z-a i)) = (z-s)*p.eval z := by
    have h := (splits_iff_card_roots.mpr hQCard).eval_eq_prod_roots_of_monic hQ z
    change Q.eval z = _ at h
    rw [← show Q.roots.toFinset.val = Q.roots by rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hQNd]] at h
    rw [← Finset.prod_eq_multiset_prod] at h
    rw [← Finset.map_orderEmbOfFin_univ _ hFCard,Finset.prod_map] at h
    simpa only [Q,eval_mul,eval_sub,eval_X,eval_C,a,RelEmbedding.coe_toEmbedding] using h.symm
  have hW (z : ℝ) : 0 ≤ (z-s)*w z := by
    by_cases h : s < z
    · exact mul_nonneg (sub_nonneg.mpr h.le)
        (by simpa [w,heatHalflinePencilWeight,h] using sub_nonneg.mpr hLam.2.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (not_lt.mp h))
        (by simpa [w,heatHalflinePencilWeight,h] using neg_nonpos.mpr hLam.1.le)
  have hSign (z : ℝ) : 0 ≤ (∏ i, (z-a i))*(w z*p.eval z) := by
    rw [hProd,show (z-s)*p.eval z*(w z*p.eval z) = ((z-s)*w z)*(p.eval z)^2 by ring]
    exact mul_nonneg (hW z) (sq_nonneg _)
  have hPos : 0 < (volume : Measure ℝ) {z | 0 < (∏ i, (z-a i))*(w z*p.eval z)} := by
    let U := Ioi s \ (p.roots.toFinset : Set ℝ)
    have hSub : U ⊆ {z | 0 < (∏ i, (z-a i))*(w z*p.eval z)} := by
      intro z hz
      change 0 < (∏ i, (z-a i))*(w z*p.eval z)
      rw [hProd,show (z-s)*p.eval z*(w z*p.eval z) = ((z-s)*w z)*(p.eval z)^2 by ring]
      have hz' : s < z := hz.1
      have hp' : p.eval z ≠ 0 := fun h => hz.2 (Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).2 h))
      refine mul_pos (mul_pos (sub_pos.mpr hz') ?_) (sq_pos_of_ne_zero hp')
      simpa [w,heatHalflinePencilWeight,hz'] using sub_pos.mpr hLam.2
    have hU : (volume : Measure ℝ) U = ⊤ := by
      rw [measure_diff_null ((Finset.finite_toSet _).measure_zero volume),Real.volume_Ioi]
    exact (by rw [hU]; exact ENNReal.zero_lt_top : 0 < (volume : Measure ℝ) U).trans_le
      (measure_mono hSub)
  exact last_heatMoment_pos_of_sign_changes ht hx a.strictMono (fun z => w z*p.eval z)
    hI hZero hSign hPos

end
end AggarwalHuang
