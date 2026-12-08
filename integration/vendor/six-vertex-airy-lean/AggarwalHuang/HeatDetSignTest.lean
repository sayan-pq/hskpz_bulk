import SixVertexJams.OrderedHeatRatio
import AggarwalHuang.DeformedDysonCount
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sign tests in the span of shifted Gaussian densities
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix
open SixVertexJams.Dyson

noncomputable section

private theorem normalizedHeatKernel_comp_perm_right {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : Function.Injective y) (σ : Equiv.Perm (Fin n)) :
    normalizedHeatKernel t x (y ∘ σ) = normalizedHeatKernel t x y := by
  have hx' := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  have hy' := Matrix.det_vandermonde_ne_zero_iff.mpr hy
  have hH : heatMatrix t x (y ∘ σ) = (heatMatrix t x y).submatrix id σ := rfl
  have hV : Matrix.vandermonde (y ∘ σ) = (Matrix.vandermonde y).submatrix σ id := rfl
  have h := det_heatMatrix_eq_vandermonde ht.ne' x (y ∘ σ)
  rw [hH,hV,Matrix.det_permute',Matrix.det_permute,det_heatMatrix_eq_vandermonde ht.ne'] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hS | hS
  · simpa [hS,hx',hy',eq_comm] using h
  · simpa [hS,hx',hy',eq_comm] using h

private theorem normalizedHeatKernel_pos_of_injective_right {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : Function.Injective y) :
    0 < normalizedHeatKernel t x y := by
  let σ := Tuple.sort y
  have hs : StrictMono (y ∘ σ) := (Tuple.monotone_sort y).strictMono_of_injective
    (hy.comp σ.injective)
  rw [← normalizedHeatKernel_comp_perm_right ht hx hy σ]
  exact normalizedHeatKernel_pos_of_strictMono ht x _ hx hs

private theorem det_vandermonde_snoc {m : ℕ} (a : Fin m → ℝ) (z : ℝ) :
    (Matrix.vandermonde (Fin.snoc a z)).det =
      (Matrix.vandermonde a).det*∏ i, (z-a i) := by
  rw [Matrix.det_vandermonde,Fin.prod_univ_castSucc,Matrix.det_vandermonde]
  let r : Fin (m+1) → ℝ := Fin.snoc a z
  have hI (i : Fin m) :
      (∏ j ∈ Finset.Ioi i.castSucc, (r j-r i.castSucc)) =
        (∏ j ∈ Finset.Ioi i, (a j-a i))*(z-a i) := by
    rw [← Finset.filter_lt_eq_Ioi,Finset.prod_filter,Fin.prod_univ_castSucc,
      ← Finset.filter_lt_eq_Ioi,Finset.prod_filter]
    simp only [r,Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_lt_last,Fin.castSucc_lt_castSucc_iff,
      if_true]
  have hL : Finset.Ioi (Fin.last m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (not_lt_of_ge (Fin.le_last i)) (Finset.mem_Ioi.mp hi)
  change (∏ i : Fin m, ∏ j ∈ Finset.Ioi i.castSucc, (r j-r i.castSucc))*
    (∏ j ∈ Finset.Ioi (Fin.last m), (r j-r (Fin.last m))) = _
  simp_rw [hI,hL,Finset.prod_empty,mul_one,Finset.prod_mul_distrib]

/-- The last-column Gaussian determinant has the sign of the real
polynomial with its prescribed simple zeros. -/
theorem heatDet_snoc_sign_factorization {m : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) {a : Fin m → ℝ} (ha : StrictMono a)
    {z : ℝ} (hz : ∀ i, z ≠ a i) :
    ∃ c > 0, (heatMatrix t x (Fin.snoc a z)).det = c*(∏ i, (z-a i)) := by
  have hInj : Function.Injective (Fin.snoc a z) := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) j
      simp only [Fin.snoc_last,Fin.snoc_castSucc] at h
      exact (hz j h).elim
    · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) j
      · simp only [Fin.snoc_last,Fin.snoc_castSucc] at h
        exact (hz i h.symm).elim
      · simp only [Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (ha.injective h)
  let c := (Matrix.vandermonde x).det*(Matrix.vandermonde a).det*
    normalizedHeatKernel t x (Fin.snoc a z)
  refine ⟨c,mul_pos (mul_pos (det_vandermonde_pos hx) (det_vandermonde_pos ha))
    (normalizedHeatKernel_pos_of_injective_right ht hx hInj),?_⟩
  rw [det_heatMatrix_eq_vandermonde ht.ne',det_vandermonde_snoc]
  unfold c
  ring

private theorem heatDet_snoc_zero_of_mem {m : ℕ} (t : ℝ) (x : Fin (m+1) → ℝ)
    (a : Fin m → ℝ) {z : ℝ} (h : ∃ i, z=a i) :
    (heatMatrix t x (Fin.snoc a z)).det = 0 := by
  obtain ⟨i,hi⟩ := h
  refine Matrix.det_zero_of_column_eq (Fin.castSucc_lt_last i).ne (fun k => ?_)
  simp only [heatMatrix,Fin.snoc_castSucc,Fin.snoc_last,hi]

/-- A weight with at most the prescribed sign changes cannot be
orthogonal to every shifted heat density. -/
theorem exists_nonzero_heatMoment_of_sign_changes {m : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) {a : Fin m → ℝ} (ha : StrictMono a)
    (g : ℝ → ℝ)
    (hint : ∀ i, Integrable (fun z => heatDensity t (z-x i)*g z) volume)
    (hsign : ∀ z, 0 ≤ (∏ i, (z-a i))*g z)
    (hpos : 0 < (volume : Measure ℝ) {z | 0 < (∏ i, (z-a i))*g z}) :
    ∃ i, (∫ z, heatDensity t (z-x i)*g z) ≠ 0 := by
  let F (z : ℝ) := (heatMatrix t x (Fin.snoc a z)).det*g z
  let c (i : Fin (m+1)) := (-1:ℝ)^((i:ℕ)+m)*
    ((heatMatrix t x (Fin.snoc a (0:ℝ))).submatrix i.succAbove Fin.castSucc).det
  have hF (z : ℝ) : F z = ∑ i, c i*(heatDensity t (z-x i)*g z) := by
    unfold F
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
  have hFi : Integrable F volume := by
    rw [show F = _ from funext hF]
    exact integrable_finsetSum _ fun i _ => (hint i).const_mul _
  have hF₀ (z : ℝ) : 0 ≤ F z := by
    by_cases hz : ∃ i, z=a i
    · simp only [F,heatDet_snoc_zero_of_mem t x a hz,zero_mul,le_refl]
    · push_neg at hz
      obtain ⟨p,hp,hEq⟩ := heatDet_snoc_sign_factorization ht hx ha hz
      unfold F
      rw [hEq,mul_assoc]
      exact mul_nonneg hp.le (hsign z)
  have hFPos : 0 < ∫ z, F z := by
    rw [integral_pos_iff_support_of_nonneg hF₀ hFi]
    refine hpos.trans_le (measure_mono ?_)
    intro z hz
    have hNon : ∀ i, z ≠ a i := by
      intro i hi
      have hZero : (∏ j, (z-a j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi)
      change 0 < (∏ j, (z-a j))*g z at hz
      rw [hZero,zero_mul] at hz
      exact (lt_irrefl 0) hz
    obtain ⟨p,hp,hEq⟩ := heatDet_snoc_sign_factorization ht hx ha hNon
    apply ne_of_gt
    unfold F
    rw [hEq,mul_assoc]
    exact mul_pos hp hz
  by_contra! h
  simp_rw [hF,integral_finsetSum _ (fun i _ => (hint i).const_mul _),integral_const_mul,
    h,mul_zero,Finset.sum_const_zero] at hFPos
  exact (lt_irrefl 0) hFPos

end
end AggarwalHuang
