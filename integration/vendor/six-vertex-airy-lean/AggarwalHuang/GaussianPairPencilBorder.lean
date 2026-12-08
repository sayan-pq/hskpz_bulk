import AggarwalHuang.GaussianPairPencilSignChanges

/-!
# Border signs for Gaussian-translate pairing pencils
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory
open SixVertexJams.Dyson

noncomputable section

private theorem cut_weight_product_nonneg {s lam z : ℝ} (hLam : lam ∈ Ioo (0:ℝ) 1) :
    0 ≤ (z-s)*heatHalflinePencilWeight s lam z := by
  unfold heatHalflinePencilWeight
  by_cases h : s < z
  · rw [if_pos h]
    exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hLam.2.le)
  · rw [if_neg h,zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (not_lt.mp h)) (neg_nonpos.mpr hLam.1.le)

private theorem cut_weight_product_pos {s lam z : ℝ} (hLam : lam ∈ Ioo (0:ℝ) 1) (hz : z ≠ s) :
    0 < (z-s)*heatHalflinePencilWeight s lam z := by
  unfold heatHalflinePencilWeight
  by_cases h : s < z
  · rw [if_pos h]
    exact mul_pos (sub_pos.mpr h) (sub_pos.mpr hLam.2)
  · rw [if_neg h,zero_sub]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp h) hz)) (neg_neg_of_pos hLam.1)

/-- The right null Gaussian combination of a prefix has a strictly
positive next source moment at an interior eigenparameter. -/
theorem heatPairPencil_rightBorder_pos
    {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x : Fin (m+2) → ℝ} {y c : Fin (m+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hc : c (Fin.last m)=1)
    (s lam : ℝ) (hLam : lam ∈ Ioo (0:ℝ) 1)
    (hI : ∀ i, Integrable (fun z => heatDensity t (z-x i)*
      (heatHalflinePencilWeight s lam z*heatLinearCombination u y c z)) volume)
    (hZero : ∀ i : Fin (m+1), (∫ z,heatDensity t (z-x i.castSucc)*
      (heatHalflinePencilWeight s lam z*heatLinearCombination u y c z))=0) :
    0 < ∫ z,heatDensity t (z-x (Fin.last (m+1)))*
      (heatHalflinePencilWeight s lam z*heatLinearCombination u y c z) := by
  classical
  let f := heatLinearCombination u y c
  let w := heatHalflinePencilWeight s lam
  obtain ⟨T,hT,hRoots,hCut⟩ := heatPairPencil_nullCombination_roots ht hu
    (hx.comp Fin.strictMono_castSucc) hy hc s lam hLam (fun i => hI i.castSucc) hZero
  let a := T.orderEmbOfFin hT
  let R := insert s T
  have hR : R.card=m+1 := by dsimp only [R]; rw [Finset.card_insert_of_notMem hCut,hT]
  let b := R.orderEmbOfFin hR
  have hProdT (z : ℝ) : (∏ i, (z-a i))=∏ r ∈ T,(z-r) := by
    rw [← Finset.map_orderEmbOfFin_univ T hT,Finset.prod_map]
    rfl
  have hProdR (z : ℝ) : (∏ i, (z-b i))=(z-s)*(∏ i, (z-a i)) := by
    have hBase : (∏ i, (z-b i))=∏ r ∈ R,(z-r) := by
      rw [← Finset.map_orderEmbOfFin_univ R hR,Finset.prod_map]
      rfl
    rw [hBase,show R=insert s T from rfl,Finset.prod_insert hCut,hProdT]
  have hOrient (z : ℝ) (hz : z ∉ T) : ∃ d > 0, f z=d*(∏ i, (z-a i)) := by
    apply heatLinearCombination_sign_of_all_roots hu hy hc a.strictMono
      (fun i => (hRoots _).mpr (T.orderEmbOfFin_mem hT i))
    intro i h
    exact hz (h ▸ T.orderEmbOfFin_mem hT i)
  have hSign (z : ℝ) : 0 ≤ (∏ i, (z-b i))*(w z*f z) := by
    by_cases hz : z ∈ T
    · have hF : f z=0 := (hRoots z).mpr hz
      rw [hF,mul_zero,mul_zero]
    obtain ⟨d,hd,hf⟩ := hOrient z hz
    rw [hProdR,hf]
    have hEq : (z-s)*(∏ i, (z-a i))*(w z*(d*(∏ i, (z-a i))))=
        d*((z-s)*w z)*(∏ i, (z-a i))^2 := by ring
    rw [hEq]
    exact mul_nonneg (mul_nonneg hd.le (cut_weight_product_nonneg (s := s) (z := z) hLam)) (sq_nonneg _)
  have hStrict (z : ℝ) (hz : z ∉ R) : 0 < (∏ i, (z-b i))*(w z*f z) := by
    have hz' : z ≠ s ∧ z ∉ T := by simpa only [R,Finset.mem_insert,not_or] using hz
    obtain ⟨d,hd,hf⟩ := hOrient z hz'.2
    have hNe : (∏ i, (z-a i)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact sub_ne_zero.mpr fun h => hz'.2 (h ▸ T.orderEmbOfFin_mem hT i)
    rw [hProdR,hf]
    have hEq : (z-s)*(∏ i, (z-a i))*(w z*(d*(∏ i, (z-a i))))=
        d*((z-s)*w z)*(∏ i, (z-a i))^2 := by ring
    rw [hEq]
    exact mul_pos (mul_pos hd (cut_weight_product_pos (s := s) (z := z) hLam hz'.1)) (sq_pos_of_ne_zero hNe)
  have hPositive : 0 < (volume : Measure ℝ) {z | 0 < (∏ i, (z-b i))*(w z*f z)} := by
    have hFull : (volume : Measure ℝ) (R : Set ℝ)ᶜ=⊤ := by
      rw [Set.compl_eq_univ_diff,measure_diff_null ((Finset.finite_toSet R).measure_zero volume),Real.volume_univ]
    have hFullPos : 0 < (volume : Measure ℝ) (R : Set ℝ)ᶜ := by rw [hFull]; exact ENNReal.zero_lt_top
    exact hFullPos.trans_le (measure_mono fun z hz => hStrict z hz)
  exact last_heatMoment_pos_of_sign_changes ht hx b.strictMono (fun z => w z*f z) hI hZero hSign hPositive

end
end AggarwalHuang
