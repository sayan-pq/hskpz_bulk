import AggarwalHuang.HeatPencilRightBorder
import AggarwalHuang.HeatLinearCombination
import AggarwalHuang.FiniteZeroSignFactor

/-!
# Sign changes for Gaussian-translate pairing pencils
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory
open SixVertexJams.Dyson

noncomputable section

theorem not_all_heat_moments_zero_of_positive_signFactor
    {n : ℕ} {t : ℝ} (ht : 0 < t) {x : Fin (n+1) → ℝ} (hx : StrictMono x)
    (R : Finset ℝ) (hR : R.card ≤ n) (g : ℝ → ℝ)
    (hI : ∀ i, Integrable (fun z => heatDensity t (z-x i)*g z) volume)
    (hZero : ∀ i, (∫ z, heatDensity t (z-x i)*g z)=0)
    (hSign : ∀ z, 0 ≤ (∏ r ∈ R, (z-r))*g z)
    (hPos : 0 < (volume : Measure ℝ) {z | 0 < (∏ r ∈ R, (z-r))*g z}) : False := by
  classical
  let r := R.card
  let j : Fin (r+1) → Fin (n+1) := Fin.castLE (by dsimp only [r]; omega)
  let a : Fin r → ℝ := R.orderEmbOfFin rfl
  have hProd (z : ℝ) : (∏ i,(z-a i))=∏ y ∈ R,(z-y) := by
    rw [← Finset.map_orderEmbOfFin_univ R rfl,Finset.prod_map]
    rfl
  have hStrict : StrictMono (x ∘ j) := hx.comp (fun _ _ h => h)
  have hSign' (z : ℝ) : 0 ≤ (∏ i,(z-a i))*g z := by rw [hProd]; exact hSign z
  have hPositive : 0 < (volume : Measure ℝ) {z | 0 < (∏ i,(z-a i))*g z} := by
    simpa only [hProd] using hPos
  have h := last_heatMoment_pos_of_sign_changes ht hStrict (R.orderEmbOfFin rfl).strictMono g
    (fun i => hI (j i)) (fun i => hZero (j i.castSucc)) hSign' hPositive
  rw [show (∫ z,heatDensity t (z-(x ∘ j) (Fin.last r))*g z)=0 from hZero (j (Fin.last r))] at h
  exact (lt_irrefl 0) h

private theorem not_all_heat_moments_zero_of_sign_factor
    {n : ℕ} {t : ℝ} (ht : 0 < t) {x : Fin (n+1) → ℝ} (hx : StrictMono x)
    (R T : Finset ℝ) (hR : R.card ≤ n) (g : ℝ → ℝ)
    (hI : ∀ i, Integrable (fun z => heatDensity t (z-x i)*g z) volume)
    (hZero : ∀ i, (∫ z, heatDensity t (z-x i)*g z)=0)
    (hSign : ∀ z, 0 ≤ (∏ r ∈ R, (z-r))*g z)
    (hPos : ∀ z ∉ T, 0 < (∏ r ∈ R, (z-r))*g z) : False := by
  classical
  let r := R.card
  let j : Fin (r+1) → Fin (n+1) := Fin.castLE (by dsimp only [r]; omega)
  let a : Fin r → ℝ := R.orderEmbOfFin rfl
  have hProd (z : ℝ) : (∏ i, (z-a i))=∏ y ∈ R, (z-y) := by
    rw [← Finset.map_orderEmbOfFin_univ R rfl,Finset.prod_map]
    rfl
  have hStrict : StrictMono (x ∘ j) := hx.comp (fun _ _ h => h)
  have hSign' (z : ℝ) : 0 ≤ (∏ i, (z-a i))*g z := by rw [hProd]; exact hSign z
  have hPositive : 0 < (volume : Measure ℝ) {z | 0 < (∏ i, (z-a i))*g z} := by
    have hFull : (volume : Measure ℝ) (T : Set ℝ)ᶜ=⊤ := by
      rw [Set.compl_eq_univ_diff,measure_diff_null ((Finset.finite_toSet T).measure_zero volume),Real.volume_univ]
    have hSub : (T : Set ℝ)ᶜ ⊆ {z | 0 < (∏ i, (z-a i))*g z} := by
      intro z hz
      change 0 < (∏ i,(z-a i))*g z
      rw [hProd]
      exact hPos z hz
    have hFullPos : 0 < (volume : Measure ℝ) (T : Set ℝ)ᶜ := by
      rw [hFull]
      exact ENNReal.zero_lt_top
    exact hFullPos.trans_le (measure_mono hSub)
  have h := last_heatMoment_pos_of_sign_changes ht hStrict (R.orderEmbOfFin rfl).strictMono g
    (fun i => hI (j i)) (fun i => hZero (j i.castSucc)) hSign' hPositive
  rw [show (∫ z,heatDensity t (z-(x ∘ j) (Fin.last r))*g z)=0 from hZero (j (Fin.last r))] at h
  exact (lt_irrefl 0) h

private theorem pencil_weight_cut_sign {s lam z : ℝ} (hLam : lam ∈ Ioo (0:ℝ) 1) :
    0 ≤ (z-s)*heatHalflinePencilWeight s lam z ∧
      (z ≠ s → 0 < (z-s)*heatHalflinePencilWeight s lam z) := by
  unfold heatHalflinePencilWeight
  by_cases h : s < z
  · rw [if_pos h]
    exact ⟨(mul_pos (sub_pos.mpr h) (sub_pos.mpr hLam.2)).le,
      fun _ => mul_pos (sub_pos.mpr h) (sub_pos.mpr hLam.2)⟩
  · rw [if_neg h,zero_sub]
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (not_lt.mp h)) (neg_nonpos.mpr hLam.1.le),?_⟩
    intro hz
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp h) hz)) (neg_neg_of_pos hLam.1)

/-- A normalized Gaussian combination orthogonal through an interior
half-line pencil has all available zeros, and the cut is distinct from them. -/
theorem heatPairPencil_nullCombination_roots
    {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y c : Fin (m+1) → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hc : c (Fin.last m)=1) (s lam : ℝ) (hLam : lam ∈ Ioo (0:ℝ) 1)
    (hI : ∀ i, Integrable (fun z => heatDensity t (z-x i)*
      (heatHalflinePencilWeight s lam z*heatLinearCombination u y c z)) volume)
    (hZero : ∀ i, (∫ z,heatDensity t (z-x i)*
      (heatHalflinePencilWeight s lam z*heatLinearCombination u y c z))=0) :
    ∃ T : Finset ℝ, T.card=m ∧
      (∀ z,heatLinearCombination u y c z=0 ↔ z∈T) ∧ s ∉ T := by
  classical
  let f := heatLinearCombination u y c
  let w := heatHalflinePencilWeight s lam
  have hc₀ : c ≠ 0 := by intro h; rw [h,Pi.zero_apply] at hc; exact zero_ne_one hc
  obtain ⟨T,hT,hRoots⟩ := exists_finset_heatLinearCombination_zeros hu hy hc₀
  obtain ⟨S,hST,d,hd,hSign⟩ := exists_sign_factor_of_finite_zeros
    (continuous_heatLinearCombination u y c) T hRoots
  have hI' (i : Fin (m+1)) : Integrable (fun z => heatDensity t (z-x i)*(d*(w z*f z))) volume := by
    have h := (hI i).const_mul d
    convert h using 1
    funext z
    ring
  have hZero' (i : Fin (m+1)) : (∫ z,heatDensity t (z-x i)*(d*(w z*f z)))=0 := by
    have h := congrArg (fun a : ℝ => d*a) (hZero i)
    rw [← integral_const_mul] at h
    simpa only [mul_zero,mul_left_comm d] using h
  have hCut : s ∉ S := by
    intro hs
    let R := S.erase s
    have hR : R.card ≤ m := by
      have hLe := Finset.card_le_card hST
      dsimp only [R]
      rw [Finset.card_erase_of_mem hs]
      omega
    have hFactor (z : ℝ) : (z-s)*(∏ r ∈ R,(z-r))=∏ r ∈ S,(z-r) := by
      rw [← Finset.prod_insert (Finset.notMem_erase s S),Finset.insert_erase hs]
    have hNS (z : ℝ) : 0 ≤ (∏ r ∈ R,(z-r))*(d*(w z*f z)) := by
      by_cases hz : z=s
      · rw [hz]
        have hFs : f s=0 := (hRoots s).mpr (hST hs)
        rw [hFs,mul_zero,mul_zero,mul_zero]
      have hProd := mul_nonneg (pencil_weight_cut_sign (s := s) (z := z) hLam).1 (hSign z).1
      have hEq : (z-s)^2*((∏ r ∈ R,(z-r))*(d*(w z*f z)))=
          ((z-s)*w z)*(d*f z*(∏ r ∈ S,(z-r))) := by
        rw [← hFactor]
        ring
      rw [← hEq] at hProd
      exact nonneg_of_mul_nonneg_right hProd (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))
    have hPS (z : ℝ) (hz : z ∉ insert s T) :
        0 < (∏ r ∈ R,(z-r))*(d*(w z*f z)) := by
      have hz' : z ≠ s ∧ z ∉ T := by simpa only [Finset.mem_insert,not_or] using hz
      have hProd := mul_pos ((pencil_weight_cut_sign (s := s) (z := z) hLam).2 hz'.1) ((hSign z).2 hz'.2)
      have hEq : (z-s)^2*((∏ r ∈ R,(z-r))*(d*(w z*f z)))=
          ((z-s)*w z)*(d*f z*(∏ r ∈ S,(z-r))) := by
        rw [← hFactor]
        ring
      rw [← hEq] at hProd
      exact pos_of_mul_pos_right hProd (sq_nonneg _)
    exact not_all_heat_moments_zero_of_sign_factor ht hx R (insert s T) hR _ hI' hZero' hNS hPS
  have hSCard : S.card=m := by
    have hLe := Finset.card_le_card hST
    by_contra hNe
    have hSmall : S.card < m := by omega
    let R := insert s S
    have hR : R.card ≤ m := by dsimp only [R]; rw [Finset.card_insert_of_notMem hCut]; omega
    have hFactor (z : ℝ) : (∏ r ∈ R,(z-r))=(z-s)*(∏ r ∈ S,(z-r)) := by
      exact Finset.prod_insert hCut
    have hNS (z : ℝ) : 0 ≤ (∏ r ∈ R,(z-r))*(d*(w z*f z)) := by
      rw [hFactor]
      have hProd := mul_nonneg (pencil_weight_cut_sign (s := s) (z := z) hLam).1 (hSign z).1
      nlinarith only [hProd]
    have hPS (z : ℝ) (hz : z ∉ insert s T) :
        0 < (∏ r ∈ R,(z-r))*(d*(w z*f z)) := by
      have hz' : z ≠ s ∧ z ∉ T := by simpa only [Finset.mem_insert,not_or] using hz
      rw [hFactor]
      have hProd := mul_pos ((pencil_weight_cut_sign (s := s) (z := z) hLam).2 hz'.1) ((hSign z).2 hz'.2)
      nlinarith only [hProd]
    exact not_all_heat_moments_zero_of_sign_factor ht hx R (insert s T) hR _ hI' hZero' hNS hPS
  have hTS : T=S := (Finset.eq_of_subset_of_card_le hST (by omega)).symm
  refine ⟨T,?_,hRoots,?_⟩
  · rw [hTS]
    exact hSCard
  · rw [hTS]
    exact hCut

end
end AggarwalHuang
