module

public import HalfSpaceKPZ.Polymer.GelfandTsetlinInterlacingIntegral
public import HalfSpaceKPZ.Polymer.BrownianDysonKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # An exponential tail for the top gap between adjacent interlacing rows -/

noncomputable section
public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem gapFactor_le_exp_shift {l u a : ℝ} (hl : 0 ≤ l)
    (hu : l+a ≤ u) (hu' : 0 < u) (ha : 0 ≤ a) :
    l ≤ Real.exp (-(a/u))*(l+a) := by
  have h := Real.add_one_le_exp (-(a/u))
  have hFrac : (a/u)*(l+a) ≤ a := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hu').mpr
    exact mul_le_mul_of_nonneg_left hu ha
  calc
    l ≤ (-(a/u)+1)*(l+a) := by linarith only [hFrac]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (add_nonneg hl ha)

/-- Raising the top of an ordered row increases its Vandermonde weight
by an exponential factor controlled by the shifted row's diameter. -/
theorem det_vandermonde_raise_top_le
    {n : ℕ} (y : Fin (n+1) → ℝ) (L a : ℝ)
    (hy : StrictMono y) (hL : 0 < L) (ha : 0 ≤ a)
    (hRange : ∀ i : Fin n, y (Fin.last n)+a-y i.castSucc ≤ L) :
    (Matrix.vandermonde y).det ≤
      Real.exp (-((n:ℝ)*a/L))*
        (Matrix.vandermonde (y+fun i ↦ if i = Fin.last n then a else 0)).det := by
  let q : Fin (n+1) → ℝ := y+fun i ↦ if i = Fin.last n then a else 0
  let Y (i : Fin (n+1)) := ∏ j ∈ Finset.Ioi i, (y j-y i)
  let Q (i : Fin (n+1)) := ∏ j ∈ Finset.Ioi i, (q j-q i)
  let E := Real.exp (-(a/L))
  have hQ (i : Fin (n+1)) (hi : i ≠ Fin.last n) : q i = y i := by
    simp [q,Pi.add_apply,ite_eq_right hi]
  have hTop : q (Fin.last n) = y (Fin.last n)+a := by simp [q]
  have hLast : Finset.Ioi (Fin.last n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun j hj ↦ (not_lt_of_ge (Fin.le_last j)) (Finset.mem_Ioi.mp hj)
  have hI (i : Fin n) : Y i.castSucc ≤ E*Q i.castSucc := by
    let J := (Finset.Ioi i.castSucc).erase (Fin.last n)
    have hL' : Fin.last n ∈ Finset.Ioi i.castSucc :=
      Finset.mem_Ioi.mpr (Fin.castSucc_lt_last i)
    have hIns : insert (Fin.last n) J = Finset.Ioi i.castSucc := Finset.insert_erase hL'
    have hNe : Fin.last n ∉ J := Finset.notMem_erase _ _
    have hJ : (∏ j ∈ J, (q j-q i.castSucc)) = ∏ j ∈ J, (y j-y i.castSucc) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hQ j (Finset.ne_of_mem_erase hj),hQ _ (Fin.castSucc_ne_last i)]
    have hPos : 0 ≤ ∏ j ∈ J, (y j-y i.castSucc) :=
      Finset.prod_nonneg fun j hj ↦
        sub_nonneg.mpr (hy.monotone (Finset.mem_Ioi.mp (Finset.mem_of_mem_erase hj)).le)
    have h := gapFactor_le_exp_shift
      (sub_nonneg.mpr (hy.monotone (Fin.le_last _)))
      (show y (Fin.last n)-y i.castSucc+a ≤ L by linarith only [hRange i]) hL ha
    unfold Y Q
    rw [← hIns,Finset.prod_insert hNe,Finset.prod_insert hNe,hJ,hTop,hQ _ (Fin.castSucc_ne_last i)]
    change _ ≤ E*((y (Fin.last n)+a-y i.castSucc)*_)
    rw [← mul_assoc,show y (Fin.last n)+a-y i.castSucc = y (Fin.last n)-y i.castSucc+a by ring]
    exact mul_le_mul_of_nonneg_right h hPos
  have hYP (i : Fin n) : 0 ≤ Y i.castSucc :=
    Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hy.monotone (Finset.mem_Ioi.mp hj).le)
  have hProd : (∏ i : Fin n, Y i.castSucc) ≤ ∏ i : Fin n, E*Q i.castSucc :=
    Finset.prod_le_prod₀ (fun i _ ↦ hYP i) (fun i _ ↦ hI i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hProd
  have hE : E^n = Real.exp (-((n:ℝ)*a/L)) := by
    change (Real.exp (-(a/L)))^n = _
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [hE] at hProd
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
  change (∏ i, Y i) ≤ Real.exp (-((n:ℝ)*a/L))*(∏ i, Q i)
  have hYLast : Y (Fin.last n) = 1 := by simp [Y,hLast]
  have hQLast : Q (Fin.last n) = 1 := by simp [Q,hLast]
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,hYLast,hQLast,mul_one,mul_one]
  exact hProd

private theorem continuous_rowRatio {n : ℕ} (x : Fin (n+1) → ℝ) :
    Continuous (gelfandTsetlinRowDensity x) := by
  unfold gelfandTsetlinRowDensity
  simp_rw [Matrix.det_vandermonde]
  exact ((continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦
    (continuous_apply j).sub (continuous_apply i)).const_mul _).div_const _

private theorem rowRatio_nonneg {n : ℕ} {x : Fin (n+1) → ℝ} (hx : StrictMono x)
    {y : Fin n → ℝ} (hy : y ∈ gelfandTsetlinInterlacingRow x) :
    0 ≤ gelfandTsetlinRowDensity x y := by
  have hY := strictMono_of_mem_gelfandTsetlinInterlacingRow hy
  unfold gelfandTsetlinRowDensity
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
  exact div_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
    Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hY.monotone (Finset.mem_Ioi.mp hj).le)))
    (Finset.prod_nonneg fun i _ ↦
      Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hx.monotone (Finset.mem_Ioi.mp hj).le))

private theorem integrableOn_rowRatio {n : ℕ} (x : Fin (n+1) → ℝ) :
    IntegrableOn (gelfandTsetlinRowDensity x) (gelfandTsetlinInterlacingRow x) := by
  let K := univ.pi (fun i : Fin n ↦ Icc (x i.castSucc) (x i.succ))
  exact (((continuous_rowRatio x).continuousOn).integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact K)).mono_set
      (fun _ hy i hi ↦ Ioo_subset_Icc_self (hy i hi))

/-- In the normalized strict interlacing row law, the distance from
the largest hidden entry to the largest visible entry has an exponential
upper tail. The rate is the number of other hidden entries divided by
the diameter of the visible row. -/
theorem integral_gelfandTsetlinInterlacingRow_topGap_tail_le
    {n : ℕ} {x : Fin (n+2) → ℝ} (hx : StrictMono x) {a : ℝ} (ha : 0 ≤ a) :
    (∫ y in gelfandTsetlinInterlacingRow x ∩ {y | a < x (Fin.last (n+1))-y (Fin.last n)},
      ((n+1).factorial:ℝ)*(Matrix.vandermonde y).det/(Matrix.vandermonde x).det) ≤
      Real.exp (-((n:ℝ)*a/(x (Fin.last (n+1))-x 0))) := by
  let S := gelfandTsetlinInterlacingRow x
  let U := x (Fin.last (n+1))
  let L := U-x 0
  let E : Set (Fin (n+1) → ℝ) := S ∩ {y | a < U-y (Fin.last n)}
  let b : Fin (n+1) → ℝ := fun i ↦ if i = Fin.last n then a else 0
  let T (y : Fin (n+1) → ℝ) := y+b
  let C : ℝ := Real.exp (-((n:ℝ)*a/L))
  let F (y : Fin (n+1) → ℝ) := ((n+1).factorial:ℝ)*(Matrix.vandermonde y).det/(Matrix.vandermonde x).det
  have hL : 0 < L := sub_pos.mpr (hx Fin.last_pos)
  have mS : MeasurableSet S := measurableSet_gelfandTsetlinInterlacingRow x
  have mE : MeasurableSet E := mS.inter (measurableSet_lt measurable_const
    (measurable_const.sub (measurable_pi_apply _)))
  have hX : 0 < (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))
  have hNF : ∀ y ∈ S, 0 ≤ F y := fun _ hy ↦ rowRatio_nonneg hx hy
  have hS : T '' E ⊆ S := by
    rintro _ ⟨y,⟨hy,ha'⟩,rfl⟩ i _
    have hi := hy i (mem_univ _)
    by_cases h : i = Fin.last n
    · subst i
      change y (Fin.last n)+b (Fin.last n) ∈ Ioo _ _
      have he : b (Fin.last n) = a := by simp [b]
      rw [he]
      exact ⟨hi.1.trans_le (le_add_of_nonneg_right ha),by
        change a < U-y (Fin.last n) at ha'
        change y (Fin.last n)+a < U
        linarith only [ha']⟩
    · simpa only [T,Pi.add_apply,b,ite_eq_right h,add_zero] using hi
  have hMp : MeasurePreserving T volume volume := measurePreserving_add_right volume b
  have mT : MeasurableEmbedding T := (MeasurableEquiv.addRight b).measurableEmbedding
  have hInt : IntegrableOn F S := integrableOn_rowRatio x
  have hEst (y : Fin (n+1) → ℝ) (hy : y ∈ E) : F y ≤ C*F (T y) := by
    have hRange (i : Fin n) : y (Fin.last n)+a-y i.castSucc ≤ L := by
      have hLo : x 0 ≤ y i.castSucc :=
        (hx.monotone (Fin.zero_le _)).trans (hy.1 i.castSucc (mem_univ _)).1.le
      have hHi : a < U-y (Fin.last n) := hy.2
      unfold L
      linarith only [hLo,hHi]
    have h := det_vandermonde_raise_top_le y L a
      (strictMono_of_mem_gelfandTsetlinInterlacingRow hy.1) hL ha hRange
    unfold F T C
    rw [show Real.exp (-((n:ℝ)*a/L))*(((n+1).factorial:ℝ)*
      (Matrix.vandermonde (y+b)).det/(Matrix.vandermonde x).det) =
        ((n+1).factorial:ℝ)*(Real.exp (-((n:ℝ)*a/L))*(Matrix.vandermonde (y+b)).det)/
          (Matrix.vandermonde x).det by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hX.le
  have hIntTE : IntegrableOn F (T '' E) := hInt.mono_set hS
  have hIntE : IntegrableOn (F ∘ T) E :=
    ((hMp.restrict_image_emb mT E).integrable_comp_emb mT).mpr hIntTE
  calc
    _ ≤ ∫ y in E, C*F (T y) :=
      setIntegral_mono_on (hInt.mono_set inter_subset_left) (hIntE.const_mul C) mE hEst
    _ = C*∫ y in T '' E, F y := by
      rw [integral_const_mul,hMp.setIntegral_image_emb mT F E]
    _ ≤ C*∫ y in S, F y :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hInt ((ae_restrict_iff' mS).mpr (ae_of_all _ hNF)) (ae_of_all _ hS))
        (Real.exp_nonneg _)
    _ = _ := by rw [show (∫ y in S, F y) = 1 from integral_gelfandTsetlinInterlacingRow_density hx,mul_one]

/-- The Markov row kernel satisfies the same normalized upper-tail bound. -/
theorem gelfandTsetlinRowKernel_topGap_tail_le
    {n : ℕ} {x : Fin (n+2) → ℝ} (hx : StrictMono x) {a : ℝ} (ha : 0 ≤ a) :
    gelfandTsetlinRowKernel (n+1) x {y | a < x (Fin.last (n+1))-y (Fin.last n)} ≤
      ENNReal.ofReal (Real.exp (-((n:ℝ)*a/(x (Fin.last (n+1))-x 0)))) := by
  let S := gelfandTsetlinInterlacingRow x
  let E : Set (Fin (n+1) → ℝ) := {y | a < x (Fin.last (n+1))-y (Fin.last n)}
  have mS : MeasurableSet S := measurableSet_gelfandTsetlinInterlacingRow x
  have mE : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_const.sub (measurable_pi_apply _))
  have hInd : gelfandTsetlinLinkDensity x = S.indicator (fun y ↦ ENNReal.ofReal (gelfandTsetlinRowDensity x y)) := by
    funext y
    by_cases hy : y ∈ S <;> simp [gelfandTsetlinLinkDensity,S] at hy ⊢ <;> simp [hy]
  rw [gelfandTsetlinRowKernel_apply_of_strictMono hx,withDensity_apply _ mE,hInd,
    lintegral_indicator mS,Measure.restrict_restrict mS]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_rowRatio x).mono_set inter_subset_left)
    ((ae_restrict_iff' (mS.inter mE)).mpr (ae_of_all _ fun y hy ↦ rowRatio_nonneg hx hy.1))]
  exact ENNReal.ofReal_le_ofReal (integral_gelfandTsetlinInterlacingRow_topGap_tail_le hx ha)

end HalfSpaceKPZ.Polymer
