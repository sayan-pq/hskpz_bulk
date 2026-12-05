module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.LinearCombination

/-! # Cross-distance decay for the nested mixed Barnes integrals -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private def aboveThreshold (x u : ℝ) : ℝ := if u<x then 1 else 0

private theorem integral_abs_aboveThreshold_sub (x y : ℝ) :
    Integrable (fun u : ℝ ↦ |aboveThreshold x u-aboveThreshold y u|) ∧
      (∫ u : ℝ, |aboveThreshold x u-aboveThreshold y u|) = |x-y| := by
  have hOrder (a b : ℝ) (hab : a ≤ b) :
      (fun u : ℝ ↦ |aboveThreshold a u-aboveThreshold b u|) =
        (Ico a b).indicator (fun _ ↦ (1:ℝ)) := by
    funext u
    unfold aboveThreshold
    by_cases ha : u<a
    · have hb := ha.trans_le hab
      simp [ha,hb,not_le.mpr ha]
    · by_cases hb : u<b
      · simp [ha,hb,le_of_not_gt ha]
      · simp [ha,hb]
  have hI (a b : ℝ) : Integrable ((Ico a b).indicator (fun _ : ℝ ↦ (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := by rw [volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hInd (a b : ℝ) (hab : a ≤ b) : (∫ u : ℝ, (Ico a b).indicator (fun _ ↦ (1:ℝ)) u) = b-a := by
    rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rcases le_total x y with hxy|hyx
  · rw [hOrder x y hxy,abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
    exact ⟨hI x y,hInd x y hxy⟩
  · have hSym : (fun u ↦ |aboveThreshold x u-aboveThreshold y u|) =
        fun u ↦ |aboveThreshold y u-aboveThreshold x u| := by funext u; exact abs_sub_comm _ _
    rw [hSym,hOrder y x hyx,abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact ⟨hI y x,hInd y x hyx⟩

private theorem sum_abs_aboveThreshold_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) (u : ℝ) :
    (∑ i, ∑ j, |aboveThreshold (x i) u-aboveThreshold (y j) u|) =
      (Fintype.card κ:ℝ)*(∑ i, aboveThreshold (x i) u)+
      (Fintype.card ι:ℝ)*(∑ j, aboveThreshold (y j) u)-
      2*(∑ i, aboveThreshold (x i) u)*(∑ j, aboveThreshold (y j) u) := by
  have hBits (a b : ℝ) : |aboveThreshold a u-aboveThreshold b u| =
      aboveThreshold a u+aboveThreshold b u-2*aboveThreshold a u*aboveThreshold b u := by
    unfold aboveThreshold
    split <;> split <;> norm_num
  have hRow (i : ι) : (∑ j, |aboveThreshold (x i) u-aboveThreshold (y j) u|) =
      (Fintype.card κ:ℝ)*aboveThreshold (x i) u + (∑ j, aboveThreshold (y j) u) -
        2*aboveThreshold (x i) u*(∑ j, aboveThreshold (y j) u) := by
    simp only [hBits,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sum]
  simp_rw [hRow,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,← mul_sum]

private theorem aboveThreshold_cross_ge {m : ℕ} (t : Fin (m+1) → ℝ) (s : Fin m → ℝ) (u : ℝ) :
    (∑ i, ∑ j, |aboveThreshold (t i) u-aboveThreshold (t j) u|) +
      (∑ i, ∑ j, |aboveThreshold (s i) u-aboveThreshold (s j) u|) ≤
      2*(∑ i, ∑ j, |aboveThreshold (t i) u-aboveThreshold (s j) u|) := by
  let T := ∑ i, aboveThreshold (t i) u
  let S := ∑ j, aboveThreshold (s j) u
  let d : ℤ := (∑ i, if u<t i then 1 else 0)-(∑ j, if u<s j then 1 else 0)
  have hD : (d:ℝ) = T-S := by unfold d T S aboveThreshold; push_cast; rfl
  have hPos : 0 ≤ d*(d-1) := by
    by_cases h : d ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hCast : 0 ≤ (T-S)*(T-S-1) := by
    rw [← hD]
    exact_mod_cast hPos
  simp only [sum_abs_aboveThreshold_sub,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  change (((m:ℝ)+1)*T+((m:ℝ)+1)*T-2*T*T)+((m:ℝ)*S+(m:ℝ)*S-2*S*S) ≤
    2*((m:ℝ)*T+((m:ℝ)+1)*S-2*T*S)
  nlinarith

private theorem integrable_and_integral_thresholdSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) :
    Integrable (fun u : ℝ ↦ ∑ i, ∑ j, |aboveThreshold (x i) u-aboveThreshold (y j) u|) ∧
      (∫ u : ℝ, ∑ i, ∑ j, |aboveThreshold (x i) u-aboveThreshold (y j) u|) = ∑ i, ∑ j, |x i-y j| := by
  have hI (i : ι) (j : κ) := (integral_abs_aboveThreshold_sub (x i) (y j)).1
  refine ⟨integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI i j),?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI i j)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hI i j)]
  exact sum_congr rfl fun j _ ↦ (integral_abs_aboveThreshold_sub (x i) (y j)).2

/-- The cross distances between two sets of spectral coordinates whose
sizes differ by one dominate half the two ordered within-set sums. -/
theorem mixedBarnes_crossDistance_ge_within {m : ℕ} (t : Fin (m+1) → ℝ) (s : Fin m → ℝ) :
    (∑ i, ∑ j, |t i-t j|)+(∑ i, ∑ j, |s i-s j|) ≤ 2*(∑ i, ∑ j, |t i-s j|) := by
  have ht := integrable_and_integral_thresholdSum t t
  have hs := integrable_and_integral_thresholdSum s s
  have hts := integrable_and_integral_thresholdSum t s
  have h := integral_mono (ht.1.add hs.1) (hts.1.const_mul (2:ℝ)) (aboveThreshold_cross_ge t s)
  change (∫ u : ℝ, (∑ i, ∑ j, |aboveThreshold (t i) u-aboveThreshold (t j) u|) +
    (∑ i, ∑ j, |aboveThreshold (s i) u-aboveThreshold (s j) u|)) ≤
    (∫ u : ℝ, 2*(∑ i, ∑ j, |aboveThreshold (t i) u-aboveThreshold (s j) u|)) at h
  rwa [integral_add ht.1 hs.1,integral_const_mul,ht.2,hs.2,hts.2] at h

end HalfSpaceKPZ.Polymer
