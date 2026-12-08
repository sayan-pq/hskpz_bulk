import AggarwalHuang.DyadicHolder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A path Hölder bound from eighth moments

The eighth-moment estimate contributes a summable geometric factor
after a union over adjacent pairs on each dyadic grid.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

theorem measure_large_increment_le_of_eighth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r)
    (hI : Integrable (fun ω => (X ω)^8) μ)
    (hM : ∫ ω, (X ω)^8 ∂μ ≤ B) :
    μ {ω | r < |X ω|} ≤ ENNReal.ofReal (B/r^8) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  have hSub : {ω | r < |X ω|} ⊆ {ω | r^8 ≤ (X ω)^8} := by
    intro ω hω
    change r < |X ω| at hω
    change r^8 ≤ (X ω)^8
    have h : |X ω|^8 = (X ω)^8 := by
      rw [← abs_pow,abs_of_nonneg ((show Even (8:ℕ) by decide).pow_nonneg _)]
    rw [← h]
    exact pow_le_pow_left₀ hr.le hω.le _
  have hM' := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω => (show Even (8:ℕ) by decide).pow_nonneg (X ω)) hI (r^8)
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  have h := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hSub) (pow_nonneg hr.le 8)
  rw [mul_comm (μ {ω | r < |X ω|}).toReal]
  exact h.trans (hM'.trans hM)

def dyadicFourEleventhsRatio : ℝ := (2:ℝ)^(-(1/11:ℝ))

theorem dyadicFourEleventhsRatio_pos : 0 < dyadicFourEleventhsRatio :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem dyadicFourEleventhsRatio_lt_one : dyadicFourEleventhsRatio < 1 := by
  unfold dyadicFourEleventhsRatio
  rw [← Real.rpow_zero (2:ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

theorem dyadicFourEleventhsRatio_pow_eleven (k : ℕ) :
    (dyadicFourEleventhsRatio^k)^11 = ((2:ℝ)^k)⁻¹ := by
  have h : dyadicFourEleventhsRatio^11 = (2:ℝ)⁻¹ := by
    unfold dyadicFourEleventhsRatio
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [← pow_mul,Nat.mul_comm k 11,pow_mul,h,inv_pow]

theorem fourEleventhsPowerDyadic (k : ℕ) :
    (((2:ℝ)^k)⁻¹)^(4/11:ℝ) = (dyadicFourEleventhsRatio^k)^4 := by
  rw [realPowerDyadic,← pow_mul,Nat.mul_comm k 4,pow_mul]
  have h : dyadicFourEleventhsRatio^4 = (2:ℝ)^(-(4/11:ℝ)) := by
    unfold dyadicFourEleventhsRatio
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [h]

theorem measure_holder_fourElevenths_failure_le_of_eighth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ → ℝ} (hContinuous : ∀ ω, Continuous (X ω))
    {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 < Q)
    (hMoment : ∀ s t : ℝ, Integrable (fun ω => (X ω t-X ω s)^8) μ ∧
      (∫ ω, (X ω t-X ω s)^8 ∂μ) ≤ C*|t-s|^4) :
    μ {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      18*Q*|t-s|^(4/11:ℝ) < |X ω t-X ω s|} ≤
      ENNReal.ofReal ((C/Q^8)/(1-dyadicFourEleventhsRatio)) := by
  let q := dyadicFourEleventhsRatio
  have hq := dyadicFourEleventhsRatio_pos
  let B (k : ℕ) (j : Fin (2^k)) : Set Ω :=
    {ω | Q*(q^k)^4 < |X ω (((j.val:ℝ)+1)/(2:ℝ)^k)-X ω ((j.val:ℝ)/(2:ℝ)^k)|}
  have hSub : {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      18*Q*|t-s|^(4/11:ℝ) < |X ω t-X ω s|} ⊆ ⋃ k, ⋃ j, B k j := by
    rintro ω ⟨s,hs,t,ht,hBad⟩
    by_contra h
    have hGrid (k j : ℕ) (hj : j < 2^k) :
        |X ω ((j:ℝ)/(2:ℝ)^k)-X ω (((j:ℝ)+1)/(2:ℝ)^k)| ≤
          Q*(((2:ℝ)^k)⁻¹)^(4/11:ℝ) := by
      rw [fourEleventhsPowerDyadic,abs_sub_comm]
      exact le_of_not_gt fun hh => h (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨⟨j,hj⟩,hh⟩⟩)
    exact (not_lt_of_ge (holder_of_dyadic (hContinuous ω) (by norm_num) (by norm_num) hQ.le hGrid hs ht)) hBad
  have hPoint (k : ℕ) (j : Fin (2^k)) :
      μ (B k j) ≤ ENNReal.ofReal ((C/Q^8)*(q^k)^12) := by
    let s := (j.val:ℝ)/(2:ℝ)^k
    let t := ((j.val:ℝ)+1)/(2:ℝ)^k
    have hDiff : |t-s| = ((2:ℝ)^k)⁻¹ := by
      have h : t-s = ((2:ℝ)^k)⁻¹ := by unfold s t; ring
      rw [h,abs_of_nonneg (by positivity)]
    have hP := measure_large_increment_le_of_eighth μ
      (show 0 ≤ C*|t-s|^4 from mul_nonneg hC (by positivity))
      (mul_pos hQ (pow_pos (pow_pos hq k) 4)) (hMoment s t).1 (hMoment s t).2
    refine hP.trans_eq ?_
    congr 1
    rw [hDiff,← dyadicFourEleventhsRatio_pow_eleven k]
    change C*((q^k)^11)^4/(Q*(q^k)^4)^8 = _
    field_simp
  have hLevel (k : ℕ) : μ (⋃ j, B k j) ≤ ENNReal.ofReal ((C/Q^8)*q^k) := by
    refine (measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum fun j _ => hPoint k j).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    have hPow : (2:ℝ)^k*(q^k)^11 = 1 := by
      rw [dyadicFourEleventhsRatio_pow_eleven,mul_inv_cancel₀ (by positivity)]
    linear_combination (C/Q^8)*q^k*hPow
  refine (measure_mono hSub).trans
    ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hLevel).trans_eq ?_))
  have hSummable := summable_geometric_of_lt_one hq.le dyadicFourEleventhsRatio_lt_one
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hSummable.mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one hq.le dyadicFourEleventhsRatio_lt_one]
  rfl

end

end AggarwalHuang
