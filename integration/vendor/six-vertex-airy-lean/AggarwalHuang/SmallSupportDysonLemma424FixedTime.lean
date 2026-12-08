import AggarwalHuang.SmallSupportDysonGap25Scaling

/-!
# The fixed-time form of Lemma 4.24 in the paper's normalization

The actual Dyson law has the paper's time `t*n^(1/3)`, initial-width
condition of order `n^(2/3)`, leading gap coefficient `25*sqrt t`, and
logarithmic-twentieth rank error.  The single constant controls both
the source width and the probability tail in every dimension.  The
time parameter in this statement is deterministic.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

def spectralAbsoluteGapFailure (n : ℕ) (R η : ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ i j : Fin n,i < j ∧ j.val < n/2 ∧
    R*(onScaleRankHeight j-onScaleRankHeight i)+η*onScaleInverseRank i < |z i.rev-z j.rev|}

theorem dysonMotionMeasure_spectralAbsoluteGapFailure_eq {n : ℕ} {t : ℝ}
    (_ht : 0 < t) (x : closedChamber n) (R η : ℝ) :
    dysonMotionMeasure t x (spectralAbsoluteGapFailure n R η) =
      dysonMotionMeasure t x (spectralGapFailure n R η) := by
  apply measure_congr
  filter_upwards [ae_mem_strictChamber_dysonMotionMeasure t x] with z hz
  change (∃ i j : Fin n,i < j ∧ j.val < n/2 ∧
    R*(onScaleRankHeight j-onScaleRankHeight i)+η*onScaleInverseRank i < |z i.rev-z j.rev|) ↔ _
  constructor
  · rintro ⟨i,j,hij,hj,hFail⟩
    have hOrder : z j.rev ≤ z i.rev := (show StrictMono z from hz).monotone
      (Fin.rev_le_rev.mpr hij.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hOrder)] at hFail
    exact ⟨i,j,hij,hj,hFail⟩
  · rintro ⟨i,j,hij,hj,hFail⟩
    exact ⟨i,j,hij,hj,hFail.trans_le (le_abs_self _)⟩

theorem smallSupport_dysonGap_twentyFive_paper_time_interval
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ),∀ m : ℕ,∀ t ∈ Icc B⁻¹ B,∀ a b : ℝ,a ≤ b →
      b-a ≤ onScaleTime (m+1)^2/(100*Real.sqrt B) →
      ∀ x : closedChamber (m+1),(∀ i,x.val i ∈ Icc a b) →
      dysonMotionMeasure (t*onScaleTime (m+1)) x
        (spectralGapFailure (m+1) (25*Real.sqrt t) ((Real.log (criticalCount m))^20)) ≤
        ENNReal.ofReal (C*Real.exp (-(1/2:ℝ)*(Real.log (criticalCount m))^2)) := by
  obtain ⟨C,hC,hAll⟩ := smallSupport_dysonGap_twentyFive_of_intervalWidth hB
  refine ⟨C,hC,?_⟩
  intro m t ht a b hab hWidth x hx
  let S := onScaleTime (m+1)
  let c := S^2
  have hS : 0 < S := onScaleTime_pos (by omega)
  have hc : 0 < c := sq_pos_of_pos hS
  let z : closedChamber (m+1) := ⟨fun i => x.val i/c,
    fun i j hij => (div_le_div_iff_of_pos_right hc).mpr (x.property hij)⟩
  have hZ : ∀ i,z.val i ∈ Icc (a/c) (b/c) := fun i =>
    ⟨(div_le_div_iff_of_pos_right hc).mpr (hx i).1,(div_le_div_iff_of_pos_right hc).mpr (hx i).2⟩
  have hNormalizedWidth : b/c-a/c ≤ 1/(100*Real.sqrt B) := by
    rw [← sub_div]
    apply (div_le_iff₀ hc).mpr
    convert hWidth using 1
    dsimp only [c,S]
    ring
  have h := hAll m t ht (a/c) (b/c) ((div_le_div_iff_of_pos_right hc).mpr hab) hNormalizedWidth z hZ
  have hSource : scaleChamberPoint c hc.le z=x := by
    apply Subtype.ext
    funext i
    change c*(x.val i/c)=x.val i
    field_simp
  have hCube : S^3=criticalCount m := by
    dsimp only [S,onScaleTime,criticalCount]
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (m+1:ℕ))]
    norm_num
  have hTime : c^2*(t/criticalCount m)=t*S := by
    dsimp only [c]
    rw [← hCube]
    field_simp
  have htPos : 0 < t := (inv_pos.mpr (zero_lt_one.trans_le hB)).trans_le ht.1
  rw [← hSource,← hTime,
    show 25*Real.sqrt t=c*(25*Real.sqrt t/c) by field_simp,
    show (Real.log (criticalCount m))^20=c*((Real.log (criticalCount m))^20/c) by field_simp,
    dysonMotionMeasure_spectralGapFailure_scale (div_pos htPos (criticalCount_pos m)) hc]
  exact h

theorem smallSupport_dysonGap_lemma424_fixed_time
    {B : ℝ} (hB : 1 < B) :
    ∃ κ > (0:ℝ),∀ m : ℕ,∀ t ∈ Icc B⁻¹ B,∀ x : closedChamber (m+1),
      x.val (Fin.last m)-x.val 0 < κ*onScaleTime (m+1)^2 →
      dysonMotionMeasure (t*onScaleTime (m+1)) x
        (spectralAbsoluteGapFailure (m+1) (25*Real.sqrt t) ((Real.log (criticalCount m))^20)) ≤
        ENNReal.ofReal (κ⁻¹*Real.exp (-κ*(Real.log (criticalCount m))^2)) := by
  obtain ⟨C,hC,hAll⟩ := smallSupport_dysonGap_twentyFive_paper_time_interval hB.le
  let ρ := 1/(100*Real.sqrt B)
  let κ := min ρ (min (1/2:ℝ) C⁻¹)
  have hρ : 0 < ρ := div_pos (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans hB)))
  have hκ : 0 < κ := lt_min hρ (lt_min (by norm_num) (inv_pos.mpr hC))
  have hκρ : κ ≤ ρ := min_le_left _ _
  have hκHalf : κ ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ ≤ C⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hPref : C ≤ κ⁻¹ := by simpa only [inv_inv] using inv_anti₀ hκ hκC
  refine ⟨κ,hκ,?_⟩
  intro m t ht x hx
  have hWidth : x.val (Fin.last m)-x.val 0 ≤ onScaleTime (m+1)^2/(100*Real.sqrt B) := by
    refine hx.le.trans ((mul_le_mul_of_nonneg_right hκρ (sq_nonneg _)).trans_eq ?_)
    dsimp only [ρ]
    ring
  have hSource : ∀ i,x.val i ∈ Icc (x.val 0) (x.val (Fin.last m)) := fun i =>
    ⟨x.property (Fin.zero_le i),x.property (Fin.le_last i)⟩
  have h := hAll m t ht (x.val 0) (x.val (Fin.last m))
    (x.property (Fin.zero_le _)) hWidth x hSource
  have htPos : 0 < t*onScaleTime (m+1) := mul_pos
    ((inv_pos.mpr (zero_lt_one.trans hB)).trans_le ht.1) (onScaleTime_pos (by omega))
  rw [dysonMotionMeasure_spectralAbsoluteGapFailure_eq htPos]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul hPref _ (Real.exp_nonneg _) (inv_nonneg.mpr hκ.le)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hκHalf) (sq_nonneg _)

end
end AggarwalHuang
