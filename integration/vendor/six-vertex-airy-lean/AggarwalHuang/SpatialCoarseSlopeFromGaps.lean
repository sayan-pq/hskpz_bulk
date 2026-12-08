import AggarwalHuang.SpatialQuantileCoarseSlope

/-!
# Normalizing the on-scale gap estimate

The gap error at ranks of order n is of order (log N)^25/n
in the spatial profile coordinates.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.LineEnsemble
open scoped Topology

noncomputable section

theorem normalized_rank_gap_of_onScaleGap
    {n N i j : ℕ} (hn : 0 < n) (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ N)
    {L : Ensemble} {D : Set ℝ} {R t : ℝ}
    (hG : L ∈ onScaleGapEvent N D R) (ht : t ∈ D) :
    L (i-1) t/(n:ℝ)^(2/3:ℝ) - L (j-1) t/(n:ℝ)^(2/3:ℝ) ≤
      R*(((j:ℝ)/(n:ℝ))^(2/3:ℝ)-((i:ℝ)/(n:ℝ))^(2/3:ℝ))+
        (Real.log N)^25/(n:ℝ)*((i:ℝ)/(n:ℝ))^(-(1/3:ℝ)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  by_cases he : i = j
  · subst j
    simp only [sub_self,mul_zero,zero_add]
    exact mul_nonneg (div_nonneg (pow_nonneg (Real.log_nonneg hN) _) hn'.le)
      (Real.rpow_nonneg (by positivity) _)
  have h := hG (i-1) (j-1) (by omega) (by omega) t ht
  have hiCast : ((i-1:ℕ):ℝ)+1 = i := by
    rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,sub_add_cancel]
  have hjCast : ((j-1:ℕ):ℝ)+1 = j := by
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,sub_add_cancel]
  rw [gapAllowance,onScaleRankHeight,onScaleRankHeight,onScaleInverseRank,hiCast,hjCast] at h
  rw [← sub_div]
  refine (div_le_div_of_nonneg_right h (Real.rpow_nonneg hn'.le _)).trans_eq ?_
  rw [add_div,mul_div_assoc,sub_div,← Real.div_rpow (Nat.cast_nonneg j) hn'.le,
    ← Real.div_rpow hi'.le hn'.le]
  congr 1
  have hnPow : (n:ℝ)^(2/3:ℝ) = (n:ℝ)/((n:ℝ)^(1/3:ℝ)) := by
    rw [show (2/3:ℝ) = 1-1/3 by norm_num,Real.rpow_sub hn',Real.rpow_one]
  rw [Real.div_rpow hi'.le hn'.le,Real.rpow_neg hn'.le,hnPow]
  field_simp [(Real.rpow_pos_of_pos hn' (1/3:ℝ)).ne',hn'.ne']

theorem abs_quantile_sub_le_of_onScaleGap
    {n N : ℕ} (hn : 0 < n) (hN : n^2 ≤ N) {a y z R w e : ℝ}
    (ha : 0 < a) (haY : a ≤ y) (hyz : y ≤ z) (hR : 0 ≤ R) (hw : 0 ≤ w)
    (hMargin : w+1/(n:ℝ) ≤ a/2) (hCap : z+w+1/(n:ℝ) ≤ n)
    {L : Ensemble} {D : Set ℝ} {t : ℝ} (hG : L ∈ onScaleGapEvent N D R) (ht : t ∈ D)
    {γ : ℝ → ℝ} (hγ : Antitone γ)
    (hRank : ∀ i : ℕ, 0 < i → i ≤ n^2 →
      let x := L (i-1) t / (n:ℝ)^(2/3:ℝ)
      γ ((i:ℝ)/(n:ℝ)+w)-e ≤ x ∧ x ≤ γ ((i:ℝ)/(n:ℝ)-w)+e) :
    |γ y-γ z| ≤ R*((2/3:ℝ)*(a/2)^(-(1/3:ℝ)))*(z-y+2*w+2/(n:ℝ))+
      (Real.log N)^25/(n:ℝ)*(a/2)^(-(1/3:ℝ))+2*e := by
  have hN' : 1 ≤ (N:ℝ) := by
    have : 1 ≤ n^2 := pow_pos hn 2
    exact_mod_cast this.trans hN
  apply abs_quantile_sub_le_of_rank_brackets hn ha haY hyz hR hw hMargin hCap hγ hRank
  intro i j hi hij hj hBand
  apply (normalized_rank_gap_of_onScaleGap hn hi hij (hj.trans hN) hG ht).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (half_pos ha) hBand (by norm_num))
    (div_nonneg (pow_nonneg (Real.log_nonneg hN') _) (Nat.cast_nonneg n))) _

end

end AggarwalHuang
