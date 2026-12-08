import AggarwalHuang.TallRectangleCouplingGoodEvent

/-!
# The initial improved Hölder exponent

The first Hölder bound implies the second at exponent `3/4`.
For a time window of radius `A` the factor on the square-root
increment is at most `4 + sqrt (2 A)`.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- The intersection of the FHR events from Definition 12.7. -/
def tallFirstHolderEvent (k n : ℕ) (L D A : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ s ∈ Icc (-A) A, ∀ t ∈ Icc (-A) A,
    |X i (t*onScaleTime k)-X i (s*onScaleTime k)| ≤
      onScaleTime k^2*tallFirstHolderBound k i L D (t-s)}

theorem isClosed_tallFirstHolderEvent (k n : ℕ) (L D A : ℝ) :
    IsClosed (tallFirstHolderEvent k n L D A) := by
  unfold tallFirstHolderEvent
  simp only [setOf_forall]
  repeat' apply isClosed_iInter; intro _
  exact isClosed_le (((continuous_eval_const _).comp (continuous_apply _)).sub
     ((continuous_eval_const _).comp (continuous_apply _))).abs continuous_const

theorem tallFirstHolderEvent_mono {k n n' : ℕ} {L D A A' : ℝ}
    (hN : n ≤ n') (hA : A ≤ A') :
    tallFirstHolderEvent k n' L D A' ⊆ tallFirstHolderEvent k n L D A :=
  fun _ h i hi s hs t ht => h i (hi.trans_le hN) s
    ⟨(neg_le_neg hA).trans hs.1,hs.2.trans hA⟩ t
    ⟨(neg_le_neg hA).trans ht.1,ht.2.trans hA⟩

theorem tallImprovedHolderEvent_mono_time {k n : ℕ} {L D A A' β R S : ℝ}
    (hA : A ≤ A') :
    tallImprovedHolderEvent k n L D A' β R S ⊆ tallImprovedHolderEvent k n L D A β R S :=
  fun _ h i hi s hs t ht => h i hi s ⟨(neg_le_neg hA).trans hs.1,hs.2.trans hA⟩ t
    ⟨(neg_le_neg hA).trans ht.1,ht.2.trans hA⟩

private theorem tallFirstHolderBound_le_second_at_threeQuarters
    {k i : ℕ} (hk : 0 < k) {L D A R S t : ℝ} (hL : 1 ≤ L) (hS : 4 ≤ S)
    (hR : 4+Real.sqrt (2*A) ≤ R) (ht : |t| ≤ 2*A)
    (hCut : L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ)+1) :
    tallFirstHolderBound k i L D t ≤ tallSecondHolderBound k i (3/4) R D t := by
  let r := ((i:ℝ)+1)/(k:ℝ)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hr : 0 < r := div_pos (by positivity) hk'
  have hχ : 0 < tallRectangleChi := by unfold tallRectangleChi; positivity
  have hCut' : L^(3*S*tallRectangleChi/2:ℝ) ≤ r := (le_div_iff₀ hk').mpr hCut
  have hPow : (6:ℝ)*tallRectangleChi ≤ 3*S*tallRectangleChi/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hS) hχ.le]
  have hr' : L^(6*tallRectangleChi) ≤ r :=
    (Real.rpow_le_rpow_of_exponent_le hL hPow).trans hCut'
  have hkI : k ≤ i+1 := by
    have h := mul_le_mul_of_nonneg_right (Real.one_le_rpow hL (by positivity : 0 ≤ 6*tallRectangleChi)) hk'.le
    rw [one_mul] at h
    have hI := (mul_le_mul_of_nonneg_right hr' hk'.le)
    change L^(6*tallRectangleChi)*(k:ℝ) ≤ ((i:ℝ)+1)/(k:ℝ)*(k:ℝ) at hI
    rw [div_mul_cancel₀ _ hk'.ne'] at hI
    exact_mod_cast (h.trans hI)
  have hSix : L^tallRectangleChi ≤ r^(1/6:ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) hr' (by norm_num : (0:ℝ)≤1/6)
    rw [← Real.rpow_mul (zero_le_one.trans hL),show 6*tallRectangleChi*(1/6)=tallRectangleChi by ring] at h
    exact h
  have hDrift : L^tallRectangleChi*r^(1/3:ℝ) ≤ Real.sqrt r := by
    refine (mul_le_mul_of_nonneg_right hSix (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [← Real.rpow_add hr,show (1/6:ℝ)+1/3=1/2 by norm_num,Real.sqrt_eq_rpow]
  have hTime : |t| ≤ Real.sqrt (2*A)*Real.sqrt |t| := by
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg |t|)
    rwa [Real.mul_self_sqrt (abs_nonneg _)] at h
  have hScale : r^(2*(3/4)/3:ℝ) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have hR' : 1 ≤ R := by linarith only [hR,Real.sqrt_nonneg (2*A)]
  have hErr : 0 ≤ (k:ℝ)^(-D) := Real.rpow_nonneg hk'.le _
  have hLog : 0 ≤ Real.sqrt r*|t| *(Real.log (R/|t|))^2 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (sq_nonneg _)
  simp only [tallFirstHolderBound,tallSecondHolderBound,max_eq_left hkI,Nat.cast_add,Nat.cast_one]
  change L^tallRectangleChi*r^(1/3:ℝ)*|t|+4*Real.sqrt r*Real.sqrt |t|+(k:ℝ)^(-D) ≤
    R*(Real.sqrt r*|t| *(Real.log (R/|t|))^2+r^(2*(3/4)/3:ℝ)*Real.sqrt |t|+(k:ℝ)^(-D))
  rw [hScale]
  have hDrift' := (mul_le_mul_of_nonneg_right hDrift (abs_nonneg t)).trans
    (mul_le_mul_of_nonneg_left hTime (Real.sqrt_nonneg r))
  have hR'' := mul_le_mul_of_nonneg_right hR (mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg |t|))
  have hE := mul_le_mul_of_nonneg_right hR' hErr
  have hRL := mul_nonneg (zero_le_one.trans hR') hLog
  nlinarith only [hDrift',hR'',hE,hRL]

/-- Lemma 14.2 with the full-window constant. The published `5`
bound on the square-root coefficient uses a unit-length increment. -/
theorem tallImprovedHolderEvent_eq_first_at_threeQuarters
    {k n : ℕ} (hk : 0 < k) {L D A R S : ℝ}
    (hL : 1 ≤ L) (hS : 4 ≤ S) (hR : 4+Real.sqrt (2*A) ≤ R) :
    tallImprovedHolderEvent k n L D A (3/4) R S = tallFirstHolderEvent k n L D A := by
  refine Subset.antisymm ?_ ?_
  · intro X hX i hi s hs t ht
    have h := hX i hi s hs t ht
    exact h.trans (mul_le_mul_of_nonneg_left
      (by unfold tallImprovedHolderAllowance; split <;> simp)
      (sq_nonneg (onScaleTime k)))
  · intro X hX i hi s hs t ht
    have h := hX i hi s hs t ht
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (onScaleTime k)))
    unfold tallImprovedHolderAllowance
    split
    · rename_i hCut
      have ht' : |t-s| ≤ 2*A := abs_le.mpr
        ⟨by linarith only [hs.2,ht.1],by linarith only [hs.1,ht.2]⟩
      exact le_min le_rfl (tallFirstHolderBound_le_second_at_threeQuarters hk hL hS hR ht' hCut)
    · exact le_rfl

end
end AggarwalHuang
