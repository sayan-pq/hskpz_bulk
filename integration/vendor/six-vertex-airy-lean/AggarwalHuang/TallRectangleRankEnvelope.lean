import AggarwalHuang.TallRectangleEndpointClass

/-!
# Continuous approximation of endpoint quantiles in Section 16.2

A lower envelope in the coordinate `r^(2/3)` removes a spacing slack
of size `κ` while lowering every quantile by at most `κ`.
The one-sided choice preserves the upper bound on right-tail mass.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- The lower envelope of a quantile profile in the rank coordinate. -/
def tallRankLowerEnvelope (G : ℝ → ℝ) (M U : ℝ) (r : ℝ) : ℝ :=
  sInf ((fun s => G s+U*max 0 (s^(2/3:ℝ)-r^(2/3:ℝ))) '' Icc 0 M)

set_option maxHeartbeats 900000 in
/-- An explicit approximation with the same prescribed spacing modulus. -/
theorem tallRankLowerEnvelope_spec {G : ℝ → ℝ} {M U κ a b : ℝ}
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hκ : 0 ≤ κ)
    (hG : AntitoneOn G (Icc 0 M)) (hRange : ∀ r ∈ Icc 0 M, G r ∈ Icc a b)
    (hGap : ∀ r ∈ Icc 0 M, ∀ s ∈ Icc 0 M, r ≤ s →
      G r-G s ≤ U*(s^(2/3:ℝ)-r^(2/3:ℝ))+κ) :
    let H := tallRankLowerEnvelope G M U
    ContinuousOn H (Icc 0 M) ∧ AntitoneOn H (Icc 0 M) ∧
      (∀ r ∈ Icc 0 M, H r ∈ Icc a b ∧ G r-κ ≤ H r ∧ H r ≤ G r) ∧
      ∀ r ∈ Icc 0 M, ∀ s ∈ Icc 0 M, r ≤ s →
        H r-H s ≤ U*(s^(2/3:ℝ)-r^(2/3:ℝ)) := by
  let H := tallRankLowerEnvelope G M U
  let cost (r s : ℝ) := G s+U*max 0 (s^(2/3:ℝ)-r^(2/3:ℝ))
  let K (r : ℝ) := cost r '' Icc 0 M
  have hNon (r : ℝ) : (K r).Nonempty := ⟨cost r 0,⟨0,⟨le_rfl,hM⟩,rfl⟩⟩
  have hBdd (r : ℝ) : BddBelow (K r) := by
    refine ⟨a,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (hRange s hs).1.trans (le_add_of_nonneg_right (mul_nonneg hU (le_max_left _ _)))
  have hLower (r : ℝ) (hr : r ∈ Icc 0 M) : G r-κ ≤ H r := by
    apply le_csInf (hNon r)
    rintro _ ⟨s,hs,rfl⟩
    by_cases hrs : r ≤ s
    · have hQ := Real.rpow_le_rpow hr.1 hrs (by norm_num : (0:ℝ)≤2/3)
      have h := hGap r hr s hs hrs
      dsimp [cost]
      rw [max_eq_right (sub_nonneg.mpr hQ)]
      linarith only [h]
    · exact (sub_le_self _ hκ).trans
        ((hG hs hr (le_of_not_ge hrs)).trans (le_add_of_nonneg_right (mul_nonneg hU (le_max_left _ _))))
  have hUpper (r : ℝ) (hr : r ∈ Icc 0 M) : H r ≤ G r := by
    have hh := csInf_le (hBdd r) (show cost r r ∈ K r from ⟨r,hr,rfl⟩)
    change sInf (K r) ≤ G r
    simpa only [cost, sub_self, max_self, mul_zero, add_zero] using hh
  have hMono : AntitoneOn H (Icc 0 M) := by
    intro r hr s hs hrs
    apply le_csInf (hNon r)
    rintro _ ⟨t,ht,rfl⟩
    have hQ := Real.rpow_le_rpow hr.1 hrs (by norm_num : (0:ℝ)≤2/3)
    have hh : cost s t ≤ cost r t := by
      unfold cost
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (max_le_max le_rfl (sub_le_sub_left hQ _)) hU) _
    exact (csInf_le (hBdd s) (show cost s t ∈ K s from ⟨t,ht,rfl⟩)).trans hh
  have hMod (r : ℝ) (hr : r ∈ Icc 0 M) (s : ℝ) (_ : s ∈ Icc 0 M) (hrs : r ≤ s) :
      H r-H s ≤ U*(s^(2/3:ℝ)-r^(2/3:ℝ)) := by
    let D := s^(2/3:ℝ)-r^(2/3:ℝ)
    have hD : 0 ≤ D :=
      sub_nonneg.mpr (Real.rpow_le_rpow hr.1 hrs (by norm_num : (0:ℝ)≤2/3))
    have hn : H r-U*D ≤ H s := by
      apply le_csInf (hNon s)
      rintro _ ⟨t,ht,rfl⟩
      have hC : max 0 (t^(2/3:ℝ)-r^(2/3:ℝ)) ≤ max 0 (t^(2/3:ℝ)-s^(2/3:ℝ))+D := by
        refine max_le (add_nonneg (le_max_left _ _) hD) ?_
        have h := le_max_right 0 (t^(2/3:ℝ)-s^(2/3:ℝ))
        dsimp [D]
        linarith only [h]
      have hDiff : cost r t ≤ cost s t + U*D := by
        have h := mul_le_mul_of_nonneg_left hC hU
        unfold cost
        linarith only [h]
      have hEval := (csInf_le (hBdd r) (show cost r t ∈ K r from ⟨t,ht,rfl⟩)).trans hDiff
      change H r ≤ cost s t + U*D at hEval
      linarith only [hEval]
    dsimp [D] at hn
    linarith only [hn]
  have hAbs (r : ℝ) (hr : r ∈ Icc 0 M) (s : ℝ) (hs : s ∈ Icc 0 M) :
      |H r-H s| ≤ U*|r^(2/3:ℝ)-s^(2/3:ℝ)| := by
    by_cases hrs : r ≤ s
    · have hQ := Real.rpow_le_rpow hr.1 hrs (by norm_num : (0:ℝ)≤2/3)
      rw [abs_of_nonneg (sub_nonneg.mpr (hMono hr hs hrs)),abs_sub_comm (r^(2/3:ℝ)),
        abs_of_nonneg (sub_nonneg.mpr hQ)]
      exact hMod r hr s hs hrs
    · have hsr := le_of_not_ge hrs
      have hQ := Real.rpow_le_rpow hs.1 hsr (by norm_num : (0:ℝ)≤2/3)
      rw [abs_sub_comm (H r),abs_of_nonneg (sub_nonneg.mpr (hMono hs hr hsr)),
        abs_of_nonneg (sub_nonneg.mpr hQ)]
      exact hMod s hs r hr hsr
  refine ⟨?_,hMono,?_,hMod⟩
  · intro r hr
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    have hPower : ContinuousAt (fun z : ℝ => z^(2/3:ℝ)) r :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    obtain ⟨δ,hδ,hQ⟩ := Metric.continuousAt_iff.mp hPower (ε/(U+1)) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro s hs hrs
    have hd := hQ hrs
    rw [Real.dist_eq] at hd ⊢
    have h := hAbs s hs r hr
    apply lt_of_le_of_lt h
    have h' : U*|s^(2/3:ℝ)-r^(2/3:ℝ)| ≤ U*(ε/(U+1)) := mul_le_mul_of_nonneg_left hd.le hU
    refine h'.trans_lt ?_
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < U+1)).mpr
    nlinarith only [hε]
  · intro r hr
    have hlo : a ≤ H r := by
      apply le_csInf (hNon r)
      rintro _ ⟨s,hs,rfl⟩
      exact (hRange s hs).1.trans (le_add_of_nonneg_right (mul_nonneg hU (le_max_left _ _)))
    have hup := hUpper r hr
    exact ⟨⟨hlo,hup.trans (hRange r hr).2⟩,hLower r hr,hup⟩

end

end AggarwalHuang
