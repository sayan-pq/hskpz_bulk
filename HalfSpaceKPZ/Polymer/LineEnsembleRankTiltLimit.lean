module

public import HalfSpaceKPZ.Polymer.LineEnsembleRankTilt

/-! # Recovering the rightmost crossing clock from the penalized value -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The right derivative of the upper-rank penalty loss equals the time
spent in the upper block by the rightmost maximizing geodesic. -/
theorem tendsto_lineEnsembleRankPenaltyDrop_div
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun θ : ℝ ↦ (lineEnsembleLastPassage f base (k+1+l) s t -
      lineEnsembleLastPassage (lineEnsembleUpperRankTilt f (base+k) (-θ)) base (k+1+l) s t)/θ)
      (𝓝[>] 0) (𝓝 (t-lineEnsembleReverseJumpTimes (k+1+l)
        (rightmostLineEnsembleGeodesic f base (k+1+l) hst) (k+1))) := by
  let p := rightmostLineEnsembleGeodesic f base (k+1+l) hst
  let u := p ⟨l+1,by omega⟩
  let V := lineEnsembleLastPassage f base (k+1+l) s t
  let W (θ : ℝ) := lineEnsembleLastPassage (lineEnsembleUpperRankTilt f (base+k) (-θ)) base (k+1+l) s t
  let H (a : ℝ) := lineEnsembleLastPassage f (base+(k+1)) l s a +
    lineEnsembleLastPassage f base k a t
  have hClock (q : Fin (k+1+l+2) → ℝ) :
      lineEnsembleReverseJumpTimes (k+1+l) q (k+1) = q ⟨l+1,by omega⟩ := by
    unfold lineEnsembleReverseJumpTimes
    exact congrArg q (Fin.ext (by simp; omega))
  have hp : p ∈ lineEnsembleGeodesicSet f base (k+1+l) s t :=
    (isGreatest_rightmostLineEnsembleGeodesic f base (k+1+l) hst).1
  obtain ⟨hu, _⟩ := lineEnsembleLastPassage_eq_lineCut_of_maximizingClock f base k l hst hp
  change u ∈ Icc s t at hu
  have hBound (a : ℝ) (ha : a ∈ Icc s t) : H a ≤ V := (lineEnsembleLastPassage_lineCut f base k l hst).2 a ha
  have hMax (a : ℝ) (ha : a ∈ Icc s t) (he : V = H a) : a ≤ u := by
    obtain ⟨q,hq,hqa,hqM⟩ := exists_lineEnsembleLastPassage_maximizer_of_lineCut f base k l ha
      (by simpa only [H,V,Nat.add_assoc] using he)
    have hqp := (isGreatest_rightmostLineEnsembleGeodesic f base (k+1+l) hst).2
      (show q ∈ lineEnsembleGeodesicSet f base (k+1+l) s t from ⟨hq,hqM⟩)
    have hh : q ⟨l+1,by omega⟩ ≤ u := hqp ⟨l+1,by omega⟩
    exact hqa ▸ hh
  have hW (θ : ℝ) : ∃ a ∈ Icc s t, W θ = H a - θ*(t-a) := by
    obtain ⟨a,ha,he⟩ := (lineEnsembleLastPassage_lineCut
      (lineEnsembleUpperRankTilt f (base+k) (-θ)) base k l hst).1
    rw [lineEnsembleLineCut_upperRankTilt_eq f base k l (-θ) ha] at he
    exact ⟨a,ha,by simpa only [neg_mul, ← sub_eq_add_neg] using he⟩
  have hLower (θ : ℝ) : V - θ*(t-u) ≤ W θ := by
    have h := lineEnsembleLastPassage_tilt_ge_of_maximizingClock f base k l (-θ) hst hp
    rw [hClock] at h
    simpa only [neg_mul, ← sub_eq_add_neg] using h
  have hH : Continuous H :=
    ((continuous_lineEnsembleLastPassage (base+(k+1)) l).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).add
      ((continuous_lineEnsembleLastPassage base k).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  rw [hClock]
  change Tendsto (fun θ : ℝ ↦ (V-W θ)/θ) (𝓝[>] 0) (𝓝 (t-u))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu' : s < u+ε := hu.1.trans_lt (lt_add_of_pos_right _ hε)
  let K := Icc (u+ε) t
  have hGap : ∃ δ > 0, ∀ a ∈ K, H a ≤ V - δ := by
    by_cases hn : K.Nonempty
    · obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hH.continuousOn
      have has : a ∈ Icc s t := ⟨hu'.le.trans ha.1,ha.2⟩
      have hlt : H a < V :=
        lt_of_le_of_ne (hBound a has) (fun he ↦
          (not_le_of_gt ((lt_add_of_pos_right u hε).trans_le ha.1)) (hMax a has he.symm))
      exact ⟨V-H a,sub_pos.mpr hlt,fun b hb ↦ by rw [sub_sub_cancel]; exact hmax hb⟩
    · exact ⟨1,zero_lt_one,fun a ha ↦ (hn ⟨a,ha⟩).elim⟩
  obtain ⟨δ,hδ,hGap⟩ := hGap
  let b := δ/(t-u+1)
  have hb : 0 < b := div_pos hδ (by linarith [hu.2])
  have hθmem : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo 0 b :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b,hb,Subset.rfl⟩
  filter_upwards [hθmem] with θ hθ
  obtain ⟨a,ha,hWa⟩ := hW θ
  have hUpper : (V-W θ)/θ ≤ t-u := (div_le_iff₀ hθ.1).mpr (by linarith only [hLower θ])
  have ha' : a < u+ε := by
    by_contra! h
    have hSmall : θ*(t-u+1) < δ := (lt_div_iff₀ (by linarith [hu.2])).mp hθ.2
    have hNon : 0 ≤ θ*(t-a) := mul_nonneg hθ.1.le (sub_nonneg.mpr ha.2)
    linarith only [hGap a ⟨h,ha.2⟩,hLower θ,hWa,hSmall,hNon,hθ.1]
  have hUnder : t-u-ε < (V-W θ)/θ := by
    have HH : t-a ≤ (V-W θ)/θ := (le_div_iff₀ hθ.1).mpr (by linarith only [hBound a ha,hWa])
    exact (by linarith only [ha'] : t-u-ε < t-a).trans_le HH
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hUpper)]
  linarith only [hUnder]

end HalfSpaceKPZ.Polymer
