import AggarwalHuang.StieltjesVerticalRoot

/-!
# Continuity of the height solving the Stieltjes equation
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem stieltjesVerticalRoot_gt_of_height_gt
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {c E v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hV : c < stieltjesHeightIntegral μ E v) :
    v < stieltjesVerticalRoot μ c E := by
  obtain ⟨y,hy,he⟩ := exists_stieltjesHeight_eq_of_lt μ E hv hc hV
  rwa [stieltjesVerticalRoot_eq_of_witness hμ (hv.trans hy) he]

theorem stieltjesVerticalRoot_lt_of_height_lt
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {c E v : ℝ} (hv : 0 < v)
    (hV : stieltjesHeightIntegral μ E v < c) :
    stieltjesVerticalRoot μ c E < v := by
  by_contra! he
  have hp := hv.trans_le he
  have h := (strictAntiOn_stieltjesHeightIntegral μ hμ E).antitoneOn hv hp he
  change stieltjesHeightIntegral μ E (stieltjesVerticalRoot μ c E) ≤ _ at h
  rw [stieltjesHeightIntegral_verticalRoot_eq hp] at h
  exact hV.not_ge h

set_option maxHeartbeats 550000 in
theorem continuous_stieltjesVerticalRoot
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {c : ℝ} (hc : 0 < c) :
    Continuous (stieltjesVerticalRoot μ c) := by
  apply continuous_iff_continuousAt.mpr
  intro E
  change Tendsto (stieltjesVerticalRoot μ c) (𝓝 E) (𝓝 (stieltjesVerticalRoot μ c E))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let v := stieltjesVerticalRoot μ c E
  have hv := stieltjesVerticalRoot_nonneg μ c E
  have hCont (t : ℝ) (ht : 0 < t) :
      ContinuousAt (fun u : ℝ => stieltjesHeightIntegral μ u t) E := by
    have hPair : ContinuousAt (fun u : ℝ => (u,t)) E :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h : ContinuousAt ((fun q : ℝ × ℝ => stieltjesHeightIntegral μ q.1 q.2) ∘
        (fun u : ℝ => (u,t))) E :=
      ContinuousAt.comp_of_eq (f := fun u : ℝ => (u,t))
        (continuousAt_stieltjesHeightIntegral μ E t ht) hPair rfl
    simpa only [Function.comp_def] using h
  rcases hv.eq_or_lt with he | hv'
  · have hv₀ : v = 0 := he.symm
    have hV : stieltjesHeightIntegral μ E (ε/2) ≤ c := by
      by_contra! h
      have hP := stieltjesVerticalRoot_gt_of_height_gt hμ hc (half_pos hε) h
      change ε/2 < v at hP
      linarith only [hP,hv₀,hε]
    have hS : stieltjesHeightIntegral μ E ε < c :=
      ((strictAntiOn_stieltjesHeightIntegral μ hμ E) (half_pos hε) hε (half_lt_self hε)).trans_le hV
    have hN : ∀ᶠ y : ℝ in 𝓝 E, stieltjesHeightIntegral μ y ε < c :=
      (hCont ε hε).eventually (Iio_mem_nhds hS)
    filter_upwards [hN] with y hy
    have hY := stieltjesVerticalRoot_lt_of_height_lt hμ hε hy
    change dist (stieltjesVerticalRoot μ c y) v < ε
    simpa only [Real.dist_eq,hv₀,sub_zero,abs_of_nonneg (stieltjesVerticalRoot_nonneg μ c y)] using hY
  · let η := min (ε/2) (v/2)
    let a := v-η
    let b := v+η
    have hη : 0 < η := lt_min (half_pos hε) (half_pos hv')
    have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hηv : η < v := (min_le_right _ _).trans_lt (half_lt_self hv')
    have ha : 0 < a := sub_pos.mpr hηv
    have hb : 0 < b := add_pos hv' hη
    have hav : a < v := sub_lt_self _ hη
    have hvb : v < b := lt_add_of_pos_right _ hη
    have hEq := stieltjesHeightIntegral_verticalRoot_eq hv'
    have hLower : c < stieltjesHeightIntegral μ E a := by
      rw [← hEq]
      exact (strictAntiOn_stieltjesHeightIntegral μ hμ E) ha hv' hav
    have hUpper : stieltjesHeightIntegral μ E b < c := by
      rw [← hEq]
      exact (strictAntiOn_stieltjesHeightIntegral μ hμ E) hv' hb hvb
    have hL : ∀ᶠ y : ℝ in 𝓝 E, c < stieltjesHeightIntegral μ y a :=
      (hCont a ha).eventually (Ioi_mem_nhds hLower)
    have hU : ∀ᶠ y : ℝ in 𝓝 E, stieltjesHeightIntegral μ y b < c :=
      (hCont b hb).eventually (Iio_mem_nhds hUpper)
    filter_upwards [hL,hU] with y hy hyy
    have hY₁ := stieltjesVerticalRoot_gt_of_height_gt hμ hc ha hy
    have hY₂ := stieltjesVerticalRoot_lt_of_height_lt hμ hb hyy
    change a < stieltjesVerticalRoot μ c y at hY₁
    rw [Real.dist_eq,abs_lt]
    change -ε < stieltjesVerticalRoot μ c y-v ∧ stieltjesVerticalRoot μ c y-v < ε
    dsimp only [a,b] at hY₁ hY₂
    exact ⟨by linarith only [hY₁,hηε],by linarith only [hY₂,hηε]⟩

end

end AggarwalHuang
