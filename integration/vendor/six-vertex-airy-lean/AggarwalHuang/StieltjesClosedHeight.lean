import AggarwalHuang.StieltjesInteriorHeight

/-!
# Matching the positive imaginary-height root to the real boundary
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def stieltjesClosedHeight (μ : Measure ℝ) (τ E η : ℝ) : ℝ :=
  if 0 < η then stieltjesInteriorHeight μ τ E η else stieltjesVerticalRoot μ τ⁻¹ E

theorem stieltjesClosedHeight_nonneg
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (E η : ℝ) :
    0 ≤ stieltjesClosedHeight μ τ E η := by
  by_cases h : 0 < η
  · simp only [stieltjesClosedHeight,if_pos h]
    exact h.le.trans (stieltjesInteriorHeight_spec μ hμ hτ E h).1.le
  · simp only [stieltjesClosedHeight,if_neg h]
    exact stieltjesVerticalRoot_nonneg μ τ⁻¹ E

theorem stieltjesClosedHeight_gt_of_shifted_gt
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {E η a : ℝ} (ha : 0 < a)
    (hLower : τ⁻¹ < shiftedStieltjesHeightIntegral μ τ E (max η 0) a) :
    a < stieltjesClosedHeight μ τ E η := by
  by_cases h : 0 < η
  · simp only [stieltjesClosedHeight,if_pos h]
    rw [max_eq_left h.le] at hLower
    obtain ⟨hR,he⟩ := stieltjesInteriorHeight_spec μ hμ hτ E h
    by_contra! hZ
    have hh := (strictAntiOn_shiftedStieltjesHeightIntegral μ hμ hτ h.le E).antitoneOn
      (h.trans hR) ha hZ
    rw [he] at hh
    exact hLower.not_ge hh
  · simp only [stieltjesClosedHeight,if_neg h]
    rw [max_eq_right (le_of_not_gt h)] at hLower
    simp only [shiftedStieltjesHeightIntegral,zero_div,add_zero] at hLower
    exact stieltjesVerticalRoot_gt_of_height_gt hμ (inv_pos.mpr hτ) ha hLower

theorem stieltjesClosedHeight_lt_of_shifted_lt
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {E η a : ℝ} (ha : 0 < a)
    (hUpper : shiftedStieltjesHeightIntegral μ τ E (max η 0) a < τ⁻¹) :
    stieltjesClosedHeight μ τ E η < a := by
  by_cases h : 0 < η
  · simp only [stieltjesClosedHeight,if_pos h]
    rw [max_eq_left h.le] at hUpper
    obtain ⟨hR,he⟩ := stieltjesInteriorHeight_spec μ hμ hτ E h
    by_contra! hZ
    have hh := (strictAntiOn_shiftedStieltjesHeightIntegral μ hμ hτ h.le E).antitoneOn
      ha (h.trans hR) hZ
    rw [he] at hh
    exact hUpper.not_ge hh
  · simp only [stieltjesClosedHeight,if_neg h]
    rw [max_eq_right (le_of_not_gt h)] at hUpper
    simp only [shiftedStieltjesHeightIntegral,zero_div,add_zero] at hUpper
    exact stieltjesVerticalRoot_lt_of_height_lt hμ ha hUpper

set_option maxHeartbeats 900000 in
theorem continuous_stieltjesClosedHeight
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun q : ℝ × ℝ => stieltjesClosedHeight μ τ q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨E,η⟩
  have hVert := continuous_stieltjesVerticalRoot μ hμ (inv_pos.mpr hτ)
  rcases lt_trichotomy η 0 with hn | he | hp
  · have hN : ∀ᶠ q : ℝ × ℝ in 𝓝 (E,η), q.2 < 0 :=
      continuous_snd.continuousAt.eventually (Iio_mem_nhds hn)
    apply (hVert.comp continuous_fst).continuousAt.congr
    filter_upwards [hN] with q hq
    simp only [Function.comp_apply,stieltjesClosedHeight,if_neg (not_lt_of_ge hq.le)]
  · subst η
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let v := stieltjesVerticalRoot μ τ⁻¹ E
    have hv := stieltjesVerticalRoot_nonneg μ τ⁻¹ E
    have hPoint : stieltjesClosedHeight μ τ E 0 = v := by simp [stieltjesClosedHeight,v]
    have hEval (t : ℝ) (ht : 0 < t) : ContinuousAt (fun q : ℝ × ℝ =>
        shiftedStieltjesHeightIntegral μ τ q.1 (max q.2 0) t) (E,0) := by
      have hMap : ContinuousAt (fun q : ℝ × ℝ => (q.1,max q.2 0,t)) (E,0) :=
        (continuous_fst.prodMk ((continuous_snd.max continuous_const).prodMk continuous_const)).continuousAt
      have hh := ContinuousAt.comp_of_eq (f := fun q : ℝ × ℝ => (q.1,max q.2 0,t))
        (continuousAt_shiftedStieltjesHeightIntegral μ hτ E 0 t ht) hMap (by simp)
      simpa only [Function.comp_def] using hh
    rcases hv.eq_or_lt with hz | hv'
    · have hv₀ : v = 0 := hz.symm
      have hBound := stieltjesHeightIntegral_le_of_verticalRoot_zero hμ (inv_pos.mpr hτ) hv₀ (half_pos hε)
      have hU : stieltjesHeightIntegral μ E ε < τ⁻¹ :=
        ((strictAntiOn_stieltjesHeightIntegral μ hμ E) (half_pos hε) hε (half_lt_self hε)).trans_le hBound
      have hAt : shiftedStieltjesHeightIntegral μ τ E (max 0 0) ε < τ⁻¹ := by
        simpa only [max_self,shiftedStieltjesHeightIntegral,zero_div,add_zero] using hU
      have hN : ∀ᶠ q : ℝ × ℝ in 𝓝 (E,0),
          shiftedStieltjesHeightIntegral μ τ q.1 (max q.2 0) ε < τ⁻¹ :=
        (hEval ε hε).eventually (Iio_mem_nhds hAt)
      filter_upwards [hN] with q hq
      have hh := stieltjesClosedHeight_lt_of_shifted_lt μ hμ hτ hε hq
      change dist (stieltjesClosedHeight μ τ q.1 q.2) (stieltjesClosedHeight μ τ E 0) < ε
      rw [hPoint,hv₀,Real.dist_eq,sub_zero,abs_of_nonneg (stieltjesClosedHeight_nonneg μ hμ hτ _ _)]
      exact hh
    · let δ := min (v/2) (ε/2)
      let a := v-δ
      let b := v+δ
      have hδ : 0 < δ := lt_min (half_pos hv') (half_pos hε)
      have ha : 0 < a := by dsimp only [a]; linarith only [min_le_left (v/2) (ε/2),hv']
      have hb : 0 < b := add_pos hv' hδ
      have hva : a < v := sub_lt_self _ hδ
      have hvb : v < b := lt_add_of_pos_right _ hδ
      have hδe : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      have hh := stieltjesHeightIntegral_verticalRoot_eq hv'
      have hLow : τ⁻¹ < shiftedStieltjesHeightIntegral μ τ E (max 0 0) a := by
        simp only [max_self,shiftedStieltjesHeightIntegral,zero_div,add_zero]
        rw [← hh]
        exact (strictAntiOn_stieltjesHeightIntegral μ hμ E) ha hv' hva
      have hUp : shiftedStieltjesHeightIntegral μ τ E (max 0 0) b < τ⁻¹ := by
        simp only [max_self,shiftedStieltjesHeightIntegral,zero_div,add_zero]
        rw [← hh]
        exact (strictAntiOn_stieltjesHeightIntegral μ hμ E) hv' hb hvb
      have hN₁ := (hEval a ha).eventually (Ioi_mem_nhds hLow)
      have hN₂ := (hEval b hb).eventually (Iio_mem_nhds hUp)
      filter_upwards [hN₁,hN₂] with q hq₁ hq₂
      have h₁ := stieltjesClosedHeight_gt_of_shifted_gt μ hμ hτ ha hq₁
      have h₂ := stieltjesClosedHeight_lt_of_shifted_lt μ hμ hτ hb hq₂
      change dist (stieltjesClosedHeight μ τ q.1 q.2) (stieltjesClosedHeight μ τ E 0) < ε
      rw [hPoint,Real.dist_eq,abs_lt]
      exact ⟨by dsimp only [a] at h₁; linarith only [h₁,hδe],
        by dsimp only [b] at h₂; linarith only [h₂,hδe]⟩
  · have hN : ∀ᶠ q : ℝ × ℝ in 𝓝 (E,η), 0 < q.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds hp)
    apply (continuousAt_stieltjesInteriorHeight μ hμ hτ E hp).congr
    filter_upwards [hN] with q hq
    simp only [stieltjesClosedHeight,if_pos hq]

end

end AggarwalHuang
