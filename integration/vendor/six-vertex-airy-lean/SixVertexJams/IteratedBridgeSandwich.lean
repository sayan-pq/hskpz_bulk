import SixVertexJams.OrderedBridgeSandwich

/-!
# The iterated upward and downward perturbation in Lemma 6.3
-/

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The common-limit argument when the comparison laws approach the desired
law after taking the discrete limit and then shrinking their perturbations. -/
theorem tendsto_of_iterated_bridge_couplings {m : ℕ}
    {μ : ProbabilityMeasure (Block m)}
    (νs νlow νhigh : ℕ → ProbabilityMeasure (Block m))
    (κ : ℕ → ℕ → ProbabilityMeasure (Block m × Block m × Block m))
    (hOrder : ∀ k, ∀ᶠ j in atTop, ∀ᵐ z ∂(κ k j : Measure (Block m × Block m × Block m)),
      (∀ i t, z.1 i t ≤ z.2.1 i t) ∧ (∀ i t, z.2.1 i t ≤ z.2.2 i t))
    (hMid : ∀ k, ∀ᶠ j in atTop, (κ k j).map (continuous_fst.comp continuous_snd).measurable.aemeasurable =
      νs j)
    (hLow : ∀ k, Tendsto (fun j => (κ k j).map continuous_fst.measurable.aemeasurable)
      atTop (𝓝 (νlow k)))
    (hHigh : ∀ k, Tendsto (fun j => (κ k j).map (continuous_snd.comp continuous_snd).measurable.aemeasurable)
      atTop (𝓝 (νhigh k)))
    (hlow : Tendsto νlow atTop (𝓝 μ)) (hhigh : Tendsto νhigh atTop (𝓝 μ)) :
    Tendsto νs atTop (𝓝 μ) := by
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := Block m)
  apply e.isInducing.tendsto_nhds_iff.mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra! hb
  have hBad : ∃ᶠ j in atTop, ε ≤ dist (e (νs j)) (e μ) := by
    simpa only [not_eventually, not_lt, Function.comp_apply] using hb
  let r (k : ℕ) := 1 / (k + 1 : ℝ)
  let f (k j : ℕ) := (κ k j).map continuous_fst.measurable.aemeasurable
  let g (k j : ℕ) := (κ k j).map (continuous_snd.comp continuous_snd).measurable.aemeasurable
  have hClose (k : ℕ) : ∀ᶠ j in atTop,
      dist (e (f k j)) (e (νlow k)) < r k ∧ dist (e (g k j)) (e (νhigh k)) < r k := by
    have hr : 0 < r k := by unfold r; positivity
    exact (Metric.tendsto_nhds.mp ((e.continuous.tendsto _).comp (hLow k)) _ hr).and
      (Metric.tendsto_nhds.mp ((e.continuous.tendsto _).comp (hHigh k)) _ hr)
  have hPick (k : ℕ) : ∃ j, (∀ᵐ z ∂(κ k j : Measure (Block m × Block m × Block m)),
        (∀ i t, z.1 i t ≤ z.2.1 i t) ∧ (∀ i t, z.2.1 i t ≤ z.2.2 i t)) ∧
      (κ k j).map (continuous_fst.comp continuous_snd).measurable.aemeasurable = νs j ∧
      (dist (e (f k j)) (e (νlow k)) < r k ∧ dist (e (g k j)) (e (νhigh k)) < r k) ∧
      ε ≤ dist (e (νs j)) (e μ) := by
    exact ((hOrder k).and_frequently ((hMid k).and_frequently
      ((hClose k).and_frequently hBad))).exists
  choose α hα using hPick
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDist (xs : ℕ → ProbabilityMeasure (Block m))
      (hxs : Tendsto xs atTop (𝓝 μ)) (ys : ℕ → ProbabilityMeasure (Block m))
      (hys : ∀ k, dist (e (ys k)) (e (xs k)) < r k) :
      Tendsto ys atTop (𝓝 μ) := by
    apply e.isInducing.tendsto_nhds_iff.mpr
    rw [Metric.tendsto_nhds]
    intro d hd
    have hX := Metric.tendsto_nhds.mp ((e.continuous.tendsto _).comp hxs) (d / 2) (by positivity)
    filter_upwards [hX, hr0.eventually_lt_const (show 0 < d / 2 by positivity)] with k hk hR
    have hTri := dist_triangle (e (ys k)) (e (xs k)) (e μ)
    change dist (e (xs k)) (e μ) < d / 2 at hk
    change dist (e (ys k)) (e μ) < d
    linarith only [hk, hTri, hys k, hR]
  have h := tendsto_of_ordered_bridge_couplings (fun k => κ k (α k))
    (fun k => (hα k).1) (hDist νlow hlow (fun k => f k (α k)) (fun k => (hα k).2.2.1.1))
    (hDist νhigh hhigh (fun k => g k (α k)) (fun k => (hα k).2.2.1.2))
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp ((e.continuous.tendsto _).comp h) _ hε).exists
  change dist (e ((κ k (α k)).map (continuous_fst.comp continuous_snd).measurable.aemeasurable))
    (e μ) < ε at hk
  rw [(hα k).2.1] at hk
  exact (not_lt_of_ge (hα k).2.2.2) hk

end

end SixVertexJams.LineEnsemble
