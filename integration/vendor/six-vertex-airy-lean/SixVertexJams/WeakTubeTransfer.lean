import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- Portmanteau transfers a positive open ball to a positive eventual lower
bound even when the centers of the approximating balls move. -/
theorem exists_eventually_measure_ball_pos_of_tendsto {X ι : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {L : Filter ι} {μ : ProbabilityMeasure X} {μs : ι → ProbabilityMeasure X}
    (hμ : Tendsto μs L (𝓝 μ)) {f : X} {fs : ι → X} (hf : Tendsto fs L (𝓝 f))
    {ε : ℝ} (hε : 0 < ε) (hPos : 0 < (μ : Measure X) (Metric.ball f (ε / 2))) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ᶠ i in L, κ ≤ (μs i : Measure X) (Metric.ball (fs i) ε) := by
  obtain ⟨κ, hκ, hκ'⟩ := exists_between hPos
  refine ⟨κ, hκ, ?_⟩
  have hLip := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    (G := Metric.ball f (ε / 2)) Metric.isOpen_ball
  have hMass := eventually_lt_of_lt_liminf (hκ'.trans_le hLip)
  have hClose := hf.eventually (Metric.ball_mem_nhds f (half_pos hε))
  filter_upwards [hMass, hClose] with i hi hs
  apply hi.le.trans
  apply measure_mono
  intro x hx
  rw [Metric.mem_ball]
  have hd := dist_triangle_right x (fs i) f
  linarith only [hd, Metric.mem_ball.mp hx, hs]

/-- Compact families of target paths and parameters share a common eventual
tube bound when all convergent parameter subsequences have the weak limits
with positive tube mass. -/
theorem exists_uniform_eventually_measure_ball_pos {Θ X : Type*}
    [PseudoMetricSpace Θ] [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Set (Θ × X)) (hK : IsCompact K)
    (law : ℕ → Θ → ProbabilityMeasure X) (limit : Θ → ProbabilityMeasure X)
    (hWeak : ∀ (q : ℕ → ℕ) (u : ℕ → Θ × X) (p : Θ × X),
      Tendsto q atTop atTop → (∀ n, u n ∈ K) → p ∈ K → Tendsto u atTop (𝓝 p) →
      Tendsto (fun n => law (q n) (u n).1) atTop (𝓝 (limit p.1)))
    {ε : ℝ} (hε : 0 < ε)
    (hPos : ∀ p ∈ K, 0 < (limit p.1 : Measure X) (Metric.ball p.2 (ε / 2))) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ᶠ n in atTop, ∀ p ∈ K,
      κ ≤ (law n p.1 : Measure X) (Metric.ball p.2 ε) := by
  classical
  simp only [Filter.eventually_atTop]
  by_contra! hn
  let δ (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / (n + 1 : ℝ))
  have hδ (n : ℕ) : 0 < δ n := ENNReal.ofReal_pos.mpr (by positivity)
  have hBad (n : ℕ) : ∃ q : ℕ, n ≤ q ∧ ∃ p ∈ K,
      (law q p.1 : Measure X) (Metric.ball p.2 ε) < δ n := by
    exact hn (δ n) (hδ n) n
  choose q hq w hw hBad using hBad
  obtain ⟨p, hp, φ, hφ, hT⟩ := hK.tendsto_subseq hw
  have hqT : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
  have hqφ : Tendsto (q ∘ φ) atTop atTop := hqT.comp hφ.tendsto_atTop
  have hμ := hWeak (q ∘ φ) (w ∘ φ) p hqφ (fun n => hw (φ n)) hp hT
  have hf : Tendsto (fun n => (w (φ n)).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hT
  obtain ⟨κ, hκ, hκT⟩ := exists_eventually_measure_ball_pos_of_tendsto hμ hf hε (hPos p hp)
  have hδT : Tendsto δ atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at h
    exact h
  have hc := ((tendsto_order.mp (hδT.comp hφ.tendsto_atTop)).2 κ hκ)
  have bad : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hκT, hc] with n hn hn'
    exact (not_lt_of_ge hn) ((hBad (φ n)).trans hn')
  exact bad.exists.choose_spec

end

end SixVertexJams
