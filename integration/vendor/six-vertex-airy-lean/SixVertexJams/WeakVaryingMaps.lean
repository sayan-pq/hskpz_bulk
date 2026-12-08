import SixVertexJams.WeakOpenConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Weak convergence for varying maps on the supports of the finite laws

The sequential hypothesis tests arbitrary diverging sizes and
approximating supported inputs. An open-set cover converts it into
Portmanteau estimates without a joint realization of the sequence.
-/

namespace SixVertexJams

open MeasureTheory Filter Set
open scoped Topology ENNReal
open scoped BoundedContinuousFunction

noncomputable section

private theorem eventually_maps_supported_ball {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {S : ℕ → Set X} {f : ℕ → X → Y} {g : X → Y} {x : X} {G : Set Y}
    (hG : IsOpen G) (hx : g x ∈ G)
    (hApprox : ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∀ z : ℕ → X,
      (∀ n, z n ∈ S (N n)) → Tendsto z atTop (𝓝 x) →
      Tendsto (fun n => f (N n) (z n)) atTop (𝓝 (g x))) :
    ∃ j : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ j, ∀ y ∈ S n, dist y x < δ → f n y ∈ G := by
  by_contra! h
  have hChoice (k : ℕ) : ∃ n ≥ k, ∃ y ∈ S n, dist y x < 1 / (k + 1 : ℝ) ∧ f n y ∉ G :=
    h k (1 / (k + 1 : ℝ)) (by positivity)
  choose N hN z hS hz hBad using hChoice
  have hN' : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hz' : Tendsto z atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn
    exact (hz n).trans hn
  have hE : ∀ᶠ n in atTop, f (N n) (z n) ∈ G :=
    (hApprox N hN' z hS hz') (hG.mem_nhds hx)
  obtain ⟨n, hn⟩ := hE.exists
  exact hBad n hn

/-- A version of the continuous mapping theorem for maps that vary with the
law and converge along supported sequences at almost every limiting input. -/
theorem tendsto_map_of_supported_sequences
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {S : ℕ → Set X} (hSupport : ∀ n, ∀ᵐ x ∂(μs n : Measure X), x ∈ S n)
    {f : ℕ → X → Y} {g : X → Y} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hApprox : ∀ᵐ x ∂(μ : Measure X), ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∀ z : ℕ → X,
      (∀ n, z n ∈ S (N n)) → Tendsto z atTop (𝓝 x) →
      Tendsto (fun n => f (N n) (z n)) atTop (𝓝 (g x))) :
    Tendsto (fun n => (μs n).map (hf n).aemeasurable) atTop (𝓝 (μ.map hg.aemeasurable)) := by
  apply tendsto_probabilityMeasure_of_liminf_measure_open
  intro G hG
  let good (j : ℕ) (U : Set X) :=
    IsOpen U ∧ ∀ n ≥ j, ∀ x ∈ S n, x ∈ U → f n x ∈ G
  let V (j : ℕ) := ⋃ U : {U : Set X // good j U}, U.val
  have hV (j : ℕ) : IsOpen (V j) := isOpen_iUnion fun U => U.prop.1
  have hMono : Monotone V := by
    intro i j hij x hx
    obtain ⟨U, hxU⟩ := mem_iUnion.mp hx
    have hu : good j U.val :=
      ⟨U.prop.1, fun n hn => U.prop.2 n (hij.trans hn)⟩
    exact mem_iUnion.mpr ⟨⟨U.val, hu⟩, hxU⟩
  have hCover : (g ⁻¹' G : Set X) ≤ᵐ[(μ : Measure X)] ⋃ j : ℕ, V j := by
    filter_upwards [hApprox] with x hx hGx
    obtain ⟨j, δ, hδ, hBall⟩ := eventually_maps_supported_ball hG hGx hx
    have hh : good j (Metric.ball x δ) := ⟨Metric.isOpen_ball, hBall⟩
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨Metric.ball x δ, hh⟩, Metric.mem_ball_self hδ⟩⟩
  have hLess (j : ℕ) : ∀ᶠ n in atTop, (μs n : Measure X) (V j) ≤ (μs n : Measure X) (f n ⁻¹' G) := by
    filter_upwards [eventually_ge_atTop j] with n hn
    apply measure_mono_ae
    filter_upwards [hSupport n] with x hx hxV
    obtain ⟨U, hxU⟩ := mem_iUnion.mp hxV
    exact U.prop.2 n hn x hx hxU
  have hL (j : ℕ) :
      (μ : Measure X) (V j) ≤ atTop.liminf (fun n => (μs n : Measure X) (f n ⁻¹' G)) :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (hV j)).trans
      (liminf_le_liminf (hLess j))
  change ((μ : Measure X).map g) G ≤
    atTop.liminf (fun n => ((μs n : Measure X).map (f n)) G)
  rw [Measure.map_apply hg hG.measurableSet]
  simp_rw [Measure.map_apply (hf _) hG.measurableSet]
  refine (measure_mono_ae hCover).trans ?_
  rw [hMono.measure_iUnion]
  exact iSup_le hL

/-- Bounded real-valued integrals pass to the same limit. -/
theorem tendsto_integral_of_supported_sequences {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {S : ℕ → Set X} (hSupport : ∀ n, ∀ᵐ x ∂(μs n : Measure X), x ∈ S n)
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hApprox : ∀ᵐ x ∂(μ : Measure X), ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∀ z : ℕ → X,
      (∀ n, z n ∈ S (N n)) → Tendsto z atTop (𝓝 x) →
      Tendsto (fun n => f (N n) (z n)) atTop (𝓝 (g x)))
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ n, ∀ᵐ x ∂(μs n : Measure X), |f n x| ≤ M)
    (hG : ∀ᵐ x ∂(μ : Measure X), |g x| ≤ M) :
    Tendsto (fun n => ∫ x, f n x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  let clip : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-M) (min M x)) (continuous_const.max (continuous_const.min continuous_id)) M
    (fun x => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hEq (x : ℝ) (hx : |x| ≤ M) : clip x = x := by
    have h := abs_le.mp hx
    change max (-M) (min M x) = x
    rw [min_eq_right h.2, max_eq_right h.1]
  have hMap := tendsto_map_of_supported_sequences hμ hSupport hf hg hApprox
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hMap clip
  have he (ν : ProbabilityMeasure X) (q : X → ℝ) (hq : Measurable q)
      (hqM : ∀ᵐ x ∂(ν : Measure X), |q x| ≤ M) :
      (∫ y, clip y ∂(ν.map hq.aemeasurable : Measure ℝ)) = ∫ x, q x ∂(ν : Measure X) := by
    change (∫ y, clip y ∂((ν : Measure X).map q)) = _
    rw [integral_map hq.aemeasurable clip.continuous.measurable.aestronglyMeasurable]
    exact integral_congr_ae (hqM.mono fun x hx => hEq _ hx)
  have hAll : (fun n => ∫ y, clip y ∂((μs n).map (hf n).aemeasurable : Measure ℝ)) =
      (fun n => ∫ x, f n x ∂(μs n : Measure X)) :=
    funext fun n => he (μs n) (f n) (hf n) (hF n)
  rw [hAll, he μ g hg hG] at h
  exact h

end

end SixVertexJams
