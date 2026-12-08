import SixVertexJams.WeakAcceptanceConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

private def stableOpen {X : Type*} [TopologicalSpace X] (A : Set X)
    (S : ℕ → Set X) (w : ℕ → X → ℝ≥0∞) (q : ℝ≥0∞) (k : ℕ) : Set X :=
  interior {x | x ∈ A ∧ ∀ n ≥ k, x ∈ S n → w n x = q}

private theorem monotone_stableOpen {X : Type*} [TopologicalSpace X] (A : Set X)
    (S : ℕ → Set X) (w : ℕ → X → ℝ≥0∞) (q : ℝ≥0∞) :
    Monotone (stableOpen A S w q) := by
  intro k l h
  exact interior_mono fun x hx => ⟨hx.1, fun n hn => hx.2 n (h.trans hn)⟩

private theorem iUnion_stableOpen {X : Type*} [TopologicalSpace X] (A : Set X)
    (S : ℕ → Set X) (w : ℕ → X → ℝ≥0∞) (q : ℝ≥0∞) (hA : IsOpen A)
    (h : ∀ x ∈ A, ∃ k : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ k, y ∈ S n → w n y = q) :
    ⋃ k, stableOpen A S w q k = A := by
  ext x
  constructor
  · rintro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (interior_subset hn).1
  · intro hx
    obtain ⟨k, hk⟩ := h x hx
    have hMem : ∀ᶠ y in 𝓝 x, y ∈ A := hA.mem_nhds hx
    exact mem_iUnion.mpr ⟨k, mem_interior_iff_mem_nhds.mpr (hMem.and hk)⟩

/-- A sequential stability statement also controls lattice-supported paths
uniformly in a fixed neighborhood after sufficiently many steps. -/
theorem eventually_exact_weight_of_sequential {X : Type*} [PseudoMetricSpace X]
    (S : ℕ → Set X) (w : ℕ → X → ℝ≥0∞) (q : ℝ≥0∞) (x : X)
    (h : ∀ (n : ℕ → ℕ) (z : ℕ → X), Tendsto n atTop atTop → Tendsto z atTop (𝓝 x) →
      (∀ i, z i ∈ S (n i)) → ∀ᶠ i in atTop, w (n i) (z i) = q) :
    ∃ k : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ k, y ∈ S n → w n y = q := by
  by_contra! hBad
  have hB (k : ℕ) : ∃ y : X, dist y x < ((k : ℝ) + 1)⁻¹ ∧
      ∃ n ≥ k, y ∈ S n ∧ w n y ≠ q := by
    have hk : ¬ ∀ᶠ y in 𝓝 x, ∀ n ≥ k, y ∈ S n → w n y = q := by
      simpa only [Filter.Frequently,not_exists,not_and,not_not] using hBad k
    rw [Metric.eventually_nhds_iff] at hk
    push_neg at hk
    obtain ⟨y, hy, n, hn, hS, hw⟩ := hk ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨y, hy, n, hn, hS, hw⟩
  choose z hz n hn hS hW using hB
  have hN : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hDist : Tendsto (fun k => dist (z k) x) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => (hz k).le) ?_
    have h := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact h.congr fun k => by
      change ((↑(k + 1) : ℝ))⁻¹ = ((k : ℝ) + 1)⁻¹
      push_cast
      rfl
  have hZ : Tendsto z atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hDist
  obtain ⟨i, hi⟩ := (h n z hN hZ hS).exists
  exact hW i hi

/-- Accepted finite measures converge when draw laws converge, and the
interaction weight is eventually one or zero locally on supported points. -/
theorem tendsto_weighted_draws_of_local_exact_weights {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (A V : Set X) (hA : IsOpen A) (hV : IsOpen V)
    (hCover : (μ : Measure X).real A + (μ : Measure X).real V = 1)
    (hPos : 0 < (μ : Measure X).real A)
    (S : ℕ → Set X) (w : ℕ → X → ℝ≥0∞)
    (hS : ∀ n, ∀ᵐ x ∂(μs n : Measure X), x ∈ S n) (hw : ∀ n, w n ≤ 1)
    (hYes : ∀ x ∈ A, ∃ k : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ k, y ∈ S n → w n y = 1)
    (hNo : ∀ x ∈ V, ∃ k : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ k, y ∈ S n → w n y = 0) :
    ∃ (ρs : ℕ → FiniteMeasure X),
      (∀ n, (ρs n : Measure X) = (μs n : Measure X).withDensity (w n)) ∧
        Tendsto ρs atTop (𝓝 (⟨(μ : Measure X).restrict A, inferInstance⟩ : FiniteMeasure X)) := by
  let dom (n : ℕ) : (μs n : Measure X).withDensity (w n) ≤ (μs n : Measure X) := by
    calc
      _ ≤ (μs n : Measure X).withDensity 1 := withDensity_mono (Eventually.of_forall (hw n))
      _ = _ := withDensity_one
  let ρs (n : ℕ) : FiniteMeasure X :=
    ⟨(μs n : Measure X).withDensity (w n), isFiniteMeasure_of_le _ (dom n)⟩
  let U := stableOpen A S w 1
  let R := stableOpen V S w 0
  have hU (k : ℕ) : IsOpen (U k) := isOpen_interior
  have hR (k : ℕ) : IsOpen (R k) := isOpen_interior
  have hUeq : ⋃ k, U k = A := iUnion_stableOpen A S w 1 hA hYes
  have hReq : ⋃ k, R k = V := iUnion_stableOpen V S w 0 hV hNo
  have hAccept (G : Set X) (hG : IsOpen G) (k : ℕ) :
      ∀ᶠ n in atTop, (μs n : Measure X) (G ∩ U k) ≤ (ρs n : Measure X) G := by
    refine eventually_atTop.mpr ⟨k, fun n hn => ?_⟩
    refine le_trans ?_ (measure_mono (Set.inter_subset_left : G ∩ U k ⊆ G))
    change (μs n : Measure X) (G ∩ U k) ≤
      ((μs n : Measure X).withDensity (w n)) (G ∩ U k)
    rw [withDensity_apply _ (hG.inter (hU k)).measurableSet]
    have hW : w n =ᵐ[(μs n : Measure X).restrict (G ∩ U k)] (fun _ => 1) := by
      change ∀ᵐ x ∂(μs n : Measure X).restrict (G ∩ U k), w n x = 1
      rw [ae_restrict_iff' (hG.inter (hU k)).measurableSet]
      filter_upwards [hS n] with x hx hE
      exact (interior_subset hE.2).2 n hn hx
    rw [lintegral_congr_ae hW, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hReject (k : ℕ) : ∀ᶠ n in atTop, (ρs n : Measure X) (R k) = 0 := by
    refine eventually_atTop.mpr ⟨k, fun n hn => ?_⟩
    change ((μs n : Measure X).withDensity (w n)) (R k) = 0
    rw [withDensity_apply _ (hR k).measurableSet]
    have hW : w n =ᵐ[(μs n : Measure X).restrict (R k)] (fun _ => 0) := by
      change ∀ᵐ x ∂(μs n : Measure X).restrict (R k), w n x = 0
      rw [ae_restrict_iff' (hR k).measurableSet]
      filter_upwards [hS n] with x hx hxR
      exact (interior_subset hxR).2 n hn hx
    rw [lintegral_congr_ae hW, lintegral_zero]
  refine ⟨ρs, fun _ => rfl, ?_⟩
  have h := tendsto_reweighted_finiteMeasure_of_open_covers hμ ρs U R
    (monotone_stableOpen A S w 1) (monotone_stableOpen V S w 0) hU hR
    (by rwa [hUeq, hReq]) (by rwa [hUeq]) dom hAccept hReject
  rwa [hUeq] at h

end

end SixVertexJams
