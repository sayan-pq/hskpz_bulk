import SixVertexJams.BrownianGibbs
import SixVertexJams.PathModulusTightness
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Compact-window estimates from tightness and strict separation
-/

namespace SixVertexJams

open Set Filter MeasureTheory Topology
open scoped ENNReal Topology

noncomputable section

theorem exists_uniform_modulusBad_bound_of_tight {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace C(X, ℝ)] {νs : ℕ → ProbabilityMeasure C(X, ℝ)}
    (h : IsTightMeasureSet (range fun n => (νs n : Measure C(X, ℝ)))) {ε : ℝ≥0∞} (hε : 0 < ε)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ n, (νs n : Measure C(X, ℝ)) (modulusBad δ ρ) ≤ ε := by
  obtain ⟨K, hK, hμ⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h ε hε
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (z : K × X) := (z.1.val : C(X, ℝ)) z.2
  have hF : Continuous F := by unfold F; fun_prop
  have hUC := CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨δ, hδ, hD⟩ := Metric.uniformContinuous_iff.mp hUC ρ hρ
  refine ⟨δ, hδ, fun n => ?_⟩
  apply (measure_mono (t := Kᶜ) ?_).trans (hμ _ (mem_range_self n))
  intro f hf hKf
  obtain ⟨x, y, hxy, hBad⟩ := hf
  let p : K := ⟨f, hKf⟩
  have h := hD (a := (p, x)) (b := (p, y)) (by simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hxy)
  exact (not_lt_of_ge h.le) hBad

namespace LineEnsemble

open Brownian

def blockSmallGap {m : ℕ} (J : Set UnitTime) (a : ℝ) : Set (Block m) :=
  {Z | ∃ i : Fin m, ∃ t ∈ J, Z i.castSucc t - Z i.succ t ≤ a}

private theorem continuous_gap_eval {m : ℕ} (i : Fin m) :
    Continuous (fun z : Block m × UnitTime => z.1 i.castSucc z.2 - z.1 i.succ z.2) := by
  fun_prop

theorem isClosed_blockSmallGap {m : ℕ} {J : Set UnitTime} (hJ : IsClosed J) (a : ℝ) :
    IsClosed (blockSmallGap (m := m) J a) := by
  let A (i : Fin m) : Set (Block m × UnitTime) :=
    {z | z.2 ∈ J ∧ z.1 i.castSucc z.2 - z.1 i.succ z.2 ≤ a}
  have hA (i : Fin m) : IsClosed (A i) :=
    (hJ.preimage continuous_snd).inter (isClosed_le (continuous_gap_eval i) continuous_const)
  have h : blockSmallGap (m := m) J a = ⋃ i : Fin m, Prod.fst '' A i := by
    ext Z
    constructor
    · rintro ⟨i, t, ht, hz⟩
      exact mem_iUnion.mpr ⟨i, ⟨(Z, t), ⟨ht, hz⟩, rfl⟩⟩
    · intro h
      obtain ⟨i, ⟨⟨Y, t⟩, hY, rfl⟩⟩ := mem_iUnion.mp h
      exact ⟨i, t, hY.1, hY.2⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosedMap_fst_of_compactSpace _ (hA i)

private theorem iInter_blockSmallGap_eq_zero {m : ℕ} {J : Set UnitTime} (hJ : IsCompact J) :
    (⋂ j : ℕ, blockSmallGap (m := m) J (1 / (j + 1 : ℝ))) = blockSmallGap J 0 := by
  ext Z
  constructor
  · intro hZ
    obtain ⟨i, t, ht, _⟩ := mem_iInter.mp hZ 0
    let f (z : Fin m × UnitTime) := Z z.1.castSucc z.2 - Z z.1.succ z.2
    have hf : Continuous f := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hi : ∀ᶠ v in 𝓝 z, v.1 = z.1 := by
        change Prod.fst ⁻¹' {z.1} ∈ 𝓝 z
        exact continuous_fst.continuousAt (isOpen_discrete _ |>.mem_nhds (mem_singleton z.1))
      exact (((Z z.1.castSucc).continuous.sub (Z z.1.succ).continuous).comp continuous_snd).continuousAt.congr
        (hi.mono fun v hv => by simp [f, hv])
    let D := (univ : Set (Fin m)) ×ˢ J
    have hD : IsCompact D := isCompact_univ.prod hJ
    obtain ⟨y, hy, hMin⟩ := hD.exists_isMinOn ⟨(i, t), mem_univ _, ht⟩ hf.continuousOn
    have hB (j : ℕ) : f y ≤ 1 / (j + 1 : ℝ) := by
      obtain ⟨k, s, hs, hGap⟩ := mem_iInter.mp hZ j
      exact (hMin (show (k, s) ∈ D from ⟨mem_univ _, hs⟩)).trans hGap
    exact ⟨y.1, y.2, hy.2, ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hB)⟩
  · rintro ⟨i, t, ht, hi⟩
    exact mem_iInter.mpr fun j => ⟨i, t, ht, hi.trans (by positivity)⟩

/-- A weak limit with strictly positive gaps on a compact window gives
the small-gap probability estimate used in Lemma 6.3. -/
theorem eventually_blockSmallGap_le_of_weak {m : ℕ} {J : Set UnitTime} (hJ : IsCompact J)
    {μs : ℕ → ProbabilityMeasure (Block m)} {μ : ProbabilityMeasure (Block m)}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hStrict : ∀ᵐ Z ∂(μ : Measure (Block m)), ∀ (i : Fin m) (t : UnitTime), t ∈ J →
      Z i.succ t < Z i.castSucc t) :
    ∀ (ε : ℝ≥0∞), 0 < ε → ∃ a > 0, ∀ᶠ n in atTop,
      (μs n : Measure (Block m)) (blockSmallGap J a) ≤ ε := by
  let G (j : ℕ) := blockSmallGap (m := m) J (1 / (j + 1 : ℝ))
  have hClosed (j : ℕ) : IsClosed (G j) := isClosed_blockSmallGap hJ.isClosed _
  have hAnti : Antitone G := by
    intro j k hjk Z hZ
    obtain ⟨i, t, ht, h⟩ := hZ
    refine ⟨i, t, ht, h.trans ?_⟩
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_right (Nat.cast_le.mpr hjk) 1
  have hZero : (μ : Measure (Block m)) (blockSmallGap J 0) = 0 := by
    have h : ∀ᵐ Z ∂(μ : Measure (Block m)), Z ∉ blockSmallGap J 0 := by
      filter_upwards [hStrict] with Z hZ
      rintro ⟨i, t, ht, h⟩
      exact (not_le_of_gt (sub_pos.mpr (hZ i t ht))) h
    simpa only [not_not, setOf_mem_eq] using ae_iff.mp h
  have hiInf : (⨅ j, (μ : Measure (Block m)) (G j)) = 0 := by
    rw [← hAnti.measure_iInter (fun j => (hClosed j).measurableSet.nullMeasurableSet),
      iInter_blockSmallGap_eq_zero hJ, hZero]
    exact ⟨0, measure_ne_top _ _⟩
  have hT := tendsto_atTop_iInf (fun j k hjk => (measure_mono (hAnti hjk) :
    (μ : Measure (Block m)) (G k) ≤ (μ : Measure (Block m)) (G j)))
  rw [hiInf] at hT
  intro ε hε
  obtain ⟨j, hj⟩ := (hT.eventually_lt_const hε).exists
  refine ⟨1 / (j + 1 : ℝ), by positivity, ?_⟩
  have hL := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (hClosed j)
  exact (eventually_lt_of_limsup_lt (hL.trans_lt hj) (by isBoundedDefault)).mono fun _ h => h.le

end LineEnsemble

end

end SixVertexJams
