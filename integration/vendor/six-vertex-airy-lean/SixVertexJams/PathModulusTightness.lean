import SixVertexJams.EnsembleTightness
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From compact height and modulus estimates to tightness
-/

namespace SixVertexJams

open MeasureTheory Filter Set Topology
open scoped ENNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X]

def modulusBad (δ ρ : ℝ) : Set C(X, ℝ) :=
  {f | ∃ x y : X, dist x y < δ ∧ ρ < dist (f x) (f y)}

theorem isCompact_pathConstraints {R : ℝ} (hR : 0 ≤ R) (δ ρ : ℕ → ℝ)
    (hδ : ∀ j, 0 < δ j) (hρ : Tendsto ρ atTop (𝓝 0)) :
    IsCompact {f : C(X, ℝ) | ‖f‖ ≤ R ∧ ∀ j, f ∉ modulusBad (δ j) (ρ j)} := by
  let H : Set C(X, ℝ) := {f | ‖f‖ ≤ R ∧ ∀ j, f ∉ modulusBad (δ j) (ρ j)}
  let B : Set (X → ℝ) := {f | ∀ x, f x ∈ Icc (-R) R}
  let D : Set (X → ℝ) :=
    {f | ∀ j x y, dist x y < δ j → dist (f x) (f y) ≤ ρ j}
  have hB : IsCompact B := isCompact_pi_infinite fun _ => isCompact_Icc
  have hd : D = ⋂ j : ℕ, ⋂ x : X, ⋂ y : X, ⋂ (_ : dist x y < δ j), {f : X → ℝ | dist (f x) (f y) ≤ ρ j} := by
    ext f
    simp [D]
  have hD : IsClosed D := by
    rw [hd]
    exact isClosed_iInter fun j => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
  have hMod (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, ρ j < ε := (hρ.eventually_lt_const hε).exists
  have hImage : ContinuousMap.toFun '' H = B ∩ D := by
    ext f
    constructor
    · rintro ⟨g, ⟨hg₀, hg⟩, rfl⟩
      exact ⟨fun x => abs_le.mp (by simpa only [Real.norm_eq_abs, ContinuousMap.toFun_eq_coe] using (g.norm_le hR).mp hg₀ x),
        fun j x y hxy => le_of_not_gt (fun h => hg j ⟨x, y, hxy, h⟩)⟩
    · rintro ⟨hfB, hfD⟩
      have hC : UniformContinuous f := by
        refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
        obtain ⟨j, hj⟩ := hMod ε hε
        exact ⟨δ j, hδ j, fun x y hxy => (hfD j x y hxy).trans_lt hj⟩
      refine ⟨⟨f, hC.continuous⟩, ⟨?_, ?_⟩, rfl⟩
      · exact (ContinuousMap.norm_le _ hR).mpr fun x => by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr (hfB x)
      · rintro j ⟨x, y, hxy, hBad⟩
        exact (not_lt_of_ge (hfD j x y hxy)) hBad
  apply ArzelaAscoli.isCompact_of_equicontinuous H
  · rw [hImage]
    exact hB.inter_right hD
  · apply UniformEquicontinuous.equicontinuous
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
    obtain ⟨j, hj⟩ := hMod ε hε
    refine ⟨δ j, hδ j, ?_⟩
    intro x y hxy f
    have hDiff : dist (f.val x) (f.val y) ≤ ρ j := by
      apply le_of_not_gt
      exact fun hg => f.prop.2 j ⟨x, y, hxy, hg⟩
    exact hDiff.trans_lt hj

variable [MeasurableSpace C(X, ℝ)]

/-- Eventual bounds on the sup norm and oscillation suffice for uniform
tightness of the compact-window laws for a sequence with finite supports. -/
theorem isTightMeasureSet_of_eventual_modulus {μs : ℕ → ProbabilityMeasure C(X, ℝ)}
    (S : ℕ → Finset C(X, ℝ))
    (hSupport : ∀ n, ∀ᵐ f ∂(μs n : Measure C(X, ℝ)), f ∈ S n)
    (hHeight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop,
      (μs n : Measure C(X, ℝ)) {f | R < ‖f‖} ≤ ε)
    (hModulus : ∀ (ε : ℝ≥0∞) (ρ : ℝ), 0 < ε → 0 < ρ → ∃ δ > 0,
      ∀ᶠ n in atTop, (μs n : Measure C(X, ℝ)) (modulusBad δ ρ) ≤ ε) :
    IsTightMeasureSet (range fun n => (μs n : Measure C(X, ℝ))) := by
  classical
  let P (N : ℕ) := (Finset.range N).biUnion S
  have hEarly {n N : ℕ} (hn : n < N) {f : C(X, ℝ)} (hf : f ∈ S n) : f ∈ P N :=
    Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, hf⟩
  have hH (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ R : ℝ, 0 ≤ R ∧ ∀ n, (μs n : Measure C(X, ℝ)) {f | R < ‖f‖} ≤ ε := by
    obtain ⟨R, hR, hEv⟩ := hHeight ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
    obtain ⟨B, hB⟩ := ((P N).finite_toSet.image fun f => ‖f‖).bddAbove
    refine ⟨max R B, hR.trans (le_max_left _ _), fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (measure_mono (fun _ h => (le_max_left R B).trans_lt h)).trans (hN n hn)
    · have hZ : (μs n : Measure C(X, ℝ)) {f | max R B < ‖f‖} ≤
          (μs n : Measure C(X, ℝ)) ∅ := by
        apply measure_mono_ae
        filter_upwards [hSupport n] with f hf hb
        exact False.elim ((not_lt_of_ge ((hB (mem_image_of_mem _ (hEarly (lt_of_not_ge hn) hf))).trans
          (le_max_right _ _))) hb)
      exact hZ.trans (by simp)
  have hM (ε : ℝ≥0∞) (ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
      ∃ δ > 0, ∀ n, (μs n : Measure C(X, ℝ)) (modulusBad δ ρ) ≤ ε := by
    obtain ⟨δ, hδ, hEv⟩ := hModulus ε ρ hε hρ
    obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
    have hEq : UniformEquicontinuous (fun f : P N => (f.val : X → ℝ)) :=
      uniformEquicontinuous_finite.mpr fun f => CompactSpace.uniformContinuous_of_continuous f.val.continuous
    obtain ⟨d, hd, hD⟩ := Metric.uniformEquicontinuous_iff.mp hEq ρ hρ
    refine ⟨min δ d, lt_min hδ hd, fun n => ?_⟩
    by_cases hn : N ≤ n
    · apply le_trans _ (hN n hn)
      apply measure_mono
      rintro f ⟨x, y, hxy, hf⟩
      exact ⟨x, y, hxy.trans_le (min_le_left _ _), hf⟩
    · have hZ : (μs n : Measure C(X, ℝ)) (modulusBad (min δ d) ρ) ≤
          (μs n : Measure C(X, ℝ)) ∅ := by
        apply measure_mono_ae
        filter_upwards [hSupport n] with f hf hb
        obtain ⟨x, y, hxy, hBad⟩ := hb
        have h := hD x y (hxy.trans_le (min_le_right _ _)) ⟨f, hEarly (lt_of_not_ge hn) hf⟩
        exact False.elim ((not_lt_of_ge h.le) hBad)
      exact hZ.trans (by simp)
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨e, he, heSum⟩ := exists_positive_tsum_le hε
  obtain ⟨R, hR, hUniform⟩ := hH (e 0) (he 0)
  let ρ (j : ℕ) := 1 / (j + 1 : ℝ)
  have hρ (j : ℕ) : 0 < ρ j := by dsimp [ρ]; positivity
  choose δ hδ hδμ using fun j : ℕ => hM (e (j + 1)) (ρ j) (he (j + 1)) (hρ j)
  let K : Set C(X, ℝ) := {f | ‖f‖ ≤ R ∧ ∀ j, f ∉ modulusBad (δ j) (ρ j)}
  have hK : IsCompact K := isCompact_pathConstraints hR δ ρ hδ tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hKc : Kᶜ = {f | R < ‖f‖} ∪ ⋃ j : ℕ, modulusBad (δ j) (ρ j) := by
    ext f
    by_cases h : ‖f‖ ≤ R
    · simp [K, h, not_lt_of_ge h]
    · simp [K, h, lt_of_not_ge h]
  rw [hKc]
  calc
    _ ≤ (μs n : Measure C(X, ℝ)) {f | R < ‖f‖} +
        (μs n : Measure C(X, ℝ)) (⋃ j, modulusBad (δ j) (ρ j)) := measure_union_le _ _
    _ ≤ e 0 + ∑' j : ℕ, e (j + 1) := by
      apply add_le_add (hUniform n)
      exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => hδμ j n)
    _ ≤ ε := by rw [← tsum_eq_zero_add' ENNReal.summable]; exact heSum

end

end SixVertexJams
