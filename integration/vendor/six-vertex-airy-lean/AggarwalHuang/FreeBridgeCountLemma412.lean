import AggarwalHuang.BridgeCountLemma412
import AggarwalHuang.NoWallBridgeMarginal
import AggarwalHuang.FreeBridgeEnvelope

/-!
# Lemma 4.12 for free ordered Brownian bridges

The one-time count estimate for the native bridge marginal transfers to
the path measure, including the deterministic counts at its endpoint times.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble

noncomputable section

private theorem exists_count_concentration_of_ae_constant
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ) (k : ℕ)
    (hN : ∀ᵐ ω ∂μ,N ω=k) :
    ∃ Y : ℝ,0 ≤ Y ∧ ∀ B : ℝ,1 ≤ B → ∀ r : ℝ,1 ≤ r →
      μ.real {ω | r*Real.sqrt B ≤ |(N ω:ℝ)-Y|} ≤
        4*Real.exp (-r^2/4)+2*μ.real {ω | B < (N ω:ℝ)} := by
  refine ⟨k,Nat.cast_nonneg k,?_⟩
  intro B hB r hr
  have hPos : 0 < r*Real.sqrt B :=
    mul_pos (zero_lt_one.trans_le hr) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hB))
  have hNull : μ {ω | r*Real.sqrt B ≤ |(N ω:ℝ)-(k:ℝ)|}=0 := by
    calc
      _ = μ ∅ := measure_congr (hN.mono fun ω hω => by
        apply propext
        change (r*Real.sqrt B ≤ |(N ω:ℝ)-(k:ℝ)|) ↔ False
        simp [hω,not_le.mpr hPos])
      _ = 0 := measure_empty
  rw [measureReal_def,hNull,ENNReal.toReal_zero]
  positivity

/-- At an interior time, the path count has exactly the native free bridge
count law, independent of the reversal used to label its ordered coordinates. -/
theorem exists_freeOrderedBridge_count_median_concentration_interior
    {m : ℕ} {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (τ : UnitTime) (hτ : 0 < (τ:ℝ)) (hτ' : (τ:ℝ) < 1) (s : ℝ) :
    let μ := freeOrderedBridgeMeasure x y
    ∃ Y : ℝ,0 ≤ Y ∧ ∀ B : ℝ,1 ≤ B → ∀ r : ℝ,1 ≤ r →
      μ.real {p | r*Real.sqrt B ≤ |(gueCountAbove s (fun i => p i τ):ℝ)-Y|} ≤
        4*Real.exp (-r^2/4)+2*μ.real {p | B < (gueCountAbove s (fun i => p i τ):ℝ)} := by
  intro μ
  have hx' : StrictMono (x ∘ Fin.rev) := fun _ _ h => hx (Fin.rev_lt_rev.mpr h)
  have hy' : StrictMono (y ∘ Fin.rev) := fun _ _ h => hy (Fin.rev_lt_rev.mpr h)
  let ν := dysonBridgeMarginalMeasure (τ:ℝ) (1-(τ:ℝ))
    (blockReversedEndpoint x hx) (blockReversedEndpoint y hy)
  have hMap : μ.map (bridgeIncreasingSnapshot τ)=ν := by
    dsimp only [μ,ν]
    rw [freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx hy]
    exact freeBrownianBlockLaw_map_increasingSnapshot hx hy hτ hτ'
  have hObs := (continuous_bridgeIncreasingSnapshot (m := m) τ).measurable
  have hCount (p : Block m) :
      gueCountAbove s (bridgeIncreasingSnapshot τ p)=gueCountAbove s (fun i => p i τ) :=
    gueCountAbove_reindex Fin.revPerm s (fun i => p i τ)
  have hRealCount : Measurable (fun z : Fin (m+1) → ℝ => (gueCountAbove s z:ℝ)) :=
    (show Measurable (fun k : ℕ => (k:ℝ)) from Measurable.of_discrete).comp
      (measurable_gueCountAbove s)
  obtain ⟨Y,hY,hTail⟩ := exists_dysonBridge_count_median_concentration
    hτ (sub_pos.mpr hτ') hx' hy' s
  refine ⟨Y,hY,?_⟩
  intro B hB r hr
  have hE : MeasurableSet {z : Fin (m+1) → ℝ |
      r*Real.sqrt B ≤ |(gueCountAbove s z:ℝ)-Y|} :=
    measurableSet_le measurable_const (hRealCount.sub_const Y).abs
  have hBad : MeasurableSet {z : Fin (m+1) → ℝ | B < (gueCountAbove s z:ℝ)} :=
    measurableSet_lt measurable_const hRealCount
  have h := hTail B hB r hr
  change ν.real _ ≤ 4*Real.exp (-r^2/4)+2*ν.real _ at h
  rw [← hMap,measureReal_def,measureReal_def,Measure.map_apply hObs hE,
    Measure.map_apply hObs hBad] at h
  simpa only [preimage_setOf_eq,hCount,← measureReal_def] using h

/-- The free case of Lemma 4.12 for every rank count, threshold and time in
the closed bridge interval, with arbitrary strictly decreasing endpoints. -/
theorem exists_freeOrderedBridge_count_median_concentration
    {n : ℕ} {x y : Fin n → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (τ : UnitTime) (s : ℝ) :
    let μ := freeOrderedBridgeMeasure x y
    ∃ Y : ℝ,0 ≤ Y ∧ ∀ B : ℝ,1 ≤ B → ∀ r : ℝ,1 ≤ r →
      μ.real {p | r*Real.sqrt B ≤ |(gueCountAbove s (fun i => p i τ):ℝ)-Y|} ≤
        4*Real.exp (-r^2/4)+2*μ.real {p | B < (gueCountAbove s (fun i => p i τ):ℝ)} := by
  intro μ
  have hEndpoints : ∀ᵐ p ∂μ,
      (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y := by
    dsimp only [μ]
    unfold freeOrderedBridgeMeasure
    exact Measure.ae_smul_measure
      (ae_restrict_of_ae (independentUnitBridges_endpoints_ae x y)) _
  by_cases hτ0 : (τ:ℝ)=0
  · have hτEq : τ=unitTimeZero := Subtype.ext hτ0
    subst τ
    exact exists_count_concentration_of_ae_constant μ
      (fun p => gueCountAbove s (fun i => p i unitTimeZero)) (gueCountAbove s x)
      (hEndpoints.mono fun p hp => congrArg (gueCountAbove s) hp.1)
  by_cases hτ1 : (τ:ℝ)=1
  · have hτEq : τ=unitTimeOne := Subtype.ext hτ1
    subst τ
    exact exists_count_concentration_of_ae_constant μ
      (fun p => gueCountAbove s (fun i => p i unitTimeOne)) (gueCountAbove s y)
      (hEndpoints.mono fun p hp => congrArg (gueCountAbove s) hp.2)
  cases n with
  | zero =>
      exact exists_count_concentration_of_ae_constant μ
        (fun p => gueCountAbove s (fun i => p i τ)) 0
        (ae_of_all _ fun p => by simp [gueCountAbove])
  | succ m =>
      exact exists_freeOrderedBridge_count_median_concentration_interior hx hy τ
        (lt_of_le_of_ne τ.property.1 (Ne.symm hτ0))
        (lt_of_le_of_ne τ.property.2 hτ1) s

end
end AggarwalHuang
