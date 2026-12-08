import SixVertexJams.BrownianBridgeEndpointTightness
import SixVertexJams.SeparatedBridgeContinuity
import SixVertexJams.DysonBridgeMarginal
import SixVertexJams.FreeFermionRows

/-!
# Ordered comparison and endpoint estimates in Weyl chamber coordinates
-/

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory Brownian LineEnsemble
open scoped Topology ENNReal

noncomputable section

theorem antitone_endpoint_reverse {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : Monotone x) :
    Antitone (x ∘ Fin.rev) :=
  fun _ _ h => hx (Fin.rev_le_rev.mpr h)

theorem strictAnti_endpoint_reverse {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictMono x) :
    StrictAnti (x ∘ Fin.rev) :=
  fun _ _ h => hx (Fin.rev_lt_rev.mpr h)

theorem nonintersectingUnitBridgeLaw_eq_free_reversed {m : ℕ}
    (x y : strictChamber (m + 1)) :
    (freeBrownianBlockLaw (x.val ∘ Fin.rev) (y.val ∘ Fin.rev)
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse y.prop)).map
        reverseBlock =
      nonintersectingUnitBridgeLaw x y := by
  apply Subtype.ext
  change (freeBrownianBlockLaw (x.val ∘ Fin.rev) (y.val ∘ Fin.rev)
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse y.prop) : Measure (Block m)).map
        reverseBlock = nonintersectingUnitBridgeMeasure x.val y.val
  rw [freeBrownianBlockLaw_eq_reverse]
  have h₁ : (x.val ∘ Fin.rev) ∘ Fin.rev = x.val := by
    funext i
    simp
  have h₂ : (y.val ∘ Fin.rev) ∘ Fin.rev = y.val := by
    funext i
    simp
  rw [h₁, h₂, Measure.map_map (continuous_reverseBlock m).measurable
    (continuous_reverseBlock m).measurable]
  have h : @reverseBlock m ∘ reverseBlock = id := funext reverseBlock_reverseBlock
  rw [h, Measure.map_id]

theorem nonintersectingUnitBridgeLaw_exists_orderedCoupling {m : ℕ}
    (x y x' y' : strictChamber (m + 1)) (hs : x.val ≤ x'.val) (hf : y.val ≤ y'.val) :
    ∃ ρ : ProbabilityMeasure (BridgeFamily (m + 1) × BridgeFamily (m + 1)),
      ρ.map Prod.fst = nonintersectingUnitBridgeLaw x y ∧
      ρ.map Prod.snd = nonintersectingUnitBridgeLaw x' y' ∧
      (∀ᵐ z ∂(ρ : Measure (BridgeFamily (m + 1) × BridgeFamily (m + 1))), ∀ i t, z.1 i t ≤ z.2 i t) := by
  obtain ⟨ρ, hρ₁, hρ₂, hO⟩ :=
    freeBrownianBlockLaw_exists_orderedCoupling FreeFermion.weights FreeFermion.weights_admissible
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse y.prop)
      (strictAnti_endpoint_reverse x'.prop) (strictAnti_endpoint_reverse y'.prop)
      (fun i => hs i.rev) (fun i => hf i.rev)
  let p : Block m × Block m → Block m × Block m := fun z => (reverseBlock z.1, reverseBlock z.2)
  have hP : Continuous p :=
    ((continuous_reverseBlock m).comp continuous_fst).prodMk ((continuous_reverseBlock m).comp continuous_snd)
  let κ := ρ.map p
  have h₁ : κ.map Prod.fst =
      (ρ.map Prod.fst).map
        reverseBlock := by
    apply Subtype.ext
    change (((ρ : Measure (Block m × Block m)).map p).map Prod.fst) =
      (((ρ : Measure (Block m × Block m)).map Prod.fst).map reverseBlock)
    rw [Measure.map_map measurable_fst hP.measurable,
      Measure.map_map (continuous_reverseBlock m).measurable measurable_fst]
    rfl
  have h₂ : κ.map Prod.snd =
      (ρ.map Prod.snd).map
        reverseBlock := by
    apply Subtype.ext
    change (((ρ : Measure (Block m × Block m)).map p).map Prod.snd) =
      (((ρ : Measure (Block m × Block m)).map Prod.snd).map reverseBlock)
    rw [Measure.map_map measurable_snd hP.measurable,
      Measure.map_map (continuous_reverseBlock m).measurable measurable_snd]
    rfl
  refine ⟨κ, ?_, ?_, ?_⟩
  · rw [h₁, hρ₁, nonintersectingUnitBridgeLaw_eq_free_reversed]
  · rw [h₂, hρ₂, nonintersectingUnitBridgeLaw_eq_free_reversed]
  · have hm : MeasurableSet {z : Block m × Block m | ∀ i t, z.1 i t ≤ z.2 i t} := by
      apply IsClosed.measurableSet
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
    exact (ae_map_iff hP.measurable.aemeasurable hm).mpr (hO.mono fun z hz i t => hz i.rev t)

private theorem endpointOscillationBad_preimage_reverse {m : ℕ}
    (e : UnitTime) (x : Fin (m + 1) → ℝ) (δ ε : ℝ) :
    reverseBlock ⁻¹' endpointOscillationBad e x δ ε =
      endpointOscillationBad e (x ∘ Fin.rev) δ ε := by
  ext Z
  constructor
  · rintro ⟨j, t, ht, hZ⟩
    refine ⟨j.rev, t, ht, ?_⟩
    simpa only [Function.comp_apply, Fin.rev_rev, reverseBlock] using hZ
  · rintro ⟨j, t, ht, hZ⟩
    refine ⟨j.rev, t, ht, ?_⟩
    simpa only [Function.comp_apply, Fin.rev_rev, reverseBlock] using hZ

/-- Uniform control next to the left or right endpoint for strict
Brownian bridges whose endpoint vectors approach the closed Weyl chamber. -/
theorem exists_uniform_ascending_endpointOscillation_bound {m : ℕ}
    (xs ys : ℕ → strictChamber (m + 1)) (x y : closedChamber (m + 1))
    (hxT : Tendsto (fun i => (xs i).val) atTop (𝓝 x.val))
    (hyT : Tendsto (fun i => (ys i).val) atTop (𝓝 y.val))
    (e : UnitTime) (he : e = unitTimeZero ∨ e = unitTimeOne)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    let w := if e = unitTimeZero then x.val else y.val
    ∃ δ > 0, ∀ᶠ i in atTop, (nonintersectingUnitBridgeLaw (xs i) (ys i) : Measure (Block m))
      (endpointOscillationBad e w δ ε) ≤ η := by
  let rev (z : Fin (m + 1) → ℝ) := z ∘ Fin.rev
  have hRev : Continuous rev := continuous_pi fun j => continuous_apply j.rev
  obtain ⟨δ, hδ, h⟩ := exists_uniform_endpointOscillation_bound FreeFermion.weights
    FreeFermion.weights_admissible (antitone_endpoint_reverse x.prop)
    (antitone_endpoint_reverse y.prop) (fun i => rev (xs i).val) (fun i => rev (ys i).val)
    (fun i => strictAnti_endpoint_reverse (xs i).prop) (fun i => strictAnti_endpoint_reverse (ys i).prop)
    ((hRev.tendsto x.val).comp hxT) ((hRev.tendsto y.val).comp hyT) e he hε hη
  let w := if e = unitTimeZero then x.val else y.val
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with i hi
  rw [← nonintersectingUnitBridgeLaw_eq_free_reversed,
    ProbabilityMeasure.map_apply' _ (continuous_reverseBlock m).measurable.aemeasurable
      (isOpen_endpointOscillationBad e w δ ε).measurableSet, endpointOscillationBad_preimage_reverse]
  have hw : w ∘ Fin.rev = (if e = unitTimeZero then x.val ∘ Fin.rev else y.val ∘ Fin.rev) := by
    by_cases h : e = unitTimeZero <;> simp [w, h]
  rw [hw]
  exact hi

end

end SixVertexJams.Dyson
