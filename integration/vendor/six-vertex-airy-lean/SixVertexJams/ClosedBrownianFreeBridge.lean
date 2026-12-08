import SixVertexJams.ArcticEnsembleTightness
import SixVertexJams.ClosedBrownianBridge

namespace SixVertexJams.LineEnsemble

open Set Filter Brownian MeasureTheory Dyson WindowLowerTail
open scoped Topology

noncomputable section

/-- The closed Weyl chamber with the descending rank convention. -/
def descendingChamber (m : ℕ) : Set (Fin (m + 1) → ℝ) := {x | Antitone x}

private def ascendingEndpoint {m : ℕ} (x : descendingChamber m) : closedChamber (m + 1) :=
  ⟨x.val ∘ Fin.rev, fun _ _ h => x.property (Fin.rev_le_rev.mpr h)⟩

private theorem continuous_ascendingEndpoint (m : ℕ) : Continuous (@ascendingEndpoint m) :=
  (continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val).subtype_mk _

/-- The nonintersecting Brownian bridge law for possibly colliding endpoints. -/
def freeClosedBrownianBlockLaw {m : ℕ} (x y : descendingChamber m) : ProbabilityMeasure (Block m) :=
  (closedNonintersectingUnitBridgeLaw (ascendingEndpoint x) (ascendingEndpoint y)).map
    (continuous_reverseBlock m).measurable.aemeasurable

/-- The Brownian part of Lemma 6.2, including weak continuity on the closed chamber. -/
theorem continuous_freeClosedBrownianBlockLaw (m : ℕ) :
    Continuous (fun z : descendingChamber m × descendingChamber m => freeClosedBrownianBlockLaw z.1 z.2) := by
  have hMap := ProbabilityMeasure.continuous_map (continuous_reverseBlock m)
  exact hMap.comp (continuous_closedNonintersectingUnitBridgeLaw.comp (((continuous_ascendingEndpoint m).comp continuous_fst).prodMk
    ((continuous_ascendingEndpoint m).comp continuous_snd)))

theorem freeClosedBrownianBlockLaw_eq_strict {m : ℕ} (x y : Fin (m + 1) → ℝ)
    (hx : StrictAnti x) (hy : StrictAnti y) :
    freeClosedBrownianBlockLaw ⟨x, hx.antitone⟩ ⟨y, hy.antitone⟩ = freeBrownianBlockLaw x y hx hy := by
  let x' : strictChamber (m + 1) := ⟨x ∘ Fin.rev, fun _ _ h => hx (Fin.rev_lt_rev.mpr h)⟩
  let y' : strictChamber (m + 1) := ⟨y ∘ Fin.rev, fun _ _ h => hy (Fin.rev_lt_rev.mpr h)⟩
  have he' : closedNonintersectingUnitBridgeLaw (ascendingEndpoint ⟨x, hx.antitone⟩)
      (ascendingEndpoint ⟨y, hy.antitone⟩) = nonintersectingUnitBridgeLaw x' y' :=
    closedNonintersectingUnitBridgeLaw_eq_of_strict x' y'
  apply Subtype.ext
  change (closedNonintersectingUnitBridgeLaw (ascendingEndpoint ⟨x, hx.antitone⟩)
      (ascendingEndpoint ⟨y, hy.antitone⟩) : Measure (Block m)).map reverseBlock =
    (freeBrownianBlockLaw x y hx hy : Measure (Block m))
  rw [he']
  exact (freeBrownianBlockLaw_eq_reverse hx hy).symm

theorem tendsto_freeBrownianBlockLaw_of_ordered_endpoints {m : ℕ}
    {x y : descendingChamber m} (xs ys : ℕ → Fin (m + 1) → ℝ)
    (hx : ∀ i, StrictAnti (xs i)) (hy : ∀ i, StrictAnti (ys i))
    (hxT : Tendsto xs atTop (𝓝 x.val)) (hyT : Tendsto ys atTop (𝓝 y.val)) :
    Tendsto (fun i => freeBrownianBlockLaw (xs i) (ys i) (hx i) (hy i))
      atTop (𝓝 (freeClosedBrownianBlockLaw x y)) := by
  let x' (i : ℕ) : descendingChamber m := ⟨xs i, (hx i).antitone⟩
  let y' (i : ℕ) : descendingChamber m := ⟨ys i, (hy i).antitone⟩
  have hx' : Tendsto x' atTop (𝓝 x) := tendsto_subtype_rng.mpr hxT
  have hy' : Tendsto y' atTop (𝓝 y) := tendsto_subtype_rng.mpr hyT
  exact ((continuous_freeClosedBrownianBlockLaw m).tendsto (x, y) |>.comp (hx'.prodMk_nhds hy')).congr
    fun i => freeClosedBrownianBlockLaw_eq_strict (xs i) (ys i) (hx i) (hy i)

theorem ae_freeClosedBrownianBlockLaw_interiorOrder {m : ℕ} (x y : descendingChamber m) :
    ∀ᵐ L ∂(freeClosedBrownianBlockLaw x y : Measure (Block m)), InteriorBridgeOrder L := by
  exact ae_reverse_InteriorBridgeOrder _ (closedNonintersectingUnitBridgeLaw_strictInterior_ae _ _)

theorem ae_freeClosedBrownianBlockLaw_endpoints {m : ℕ} (x y : descendingChamber m) :
    ∀ᵐ L ∂(freeClosedBrownianBlockLaw x y : Measure (Block m)), ∀ j : Fin (m + 1),
      L j unitTimeZero = x.val j ∧ L j unitTimeOne = y.val j := by
  let μ := closedNonintersectingUnitBridgeLaw (ascendingEndpoint x) (ascendingEndpoint y)
  change ∀ᵐ L ∂((μ : Measure (Block m)).map reverseBlock), ∀ j : Fin (m + 1),
    L j unitTimeZero = x.val j ∧ L j unitTimeOne = y.val j
  apply ae_all_iff.mpr
  intro j
  have hE : MeasurableSet {L : Block m | L j unitTimeZero = x.val j ∧ L j unitTimeOne = y.val j} :=
    (measurableSet_eq_fun (continuous_eval_const _ |>.comp (continuous_apply j)).measurable measurable_const).inter
      (measurableSet_eq_fun (continuous_eval_const _ |>.comp (continuous_apply j)).measurable measurable_const)
  apply (ae_map_iff (continuous_reverseBlock m).measurable.aemeasurable hE).mpr
  filter_upwards [closedNonintersectingUnitBridgeLaw_endpoints_ae (ascendingEndpoint x) (ascendingEndpoint y)] with L hL
  simpa only [observeBridgeFamily, ascendingEndpoint, Function.comp_apply, Fin.rev_rev, reverseBlock] using
    And.intro (congrFun hL.1 j.rev) (congrFun hL.2 j.rev)

end

end SixVertexJams.LineEnsemble
