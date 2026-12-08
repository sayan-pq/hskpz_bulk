import AggarwalHuang.RecenteringBlockWallComparison
import AggarwalHuang.BridgeSectionBottomTail
import AggarwalHuang.TallRectangleUniformComparison

/-!
# Whole-path profile comparison with infinite walls

The cylinder expectation comparison passes to continuous path profiles
under normalized bridge restrictions. Either wall may be infinite.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The normalized cylinder expectation order permits absent walls. -/
theorem normalized_unitBridgeAvoidance_expectation_compare {j n : ℕ}
    {a a' b b' : Fin n → ℝ} (ha : a ≤ a') (hb : b ≤ b')
    {l l' u u' : UnitTime → EReal}
    (hl : Continuous l) (hl' : Continuous l') (hu : Continuous u) (hu' : Continuous u')
    (hlo : l ≤ l') (hup : u ≤ u')
    (hE : 0 < independentUnitBridges a b (unitBridgeAvoidanceEvent l u))
    (hE' : 0 < independentUnitBridges a' b' (unitBridgeAvoidanceEvent l' u'))
    (sites : Fin j → Fin n × UnitTime) (F : (Fin j → ℝ) → ℝ)
    (hF : Continuous F) (hFm : Monotone F) (hFI : ∀ z,F z ∈ Icc 0 1) :
    (∫ p,F (bridgeSites sites p) ∂normalizedRestriction (independentUnitBridges a b)
      (unitBridgeAvoidanceEvent l u)) ≤
      ∫ p,F (bridgeSites sites p) ∂normalizedRestriction (independentUnitBridges a' b')
        (unitBridgeAvoidanceEvent l' u') := by
  have h := unitBridgeAvoidance_expectation_compare ha hb hl hl' hu hu' hlo hup sites F hF hFm hFI
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at h
  have hPos : 0 < (independentUnitBridges a b).real (unitBridgeAvoidanceEvent l u) :=
    ENNReal.toReal_pos hE.ne' (measure_ne_top _ _)
  have hPos' : 0 < (independentUnitBridges a' b').real (unitBridgeAvoidanceEvent l' u') :=
    ENNReal.toReal_pos hE'.ne' (measure_ne_top _ _)
  have hRatio := (div_le_div_iff₀ hPos hPos').mpr (h.trans_eq (mul_comm _ _))
  simpa only [normalizedRestriction,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    Measure.real,div_eq_inv_mul] using hRatio

/-- Moving the endpoints and the walls upward compares both complete
one-sided profile events at every rank. -/
theorem normalized_unitBridgeAvoidance_profile_compare {m : ℕ}
    {a a' b b' : Fin (m+1) → ℝ} (ha : a ≤ a') (hb : b ≤ b')
    {l l' u u' : UnitTime → EReal}
    (hl : Continuous l) (hl' : Continuous l') (hu : Continuous u) (hu' : Continuous u')
    (hlo : l ≤ l') (hup : u ≤ u')
    (hE : 0 < independentUnitBridges a b (unitBridgeAvoidanceEvent l u))
    (hE' : 0 < independentUnitBridges a' b' (unitBridgeAvoidanceEvent l' u'))
    (i : Fin (m+1)) (g : UnitPath) :
    let μ := normalizedRestriction (independentUnitBridges a b) (unitBridgeAvoidanceEvent l u)
    let ν := normalizedRestriction (independentUnitBridges a' b') (unitBridgeAvoidanceEvent l' u')
    μ (bridgeProfile true i g) ≤ ν (bridgeProfile true i g) ∧
      ν (bridgeProfile false i g) ≤ μ (bridgeProfile false i g) := by
  intro μ ν
  haveI : IsProbabilityMeasure μ := normalizedRestriction_isProbability _ hE
  haveI : IsProbabilityMeasure ν := normalizedRestriction_isProbability _ hE'
  exact bridgeProfile_comparison i g (fun _ sites F hF hFm hFI =>
    normalized_unitBridgeAvoidance_expectation_compare ha hb hl hl' hu hu' hlo hup hE hE'
      sites F hF hFm hFI)

theorem unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered (n : ℕ) :
    unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤)=freeBridgeOrdered n := by
  ext p
  simp [unitBridgeAvoidanceEvent]

/-- The normalized free law is the infinite-wall specialization of the
same ordered bridge restriction. -/
theorem freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance {n : ℕ}
    (a b : Fin n → ℝ) :
    freeOrderedBridgeMeasure a b=normalizedRestriction (independentUnitBridges a b)
      (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
  rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered]
  simp only [freeOrderedBridgeMeasure,normalizedRestriction,Measure.restrict_apply_univ]

/-- The upper crossing probability is monotone under upward endpoint
and wall perturbations, including infinite walls. -/
theorem normalized_unitBridgeAvoidance_upperCrossing_compare {m : ℕ}
    {a a' b b' : Fin (m+1) → ℝ} (ha : a ≤ a') (hb : b ≤ b')
    {l l' u u' : UnitTime → EReal}
    (hl : Continuous l) (hl' : Continuous l') (hu : Continuous u) (hu' : Continuous u')
    (hlo : l ≤ l') (hup : u ≤ u')
    (hE : 0 < independentUnitBridges a b (unitBridgeAvoidanceEvent l u))
    (hE' : 0 < independentUnitBridges a' b' (unitBridgeAvoidanceEvent l' u'))
    (i : Fin (m+1)) (g : UnitPath) :
    normalizedRestriction (independentUnitBridges a b) (unitBridgeAvoidanceEvent l u)
        (bridgeProfile false i g)ᶜ ≤
      normalizedRestriction (independentUnitBridges a' b') (unitBridgeAvoidanceEvent l' u')
        (bridgeProfile false i g)ᶜ := by
  have h := (normalized_unitBridgeAvoidance_profile_compare ha hb hl hl' hu hu' hlo hup hE hE' i g).2
  haveI := normalizedRestriction_isProbability _ hE
  haveI := normalizedRestriction_isProbability _ hE'
  rw [measure_compl (measurableSet_bridgeProfile false i g) (measure_ne_top _ _),
    measure_compl (measurableSet_bridgeProfile false i g) (measure_ne_top _ _),measure_univ,measure_univ]
  exact tsub_le_tsub_left h 1

/-- A free bridge with smaller endpoints has a smaller upper crossing
probability than a bridge with a continuous lower wall. -/
theorem freeOrderedBridge_upperCrossing_le_wall {m : ℕ}
    {a a' b b' : Fin (m+1) → ℝ} (ha : a ≤ a') (hb : b ≤ b')
    (hA : StrictAnti a) (hB : StrictAnti b) (f : UnitPath)
    (hE' : 0 < independentUnitBridges a' b'
      (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤)))
    (i : Fin (m+1)) (g : UnitPath) :
    freeOrderedBridgeMeasure a b (bridgeProfile false i g)ᶜ ≤
      normalizedRestriction (independentUnitBridges a' b')
        (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤))
          (bridgeProfile false i g)ᶜ := by
  have hE : 0 < independentUnitBridges a b
      (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered,freeBridgeOrdered_eq_freeBlockOrdered]
    exact independentUnitBridges_freeBlockOrdered_pos hA hB
  rw [freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance]
  exact normalized_unitBridgeAvoidance_upperCrossing_compare ha hb continuous_const
    (continuous_coe_real_ereal.comp f.continuous) continuous_const continuous_const
    (fun _ => bot_le) le_rfl hE hE' i g

end
end AggarwalHuang
