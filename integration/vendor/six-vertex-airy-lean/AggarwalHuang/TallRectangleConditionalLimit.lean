import AggarwalHuang.TallRectangleHydrodynamicReduction

/-!
# Selecting the comparison process after conditioning

The deterministic endpoints of the free bridges can be functions of
the exterior. A finite measurable partition selects a pair of reference
boundaries and gives a joint good event with the required fiber bound.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

private theorem exists_measurable_reference_event
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Finite ι]
    {D : Set X} (A : ι → Set X) (B : ι → Set Y)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hCover : ∀ x ∈ D, ∃ i, x ∈ A i) :
    ∃ T : Set (X × Y), MeasurableSet T ∧
      ∀ x ∈ D, ∃ i, x ∈ A i ∧ Prod.mk x ⁻¹' T = B i := by
  classical
  letI := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let C (j : ℕ) := if h : j < Fintype.card ι then A (e.symm ⟨j,h⟩) else ∅
  let S (j : ℕ) := if h : j < Fintype.card ι then B (e.symm ⟨j,h⟩) else ∅
  have hC (j : ℕ) : MeasurableSet (C j) := by unfold C; split <;> simp [hA]
  have hS (j : ℕ) : MeasurableSet (S j) := by unfold S; split <;> simp [hB]
  let T := ⋃ j : ℕ, disjointed C j ×ˢ S j
  refine ⟨T,MeasurableSet.iUnion fun j => (MeasurableSet.disjointed hC j).prod (hS j),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hCover x hx
  have hX : x ∈ ⋃ j, disjointed C j := by
    rw [iUnion_disjointed]
    apply mem_iUnion.mpr
    exact ⟨(e i).val,by simpa [C,(e i).isLt] using hi⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hX
  have hjC : x ∈ C j := disjointed_subset C j hj
  have hjN : j < Fintype.card ι := by
    by_contra! h
    simp [C,not_lt.mpr h] at hjC
  let j' := e.symm ⟨j,hjN⟩
  refine ⟨j',by simpa only [C,dif_pos hjN] using hjC,?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨j₂,h₂⟩ := mem_iUnion.mp hp
    have he : j = j₂ := by
      by_contra h
      exact (Set.disjoint_left.mp (disjoint_disjointed C h)) hj h₂.1
    subst j₂
    simpa only [S,dif_pos hjN] using h₂.2
  · intro hp
    exact mem_iUnion.mpr ⟨j,hj,by simpa only [S,dif_pos hjN] using hp⟩

/-- For an arbitrary measurable exterior with admissible endpoint arrays,
one joint measurable good event has the uniform conditional bound of
Proposition 16.3. In Section 16.3 the exterior is the Brownian Gibbs
sigma algebra of the tall rectangle. -/
theorem eventually_tallRectangle_conditionalLimit
    (hLimit : HasTallFixedBridgeLimits) {L B θ : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hθ : 0 < θ)
    {X : Type*} [MeasurableSpace X] {D : Set X} :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n → (n:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      ∀ a b : X → Fin n → ℝ, Measurable a → Measurable b →
      (∀ x ∈ D, StrictAnti (a x) ∧ StrictAnti (b x) ∧
        TallRectangleEndpointData k B (a x) ∧ TallRectangleEndpointData k B (b x)) →
      ∃ T : Set (X × BridgeFamily n), MeasurableSet T ∧ ∀ x ∈ D,
        ∃ (G H : ℝ → ℝ) (ν : UnitTime → Measure ℝ),
          TallRectangleEndpointProfile L (10*B^3) G ∧
          TallRectangleEndpointProfile L (10*B^3) H ∧
          IsTallFixedBridgeLimit L G H ν ∧
          (freeOrderedBridgeMeasure (fun i => a x i/tallBridgeUnitScale k)
            (fun i => b x i/tallBridgeUnitScale k)).real (Prod.mk x ⁻¹' T)ᶜ ≤ θ ∧
          ∀ p, (x,p) ∈ T → p ∈ freeBridgeOrdered n ∧ ∀ t,
            TallTailApprox θ (tallEmpiricalTail k (fun i => p i t/tallBridgeHeightScale k))
              (fun z => (ν t).real (Ici z)) := by
  obtain ⟨R,ν,hR,hProf,hLimitR,hEvent⟩ := eventually_tallRectangle_uniformFiniteLimit hLimit hL hB hθ
  letI : Finite R := hR.to_subtype
  filter_upwards [hEvent] with k hk n hkn hRatio a b ha hb hData
  obtain ⟨hSelect,hGood⟩ := hk.2 n hkn hRatio
  let A (r : R × R) := {x | TallEndpointMatches k θ r.1 (a x) ∧ TallEndpointMatches k θ r.2 (b x)}
  let F (r : R × R) := tallBridgeTailEvent n k (tallBridgeHeightScale k) θ (ν r.1 r.2)
  have hA (r : R × R) : MeasurableSet (A r) :=
    (ha (isClosed_tallEndpointMatches hk.1 θ r.1).measurableSet).inter
      (hb (isClosed_tallEndpointMatches hk.1 θ r.2).measurableSet)
  have hF (r : R × R) : MeasurableSet (F r) := by
    apply measurableSet_tallBridgeTailEvent
    intro t
    rw [(hLimitR r.1 r.2).total t]
    exact ENNReal.ofReal_ne_top
  have hCover (x : X) (hx : x ∈ D) : ∃ r : R × R, x ∈ A r := by
    obtain ⟨hX,hY,hDX,hDY⟩ := hData x hx
    obtain ⟨G,hG⟩ := hSelect (a x) hX.antitone hDX
    obtain ⟨H,hH⟩ := hSelect (b x) hY.antitone hDY
    exact ⟨(G,H),hG,hH⟩
  obtain ⟨T,hT,hTF⟩ := exists_measurable_reference_event A F hA hF hCover
  refine ⟨T,hT,fun x hx => ?_⟩
  obtain ⟨⟨G,H⟩,hMatch,hFiber⟩ := hTF x hx
  obtain ⟨hStrictA,hStrictB,_,_⟩ := hData x hx
  have hProb := hGood (a x) (b x) G H hStrictA hStrictB hMatch.1 hMatch.2
  refine ⟨G,H,ν G H,hProf G,hProf H,hLimitR G H,?_,?_⟩
  · rw [hFiber]
    exact hProb
  · intro p hp
    have hp' : p ∈ Prod.mk x ⁻¹' T := hp
    rw [hFiber] at hp'
    exact hp'

end

end AggarwalHuang
