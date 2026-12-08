import AggarwalHuang.FiniteBridgeSubsetMarkov
import AggarwalHuang.UnitBridgeHeightCoupling
import AggarwalHuang.UnitBridgeAvoidancePositivity

/-!
# The exact lower wall seen when resampling an initial group of ranks
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def topBridgePick {m n : ℕ} (h : m+1 < n) : Fin (m+1) ↪ Fin n where
  toFun i := ⟨i.val,i.isLt.trans h⟩
  inj' _ _ hij := Fin.ext (congrArg (fun j : Fin n => j.val) hij)

def topBridgeLowerIndex {m n : ℕ} (h : m+1 < n) : Fin n := ⟨m+1,h⟩

private theorem topBridgeLowerIndex_notMem {m n : ℕ} (h : m+1 < n) :
    topBridgeLowerIndex h ∉ range (topBridgePick h) := by
  rintro ⟨i,hi⟩
  have hVal := congrArg Fin.val hi
  exact (Nat.ne_of_lt i.isLt) hVal

private theorem replaceTopBridge_at {m n : ℕ} (h : m+1 < n) (p : BridgeFamily n) (z : Block m)
    {i : Fin n} (hi : i.val < m+1) :
    replaceBridgeSubset (topBridgePick h) p z i=z ⟨i.val,hi⟩ := by
  have hEq : i=topBridgePick h ⟨i.val,hi⟩ := Fin.ext rfl
  exact (congrArg (replaceBridgeSubset (topBridgePick h) p z) hEq).trans
    (replaceBridgeSubset_at_pick (topBridgePick h) p z ⟨i.val,hi⟩)

private theorem replaceTopBridge_off {m n : ℕ} (h : m+1 < n) (p : BridgeFamily n) (z : Block m)
    {i : Fin n} (hi : m+1 ≤ i.val) :
    replaceBridgeSubset (topBridgePick h) p z i=p i := by
  apply replaceBridgeSubset_off_pick
  rintro ⟨j,hj⟩
  have hh : j.val=i.val := congrArg Fin.val hj
  exact (not_lt_of_ge hi) (hh ▸ j.isLt)

/-- Conditional acceptance of the selected top ranks is precisely
avoidance of the first unresampled curve. -/
theorem replaceTopBridge_avoidance_iff {m n : ℕ} (h : m+1 < n)
    {l : UnitTime → EReal} {p : BridgeFamily n}
    (hp : p ∈ unitBridgeAvoidanceEvent l (fun _ => ⊤)) (z : Block m) :
    replaceBridgeSubset (topBridgePick h) p z ∈ unitBridgeAvoidanceEvent l (fun _ => ⊤) ↔
      z ∈ unitBridgeAvoidanceEvent (fun t => (p (topBridgeLowerIndex h) t : EReal)) (fun _ => ⊤) := by
  constructor
  · intro hz t
    refine ⟨fun i j hij => ?_,fun i => ?_⟩
    · have hh := (hz t).1 (topBridgePick h i) (topBridgePick h j) hij
      simpa only [replaceBridgeSubset_at_pick] using hh
    · have hh := (hz t).1 (topBridgePick h i) (topBridgeLowerIndex h) i.isLt
      rw [replaceBridgeSubset_at_pick,replaceTopBridge_off h p z (le_refl _)] at hh
      exact ⟨EReal.coe_lt_coe_iff.mpr hh,EReal.coe_lt_top _⟩
  · intro hz t
    refine ⟨fun i j hij => ?_,fun i => ?_⟩
    · by_cases hi : i.val < m+1
      · by_cases hj : j.val < m+1
        · rw [replaceTopBridge_at h p z hi,replaceTopBridge_at h p z hj]
          exact (hz t).1 ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
        · rw [replaceTopBridge_at h p z hi,replaceTopBridge_off h p z (le_of_not_gt hj)]
          have hGap : p (topBridgeLowerIndex h) t < z ⟨i.val,hi⟩ t :=
            EReal.coe_lt_coe_iff.mp ((hz t).2 ⟨i.val,hi⟩).1
          by_cases hEq : j.val=m+1
          · have hJ : j=topBridgeLowerIndex h := Fin.ext hEq
            exact hJ ▸ hGap
          · have hN : m+1 < j.val := by omega
            exact ((hp t).1 (topBridgeLowerIndex h) j hN).trans hGap
      · rw [replaceTopBridge_off h p z (le_of_not_gt hi),
          replaceTopBridge_off h p z ((le_of_not_gt hi).trans (le_of_lt hij))]
        exact (hp t).1 i j hij
    · by_cases hi : i.val < m+1
      · rw [replaceTopBridge_at h p z hi]
        have hFloor := ((hp t).2 (topBridgeLowerIndex h)).1
        exact ⟨hFloor.trans ((hz t).2 ⟨i.val,hi⟩).1,EReal.coe_lt_top _⟩
      · rw [replaceTopBridge_off h p z (le_of_not_gt hi)]
        exact (hp t).2 i

/-- For a compatible accepted family the top conditional bridge event
has strictly positive mass. -/
theorem topBridge_resampling_acceptance_pos {m n : ℕ} (h : m+1 < n)
    (x y : Fin n → ℝ) {l : UnitTime → EReal} {p : BridgeFamily n}
    (hp : p ∈ unitBridgeAvoidanceEvent l (fun _ => ⊤))
    (hEnds : (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y) :
    0 < independentUnitBridges (fun i => x (topBridgePick h i)) (fun i => y (topBridgePick h i))
      (unitBridgeAvoidanceEvent (fun t => (p (topBridgeLowerIndex h) t : EReal)) (fun _ => ⊤)) := by
  let q (i : Fin (m+1)) := p (topBridgePick h i)
  have hQ : q ∈ unitBridgeAvoidanceEvent
      (fun t => (p (topBridgeLowerIndex h) t : EReal)) (fun _ => ⊤) := by
    intro t
    refine ⟨fun i j hij => (hp t).1 _ _ hij,fun i => ?_⟩
    exact ⟨EReal.coe_lt_coe_iff.mpr ((hp t).1 _ _ i.isLt),EReal.coe_lt_top _⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp
    (isOpen_unitBridgeAvoidanceEvent_lowerWall (p (topBridgeLowerIndex h))) q hQ
  have hTube := independentUnitBridges_tube_pos (fun i => x (topBridgePick h i))
    (fun i => y (topBridgePick h i)) q
    (fun i => congrFun hEnds.1 (topBridgePick h i))
    (fun i => congrFun hEnds.2 (topBridgePick h i)) hε
  exact hTube.trans_le (measure_mono hBall)

set_option maxHeartbeats 350000 in
/-- The selected-law section in the invariant resampling kernel is the
ordinary independent bridge law conditioned above the actual next curve. -/
theorem bridgeSubsetResamplingKernel_top_formula {m n : ℕ} (h : m+1 < n)
    (x y : Fin n → ℝ) (l : UnitTime → EReal) (hl : Continuous l)
    {p : BridgeFamily n} (hp : p ∈ unitBridgeAvoidanceEvent l (fun _ => ⊤))
    (hPos : 0 < independentUnitBridges (fun i => x (topBridgePick h i)) (fun i => y (topBridgePick h i))
      (unitBridgeAvoidanceEvent (fun t => (p (topBridgeLowerIndex h) t : EReal)) (fun _ => ⊤))) :
    bridgeSubsetResamplingKernel (topBridgePick h) (fun i => brownianUnitBridgeFromTo (x i) (y i))
      (measurableSet_unitBridgeAvoidanceEvent hl (continuous_const (y := (⊤ : EReal)))) p =
      (normalizedRestriction
        (independentUnitBridges (fun i => x (topBridgePick h i)) (fun i => y (topBridgePick h i)))
        (unitBridgeAvoidanceEvent (fun t => (p (topBridgeLowerIndex h) t : EReal)) (fun _ => ⊤))).map
          (replaceBridgeSubset (topBridgePick h) p) := by
  have hSet : replaceBridgeSubset (topBridgePick h) p ⁻¹' unitBridgeAvoidanceEvent l (fun _ => ⊤) =
      unitBridgeAvoidanceEvent (fun t => (p (topBridgeLowerIndex h) t : EReal)) (fun _ => ⊤) := by
    ext z
    exact replaceTopBridge_avoidance_iff h hp z
  let e := topBridgePick h
  let μ (i : Fin n) := brownianUnitBridgeFromTo (x i) (y i)
  let D : Set (Block m) :=
    unitBridgeAvoidanceEvent (fun t => (p (topBridgeLowerIndex h) t : EReal)) (fun _ => ⊤)
  let N : Measure (Block m) := Measure.pi (fun i => μ (e i))
  have hE : MeasurableSet (unitBridgeAvoidanceEvent (n := n) l (fun _ => (⊤ : EReal))) :=
    measurableSet_unitBridgeAvoidanceEvent hl continuous_const
  have hPos' : N (replaceBridgeSubset e p ⁻¹' unitBridgeAvoidanceEvent l (fun _ => ⊤)) ≠ 0 :=
    fun hz => hPos.ne' ((congrArg N hSet).symm.trans hz)
  have hApply := bridgeSubsetResamplingKernel_apply (m := m) (n := n) e μ hE p hPos'
  change bridgeSubsetResamplingKernel e μ hE p =
    (normalizedRestriction N (replaceBridgeSubset e p ⁻¹' unitBridgeAvoidanceEvent l
      (fun _ => ⊤))).map (replaceBridgeSubset e p) at hApply
  have hReplace :
      (normalizedRestriction N (replaceBridgeSubset e p ⁻¹' unitBridgeAvoidanceEvent l
        (fun _ => ⊤))).map (replaceBridgeSubset e p) =
      (normalizedRestriction N D).map (replaceBridgeSubset e p) :=
    congrArg (fun S => (normalizedRestriction N S).map (replaceBridgeSubset e p)) hSet
  exact hApply.trans hReplace

end
end AggarwalHuang
