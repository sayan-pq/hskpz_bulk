import AggarwalHuang.TallPreliminaryICECoupling

/-!
# Including the fixed lower boundary in the initial coupling event
-/

namespace AggarwalHuang

open Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble

noncomputable section

/-- Append the deterministic lower boundary as the last curve. -/
def appendUnitFloor {m : ℕ} (f : UnitPath) (p : Block m) : Block (m+1) :=
  Fin.lastCases f p

@[simp] theorem appendUnitFloor_last {m : ℕ} (f : UnitPath) (p : Block m) :
    appendUnitFloor f p (Fin.last (m+1))=f := by simp [appendUnitFloor]

@[simp] theorem appendUnitFloor_castSucc {m : ℕ} (f : UnitPath) (p : Block m) (i : Fin (m+1)) :
    appendUnitFloor f p i.castSucc=p i := by simp [appendUnitFloor]

theorem continuous_appendUnitFloor {m : ℕ} (f : UnitPath) :
    Continuous (appendUnitFloor (m := m) f) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [appendUnitFloor_last] using (continuous_const : Continuous (fun _ : Block m => f))
  | cast i => simpa only [appendUnitFloor_castSucc] using (continuous_apply i : Continuous (fun p : Block m => p i))

def tallUnitCompletedInitialCouplingEvent (k m : ℕ) (L D B β R S c : ℝ) (f : UnitPath) :
    Set (Block m) :=
  appendUnitFloor f ⁻¹' tallUnitInitialCouplingEvent k (m+1) L D B β R S c

theorem measurableSet_tallUnitCompletedInitialCouplingEvent (k m : ℕ) (L D B β R S c : ℝ) (f : UnitPath) :
    MeasurableSet (tallUnitCompletedInitialCouplingEvent k m L D B β R S c f) :=
  (continuous_appendUnitFloor f).measurable (measurableSet_tallUnitInitialCouplingEvent ..)

private theorem liftTallBlock_appendUnitFloor {k m : ℕ} {p : Block m} (f : UnitPath) (c : ℝ)
    {i : ℕ} (hi : i < m+1) (t : ℝ) :
    liftTallBlock k (m+1) (scaleBridgeFamily c (appendUnitFloor f p)) i t =
      liftTallBlock k m (scaleBridgeFamily c p) i t := by
  simp only [liftTallBlock,dif_pos (show i<m+1+1 by omega),dif_pos hi,ContinuousMap.comp_apply]
  have hFin : (⟨i,show i<m+1+1 by omega⟩ : Fin (m+1+1))=(⟨i,hi⟩ : Fin (m+1)).castSucc :=
    Fin.ext rfl
  simp only [scaleBridgeFamily,hFin,appendUnitFloor_castSucc]

theorem tallUnitCompletedInitialCouplingEvent_subset {k m : ℕ} {L D B β R S c : ℝ} (f : UnitPath) :
    tallUnitCompletedInitialCouplingEvent k m L D B β R S c f ⊆
      tallUnitInitialCouplingEvent k m L D B β R S c := by
  intro p hp
  refine ⟨?_,?_⟩
  · intro i hi s hs t ht
    have h := hp.1 i (show i < m+1+1 by omega) s hs t ht
    rw [liftTallBlock_appendUnitFloor f c hi,liftTallBlock_appendUnitFloor f c hi] at h
    exact h
  · intro i hi t ht
    have h := hp.2 i (show i < m+1+1 by omega) t ht
    rw [liftTallBlock_appendUnitFloor f c hi] at h
    exact h

end
end AggarwalHuang
