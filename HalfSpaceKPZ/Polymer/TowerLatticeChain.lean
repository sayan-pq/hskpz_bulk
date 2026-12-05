module

public import HalfSpaceKPZ.Polymer.TowerLatticePairLaw
public import HalfSpaceKPZ.Polymer.TowerLatticeSeparator

/-! # Agreement of whole crossing chains with matching box sizes -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- A sequence of boxes with growing row intervals and shrinking column
intervals has its full shape law determined by the sequence of box sizes,
provided consecutive boxes share their row edges or their column edges. -/
theorem towerLatticeChain_eq {θ : ℝ} (hθ : 0 < θ) (U V : ℕ → TowerBox) (q : ℕ)
    (h₀ : U 0 = V 0)
    (hSize : ∀ j ≤ q, (U j).height = (V j).height ∧ (U j).width = (V j).width)
    (hU : ∀ i j, i ≤ j → j ≤ q → (U i).CrossesHorizontally (U j))
    (hV : ∀ i j, i ≤ j → j ≤ q → (V i).CrossesHorizontally (V j))
    (hEdge : ∀ i < q, (U i).rows = (U (i+1)).rows ∨ (U i).columns = (U (i+1)).columns) :
    (environmentLaw θ).map (fun ω (i : Fin (q+1)) ↦ (U i.val).shape (towerBulkLogs ω)) =
      (environmentLaw θ).map (fun ω (i : Fin (q+1)) ↦ (V i.val).shape (towerBulkLogs ω)) := by
  have := isProbabilityMeasure_environmentLaw hθ
  let obs (W : ℕ → TowerBox) (ω : Environment) (i : ℕ) := (W i).shape (towerBulkLogs ω)
  have mObs (W : ℕ → TowerBox) (i : ℕ) : Measurable (obs W · i) :=
    (W i).measurable_shape.comp measurable_towerBulkLogs
  have hInit : (environmentLaw θ).map (obs U · 0) = (environmentLaw θ).map (obs V · 0) := by
    simp only [obs, h₀]
  have hPair (i : ℕ) (hi : i < q) :
      (environmentLaw θ).map (fun ω ↦ (obs U ω i,obs U ω (i+1))) =
        (environmentLaw θ).map (fun ω ↦ (obs V ω i,obs V ω (i+1))) :=
    TowerBox.map_shapePair_eq_of_crossings hθ (hSize i (Nat.le_of_lt hi)) (hSize (i+1) hi)
      (hU i (i+1) (Nat.le_succ i) hi) (hV i (i+1) (Nat.le_succ i) hi) (hEdge i hi)
  have hSep (W : ℕ → TowerBox) (hW : ∀ i j, i ≤ j → j ≤ q → (W i).CrossesHorizontally (W j))
      (i : ℕ) (hi : i < q) : TowerSequenceSeparator (environmentLaw θ) (obs W) i :=
    (W i).crossingShape_compProd (fun j : Fin i ↦ W j.val) (W (i+1))
      (fun j ↦ hW j.val i (Nat.le_of_lt j.isLt) (Nat.le_of_lt hi))
      (hW i (i+1) (Nat.le_succ i) hi) hθ
  exact towerSequencePrefix_eq_of_adjacentLaws (environmentLaw θ) (environmentLaw θ) (obs U) (obs V)
    (mObs U) (mObs V) hInit hPair (hSep U hU) (hSep V hV) q le_rfl

end HalfSpaceKPZ.Polymer
