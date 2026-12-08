import AggarwalHuang.TallRectangleProfileLimit
import Mathlib.Topology.Order.ProjIcc

/-!
# Extending the cut bridge block

A continuous block on its resampling interval can be extended by
constant paths beyond the two endpoints. The extension is only used
to express the conditional comparisons on the ensemble path space.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private def tallBlockTime (k : ℕ) : C(ℝ,UnitTime) :=
  ⟨fun t => tallBridgeUnitTime (t/onScaleTime k),
    (continuous_projIcc (h := zero_le_one)).comp
      (((continuous_id.div_const _).add continuous_const).div_const _)⟩

/-- Extend a block by clamping time to its interval and assigning zero
to all unused ranks. -/
def liftTallBlock (k m : ℕ) (p : Block m) : Ensemble :=
  fun i => if h : i < m+1 then (p ⟨i,h⟩).comp (tallBlockTime k) else 0

theorem measurable_liftTallBlock (k m : ℕ) : Measurable (liftTallBlock k m) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i < m+1
  · simp only [liftTallBlock,dif_pos h]
    exact (ContinuousMap.continuous_precomp (tallBlockTime k)).measurable.comp (measurable_pi_apply _)
  · simp only [liftTallBlock,dif_neg h]
    exact measurable_const

theorem liftTallBlock_eval {k m : ℕ} (hk : 0 < k) (p : Block m) (i : Fin (m+1)) (t : ℝ) :
    liftTallBlock k m p i.val (t*onScaleTime k) = p i (tallBridgeUnitTime t) := by
  simp only [liftTallBlock,dif_pos i.isLt,Fin.eta,ContinuousMap.comp_apply,tallBlockTime,
    ContinuousMap.coe_mk]
  change p i (tallBridgeUnitTime ((t*onScaleTime k)/onScaleTime k)) = _
  rw [mul_div_cancel_right₀ _ (onScaleTime_pos hk).ne']

theorem extractBlock_liftTallBlock {k m : ℕ} (hk : 0 < k) (p : Block m) :
    extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m (liftTallBlock k m p) = p := by
  funext i
  ext u
  let t : ℝ := 4*(u:ℝ)-2
  have hT : physicalTime (-2*onScaleTime k) (2*onScaleTime k) u = t*onScaleTime k := by
    simp only [physicalTime_apply,t]
    ring
  have htime : tallBridgeUnitTime t = u := by
    unfold tallBridgeUnitTime
    rw [show (t+2)/4 = (u:ℝ) by dsimp [t]; ring,projIcc_of_mem _ u.2]
  simp only [extractBlock,zero_add,ContinuousMap.comp_apply,hT,liftTallBlock_eval hk,htime]

theorem measure_map_liftTallBlock_extractBlock {k m : ℕ} (hk : 0 < k) (κ : Measure (Block m)) :
    (κ.map (liftTallBlock k m)).map (extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m) = κ := by
  rw [Measure.map_map (measurable_extractBlock _ _ _ _) (measurable_liftTallBlock _ _)]
  rw [show extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m ∘ liftTallBlock k m = id
    from funext (extractBlock_liftTallBlock hk),Measure.map_id]

end

end AggarwalHuang
