import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# A cut of a continuous complex function is continuous where its value vanishes
-/

namespace AggarwalHuang

open Filter
open scoped Topology

theorem continuousAt_ite_zero_of_value_zero {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} {p : X → Prop} [DecidablePred p] {x : X}
    (hCont : ContinuousAt f x) (hZero : f x=0) :
    ContinuousAt (fun z => if p z then f z else 0) x := by
  have hAt : (if p x then f x else 0)=0 := by simp only [hZero,ite_self]
  change Tendsto (fun z => if p z then f z else 0) (𝓝 x) (𝓝 (if p x then f x else 0))
  rw [hAt]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hLimit : Tendsto (fun z => ‖f z‖) (𝓝 x) (𝓝 0) := by
    have hNorm := hCont.norm
    change Tendsto (fun z => ‖f z‖) (𝓝 x) (𝓝 ‖f x‖) at hNorm
    simpa only [hZero,norm_zero] using hNorm
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
  exact Eventually.of_forall fun z => by split_ifs <;> simp only [norm_zero,le_refl,norm_nonneg]

theorem continuousAt_positive_cut_of_boundary_zero {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} {D : X → ℝ} {x : X} (hCont : ContinuousAt f x) (hD : ContinuousAt D x)
    (hBoundary : D x=0 → f x=0) :
    ContinuousAt (fun z => if 0 < D z then f z else 0) x := by
  by_cases hZero : D x=0
  · exact continuousAt_ite_zero_of_value_zero hCont (hBoundary hZero)
  · rcases lt_or_gt_of_ne hZero with hNeg|hPos
    · have hNear : (fun z => if 0 < D z then f z else 0) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [hD.eventually (Iio_mem_nhds hNeg)] with z hz
        exact if_neg (not_lt.mpr hz.le)
      exact continuousAt_const.congr_of_eventuallyEq hNear
    · have hNear : (fun z => if 0 < D z then f z else 0) =ᶠ[𝓝 x] f := by
        filter_upwards [hD.eventually (Ioi_mem_nhds hPos)] with z hz
        exact if_pos hz
      exact hCont.congr_of_eventuallyEq hNear

end AggarwalHuang
