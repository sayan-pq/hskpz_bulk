import AggarwalHuang.DeformedDysonRankFromCounts
import SixVertexJams.DysonMotionScaling

/-!
# Positive spatial rescaling of the exact deformed count mean
-/

namespace AggarwalHuang

open MeasureTheory
open SixVertexJams.Dyson

noncomputable section

theorem integral_gueCountAbove_eq_deformedDysonCountMean {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (x : strictChamber n) (s : ℝ) :
    (∫ y, (gueCountAbove s y : ℝ) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      deformedDysonCountMean t x.val s := by
  rw [deformedDysonCountMean,dysonCountCompression_trace_eq_kernel ht]
  exact integral_gueCountAbove_deformed hn ht x s

/-- When both the starting data and the threshold are multiplied by
the same positive number, the count law rescaling preserves its mean. -/
theorem deformedDysonCountMean_scale {n : ℕ} (hn : 1 ≤ n) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) :
    deformedDysonCountMean (c^2*t) (fun i => c*x.val i) (c*s)=
      deformedDysonCountMean t x.val s := by
  let X : closedChamber n := ⟨x.val,x.property.monotone⟩
  let Y : strictChamber n := ⟨fun i => c*x.val i,
    fun _ _ hi => mul_lt_mul_of_pos_left (x.property hi) hc⟩
  let F (y : Fin n → ℝ) (i : Fin n) := c*y i
  let U (y : Fin n → ℝ) := (gueCountAbove (c*s) y:ℝ)
  have hF : Measurable F := Measurable.of_eval (fun i => (measurable_pi_apply i).const_mul _)
  have hU : Measurable U :=
    (Measurable.of_discrete (f := fun j : ℕ => (j:ℝ))).comp (measurable_gueCountAbove (c*s))
  have ht' : 0 < c^2*t := mul_pos (sq_pos_of_pos hc) ht
  have hMap : (dysonMotionMeasure t X).map F =
      dysonMotionMeasure (c^2*t) ⟨Y.val,Y.property.monotone⟩ :=
    dysonMotionMeasure_map_mul hc ht X
  rw [show (fun i => c*x.val i) = Y.val from rfl,
    ← integral_gueCountAbove_eq_deformedDysonCountMean hn ht' Y,
    ← integral_gueCountAbove_eq_deformedDysonCountMean hn ht x]
  change (∫ y, U y ∂dysonMotionMeasure (c^2*t) ⟨Y.val,Y.property.monotone⟩) = _
  rw [← hMap,integral_map hF.aemeasurable hU.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    unfold U F gueCountAbove
    simp only [mul_lt_mul_iff_of_pos_left hc]

end
end AggarwalHuang
