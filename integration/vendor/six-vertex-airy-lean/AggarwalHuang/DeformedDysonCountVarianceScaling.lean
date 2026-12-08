import AggarwalHuang.DeformedDysonCountScaling
import AggarwalHuang.DysonCountWeakContinuity

/-!
# Exact count-moment rescaling, including repeated starting particles
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem closedDysonCountMean_scale {n : ℕ} {c t : ℝ} (hc : 0<c) (ht : 0<t)
    (x : closedChamber n) (s : ℝ) :
    closedDysonCountMean (c^2*t) (scaleChamberPoint c hc.le x) (c*s)=closedDysonCountMean t x s := by
  let F (y : Fin n → ℝ) (i : Fin n) := c*y i
  let U (y : Fin n → ℝ) := (gueCountAbove (c*s) y:ℝ)
  have hF : Measurable F := Measurable.of_eval (fun i => (measurable_pi_apply i).const_mul _)
  have hU : Measurable U :=
    (Measurable.of_discrete (f:=fun j : ℕ => (j:ℝ))).comp (measurable_gueCountAbove (c*s))
  unfold closedDysonCountMean
  rw [←dysonMotionMeasure_map_mul hc ht x,integral_map hF.aemeasurable hU.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    unfold U F gueCountAbove
    simp only [mul_lt_mul_iff_of_pos_left hc]

theorem closedDysonCountSecondMoment_scale {n : ℕ} {c t : ℝ} (hc : 0<c) (ht : 0<t)
    (x : closedChamber n) (s : ℝ) :
    (∫ y,(gueCountAbove (c*s) y:ℝ)^2 ∂dysonMotionMeasure (c^2*t) (scaleChamberPoint c hc.le x))=
      ∫ y,(gueCountAbove s y:ℝ)^2 ∂dysonMotionMeasure t x := by
  let F (y : Fin n → ℝ) (i : Fin n) := c*y i
  let U (y : Fin n → ℝ) := (gueCountAbove (c*s) y:ℝ)^2
  have hF : Measurable F := Measurable.of_eval (fun i => (measurable_pi_apply i).const_mul _)
  have hU : Measurable U :=
    ((Measurable.of_discrete (f:=fun j : ℕ => (j:ℝ))).comp (measurable_gueCountAbove (c*s))).pow_const 2
  rw [←dysonMotionMeasure_map_mul hc ht x,integral_map hF.aemeasurable hU.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    unfold U F gueCountAbove
    simp only [mul_lt_mul_iff_of_pos_left hc]

theorem closedDysonCountVariance_scale {n : ℕ} {c t : ℝ} (hc : 0<c) (ht : 0<t)
    (x : closedChamber n) (s : ℝ) :
    closedDysonCountVariance (c^2*t) (scaleChamberPoint c hc.le x) (c*s)=closedDysonCountVariance t x s := by
  rw [closedDysonCountVariance_eq_sub (mul_pos (sq_pos_of_pos hc) ht),closedDysonCountVariance_eq_sub ht,
    closedDysonCountSecondMoment_scale hc ht x s,closedDysonCountMean_scale hc ht x s]

theorem deformedDysonCountVariance_scale {n : ℕ} (hn : 2≤n) {c t : ℝ} (hc : 0<c) (ht : 0<t)
    (x : strictChamber n) (s : ℝ) :
    deformedDysonCountVariance (c^2*t) (fun i => c*x.val i) (c*s)=deformedDysonCountVariance t x.val s := by
  let X : closedChamber n := ⟨x.val,x.property.monotone⟩
  let Y : strictChamber n := ⟨fun i => c*x.val i,fun _ _ hi => mul_lt_mul_of_pos_left (x.property hi) hc⟩
  have h := closedDysonCountVariance_scale hc ht X s
  have hY : scaleChamberPoint c hc.le X=(⟨Y.val,Y.property.monotone⟩ : closedChamber n) := rfl
  rw [hY,closedDysonCountVariance_strict hn (mul_pos (sq_pos_of_pos hc) ht),
    closedDysonCountVariance_strict hn ht] at h
  exact h

end
end AggarwalHuang
