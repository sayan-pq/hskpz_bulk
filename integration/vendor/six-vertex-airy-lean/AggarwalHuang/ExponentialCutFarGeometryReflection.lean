import AggarwalHuang.DysonDampedCutFarGeometry
import AggarwalHuang.DysonSignedSteepPolePair

/-! # Independent pole reflections preserve the actual exponential-cut geometry -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

theorem ExponentialCutFarGeometryData.conj_left {δ C Lδ L K : ℝ} {w v z : ℂ}
    (h : ExponentialCutFarGeometryData δ C Lδ L K w v z) :
    ExponentialCutFarGeometryData δ C Lδ L K (conj w) v z := by
  have hD : ‖conj w-z‖=‖w-conj z‖ := by
    simpa only [map_sub,conj_conj] using (norm_conj (w-conj z))
  have hDS : ‖conj w-conj z‖=‖w-z‖ := by rw [←map_sub,norm_conj]
  refine {
    delta_pos := h.delta_pos
    gauge := h.gauge
    w_ne := ?_
    w_ne_conj := ?_
    v_ne := h.v_ne
    v_ne_conj := h.v_ne_conj
    scaled_w := by rw [hD];exact h.scaled_w_conj
    scaled_w_conj := by rw [hDS];exact h.scaled_w
    scaled_v := h.scaled_v
    scaled_v_conj := h.scaled_v_conj
    log_delta := h.log_delta
    log_w := by rw [hD];exact h.log_w_conj
    log_w_conj := by rw [hDS];exact h.log_w
    log_v := h.log_v
    log_v_conj := h.log_v_conj }
  · intro he
    apply h.w_ne_conj
    simpa only [conj_conj] using congrArg conj he
  · intro he
    apply h.w_ne
    simpa only [conj_conj] using congrArg conj he

theorem ExponentialCutFarGeometryData.conj_right {δ C Lδ L K : ℝ} {w v z : ℂ}
    (h : ExponentialCutFarGeometryData δ C Lδ L K w v z) :
    ExponentialCutFarGeometryData δ C Lδ L K w (conj v) z := by
  have hD : ‖conj v-z‖=‖v-conj z‖ := by
    simpa only [map_sub,conj_conj] using (norm_conj (v-conj z))
  have hDS : ‖conj v-conj z‖=‖v-z‖ := by rw [←map_sub,norm_conj]
  refine {
    delta_pos := h.delta_pos
    gauge := h.gauge
    w_ne := h.w_ne
    w_ne_conj := h.w_ne_conj
    v_ne := ?_
    v_ne_conj := ?_
    scaled_w := h.scaled_w
    scaled_w_conj := h.scaled_w_conj
    scaled_v := by rw [hD];exact h.scaled_v_conj
    scaled_v_conj := by rw [hDS];exact h.scaled_v
    log_delta := h.log_delta
    log_w := h.log_w
    log_w_conj := h.log_w_conj
    log_v := by rw [hD];exact h.log_v_conj
    log_v_conj := by rw [hDS];exact h.log_v }
  · intro he
    apply h.v_ne_conj
    simpa only [conj_conj] using congrArg conj he
  · intro he
    apply h.v_ne
    simpa only [conj_conj] using congrArg conj he

theorem ExponentialCutFarGeometryData.conjugateIf {δ C Lδ L K : ℝ} {w v z : ℂ}
    (h : ExponentialCutFarGeometryData δ C Lδ L K w v z) (e f : Bool) :
    ExponentialCutFarGeometryData δ C Lδ L K (dysonConjugateIf e w) (dysonConjugateIf f v) z := by
  cases e <;> cases f
  · exact h
  · exact h.conj_right
  · exact h.conj_left
  · exact h.conj_left.conj_right

end
end AggarwalHuang
