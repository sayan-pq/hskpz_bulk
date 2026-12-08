import AggarwalHuang.VerticalGraphPole
import Mathlib.Topology.MetricSpace.Thickening

/-! # Strict graph sides omit the slit and stay separated on compact curves -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section

theorem sub_mem_slitPlane_of_graph_strict_right_weak_left (G : VerticalGraph) {w z : ℂ}
    (hw : (G.path w.im).re < w.re) (hz : z.re ≤ (G.path z.im).re) : w-z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hIm : w.im=z.im
  · left
    rw [Complex.sub_re]
    rw [hIm] at hw
    linarith only [hw,hz]
  · right
    simpa only [Complex.sub_im] using sub_ne_zero.mpr hIm

theorem VerticalGraph.exists_compact_right_side_distance (G : VerticalGraph) {K : Set ℂ}
    (hK : IsCompact K) (hRight : ∀ z ∈ K,(G.path z.im).re < z.re) :
    ∃ ε : ℝ,0 < ε ∧ ∀ z ∈ K,∀ w : ℂ,w.re ≤ (G.path w.im).re → ε ≤ ‖z-w‖ := by
  let U : Set ℂ := {z | (G.path z.im).re < z.re}
  have hU : IsOpen U := isOpen_lt (Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im)) Complex.continuous_re
  obtain ⟨ε,hε,hThick⟩ := hK.exists_cthickening_subset_open hU hRight
  refine ⟨ε,hε,?_⟩
  intro z hz w hw
  by_contra! hDist
  have hNear : w ∈ cthickening ε K := mem_cthickening_of_dist_le w z ε K hz (by
    rw [dist_eq_norm,norm_sub_rev]
    exact hDist.le)
  have hWR : (G.path w.im).re < w.re := hThick hNear
  exact (not_lt_of_ge hw) hWR

theorem VerticalGraph.exists_compact_left_side_distance (G : VerticalGraph) {K : Set ℂ}
    (hK : IsCompact K) (hLeft : ∀ z ∈ K,z.re < (G.path z.im).re) :
    ∃ ε : ℝ,0 < ε ∧ ∀ z ∈ K,∀ w : ℂ,(G.path w.im).re ≤ w.re → ε ≤ ‖z-w‖ := by
  let U : Set ℂ := {z | z.re < (G.path z.im).re}
  have hU : IsOpen U := isOpen_lt Complex.continuous_re (Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im))
  obtain ⟨ε,hε,hThick⟩ := hK.exists_cthickening_subset_open hU hLeft
  refine ⟨ε,hε,?_⟩
  intro z hz w hw
  by_contra! hDist
  have hNear : w ∈ cthickening ε K := mem_cthickening_of_dist_le w z ε K hz (by
    rw [dist_eq_norm,norm_sub_rev]
    exact hDist.le)
  have hWL : w.re < (G.path w.im).re := hThick hNear
  exact (not_lt_of_ge hw) hWL

theorem VerticalGraph.positive_phase_ne_graph (G : VerticalGraph) (F : ℂ → ℂ) {C : ℂ}
    (hGraph : ∀ y,0 < y → (F (G.path y)).re ≤ C.re) {z : ℂ} {q : ℝ}
    (hz : 0 < z.im) (hq : 0 < q) (hPhase : F z=C+(q:ℂ)) : (G.path z.im).re ≠ z.re := by
  intro hEq
  have hSame : G.path z.im=z := Complex.ext hEq (G.im_path z.im)
  have h := hGraph z.im hz
  rw [hSame,hPhase,Complex.add_re,Complex.ofReal_re] at h
  linarith only [h,hq]

end
end AggarwalHuang
