import AggarwalHuang.VerticalGraphPole
import Mathlib.Analysis.Complex.Convex

/-! # A change of graph side forces a nearby actual graph point -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem VerticalGraph.exists_segment_point_of_right_left (G : VerticalGraph) {w z : ℂ}
    (hRight : (G.path w.im).re < w.re) (hLeft : z.re ≤ (G.path z.im).re) :
    ∃ θ ∈ Icc (0:ℝ) 1,
      let p := (1-θ) • w+θ • z
      G.path p.im=p ∧ ‖p-w‖ ≤ ‖w-z‖ ∧ ‖p-z‖ ≤ ‖w-z‖ := by
  let P : ℝ → ℂ := fun θ => (1-θ) • w+θ • z
  let g : ℝ → ℝ := fun θ => (G.path (P θ).im).re-(P θ).re
  have hP : Continuous P := by dsimp only [P];fun_prop
  have hG : Continuous g := (Complex.continuous_re.comp
    (G.continuous_path.comp (Complex.continuous_im.comp hP))).sub (Complex.continuous_re.comp hP)
  have hZero : g 0 ≤ 0 := by simpa only [g,P,sub_zero,one_smul,zero_smul,add_zero] using sub_nonpos.mpr hRight.le
  have hOne : 0 ≤ g 1 := by simpa only [g,P,sub_self,zero_smul,one_smul,zero_add] using sub_nonneg.mpr hLeft
  obtain ⟨θ,hθ,hRoot⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hG.continuousOn ⟨hZero,hOne⟩
  refine ⟨θ,hθ,?_,?_,?_⟩
  · exact Complex.ext (sub_eq_zero.mp hRoot) (G.im_path _)
  · have hEq : P θ-w = θ • (z-w) := by dsimp only [P];module
    change ‖P θ-w‖ ≤ ‖w-z‖
    rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,norm_sub_rev z w]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  · have hEq : P θ-z = (1-θ) • (w-z) := by dsimp only [P];module
    change ‖P θ-z‖ ≤ ‖w-z‖
    rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hθ.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hθ.1])

theorem VerticalGraph.exists_upper_point_of_cut_change (G : VerticalGraph) {w z : ℂ}
    (hw : 0 < w.im) (hz : 0 < z.im)
    (hChange : ((G.path w.im).re < w.re) ≠ ((G.path z.im).re < z.re)) :
    ∃ p : ℂ,0 < p.im ∧ G.path p.im=p ∧ ‖p-w‖ ≤ ‖w-z‖ ∧ ‖p-z‖ ≤ ‖w-z‖ := by
  have hCase (w z : ℂ) (hw : 0 < w.im) (hz : 0 < z.im)
      (hR : (G.path w.im).re < w.re) (hL : z.re ≤ (G.path z.im).re) :
      ∃ p : ℂ,0 < p.im ∧ G.path p.im=p ∧ ‖p-w‖ ≤ ‖w-z‖ ∧ ‖p-z‖ ≤ ‖w-z‖ := by
    obtain ⟨θ,hθ,hGraph,hW,hZ⟩ := G.exists_segment_point_of_right_left hR hL
    refine ⟨(1-θ) • w+θ • z,?_,hGraph,hW,hZ⟩
    exact (convex_halfSpace_im_gt 0) hw hz (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  by_cases hW : (G.path w.im).re < w.re
  · have hZ : ¬(G.path z.im).re < z.re := by intro hZ;exact hChange (propext (iff_of_true hW hZ))
    exact hCase w z hw hz hW (le_of_not_gt hZ)
  · have hZ : (G.path z.im).re < z.re := by by_contra hZ;exact hChange (propext (iff_of_false hW hZ))
    obtain ⟨p,hp,hGraph,hPW,hPZ⟩ := hCase z w hz hw hZ (le_of_not_gt hW)
    exact ⟨p,hp,hGraph,hPZ.trans_eq (norm_sub_rev z w),hPW.trans_eq (norm_sub_rev z w)⟩

end
end AggarwalHuang
