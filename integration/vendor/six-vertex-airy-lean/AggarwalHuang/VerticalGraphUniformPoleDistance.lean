import AggarwalHuang.VerticalGraphUniformFarGap
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform complex pole distance from a horizontal graph gap -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem VerticalGraph.norm_path_sub_le_of_velocity_bound (G : VerticalGraph) {M : ℝ}
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (y z : ℝ) :
    ‖G.path y-G.path z‖ ≤ M*|y-z| := by
  have hOrdered (a b : ℝ) (hab : a ≤ b) : ‖G.path b-G.path a‖ ≤ M*(b-a) :=
    norm_image_sub_le_of_norm_deriv_right_le_segment G.continuous_path.continuousOn
      (fun q _ => (G.hasDerivWithinAt_path q).Ici_of_Ioi) (fun q _ => hM q) b ⟨hab,le_rfl⟩
  rcases le_total z y with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hOrdered z y h
  · simpa only [norm_sub_rev,abs_sub_comm y z,abs_of_nonneg (sub_nonneg.mpr h)] using hOrdered y z h

theorem VerticalGraph.one_le_velocity_bound (G : VerticalGraph) {M : ℝ}
    (hM : ∀ y,‖G.velocity y‖ ≤ M) : 1 ≤ M := by
  have hHeight : 1 ≤ ‖G.path 1-G.path 0‖ := by
    simpa only [Complex.sub_im,G.im_path,sub_zero,abs_one] using
      Complex.abs_im_le_norm (G.path 1-G.path 0)
  have hLip := G.norm_path_sub_le_of_velocity_bound hM 1 0
  norm_num only [sub_zero,abs_one,mul_one] at hLip
  exact hHeight.trans hLip

theorem VerticalGraph.real_gap_le_one_add_velocity_bound_mul_distance
    (G : VerticalGraph) {M : ℝ} (hM : ∀ y,‖G.velocity y‖ ≤ M) (z : ℂ) (y : ℝ) :
    |(G.path z.im).re-z.re| ≤ (1+M)*‖G.path y-z‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (G.velocity 0)).trans (hM 0)
  have hVertical : |z.im-y| ≤ ‖G.path y-z‖ := by
    simpa only [Complex.sub_im,G.im_path,abs_sub_comm] using Complex.abs_im_le_norm (G.path y-z)
  calc
    _ ≤ ‖G.path z.im-z‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (G.path z.im-z)
    _ ≤ ‖G.path z.im-G.path y‖+‖G.path y-z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (G.path z.im) (G.path y) z
    _ ≤ M*|z.im-y|+‖G.path y-z‖ :=
      add_le_add_left (G.norm_path_sub_le_of_velocity_bound hM z.im y) _
    _ ≤ (1+M)*‖G.path y-z‖ := by
      have h := mul_le_mul_of_nonneg_left hVertical hM0
      nlinarith only [h]

theorem VerticalGraph.uniform_pole_distance_of_real_gap (G : VerticalGraph) {M d : ℝ}
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (_hd : 0 < d) {z : ℂ}
    (hGap : d ≤ |(G.path z.im).re-z.re|) (y : ℝ) :
    d/(1+M) ≤ ‖G.path y-z‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (G.velocity 0)).trans (hM 0)
  apply (div_le_iff₀ (by positivity : 0 < 1+M)).mpr
  have h := hGap.trans (G.real_gap_le_one_add_velocity_bound_mul_distance hM z y)
  nlinarith only [h]

theorem VerticalGraph.uniform_signed_pole_distance_of_reflection
    (G : VerticalGraph) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {d : ℝ} {z : ℂ} (hDist : ∀ y,d ≤ ‖G.path y-z‖) (e f : Bool) (y : ℝ) :
    d ≤ ‖(if e then conj (G.path y) else G.path y)-(if f then conj z else z)‖ := by
  cases e <;> cases f
  · exact hDist y
  · have h := hDist (-y)
    rw [hReflection] at h
    have hEq : ‖conj (G.path y)-z‖=‖G.path y-conj z‖ := by
      rw [←Complex.norm_conj (conj (G.path y)-z),map_sub,Complex.conj_conj]
    exact h.trans_eq hEq
  · simpa only [hReflection, ite_true, Bool.false_eq_true, ite_false] using hDist (-y)
  · change d ≤ ‖conj (G.path y)-conj z‖
    simpa only [←map_sub,Complex.norm_conj] using hDist y

theorem VerticalGraph.exists_uniform_left_far_pole_distance (G : VerticalGraph) {M : ℝ}
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (S : ℝ → ℂ) (hS : Continuous S) {B R : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hEnd : Tendsto (fun r => (S r).re) atBot atBot)
    (hLeft : ∀ r ≤ -R,(S r).re < (G.path (S r).im).re) :
    ∃ d : ℝ,0 < d ∧ ∀ r ≤ -R,∀ y,d ≤ ‖G.path y-S r‖ := by
  obtain ⟨d,hd,hGap⟩ := G.exists_uniform_left_far_gap S hS hBound hEnd hLeft
  have hM0 : 0 ≤ M := (norm_nonneg (G.velocity 0)).trans (hM 0)
  refine ⟨d/(1+M),div_pos hd (by positivity),fun r hr y => ?_⟩
  apply G.uniform_pole_distance_of_real_gap hM hd _ y
  rw [abs_of_pos (sub_pos.mpr (hLeft r hr))]
  exact hGap r hr

theorem VerticalGraph.exists_uniform_right_far_pole_distance (G : VerticalGraph) {M : ℝ}
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (S : ℝ → ℂ) (hS : Continuous S) {B R : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hEnd : Tendsto (fun r => (S r).re) atTop atTop)
    (hRight : ∀ r,R ≤ r →(G.path (S r).im).re < (S r).re) :
    ∃ d : ℝ,0 < d ∧ ∀ r,R ≤ r →∀ y,d ≤ ‖G.path y-S r‖ := by
  obtain ⟨d,hd,hGap⟩ := G.exists_uniform_right_far_gap S hS hBound hEnd hRight
  have hM0 : 0 ≤ M := (norm_nonneg (G.velocity 0)).trans (hM 0)
  refine ⟨d/(1+M),div_pos hd (by positivity),fun r hr y => ?_⟩
  apply G.uniform_pole_distance_of_real_gap hM hd _ y
  rw [abs_of_neg (sub_neg.mpr (hRight r hr))]
  have h := hGap r hr
  linarith only [h]

end
end AggarwalHuang
