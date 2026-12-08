import AggarwalHuang.DysonSignedRadialCurve
import AggarwalHuang.DysonPhaseOppositeAscentEnds

/-!
# Exact end limits of the regularized global ascent
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem tendsto_positiveCurveExtension_filter_atTop {X : Type*} [TopologicalSpace X]
    (W : C(Ioi (0:ℝ),X)) (s : X) {l : Filter X} (hW : Tendsto W atTop l) :
    Tendsto (positiveCurveExtension W s) atTop l := by
  apply tendsto_comp_val_Ioi_atTop.mp
  have hEq : (fun q : Ioi (0:ℝ) => positiveCurveExtension W s q.val)=(W : Ioi (0:ℝ) → X) :=
    funext fun q => positiveCurveExtension_of_pos W s q.prop
  rw [hEq]
  exact hW

theorem tendsto_dysonRadialPhaseParameter_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (dysonRadialPhaseParameter h) atTop atTop := by
  have h := (tendsto_pow_atTop (α := ℝ) (show (2:ℕ)≠0 by decide)).const_mul_atTop
    (div_pos hh (by norm_num : (0:ℝ)<2))
  convert h using 1
  funext r
  unfold dysonRadialPhaseParameter
  ring

theorem tendsto_dysonRadialPhaseParameter_atBot {h : ℝ} (hh : 0 < h) :
    Tendsto (dysonRadialPhaseParameter h) atBot atTop := by
  have h := (tendsto_dysonRadialPhaseParameter_atTop hh).comp tendsto_neg_atBot_atTop
  unfold dysonRadialPhaseParameter
  simpa only [Function.comp_def,dysonRadialPhaseParameter,neg_sq] using h

theorem tendsto_dysonSignedRadialCurve_atTop (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    {h : ℝ} (hh : 0 < h) {l : Filter ℂ} (hW : Tendsto W atTop l) :
    Tendsto (dysonSignedRadialCurve W Z s h) atTop l := by
  have h := (tendsto_positiveCurveExtension_filter_atTop W s hW).comp
    (tendsto_dysonRadialPhaseParameter_atTop hh)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (if_neg (not_le.mpr hr)).symm

theorem tendsto_dysonSignedRadialCurve_atBot (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    {h : ℝ} (hh : 0 < h) {l : Filter ℂ} (hZ : Tendsto Z atTop l) :
    Tendsto (dysonSignedRadialCurve W Z s h) atBot l := by
  have h := (tendsto_positiveCurveExtension_filter_atTop Z s hZ).comp
    (tendsto_dysonRadialPhaseParameter_atBot hh)
  apply h.congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with r hr
  exact (if_pos hr.le).symm

theorem dysonSignedRadialCurve_real_ends_of_branch_ends (W Z : C(Ioi (0:ℝ),ℂ))
    (s : ℂ) {h : ℝ} (hh : 0 < h)
    (hEnds :
      (Tendsto (fun q => (W q).re) atTop atTop ∧ Tendsto (fun q => (Z q).re) atTop atBot) ∨
      (Tendsto (fun q => (W q).re) atTop atBot ∧ Tendsto (fun q => (Z q).re) atTop atTop)) :
    let S := dysonSignedRadialCurve W Z s h
    (Tendsto (fun r => (S r).re) atTop atTop ∧ Tendsto (fun r => (S r).re) atBot atBot) ∨
      (Tendsto (fun r => (S r).re) atTop atBot ∧ Tendsto (fun r => (S r).re) atBot atTop) := by
  intro S
  rcases hEnds with ⟨hW,hZ⟩|⟨hW,hZ⟩
  · left
    constructor
    · have h : Tendsto W atTop (comap Complex.re atTop) := tendsto_comap_iff.mpr hW
      exact tendsto_comap_iff.mp (tendsto_dysonSignedRadialCurve_atTop W Z s hh h)
    · have h : Tendsto Z atTop (comap Complex.re atBot) := tendsto_comap_iff.mpr hZ
      exact tendsto_comap_iff.mp (tendsto_dysonSignedRadialCurve_atBot W Z s hh h)
  · right
    constructor
    · have h : Tendsto W atTop (comap Complex.re atBot) := tendsto_comap_iff.mpr hW
      exact tendsto_comap_iff.mp (tendsto_dysonSignedRadialCurve_atTop W Z s hh h)
    · have h : Tendsto Z atTop (comap Complex.re atTop) := tendsto_comap_iff.mpr hZ
      exact tendsto_comap_iff.mp (tendsto_dysonSignedRadialCurve_atBot W Z s hh h)

end

end AggarwalHuang
