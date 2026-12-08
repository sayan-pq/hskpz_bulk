import AggarwalHuang.MonotoneGraphPlanarPole
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A derivative bound supplies the shifted planar-pole comparison -/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem exists_planar_pole_majorant_of_deriv_near_I {a b : ℝ} (hab : a ≤ b)
    (F V : ℝ → ℂ) (hD : ∀ q ∈ Icc a b,HasDerivAt F (V q) q)
    (hV : ∀ q ∈ Icc a b,‖V q-I‖ ≤ (3/4:ℝ)) :
    ∃ α β : ℝ,∀ p : ℝ,∀ q ∈ Icc a b,
      Real.sqrt ((p-α)^2+(q-β)^2) ≤ 13*‖(p:ℂ)-F q‖ := by
  let X (q : ℝ) := (F q).re
  let Y (q : ℝ) := (F q).im
  have hDX (q : ℝ) (hq : q ∈ Icc a b) : HasDerivAt X (V q).re q :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt q (hD q hq)
  have hDY (q : ℝ) (hq : q ∈ Icc a b) : HasDerivAt Y (V q).im q :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt q (hD q hq)
  have hXBound (q : ℝ) (hq : q ∈ Icc a b) : |(V q).re| ≤ 2 := by
    have h := (Complex.abs_re_le_norm (V q-I)).trans (hV q hq)
    simp only [Complex.sub_re,Complex.I_re,sub_zero] at h
    linarith only [h]
  have hYBound (q : ℝ) (hq : q ∈ Icc a b) : 1/4 ≤ (V q).im := by
    have h := (Complex.abs_im_le_norm (V q-I)).trans (hV q hq)
    simp only [Complex.sub_im,Complex.I_im] at h
    linarith only [(abs_le.mp h).1]
  have hY : ContinuousOn Y (Icc a b) := fun q hq => (hDY q hq).continuousAt.continuousWithinAt
  have hX : ∀ q ∈ Icc a b,∀ r ∈ Icc a b,|X q-X r| ≤ 2*|q-r| := by
    intro q hq r hr
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hDX z hz).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using hXBound z hz)
      (convex_Icc a b) hr hq
    simpa only [Real.norm_eq_abs] using h
  have hGrowth : ∀ r ∈ Icc a b,∀ q ∈ Icc a b,r ≤ q → (q-r)/4 ≤ Y q-Y r := by
    intro r hr q hq hrq
    let G (z : ℝ) := Y z-z/4
    have hDG (z : ℝ) (hz : z ∈ Icc a b) : HasDerivAt G ((V z).im-1/4) z :=
      (hDY z hz).sub ((hasDerivAt_id z).div_const 4)
    have hMono : MonotoneOn G (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (fun z hz => (hDG z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hDG z (interior_subset hz)).hasDerivWithinAt)
      intro z hz
      exact sub_nonneg.mpr (hYBound z (interior_subset hz))
    have h := hMono hr hq hrq
    dsimp only [G] at h
    linarith only [h]
  obtain ⟨α,β,hPole⟩ := exists_monotone_graph_planar_pole_majorant hab X Y hY hX hGrowth
  refine ⟨α,β,fun p q hq => ?_⟩
  have h := hPole p q hq
  simpa only [X,Y,Complex.re_add_im] using h

end
end AggarwalHuang
