import AggarwalHuang.NearVerticalCurvePlanarPole

/-! # A transverse complex curve crosses the real axis at most once -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem strictMonoOn_im_of_deriv_near_I {a b : ℝ} (F : ℝ → ℂ)
    (hD : ∀ q ∈ Icc a b,∃ V : ℂ,HasDerivAt F V q ∧ ‖V-I‖ ≤ (3/4:ℝ)) :
    StrictMonoOn (fun q => (F q).im) (Icc a b) := by
  have hDI (q : ℝ) (hq : q ∈ Icc a b) :
      HasDerivAt (fun r => (F r).im) (deriv F q).im q := by
    obtain ⟨V,hV,hB⟩ := hD q hq
    rw [hV.deriv]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt q hV
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (fun q hq => (hDI q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hDI q (interior_subset hq)).hasDerivWithinAt)
  intro q hq
  obtain ⟨V,hV,hB⟩ := hD q (interior_subset hq)
  rw [hV.deriv]
  have h := (Complex.abs_im_le_norm (V-I)).trans hB
  simp only [Complex.sub_im,Complex.I_im] at h
  linarith only [(abs_le.mp h).1]

theorem subsingleton_real_axis_crossings_of_deriv_near_I {a b : ℝ} (F : ℝ → ℂ)
    (hD : ∀ q ∈ Icc a b,∃ V : ℂ,HasDerivAt F V q ∧ ‖V-I‖ ≤ (3/4:ℝ)) :
    Set.Subsingleton {q | q ∈ Icc a b ∧ (F q).im=0} := by
  intro q hq r hr
  exact (strictMonoOn_im_of_deriv_near_I F hD).injOn hq.1 hr.1 (hq.2.trans hr.2.symm)

theorem countable_real_axis_crossings_of_deriv_near_I {a b : ℝ} (F : ℝ → ℂ)
    (hD : ∀ q ∈ Icc a b,∃ V : ℂ,HasDerivAt F V q ∧ ‖V-I‖ ≤ (3/4:ℝ)) :
    Set.Countable {q | q ∈ Icc a b ∧ ∃ p : ℝ,(p:ℂ)=F q} := by
  apply (subsingleton_real_axis_crossings_of_deriv_near_I F hD).countable.mono
  intro q hq
  obtain ⟨p,hp⟩ := hq.2
  exact ⟨hq.1,by rw [←hp];simp⟩

end
end AggarwalHuang
