import AggarwalHuang.InverseHeightLinearization
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise slope bounds from almost-everywhere admissibility
-/

namespace AggarwalHuang

open MeasureTheory Set

noncomputable section

theorem inverseHeightPartialY_eq_fderiv {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    inverseHeightPartialY F p = fderiv ℝ F p (0,1) := by
  have hCoord : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hF.hasFDerivAt.comp_hasDerivAt p.2 hCoord).deriv

theorem continuousOn_inverseHeightPartialY {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω) : ContinuousOn (inverseHeightPartialY F) Ω := by
  have hD : ContinuousOn (fun p => fderiv ℝ F p (0,1)) Ω :=
    (hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const
  exact hD.congr (fun p hp => inverseHeightPartialY_eq_fderiv
    ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)))

theorem continuousOn_lower_bound_of_ae {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f Ω) {c : ℝ}
    (hAE : ∀ᵐ p ∂volume.restrict Ω, c ≤ f p) : ∀ p ∈ Ω, c ≤ f p := by
  have hEq : (fun p => max c (f p)) =ᵐ[volume.restrict Ω] f := hAE.mono (fun _ h => max_eq_right h)
  have hMax : ContinuousOn (fun p => max c (f p)) Ω := fun p hp =>
    continuousWithinAt_const.max (hf p hp)
  have hPoint := Measure.eqOn_open_of_ae_eq hEq hΩ hMax hf
  intro p hp
  exact max_eq_right_iff.mp (hPoint hp)

theorem inverseHeight_slope_lower_of_ae_admissible {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω) {ε : ℝ}
    (hAE : ∀ᵐ p ∂volume.restrict Ω, ε < -inverseHeightPartialY F p) :
    ∀ p ∈ Ω, ε ≤ |inverseHeightPartialY F p| := by
  have hLower := continuousOn_lower_bound_of_ae hΩ (continuousOn_inverseHeightPartialY hΩ hF).neg
    (hAE.mono fun _ h => h.le)
  intro p hp
  exact (hLower p hp).trans (neg_le_abs _)

end

end AggarwalHuang
