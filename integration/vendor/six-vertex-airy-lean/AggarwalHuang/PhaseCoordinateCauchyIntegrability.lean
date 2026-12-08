import AggarwalHuang.MeromorphicCurvedHorizontalCauchyIntegrability

/-! # A genuine complex-coordinate bound transfers finite Cauchy L1 to actual curves -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem integrable_curve_cauchy_of_complex_coordinate
    {a b c d L : ℝ} (hcd : c ≤ d) (hL : 0 ≤ L)
    (U V ψ : ℝ → ℂ) (hU : Measurable U) (hV : Measurable V) (hψ : Measurable ψ)
    (hCont : ContinuousOn ψ (Icc c d))
    (hIm : ∀ᵐ r ∂volume.restrict (Icc c d),(ψ r).im ≠ 0)
    (hMero : MeromorphicOn (fun r => (ψ r).im) (uIcc c d))
    (hCoordinate : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,
      ‖(q:ℂ)-ψ r‖ ≤ L*‖U q-V r‖) :
    Integrable (fun p : ℝ × ℝ => (U p.1-V p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  let R := |a|+|b|+1
  have hR : 0 ≤ R := by dsimp only [R];positivity
  have hRange : Icc a b ⊆ Icc (-R) R := by
    intro q hq
    constructor
    · dsimp only [R]
      linarith only [hq.1,neg_abs_le a,abs_nonneg b]
    · dsimp only [R]
      linarith only [hq.2,le_abs_self b,abs_nonneg a]
  let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
  let ν := (volume : Measure ℝ).restrict (Icc c d)
  let F : ℝ × ℝ → ℂ := fun p => if p.1 ∈ Icc a b then (U p.1-V p.2)⁻¹ else 0
  have hFM : Measurable F :=
    (((hU.comp measurable_fst).sub (hV.comp measurable_snd)).inv).piecewise
      ((measurableSet_Icc).preimage measurable_fst) measurable_const
  have hAEIm : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν,(ψ p.2).im ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae hIm
  have hAERange : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν,p.2 ∈ Icc c d :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hDom : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν,‖F p‖ ≤ L*‖(p.1:ℂ)-ψ p.2‖⁻¹ := by
    filter_upwards [hAEIm,hAERange] with p hpIm hpRange
    by_cases hp : p.1 ∈ Icc a b
    · have hNumNZ : (p.1:ℂ)-ψ p.2 ≠ 0 := by
        intro he
        have h := congrArg Complex.im he
        simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub] at h
        exact hpIm (by linarith only [h])
      have hNum : 0 < ‖(p.1:ℂ)-ψ p.2‖ := norm_pos_iff.mpr hNumNZ
      have hC := hCoordinate p.1 hp p.2 hpRange
      have hDen : 0 < ‖U p.1-V p.2‖ := by
        by_contra hn
        have he : ‖U p.1-V p.2‖=0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
        rw [he,mul_zero] at hC
        exact hNum.not_ge hC
      simp only [F,if_pos hp,norm_inv]
      have hDiv : (1:ℝ)/‖U p.1-V p.2‖ ≤ L/‖(p.1:ℂ)-ψ p.2‖ :=
        (div_le_div_iff₀ hDen hNum).mpr (by simpa only [one_mul] using hC)
      simpa only [one_div,div_eq_mul_inv,one_mul] using hDiv
    · simp only [F,if_neg hp,norm_zero]
      exact mul_nonneg hL (inv_nonneg.mpr (norm_nonneg _))
  have hI := integrable_curved_horizontal_cauchy_dominated_of_meromorphic_im hR hcd ψ hψ hCont hIm hMero F
    hFM.aestronglyMeasurable hDom
  have hIBig : IntegrableOn F ((Icc (-R) R) ×ˢ (Icc c d)) ((volume:Measure ℝ).prod volume) := by
    rw [IntegrableOn,←Measure.prod_restrict]
    exact hI
  have hISmall := hIBig.mono_set (Set.prod_mono hRange (Subset.rfl))
  rw [Measure.prod_restrict]
  apply hISmall.congr
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  simp only [F,if_pos hp.1]

end
end AggarwalHuang
