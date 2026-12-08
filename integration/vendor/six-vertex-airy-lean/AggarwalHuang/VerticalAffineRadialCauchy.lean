import AggarwalHuang.CompactParameterCauchyPullback
import AggarwalHuang.MeromorphicCurvedHorizontalCauchyIntegrability
import AggarwalHuang.AffineIntervalProductIntegrability

/-! # A genuine affine vertical segment against a meromorphic radial projection -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem integrable_vertical_curve_cauchy_of_meromorphic_re
    {h a b x : ℝ} (hh : 0 ≤ h) (hab : a ≤ b) (S : ℝ → ℂ)
    (hS : Measurable S) (hSC : ContinuousOn S (Icc a b))
    (hRe : ∀ᵐ r ∂volume.restrict (Icc a b),(S r).re ≠ x)
    (hMero : MeromorphicOn (fun r => (S r).re) (uIcc a b)) :
    Integrable (fun p : ℝ × ℝ => (verticalLinePoint x p.1-S p.2)⁻¹)
      ((volume.restrict (Icc 0 h)).prod (volume.restrict (Icc a b))) := by
  let ψ := fun r => -Complex.I*(S r-(x:ℂ))
  have hψM : Measurable ψ := by unfold ψ;fun_prop
  have hψC : ContinuousOn ψ (Icc a b) := continuousOn_const.mul (hSC.sub continuousOn_const)
  have hIm (r : ℝ) : (ψ r).im=x-(S r).re := by simp [ψ,mul_im]
  have hM : MeromorphicOn (fun r => (ψ r).im) (uIcc a b) := by
    simp_rw [hIm]
    exact (show AnalyticOnNhd ℝ (fun _ : ℝ => x) (uIcc a b) from analyticOnNhd_const).meromorphicOn.sub hMero
  have hAE : ∀ᵐ r ∂volume.restrict (Icc a b),(ψ r).im ≠ 0 := by
    filter_upwards [hRe] with r hr
    rw [hIm]
    exact sub_ne_zero.mpr hr.symm
  have hFull := integrable_curved_horizontal_cauchy_of_meromorphic_im
    (show 0 ≤ h+1 by linarith only [hh]) hab ψ hψM hψC hAE hM
  have hFullOn : IntegrableOn (fun p : ℝ × ℝ => ‖(p.1:ℂ)-ψ p.2‖⁻¹)
      (Icc (-(h+1)) (h+1) ×ˢ Icc a b) (volume.prod volume) := by
    simpa only [Measure.prod_restrict,IntegrableOn] using hFull
  have hSmall := hFullOn.mono_set (show Icc 0 h ×ˢ Icc a b ⊆
      Icc (-(h+1)) (h+1) ×ˢ Icc a b from fun p hp =>
    ⟨⟨by linarith only [hp.1.1,hh],by linarith only [hp.1.2]⟩,hp.2⟩)
  have hNorm (p : ℝ × ℝ) : ‖verticalLinePoint x p.1-S p.2‖=‖(p.1:ℂ)-ψ p.2‖ := by
    have hE : verticalLinePoint x p.1-S p.2=Complex.I*((p.1:ℂ)-ψ p.2) := by
      simp only [ψ,verticalLinePoint]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hE,norm_mul,Complex.norm_I,one_mul]
  have hFM : Measurable (fun p : ℝ × ℝ => (verticalLinePoint x p.1-S p.2)⁻¹) := by
    unfold verticalLinePoint
    fun_prop
  rw [IntegrableOn,←Measure.prod_restrict] at hSmall
  apply hSmall.mono' hFM.aestronglyMeasurable
  exact ae_of_all _ fun p => by rw [norm_inv,hNorm]

theorem integrable_affine_vertical_curve_cauchy_of_meromorphic_re
    {h a b x c d : ℝ} (hh : 0 < h) (hab : a ≤ b) (hcd : c < d)
    (S : ℝ → ℂ) (hS : Measurable S) (hSC : ContinuousOn S (Icc a b))
    (hRe : ∀ᵐ r ∂volume.restrict (Icc a b),(S r).re ≠ x)
    (hMero : MeromorphicOn (fun r => (S r).re) (uIcc a b)) (reverse : Bool) :
    Integrable (fun p : ℝ × ℝ =>
      (verticalLinePoint x (affineIntervalParameter (if reverse then h else 0)
        (if reverse then 0 else h) c d p.1)-S p.2)⁻¹)
      ((volume.restrict (Icc c d)).prod (volume.restrict (Icc a b))) := by
  let y₁ := if reverse then h else 0
  let y₂ := if reverse then 0 else h
  let k := (y₂-y₁)/(d-c)
  have hy : y₁ ≠ y₂ := by cases reverse <;> simp [y₁,y₂,hh.ne,hh.ne']
  have hk : 0 < |k| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hcd.ne'))
  have hMap : MapsTo (affineIntervalParameter y₁ y₂ c d) (Icc c d) (Icc 0 h) := by
    intro p hp
    have h := affineIntervalParameter_mapsTo_uIcc (a:=y₁) (b:=y₂) hcd hp
    cases reverse <;> simpa only [y₁,y₂,Bool.false_eq_true,↓reduceIte,
      uIcc_of_le hh.le,uIcc_of_ge hh.le] using h
  have hI := integrable_vertical_curve_cauchy_of_meromorphic_re hh.le hab S hS hSC hRe hMero
  have hPull := integrable_compact_twoParameter_pullback
    (affineIntervalParameter y₁ y₂ c d) id (fun _ => k) (fun _ => 1)
    measurableSet_Icc measurableSet_Icc
    (fun p _ => hasDerivAt_affineIntervalParameter y₁ y₂ c d p)
    (fun p _ => hasDerivAt_id p)
    (injective_affineIntervalParameter hy hcd.ne).injOn (fun _ _ _ _ h => h)
    hMap (fun _ h => h) hk (fun _ _ => by simp only [mul_one];exact le_rfl)
    (fun p : ℝ × ℝ => (verticalLinePoint x p.1-S p.2)⁻¹)
    (by simpa only [IntegrableOn,Measure.prod_restrict] using hI)
    (by
      apply Measurable.aestronglyMeasurable
      unfold verticalLinePoint affineIntervalParameter
      fun_prop)
  simpa only [IntegrableOn,←Measure.prod_restrict,id_eq,y₁,y₂] using hPull

end
end AggarwalHuang
