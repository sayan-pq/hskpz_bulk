import AggarwalHuang.DysonFiniteCauchyPhaseCoordinate
import AggarwalHuang.DysonArcCauchyReciprocityCrossings

/-! # Actual finite phase arcs satisfy Cauchy reciprocity through their crossings -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_finite_phase_arc_cauchy_reciprocity_of_meromorphic_phase
    {n : ℕ} (x : Fin n → ℝ) {t a b c d : ℝ} (ht : 0 < t) (E : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hU : Measurable U.path) (hV : Measurable V.path)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hVV : ContinuousOn V.velocity (Icc c d))
    (hUU : ∀ q ∈ Icc a b,0 < (U.path q).im) (hVU : ∀ r ∈ Icc c d,0 < (V.path r).im)
    (offset : ℂ)
    (hPhase : ∀ q ∈ Icc a b,finiteDysonPhase t E x (U.path q)=offset+(q:ℂ))
    (hIm : ∀ᵐ r ∂volume.restrict (Icc c d),(finiteDysonPhase t E x (V.path r)-offset).im ≠ 0)
    (hMero : MeromorphicOn (fun r => (finiteDysonPhase t E x (V.path r)-offset).im) (uIcc c d))
    (H : ℂ → ℂ) (hHU : ContinuousOn H (U.path '' Icc a b))
    (hHV : ContinuousOn H (V.path '' Icc c d)) :
    V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))+
      U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))=
      -V.integral (fun v => U.integral (fun u => dslope H u v)) := by
  let J := (Icc a b) ×ˢ (Icc c d)
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hBase := dyson_finite_ascent_cauchy_integrable_of_meromorphic_phase x ht E hab hcd U.path V.path
    hU hV U.continuousOn_path V.continuousOn_path hUU hVU offset hPhase hIm hMero
  have hBI : IntegrableOn (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹) J
      ((volume:Measure ℝ).prod volume) := by
    rw [IntegrableOn,←Measure.prod_restrict]
    exact hBase
  have hUC : ContinuousOn (fun p : ℝ × ℝ => U.velocity p.1) J :=
    hUV.comp continuousOn_fst (fun _ hp => hp.1)
  have hVC : ContinuousOn (fun p : ℝ × ℝ => V.velocity p.2) J :=
    hVV.comp continuousOn_snd (fun _ hp => hp.2)
  have hHU' : ContinuousOn (fun p : ℝ × ℝ => H (U.path p.1)) J :=
    (hHU.comp U.continuousOn_path (mapsTo_image _ _)).comp continuousOn_fst (fun _ hp => hp.1)
  have hHV' : ContinuousOn (fun p : ℝ × ℝ => H (V.path p.2)) J :=
    (hHV.comp V.continuousOn_path (mapsTo_image _ _)).comp continuousOn_snd (fun _ hp => hp.2)
  have hI₁ : Integrable (J.indicator (fun p : ℝ × ℝ =>
      U.velocity p.1*V.velocity p.2*(H (V.path p.2)/(U.path p.1-V.path p.2))))
      ((volume:Measure ℝ).prod volume) := by
    apply (integrable_indicator_iff hJ).mpr
    apply (hBI.mul_continuousOn ((hUC.mul hVC).mul hHV') (isCompact_Icc.prod isCompact_Icc)).congr
    exact ae_of_all _ fun p => by dsimp only [Pi.mul_apply];simp only [div_eq_mul_inv];ring
  have hI₂ : Integrable (J.indicator (fun p : ℝ × ℝ =>
      U.velocity p.1*V.velocity p.2*(H (U.path p.1)/(V.path p.2-U.path p.1))))
      ((volume:Measure ℝ).prod volume) := by
    apply (integrable_indicator_iff hJ).mpr
    have hNeg : IntegrableOn (fun p : ℝ × ℝ => -(U.path p.1-V.path p.2)⁻¹) J
        ((volume:Measure ℝ).prod volume) := hBI.neg
    apply (hNeg.mul_continuousOn ((hUC.mul hVC).mul hHU') (isCompact_Icc.prod isCompact_Icc)).congr
    exact ae_of_all _ fun p => by
      dsimp only [Pi.mul_apply,Pi.neg_apply]
      rw [show V.path p.2-U.path p.1=-(U.path p.1-V.path p.2) by ring]
      simp only [div_eq_mul_inv,inv_neg]
      ring
  have hNoRestr : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),
      U.path p.1 ≠ V.path p.2 := by
    have hIm' : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),
        (finiteDysonPhase t E x (V.path p.2)-offset).im ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae hIm
    have hMem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),p.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hIm',hMem] with p hp hq
    intro he
    apply hp
    have h := hPhase p.1 hq
    rw [he] at h
    rw [h]
    simp only [add_sub_cancel_left,Complex.ofReal_im]
  have hNo : ∀ᵐ p : ℝ × ℝ ∂((volume:Measure ℝ).prod volume),p ∈ J → U.path p.1 ≠ V.path p.2 := by
    apply (ae_restrict_iff' hJ).mp
    rw [←Measure.prod_restrict]
    exact hNoRestr
  exact U.cauchy_reciprocity_finite_of_integrable_null_crossings hab hcd V H hI₁ hI₂ hNo

end
end AggarwalHuang
