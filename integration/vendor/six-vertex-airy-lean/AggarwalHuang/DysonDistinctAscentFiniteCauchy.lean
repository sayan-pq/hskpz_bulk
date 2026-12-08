import AggarwalHuang.DysonFiniteCauchyPhaseCoordinate
import AggarwalHuang.DysonCrossObservationPhaseRegularity

/-! # Actual distinct-observation ascent arcs have finite Cauchy L1 through all crossings -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_distinct_ascent_finite_cauchy_integrable_and_ae_noncollision
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b c d : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    let U := positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁)
    let V := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
    Integrable (fun p : ℝ × ℝ => (U p.1-V p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) ∧
      (∀ᵐ r ∂volume.restrict (Icc c d),∀ q : ℝ,0 < q → U q ≠ V r) ∧
      ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),U p.1 ≠ V p.2 := by
  intro U V
  let offset := finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)
  obtain ⟨_hψ,_hψC,hMero,hIm⟩ := dyson_cross_observation_ascent_phase_regularity x ht hv₂ hMass₂
    hObs offset Z hZUpper hZPhase hc hcd
  have hUC : ContinuousOn U (Icc a b) :=
    (continuousOn_positiveCurveExtension_Ioi W (stieltjesSpectralPoint u₁ v₁)).mono (fun q hq => ha.trans_le hq.1)
  have hVC : ContinuousOn V (Icc c d) :=
    (continuousOn_positiveCurveExtension_Ioi Z (stieltjesSpectralPoint u₂ v₂)).mono (fun r hr => hc.trans_le hr.1)
  have hUU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (U q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [U,positiveCurveExtension_of_pos W _ hq0] using hWUpper ⟨q,hq0⟩
  have hVU (r : ℝ) (hr : r ∈ Icc c d) : 0 < (V r).im := by
    have hr0 := hc.trans_le hr.1
    simpa only [V,positiveCurveExtension_of_pos Z _ hr0] using hZUpper ⟨r,hr0⟩
  have hPhase (q : ℝ) (hq : 0 < q) :
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (U q)=offset+(q:ℂ) := by
    rw [show U q=W ⟨q,hq⟩ from positiveCurveExtension_of_pos W _ hq]
    exact hWPhase ⟨q,hq⟩
  have hI := dyson_finite_ascent_cauchy_integrable_of_meromorphic_phase x ht _ hab hcd U V
    (measurable_positiveComplexCurveExtension W _) (measurable_positiveComplexCurveExtension Z _)
    hUC hVC hUU hVU offset (fun q hq => hPhase q (ha.trans_le hq.1)) hIm hMero
  have hStrong : ∀ᵐ r ∂volume.restrict (Icc c d),∀ q : ℝ,0 < q → U q ≠ V r := by
    filter_upwards [hIm] with r hr
    intro q hq he
    apply hr
    have h := hPhase q hq
    rw [he] at h
    rw [h]
    simp only [add_sub_cancel_left,Complex.ofReal_im]
  have hPair : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),U p.1 ≠ V p.2 := by
    let offset₂ := finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)
    obtain ⟨_hψW,_hψWC,_hMeroW,hImW⟩ := dyson_cross_observation_ascent_phase_regularity x ht hv₁ hMass₁
      hObs.symm offset₂ W hWUpper hWPhase ha hab
    have hImW' : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (U p.1)-offset₂).im ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae hImW
    have hMem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),p.2 ∈ Icc c d :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc)
    filter_upwards [hImW',hMem] with p hp hr
    intro he
    apply hp
    have hr0 := hc.trans_le hr.1
    have hZP : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (V p.2)=offset₂+(p.2:ℂ) := by
      rw [show V p.2=Z ⟨p.2,hr0⟩ from positiveCurveExtension_of_pos Z _ hr0]
      exact hZPhase ⟨p.2,hr0⟩
    change (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (U p.1)-offset₂).im=0
    rw [he,hZP]
    simp only [add_sub_cancel_left,Complex.ofReal_im]
  exact ⟨hI,hStrong,hPair⟩

end
end AggarwalHuang
