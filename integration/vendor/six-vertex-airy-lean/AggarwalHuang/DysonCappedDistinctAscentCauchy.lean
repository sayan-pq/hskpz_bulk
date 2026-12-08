import AggarwalHuang.DysonCappedDistinctAscentAvoidance
import AggarwalHuang.VerticalAffineRadialCauchy

/-! # Genuine finite Cauchy L1 for two actual capped distinct-source ascent arms -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_distinct_capped_radial_ascent_cauchy_integrable_and_ae_avoids
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r₁ r₂ T : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hLeft₁ : Tendsto (fun p => (S₁ p).re) atBot atBot)
    (hRight₁ : Tendsto (fun p => (S₁ p).re) atTop atTop)
    (hLeft₂ : Tendsto (fun p => (S₂ p).re) atBot atBot)
    (hRight₂ : Tendsto (fun p => (S₂ p).re) atTop atTop)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (GA GB : VerticalGraph)
    (C₁ : DysonRealCappedFarArcPair S₁ GA GB r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GB GA r₂ T) (left : Bool)
    (hCapReal : (S₁ (if left then -T else T)).re ≠ (S₂ (if left then -T else T)).re)
    (e f : Bool) :
    let μ₁ := volume.restrict (Icc (if left then -T-1 else r₁) (if left then -r₁ else T+1))
    let μ₂ := volume.restrict (Icc (if left then -T-1 else r₂) (if left then -r₂ else T+1))
    Integrable (fun p : ℝ × ℝ =>
      (dysonConjugateIf e ((C₁.selectArc left).path p.1)-
        dysonConjugateIf f ((C₂.selectArc left).path p.2))⁻¹) (μ₁.prod μ₂) ∧
      (∀ᵐ q ∂μ₂,∀ p ∈ Icc (if left then -T-1 else r₁) (if left then -r₁ else T+1),
        dysonConjugateIf e ((C₁.selectArc left).path p) ≠
          dysonConjugateIf f ((C₂.selectArc left).path q)) ∧
      (∀ᵐ p ∂μ₁,∀ q ∈ Icc (if left then -T-1 else r₂) (if left then -r₂ else T+1),
        dysonConjugateIf e ((C₁.selectArc left).path p) ≠
          dysonConjugateIf f ((C₂.selectArc left).path q)) ∧
      ∀ᵐ p : ℝ × ℝ ∂μ₁.prod μ₂,
        dysonConjugateIf e ((C₁.selectArc left).path p.1) ≠
          dysonConjugateIf f ((C₂.selectArc left).path p.2) := by
  intro μ₁ μ₂
  let J₁ := dysonClosedCappedFarInterval r₁ T left
  let J₂ := dysonClosedCappedFarInterval r₂ T left
  let R₁ := dysonClosedRadialArmInterval r₁ T left
  let R₂ := dysonClosedRadialArmInterval r₂ T left
  let A := dysonClosedFarCapInterval T left
  let U := (C₁.selectArc left).path
  let V := (C₂.selectArc left).path
  have hJ₁ : MeasurableSet J₁ := by cases left <;> exact measurableSet_Icc
  have hJ₂ : MeasurableSet J₂ := by cases left <;> exact measurableSet_Icc
  have hR₁ : MeasurableSet R₁ := measurableSet_dysonClosedRadialArmInterval r₁ T left
  have hR₂ : MeasurableSet R₂ := measurableSet_dysonClosedRadialArmInterval r₂ T left
  have hA : MeasurableSet A := by cases left <;> exact measurableSet_Icc
  have hProj₁ := dyson_closed_radial_arm_real_projection x ht hv₁ hMass₁ S₁ hS₁ hUpper₁ hPhase₁
    hLeft₁ hRight₁ hr₁ C₁.order left (S₂ (if left then -T else T)).re
  have hProj₂ := dyson_closed_radial_arm_real_projection x ht hv₂ hMass₂ S₂ hS₂ hUpper₂ hPhase₂
    hLeft₂ hRight₂ hr₂ C₂.order left (S₁ (if left then -T else T)).re
  have hRR : IntegrableOn (fun p : ℝ × ℝ => (U p.1-V p.2)⁻¹) (R₁ ×ˢ R₂) (volume.prod volume) := by
    have h := dyson_distinct_radial_arms_cauchy_integrable x ht hv₁ hv₂ hMass₁ hMass₂ hObs
      S₁ S₂ hS₁ hS₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hr₁ C₁.order hr₂ C₂.order left left
    rw [Measure.prod_restrict] at h
    apply h.congr
    filter_upwards [ae_restrict_mem (hR₁.prod hR₂)] with p hp
    rw [show U p.1=S₁ p.1 from C₁.selectArc_radial_path left _ hp.1,
      show V p.2=S₂ p.2 from C₂.selectArc_radial_path left _ hp.2]
  have hCRbase : Integrable (fun p : ℝ × ℝ => (dysonFarVerticalCapPath S₁ T left p.1-S₂ p.2)⁻¹)
      ((volume.restrict A).prod (volume.restrict R₂)) := by
    cases left
    · exact integrable_affine_vertical_curve_cauchy_of_meromorphic_re (hUpper₁ T) C₂.order
        (by linarith : T < T+1) S₂ hS₂.measurable hS₂.continuousOn hProj₂.2.2 hProj₂.1 true
    · exact integrable_affine_vertical_curve_cauchy_of_meromorphic_re (hUpper₁ (-T)) (neg_le_neg C₂.order)
        (by linarith : -T-1 < -T) S₂ hS₂.measurable hS₂.continuousOn hProj₂.2.2 hProj₂.1 false
  have hCR : IntegrableOn (fun p : ℝ × ℝ => (U p.1-V p.2)⁻¹) (A ×ˢ R₂) (volume.prod volume) := by
    rw [Measure.prod_restrict] at hCRbase
    apply hCRbase.congr
    filter_upwards [ae_restrict_mem (hA.prod hR₂)] with p hp
    rw [show U p.1=dysonFarVerticalCapPath S₁ T left p.1 from C₁.selectArc_cap_path left _ hp.1,
      show V p.2=S₂ p.2 from C₂.selectArc_radial_path left _ hp.2]
  have hRCbase : Integrable (fun p : ℝ × ℝ => (dysonFarVerticalCapPath S₂ T left p.1-S₁ p.2)⁻¹)
      ((volume.restrict A).prod (volume.restrict R₁)) := by
    cases left
    · exact integrable_affine_vertical_curve_cauchy_of_meromorphic_re (hUpper₂ T) C₁.order
        (by linarith : T < T+1) S₁ hS₁.measurable hS₁.continuousOn hProj₁.2.2 hProj₁.1 true
    · exact integrable_affine_vertical_curve_cauchy_of_meromorphic_re (hUpper₂ (-T)) (neg_le_neg C₁.order)
        (by linarith : -T-1 < -T) S₁ hS₁.measurable hS₁.continuousOn hProj₁.2.2 hProj₁.1 false
  have hRC : IntegrableOn (fun p : ℝ × ℝ => (U p.1-V p.2)⁻¹) (R₁ ×ˢ A) (volume.prod volume) := by
    have h := hRCbase.swap.neg
    rw [Measure.prod_restrict] at h
    apply h.congr
    filter_upwards [ae_restrict_mem (hR₁.prod hA)] with p hp
    rw [show U p.1=S₁ p.1 from C₁.selectArc_radial_path left _ hp.1,
      show V p.2=dysonFarVerticalCapPath S₂ T left p.2 from C₂.selectArc_cap_path left _ hp.2]
    change -(dysonFarVerticalCapPath S₂ T left p.2-S₁ p.1)⁻¹=_
    rw [neg_inv,neg_sub]
  have hCC : IntegrableOn (fun p : ℝ × ℝ => (U p.1-V p.2)⁻¹) (A ×ˢ A) (volume.prod volume) := by
    have hCont₁ : Continuous (fun p : ℝ × ℝ => dysonFarVerticalCapPath S₁ T left p.1) :=
      (continuous_dysonFarVerticalCapPath S₁ T left).comp continuous_fst
    have hCont₂ : Continuous (fun p : ℝ × ℝ => dysonFarVerticalCapPath S₂ T left p.2) :=
      (continuous_dysonFarVerticalCapPath S₂ T left).comp continuous_snd
    have hNo (p : ℝ × ℝ) : dysonFarVerticalCapPath S₁ T left p.1 ≠ dysonFarVerticalCapPath S₂ T left p.2 := by
      intro he
      exact hCapReal (by simpa only [dysonFarVerticalCapPath_re] using congrArg Complex.re he)
    have hCont := (hCont₁.sub hCont₂).inv₀ (fun p => sub_ne_zero.mpr (hNo p))
    have hCompact : IsCompact (A ×ˢ A) := by cases left <;> exact isCompact_Icc.prod isCompact_Icc
    have h : IntegrableOn (fun p : ℝ × ℝ =>
        (dysonFarVerticalCapPath S₁ T left p.1-dysonFarVerticalCapPath S₂ T left p.2)⁻¹)
        (A ×ˢ A) (volume.prod volume) := hCont.continuousOn.integrableOn_compact hCompact
    apply h.congr
    filter_upwards [ae_restrict_mem (hA.prod hA)] with p hp
    rw [show U p.1=dysonFarVerticalCapPath S₁ T left p.1 from C₁.selectArc_cap_path left _ hp.1,
      show V p.2=dysonFarVerticalCapPath S₂ T left p.2 from C₂.selectArc_cap_path left _ hp.2]
  have hOrd : IntegrableOn (fun p : ℝ × ℝ => (U p.1-V p.2)⁻¹) (J₁ ×ˢ J₂) (volume.prod volume) := by
    rw [show J₁=A ∪ R₁ from dysonClosedCappedFarInterval_eq_union C₁.order left,
      show J₂=A ∪ R₂ from dysonClosedCappedFarInterval_eq_union C₂.order left,
      union_prod,prod_union,prod_union]
    exact integrableOn_union.mpr ⟨integrableOn_union.mpr ⟨hCC,hCR⟩,
      integrableOn_union.mpr ⟨hRC,hRR⟩⟩
  have hAvoid₂ := dyson_distinct_capped_radial_ascent_ae_avoids_whole_arc x ht hv₁ hv₂ hMass₁ hMass₂
    hObs S₁ S₂ hS₁ hS₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hLeft₁ hRight₁ hLeft₂ hRight₂
    hr₁ hr₂ GA GB C₁ C₂ left hCapReal e f
  have hAvoid₁ := dyson_distinct_capped_radial_ascent_ae_avoids_whole_arc x ht hv₂ hv₁ hMass₂ hMass₁
    hObs.symm S₂ S₁ hS₂ hS₁ hUpper₂ hUpper₁ hPhase₂ hPhase₁ hLeft₂ hRight₂ hLeft₁ hRight₁
    hr₂ hr₁ GB GA C₂ C₁ left hCapReal.symm f e
  have hOrdAvoid := dyson_distinct_capped_radial_ascent_ae_avoids_whole_arc x ht hv₁ hv₂ hMass₁ hMass₂
    hObs S₁ S₂ hS₁ hS₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hLeft₁ hRight₁ hLeft₂ hRight₂
    hr₁ hr₂ GA GB C₁ C₂ left hCapReal false false
  have hPair : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict J₁).prod (volume.restrict J₂),U p.1 ≠ V p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hOrdAvoid,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hJ₁)] with p hp hpMem
    exact hp p.1 hpMem
  have hSignedPair : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict J₁).prod (volume.restrict J₂),
      dysonConjugateIf e (U p.1) ≠ dysonConjugateIf f (V p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hAvoid₂,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hJ₁)] with p hp hpMem
    exact hp p.1 hpMem
  have hUC : ContinuousOn (fun p : ℝ × ℝ => dysonConjugateIf e (U p.1)) (J₁ ×ˢ J₂) :=
    (continuous_dysonConjugateIf e).comp_continuousOn
      ((C₁.continuousOn_selectArc_path left).comp continuous_fst.continuousOn (fun _ hp => hp.1))
  have hVC : ContinuousOn (fun p : ℝ × ℝ => dysonConjugateIf f (V p.2)) (J₁ ×ˢ J₂) :=
    (continuous_dysonConjugateIf f).comp_continuousOn
      ((C₂.continuousOn_selectArc_path left).comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have hM : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (dysonConjugateIf e (U p.1)-dysonConjugateIf f (V p.2))⁻¹)
      ((volume.prod volume).restrict (J₁ ×ˢ J₂)) :=
    ((hUC.aemeasurable (hJ₁.prod hJ₂)).sub (hVC.aemeasurable (hJ₁.prod hJ₂))).inv.aestronglyMeasurable
  rw [IntegrableOn,←Measure.prod_restrict] at hOrd
  rw [←Measure.prod_restrict] at hM
  have hSigned := hOrd.norm.mono' hM (by
    filter_upwards [hPair,Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hJ₁),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hJ₂)] with p hp hp₁ hp₂
    simpa only [norm_inv] using inv_norm_sub_dysonConjugateIf_le
      (C₁.selectArc_weak_upper left p.1 hp₁) (C₂.selectArc_weak_upper left p.2 hp₂) hp e f)
  have hJEq₁ : J₁=Icc (if left then -T-1 else r₁) (if left then -r₁ else T+1) := by cases left <;> rfl
  have hJEq₂ : J₂=Icc (if left then -T-1 else r₂) (if left then -r₂ else T+1) := by cases left <;> rfl
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [μ₁,μ₂,hJEq₁,hJEq₂,U,V] using hSigned
  · simpa only [μ₂,←hJEq₁,←hJEq₂] using hAvoid₂
  · have h := hAvoid₁.mono (fun _ hp q hq => (hp q hq).symm)
    simpa only [μ₁,←hJEq₁,←hJEq₂] using h
  · simpa only [μ₁,μ₂,hJEq₁,hJEq₂,U,V] using hSignedPair

end
end AggarwalHuang
