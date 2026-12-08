import AggarwalHuang.DysonReflectedCauchyReciprocityFromL1
import AggarwalHuang.DysonSignedSteepPolePair
import AggarwalHuang.DysonReflectedDividedDifferenceChain

/-! # Genuine weighted Cauchy reciprocity permits bounded piecewise C1 velocities -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonContourArc.integrable_cauchy_weight_of_ae_bounded_velocity
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.velocity q‖ ≤ B)
    (hVB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc c d),‖V.velocity q‖ ≤ B)
    (W : ℝ × ℝ → ℂ) (hW : ContinuousOn W ((Icc a b) ×ˢ (Icc c d)))
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))) :
    Integrable (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*W p*(U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  let μ := (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))
  obtain ⟨BU,hBU⟩ := hUB
  obtain ⟨BV,hBV⟩ := hVB
  obtain ⟨BW,hBW⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hW
  have hUW : Integrable U.velocity (volume.restrict (Icc a b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp U.intervalIntegrable_velocity
  have hVW : Integrable V.velocity (volume.restrict (Icc c d)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd enorm_ne_top).mp V.intervalIntegrable_velocity
  have hWI : Integrable W μ := by
    have h : IntegrableOn W ((Icc a b) ×ˢ (Icc c d)) ((volume : Measure ℝ).prod volume) :=
      hW.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rwa [IntegrableOn,←Measure.prod_restrict] at h
  have hM : AEStronglyMeasurable (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*W p) μ :=
    (hUW.aestronglyMeasurable.comp_fst.mul hVW.aestronglyMeasurable.comp_snd).mul hWI.aestronglyMeasurable
  have hMem : ∀ᵐ p : ℝ × ℝ ∂μ,p.1 ∈ Icc a b ∧ p.2 ∈ Icc c d :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hBound : ∀ᵐ p : ℝ × ℝ ∂μ,
      ‖U.velocity p.1*V.velocity p.2*W p‖ ≤ max BU 0*max BV 0*max BW 0 := by
    filter_upwards [hMem,Measure.quasiMeasurePreserving_fst.ae hBU,
      Measure.quasiMeasurePreserving_snd.ae hBV] with p hp hU hV
    rw [norm_mul,norm_mul]
    apply mul_le_mul
    · exact mul_le_mul (hU.trans (le_max_left _ _)) (hV.trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · exact (hBW p hp).trans (le_max_left _ _)
    · exact norm_nonneg _
    · exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  simpa only [mul_comm _ (_⁻¹)] using hBase.mul_bdd hM hBound

theorem DysonContourArc.cauchy_reciprocity_finite_of_ae_bounded_velocity
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.velocity q‖ ≤ B)
    (hVB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc c d),‖V.velocity q‖ ≤ B)
    (H : ℂ → ℂ) (hHU : ContinuousOn H (U.path '' Icc a b))
    (hHV : ContinuousOn H (V.path '' Icc c d))
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNoRestr : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),U.path p.1 ≠ V.path p.2) :
    V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))+
      U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))=
      -V.integral (fun v => U.integral (fun u => dslope H u v)) := by
  let J := (Icc a b) ×ˢ (Icc c d)
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hHU' : ContinuousOn (fun p : ℝ × ℝ => H (U.path p.1)) J :=
    (hHU.comp U.continuousOn_path (mapsTo_image _ _)).comp continuousOn_fst (fun _ hp => hp.1)
  have hHV' : ContinuousOn (fun p : ℝ × ℝ => H (V.path p.2)) J :=
    (hHV.comp V.continuousOn_path (mapsTo_image _ _)).comp continuousOn_snd (fun _ hp => hp.2)
  have hI₁ : Integrable (J.indicator (fun p : ℝ × ℝ =>
      U.velocity p.1*V.velocity p.2*(H (V.path p.2)/(U.path p.1-V.path p.2))))
      ((volume:Measure ℝ).prod volume) := by
    apply (integrable_indicator_iff hJ).mpr
    rw [IntegrableOn,←Measure.prod_restrict]
    simpa only [div_eq_mul_inv,mul_assoc] using
      U.integrable_cauchy_weight_of_ae_bounded_velocity hab hcd V hUB hVB _ hHV' hBase
  have hI₂ : Integrable (J.indicator (fun p : ℝ × ℝ =>
      U.velocity p.1*V.velocity p.2*(H (U.path p.1)/(V.path p.2-U.path p.1))))
      ((volume:Measure ℝ).prod volume) := by
    apply (integrable_indicator_iff hJ).mpr
    rw [IntegrableOn,←Measure.prod_restrict]
    have hI := U.integrable_cauchy_weight_of_ae_bounded_velocity hab hcd V hUB hVB _ hHU'.neg hBase
    apply hI.congr
    exact ae_of_all _ fun p => by
      dsimp only
      rw [show V.path p.2-U.path p.1=-(U.path p.1-V.path p.2) by ring]
      simp only [Pi.neg_def,div_eq_mul_inv,inv_neg]
      ring
  have hNo : ∀ᵐ p : ℝ × ℝ ∂((volume:Measure ℝ).prod volume),p ∈ J → U.path p.1 ≠ V.path p.2 := by
    apply (ae_restrict_iff' hJ).mp
    rw [←Measure.prod_restrict]
    exact hNoRestr
  exact U.cauchy_reciprocity_finite_of_integrable_null_crossings hab hcd V H hI₁ hI₂ hNo

theorem native_reflected_cauchy_reciprocity_finite_of_ae_bounded_velocity
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.velocity q‖ ≤ B)
    (hVB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc c d),‖V.velocity q‖ ≤ B)
    (H : ℂ → ℂ)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hHUS : ContinuousOn H (U.conjugate.path '' Icc a b))
    (hHVS : ContinuousOn H (V.conjugate.path '' Icc c d))
    (hBase : ∀ e f : Bool,Integrable (fun p : ℝ × ℝ =>
      (dysonConjugateIf e (U.path p.1)-dysonConjugateIf f (V.path p.2))⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNo : ∀ e f : Bool,∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),
      dysonConjugateIf e (U.path p.1) ≠ dysonConjugateIf f (V.path p.2)) :
    nativeCauchyReciprocityPair U V H-nativeCauchyReciprocityPair U V.conjugate H-
      nativeCauchyReciprocityPair U.conjugate V H+nativeCauchyReciprocityPair U.conjugate V.conjugate H=
      -nativeReflectedDividedDifferencePair U V H := by
  have hUConjB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.conjugate.velocity q‖ ≤ B := by
    obtain ⟨B,hB⟩ := hUB
    exact ⟨B,hB.mono (fun q h => by simpa only [DysonContourArc.conjugate,Complex.norm_conj] using h)⟩
  have hVConjB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc c d),‖V.conjugate.velocity q‖ ≤ B := by
    obtain ⟨B,hB⟩ := hVB
    exact ⟨B,hB.mono (fun q h => by simpa only [DysonContourArc.conjugate,Complex.norm_conj] using h)⟩
  have hBaseUU := hBase false false
  have hBaseUL := hBase false true
  have hBaseLU := hBase true false
  have hBaseLL := hBase true true
  have hNoUU := hNo false false
  have hNoUL := hNo false true
  have hNoLU := hNo true false
  have hNoLL := hNo true true
  dsimp only [dysonConjugateIf,Bool.false_eq_true] at hBaseUU hBaseUL hBaseLU hBaseLL hNoUU hNoUL hNoLU hNoLL
  have hUU := U.cauchy_reciprocity_finite_of_ae_bounded_velocity hab hcd V hUB hVB H hHU hHV hBaseUU hNoUU
  have hUL := U.cauchy_reciprocity_finite_of_ae_bounded_velocity hab hcd V.conjugate hUB hVConjB H hHU hHVS hBaseUL hNoUL
  have hLU := U.conjugate.cauchy_reciprocity_finite_of_ae_bounded_velocity hab hcd V hUConjB hVB H hHUS hHV hBaseLU hNoLU
  have hLL := U.conjugate.cauchy_reciprocity_finite_of_ae_bounded_velocity hab hcd V.conjugate hUConjB hVConjB H hHUS hHVS hBaseLL hNoLL
  unfold nativeCauchyReciprocityPair nativeReflectedDividedDifferencePair nativeDividedDifferencePair
  linear_combination hUU-hUL-hLU+hLL

end
end AggarwalHuang
