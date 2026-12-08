import AggarwalHuang.DysonHolomorphicDividedDifferencePair
import AggarwalHuang.DysonNativeNinePieceIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Symmetric parameter truncations of genuine native Cauchy pairs -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

def symmetricParameterTruncation (η : ℝ) (F : ℝ×ℝ → ℂ) (p : ℝ×ℝ) : ℂ :=
  if η < |p.1-p.2| then F p else 0

theorem measurableSet_symmetricParameterTruncation (η : ℝ) :
    MeasurableSet {p : ℝ×ℝ | η < |p.1-p.2|} :=
  measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).abs

theorem integrable_symmetricParameterTruncation {μ ν : Measure ℝ} {F : ℝ×ℝ → ℂ}
    (hF : Integrable F (μ.prod ν)) (η : ℝ) :
    Integrable (symmetricParameterTruncation η F) (μ.prod ν) :=
  hF.indicator (measurableSet_symmetricParameterTruncation η)

theorem tendsto_integral_symmetricParameterTruncation {μ ν : Measure ℝ}
    [SFinite μ] [SFinite ν] [NullSingletonClass ν] {F : ℝ×ℝ → ℂ}
    (hF : Integrable F (μ.prod ν)) :
    Tendsto (fun η : ℝ => ∫ p,symmetricParameterTruncation η F p ∂μ.prod ν)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ p,F p ∂μ.prod ν)) := by
  have hNe : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr
    exact ae_of_all _ fun s => ae_iff.mpr (by simp)
  have hB : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ),∀ᵐ p ∂μ.prod ν,
      ‖symmetricParameterTruncation η F p‖ ≤ ‖F p‖ := Eventually.of_forall fun η => ae_of_all _ fun p => by
    by_cases hp : η < |p.1-p.2|
    · simp only [symmetricParameterTruncation,if_pos hp,le_refl]
    · simp only [symmetricParameterTruncation,if_neg hp,norm_zero];exact norm_nonneg _
  apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖F p‖)
    (Eventually.of_forall fun η => (integrable_symmetricParameterTruncation hF η).aestronglyMeasurable)
    hB hF.norm
  filter_upwards [hNe] with p hp
  have hPos : 0 < |p.1-p.2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  have hEv : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ),η < |p.1-p.2| :=
    (eventually_lt_nhds hPos).filter_mono nhdsWithin_le_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [hEv] with η hη
  simp only [symmetricParameterTruncation,if_pos hη]

def nativeTruncatedCauchyPair {a b : ℝ} (U V : DysonContourArc a b) (H : ℂ → ℂ) (η : ℝ) : ℂ :=
  ∫ p,symmetricParameterTruncation η (fun p : ℝ×ℝ =>
    U.velocity p.1*V.velocity p.2*H (V.path p.2)/(U.path p.1-V.path p.2)) p
      ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))

def nativeTruncatedDividedDifferencePair {a b : ℝ} (U V : DysonContourArc a b) (H : ℂ → ℂ) (η : ℝ) : ℂ :=
  ∫ p,symmetricParameterTruncation η (dysonNativeProductKernel U V (dslope H)) p
    ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))

theorem integrable_native_parameter_weight {a b : ℝ} (hab : a ≤ b)
    (U V : DysonContourArc a b) (W : ℝ×ℝ → ℂ)
    (hW : AEStronglyMeasurable W ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))))
    {M : ℝ} (hBound : ∀ p ∈ Icc a b ×ˢ Icc a b,‖W p‖ ≤ M) :
    Integrable (fun p : ℝ×ℝ => U.velocity p.1*V.velocity p.2*W p)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  have hUI := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp U.intervalIntegrable_velocity
  have hVI := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp V.intervalIntegrable_velocity
  have hB : ∀ᵐ p : ℝ×ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)),‖W p‖ ≤ M := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    exact hBound p hp
  have hUV : Integrable (fun p : ℝ × ℝ => U.velocity p.1 * V.velocity p.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := hUI.mul_prod hVI
  exact (hUV.mul_bdd hW hB).congr (ae_of_all _ fun p => by ring)

theorem DysonContourArc.integrable_truncated_cauchy_pair {a b η : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (U V : DysonContourArc a b) (H : ℂ → ℂ)
    (hHV : ContinuousOn H (V.path '' Icc a b))
    (hAvoid : ∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q → U.path p ≠ V.path q) :
    Integrable (symmetricParameterTruncation η (fun p : ℝ×ℝ =>
      U.velocity p.1*V.velocity p.2*H (V.path p.2)/(U.path p.1-V.path p.2)))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
  let J := Icc a b ×ˢ Icc a b
  let A := {p : ℝ×ℝ | η ≤ |p.1-p.2|}
  let W := fun p : ℝ×ℝ => H (V.path p.2)/(U.path p.1-V.path p.2)
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have hU : ContinuousOn (fun p : ℝ×ℝ => U.path p.1) J :=
    U.continuousOn_path.comp continuousOn_fst (fun _ hp => hp.1)
  have hV : ContinuousOn (fun p : ℝ×ℝ => V.path p.2) J :=
    V.continuousOn_path.comp continuousOn_snd (fun _ hp => hp.2)
  have hH : ContinuousOn (fun p : ℝ×ℝ => H (V.path p.2)) J :=
    hHV.comp hV (fun _ hp => mem_image_of_mem _ hp.2)
  have hC : ContinuousOn W (J ∩ A) := by
    apply (hH.mono inter_subset_left).div ((hU.sub hV).mono inter_subset_left)
    intro p hp
    apply sub_ne_zero.mpr (hAvoid p.1 hp.1.1 p.2 hp.1.2 ?_)
    intro he
    have hd := hp.2
    simp only [A,mem_setOf_eq,he,sub_self,abs_zero] at hd
    exact hη.not_ge hd
  have hCompact : IsCompact (J ∩ A) := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  obtain ⟨M,hM⟩ := hCompact.exists_bound_of_continuousOn hC
  have hUP : AEStronglyMeasurable U.path μ := U.continuousOn_path.aestronglyMeasurable measurableSet_Icc
  have hVP : AEStronglyMeasurable V.path μ := V.continuousOn_path.aestronglyMeasurable measurableSet_Icc
  have hHP : AEStronglyMeasurable (fun q => H (V.path q)) μ :=
    (hHV.comp V.continuousOn_path (mapsTo_image _ _)).aestronglyMeasurable measurableSet_Icc
  have hWM : AEStronglyMeasurable (symmetricParameterTruncation η W) (μ.prod μ) :=
    ((hHP.comp_snd.aemeasurable.div (hUP.comp_fst.aemeasurable.sub hVP.comp_snd.aemeasurable)).aestronglyMeasurable).indicator (measurableSet_symmetricParameterTruncation η)
  have hWB (p : ℝ×ℝ) (hp : p ∈ J) : ‖symmetricParameterTruncation η W p‖ ≤ max M 0 := by
    by_cases h : η < |p.1-p.2|
    · rw [symmetricParameterTruncation,if_pos h]
      exact (hM p ⟨hp,h.le⟩).trans (le_max_left _ _)
    · rw [symmetricParameterTruncation,if_neg h,norm_zero]
      exact le_max_right _ _
  have hI := integrable_native_parameter_weight hab U V _ hWM hWB
  have hEq : (fun p : ℝ×ℝ => U.velocity p.1*V.velocity p.2*symmetricParameterTruncation η W p)=
      symmetricParameterTruncation η (fun p : ℝ×ℝ =>
        U.velocity p.1*V.velocity p.2*H (V.path p.2)/(U.path p.1-V.path p.2)) := by
    funext p
    by_cases h : η < |p.1-p.2| <;> simp only [symmetricParameterTruncation,h,if_true,if_false,W,mul_zero]
    ring
  rw [hEq] at hI
  simpa only [restrict_Ioc_eq_restrict_Icc] using hI

end
end AggarwalHuang
