import AggarwalHuang.DysonNativeSymmetricCauchyTruncation
import AggarwalHuang.DysonReflectedDividedDifferenceChain

/-! # Exact truncated Cauchy reciprocity and its genuine divided-difference limit -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem nativeTruncatedDividedDifferencePair_eq_neg_cauchy_pair
    {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) (U V : DysonContourArc a b) (H : ℂ → ℂ)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc a b))
    (hAvoid : ∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q → U.path p ≠ V.path q) :
    nativeTruncatedDividedDifferencePair U V H η=
      -nativeTruncatedCauchyPair U V H η-nativeTruncatedCauchyPair V U H η := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let A := symmetricParameterTruncation η (fun p : ℝ×ℝ =>
    U.velocity p.1*V.velocity p.2*H (V.path p.2)/(U.path p.1-V.path p.2))
  let B := symmetricParameterTruncation η (fun p : ℝ×ℝ =>
    V.velocity p.1*U.velocity p.2*H (U.path p.2)/(V.path p.1-U.path p.2))
  have hAI : Integrable A (μ.prod μ) := U.integrable_truncated_cauchy_pair hab hη V H hHV hAvoid
  have hBI : Integrable B (μ.prod μ) := V.integrable_truncated_cauchy_pair hab hη U H hHU
    (fun p hp q hq hpq => (hAvoid q hq p hp (Ne.symm hpq)).symm)
  have hBS : Integrable (fun p : ℝ×ℝ => B p.swap) (μ.prod μ) := hBI.swap
  have hEq : symmetricParameterTruncation η (dysonNativeProductKernel U V (dslope H)) =ᵐ[μ.prod μ]
      (fun p => -(A p+B p.swap)) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    by_cases h : η < |p.1-p.2|
    · have hpq : p.1 ≠ p.2 := by intro he;rw [he,sub_self,abs_zero] at h;linarith only [hη,h]
      have hUV := hAvoid p.1 ⟨hp.1.1.le,hp.1.2⟩ p.2 ⟨hp.2.1.le,hp.2.2⟩ hpq
      have h' : η < |p.2-p.1| := by simpa only [abs_sub_comm] using h
      simp only [A,B,symmetricParameterTruncation,Prod.swap,if_pos h,if_pos h',dysonNativeProductKernel]
      rw [dslope_of_ne _ (Ne.symm hUV),slope_def_field]
      field_simp [sub_ne_zero.mpr hUV,sub_ne_zero.mpr (Ne.symm hUV)]
      ring
    · have h' : ¬η < |p.2-p.1| := by simpa only [abs_sub_comm] using h
      simp only [A,B,symmetricParameterTruncation,Prod.swap,if_neg h,if_neg h',zero_add,neg_zero]
  change (∫ p,symmetricParameterTruncation η (dysonNativeProductKernel U V (dslope H)) p ∂μ.prod μ)=_
  rw [integral_congr_ae hEq,integral_neg,integral_add hAI hBS,integral_prod_swap]
  change -((∫ p,A p ∂μ.prod μ)+(∫ p,B p ∂μ.prod μ))=-(∫ p,A p ∂μ.prod μ)-(∫ p,B p ∂μ.prod μ)
  ring

theorem DysonContourArc.integrable_dividedDifference_product_on_open
    {a b : ℝ} (hab : a ≤ b) (U V : DysonContourArc a b) {H : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hH : DifferentiableOn ℂ H S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc a b ⊆ S) :
    Integrable (dysonNativeProductKernel U V (dslope H))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
  classical
  let J := S ×ˢ S
  let K : ℂ × ℂ → ℂ := J.piecewise (fun p => dslope H p.1 p.2) 0
  have hJoint := continuousOn_joint_dslope_of_differentiableOn hS hH
  have hKM : Measurable K := hJoint.measurable_piecewise continuousOn_const (hS.measurableSet.prod hS.measurableSet)
  have hKOn : ContinuousOn K J := hJoint.congr (fun p hp => piecewise_eq_of_mem J _ _ hp)
  have hPath : ContinuousOn (fun p : ℝ×ℝ => (U.path p.1,V.path p.2)) (Icc a b ×ˢ Icc a b) := by
    have h₁ : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc a b ×ˢ Icc a b) (Icc a b) := fun _ hp => hp.1
    have h₂ : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Icc a b ×ˢ Icc a b) (Icc a b) := fun _ hp => hp.2
    exact (U.continuousOn_path.comp continuousOn_fst h₁).prodMk
      (V.continuousOn_path.comp continuousOn_snd h₂)
  have hMaps : MapsTo (fun p : ℝ×ℝ => (U.path p.1,V.path p.2)) (Icc a b ×ˢ Icc a b) J :=
    fun p hp => ⟨hU (mem_image_of_mem _ hp.1),hV (mem_image_of_mem _ hp.2)⟩
  have hI := U.integrable_product_of_parameter_continuous_kernel hab hab V K hKM (hKOn.comp hPath hMaps)
  have hProd : Integrable (fun p : ℝ×ℝ => U.velocity p.1*V.velocity p.2*K (U.path p.1,V.path p.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mp hI
  have hSame : (fun p : ℝ×ℝ => U.velocity p.1*V.velocity p.2*K (U.path p.1,V.path p.2)) =ᵐ[
      (volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))] dysonNativeProductKernel U V (dslope H) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    dsimp only [dysonNativeProductKernel,K]
    rw [piecewise_eq_of_mem J _ _ ⟨hU (mem_image_of_mem _ hp.1),hV (mem_image_of_mem _ hp.2)⟩]
  simpa only [restrict_Ioc_eq_restrict_Icc] using hProd.congr hSame

theorem nativeDividedDifferencePair_eq_product_of_integrable
    {a b : ℝ} (hab : a ≤ b) (U V : DysonContourArc a b) (H : ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V (dslope H))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)))) :
    nativeDividedDifferencePair U V H=
      ∫ p,dysonNativeProductKernel U V (dslope H) p
        ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)) := by
  let F := dysonNativeProductKernel U V (dslope H)
  have hSwap : Integrable (dysonNativeProductKernel V U (fun v u => dslope H u v))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    apply hI.swap.congr
    exact ae_of_all _ fun p => by dsimp only [Function.comp_def,dysonNativeProductKernel,Prod.swap];ring
  change V.integral (fun v => U.integral (fun u => dslope H u v))=_
  rw [V.double_integral_eq_product U hab hab _ hSwap]
  calc
    _ = ∫ p,F p.swap ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by dsimp only [F,dysonNativeProductKernel,Prod.swap];ring
    _ = _ := integral_prod_swap F

theorem tendsto_nativeTruncatedDividedDifferencePair
    {a b : ℝ} (hab : a ≤ b) (U V : DysonContourArc a b) {H : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hH : DifferentiableOn ℂ H S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc a b ⊆ S) :
    Tendsto (nativeTruncatedDividedDifferencePair U V H) (𝓝[>] (0:ℝ))
      (𝓝 (nativeDividedDifferencePair U V H)) := by
  have hI := U.integrable_dividedDifference_product_on_open hab V hS hH hU hV
  rw [nativeDividedDifferencePair_eq_product_of_integrable hab U V H hI]
  exact tendsto_integral_symmetricParameterTruncation hI

end
end AggarwalHuang
