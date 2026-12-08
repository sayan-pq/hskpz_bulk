import AggarwalHuang.DysonArcProductIntegrability
import AggarwalHuang.VerticalContourDoublePole

/-! # Finite native Cauchy reciprocity removes the common pole

This is a finite-arc identity. It makes no assertion about separate
absolute convergence of unreflected expressions at infinity.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonContourArc.integrable_product_of_parameter_continuous_kernel
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (K : ℂ × ℂ → ℂ)
    (hK : Measurable K)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => K (U.path p.1,V.path p.2))
      ((Icc a b) ×ˢ (Icc c d))) :
    Integrable (((Icc a b) ×ˢ (Icc c d)).indicator
      (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*K (U.path p.1,V.path p.2)))
      ((volume : Measure ℝ).prod volume) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hCont
  have hBound (q : ℝ) (hq : q ∈ Icc a b) (r : ℝ) (hr : r ∈ Icc c d) :
      ‖K (U.path q,V.path r)‖ ≤ max M 0 := (hM (q,r) ⟨hq,hr⟩).trans (le_max_left _ _)
  exact (U.integrable_product_of_bounded_kernel hab hcd V K hK (le_max_right _ _) hBound).1

theorem DysonContourArc.integral_integral_swap_of_parameter_continuous_kernel
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (K : ℂ × ℂ → ℂ)
    (hK : Measurable K)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => K (U.path p.1,V.path p.2))
      ((Icc a b) ×ˢ (Icc c d))) :
    U.integral (fun w => V.integral (fun z => K (w,z)))=
      V.integral (fun z => U.integral (fun w => K (w,z))) := by
  let F (p : ℝ × ℝ) := U.velocity p.1*V.velocity p.2*K (U.path p.1,V.path p.2)
  have hJI := U.integrable_product_of_parameter_continuous_kernel hab hcd V K hK hCont
  have hJ : MeasurableSet ((Icc a b) ×ˢ (Icc c d)) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hJI
  have hSwap := integral_integral_swap (μ:=volume.restrict (Icc a b)) (ν:=volume.restrict (Icc c d))
    (f:=fun q r => F (q,r)) hFI
  unfold DysonContourArc.integral
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    ←integral_Icc_eq_integral_Ioc,←integral_const_mul]
  convert hSwap using 1 <;>
    congr 1 <;> funext q <;> congr 1 <;> funext r <;> dsimp only [F] <;> ring

theorem DysonContourArc.cauchy_reciprocity_finite
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,U.path q ≠ V.path r) :
    V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))+
      U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))=
      -V.integral (fun v => U.integral (fun u => dslope H u v)) := by
  let J := (Icc a b) ×ˢ (Icc c d)
  let K₁ : ℂ × ℂ → ℂ := fun p => H p.2/(p.1-p.2)
  let K₂ : ℂ × ℂ → ℂ := fun p => H p.1/(p.2-p.1)
  have hKU : ContinuousOn (fun p : ℝ × ℝ => U.path p.1) J :=
    U.continuousOn_path.comp continuousOn_fst (fun _ hp => hp.1)
  have hKV : ContinuousOn (fun p : ℝ × ℝ => V.path p.2) J :=
    V.continuousOn_path.comp continuousOn_snd (fun _ hp => hp.2)
  have hHUC : ContinuousOn (fun p : ℝ × ℝ => H (U.path p.1)) J :=
    hHU.comp hKU (fun p hp => mem_image_of_mem _ hp.1)
  have hHVC : ContinuousOn (fun p : ℝ × ℝ => H (V.path p.2)) J :=
    hHV.comp hKV (fun p hp => mem_image_of_mem _ hp.2)
  have hK₁ : Measurable K₁ := (hH.comp measurable_snd).div (measurable_fst.sub measurable_snd)
  have hK₂ : Measurable K₂ := (hH.comp measurable_fst).div (measurable_snd.sub measurable_fst)
  have hK₁C : ContinuousOn (fun p : ℝ × ℝ => K₁ (U.path p.1,V.path p.2)) J :=
    hHVC.div (hKU.sub hKV) (fun p hp => sub_ne_zero.mpr (hNo p.1 hp.1 p.2 hp.2))
  have hK₂C : ContinuousOn (fun p : ℝ × ℝ => K₂ (U.path p.1,V.path p.2)) J :=
    hHUC.div (hKV.sub hKU) (fun p hp => sub_ne_zero.mpr (Ne.symm (hNo p.1 hp.1 p.2 hp.2)))
  have hI₁ := U.integrable_product_of_parameter_continuous_kernel hab hcd V K₁ hK₁ hK₁C
  have hI₂ := U.integrable_product_of_parameter_continuous_kernel hab hcd V K₂ hK₂ hK₂C
  have hLift₁ : V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))=
      V.integral (fun v => U.integral (fun u => K₁ (u,v))) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    dsimp only [K₁]
    simp only [div_eq_mul_inv]
    ring
  have hLift₂ : U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))=
      V.integral (fun v => U.integral (fun u => K₂ (u,v))) := by
    rw [←U.integral_integral_swap_of_parameter_continuous_kernel hab hcd V K₂ hK₂ hK₂C]
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [K₂]
    simp only [div_eq_mul_inv]
    ring
  have hKSumC := hK₁C.add hK₂C
  have hISum := U.integrable_product_of_parameter_continuous_kernel hab hcd V (K₁+K₂) (hK₁.add hK₂) hKSumC
  have hSum : V.integral (fun v => U.integral (fun u => K₁ (u,v)))+
      V.integral (fun v => U.integral (fun u => K₂ (u,v)))=
      V.integral (fun v => U.integral (fun u => (K₁+K₂) (u,v))) := by
    rw [U.integral_integral_eq_rectangle hab hcd V K₁ hI₁,
      U.integral_integral_eq_rectangle hab hcd V K₂ hI₂,
      U.integral_integral_eq_rectangle hab hcd V (K₁+K₂) hISum,←integral_add hI₁ hI₂]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      by_cases hp : p ∈ J
      · change p ∈ (Icc a b) ×ˢ (Icc c d) at hp
        simp only [indicator_of_mem hp,Pi.add_apply]
        ring
      · change p ∉ (Icc a b) ×ˢ (Icc c d) at hp
        simp only [indicator_of_notMem hp,Pi.add_apply,add_zero]
  rw [hLift₁,hLift₂,hSum]
  unfold DysonContourArc.integral
  rw [←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro r hr
  have hrr : r ∈ Icc c d := by simpa only [uIcc_of_le hcd] using hr
  dsimp only
  rw [←mul_neg,←intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  have hqq : q ∈ Icc a b := by simpa only [uIcc_of_le hab] using hq
  dsimp only
  rw [dslope_of_ne H (Ne.symm (hNo q hqq r hrr)),slope_def_field]
  dsimp only [Pi.add_apply,K₁,K₂]
  field_simp [sub_ne_zero.mpr (hNo q hqq r hrr),sub_ne_zero.mpr (Ne.symm (hNo q hqq r hrr))]
  ring

end
end AggarwalHuang
