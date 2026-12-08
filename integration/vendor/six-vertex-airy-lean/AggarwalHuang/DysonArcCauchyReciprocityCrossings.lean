import AggarwalHuang.DysonArcCauchyReciprocity

/-! # Finite native Cauchy reciprocity through null crossing sets

The genuine two finite pole integrals are the only integrability inputs.
The identity permits intersections and does not replace their analysis
by a disjointness assertion.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.integral_integral_swap_of_integrable_rectangle
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (K : ℂ × ℂ → ℂ)
    (hI : Integrable (((Icc a b) ×ˢ (Icc c d)).indicator
      (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*K (U.path p.1,V.path p.2)))
      ((volume : Measure ℝ).prod volume)) :
    U.integral (fun w => V.integral (fun z => K (w,z)))=
      V.integral (fun z => U.integral (fun w => K (w,z))) := by
  let F (p : ℝ × ℝ) := U.velocity p.1*V.velocity p.2*K (U.path p.1,V.path p.2)
  have hJ : MeasurableSet ((Icc a b) ×ˢ (Icc c d)) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hI
  have hSwap := integral_integral_swap (μ:=volume.restrict (Icc a b)) (ν:=volume.restrict (Icc c d))
    (f:=fun q r => F (q,r)) hFI
  unfold DysonContourArc.integral
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    ←integral_Icc_eq_integral_Ioc,←integral_const_mul]
  convert hSwap using 1 <;>
    congr 1 <;> funext q <;> congr 1 <;> funext r <;> dsimp only [F] <;> ring

theorem DysonContourArc.cauchy_reciprocity_finite_of_integrable_null_crossings
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hI₁ : Integrable (((Icc a b) ×ˢ (Icc c d)).indicator
      (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*(H (V.path p.2)/(U.path p.1-V.path p.2))))
      ((volume : Measure ℝ).prod volume))
    (hI₂ : Integrable (((Icc a b) ×ˢ (Icc c d)).indicator
      (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*(H (U.path p.1)/(V.path p.2-U.path p.1))))
      ((volume : Measure ℝ).prod volume))
    (hNo : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      p ∈ (Icc a b) ×ˢ (Icc c d) → U.path p.1 ≠ V.path p.2) :
    V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))+
      U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))=
      -V.integral (fun v => U.integral (fun u => dslope H u v)) := by
  let J := (Icc a b) ×ˢ (Icc c d)
  let K₁ : ℂ × ℂ → ℂ := fun p => H p.2/(p.1-p.2)
  let K₂ : ℂ × ℂ → ℂ := fun p => H p.1/(p.2-p.1)
  let K₃ : ℂ × ℂ → ℂ := fun p => -dslope H p.1 p.2
  have hISum : Integrable (J.indicator
      (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*(K₁+K₂) (U.path p.1,V.path p.2)))
      ((volume : Measure ℝ).prod volume) := by
    apply (hI₁.add hI₂).congr
    exact ae_of_all _ fun p => by
      by_cases hp : p ∈ J
      · change p ∈ (Icc a b) ×ˢ (Icc c d) at hp
        simp only [J,indicator_of_mem hp,Pi.add_apply,K₁,K₂]
        ring
      · change p ∉ (Icc a b) ×ˢ (Icc c d) at hp
        simp only [J,indicator_of_notMem hp,Pi.add_apply,add_zero]
  have hPoint : (J.indicator
      (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*(K₁+K₂) (U.path p.1,V.path p.2)))=ᵐ[(volume : Measure ℝ).prod volume]
      (J.indicator (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*K₃ (U.path p.1,V.path p.2))) := by
    filter_upwards [hNo] with p hpNo
    by_cases hp : p ∈ J
    · simp only [indicator_of_mem hp]
      have hn := hpNo hp
      dsimp only [Pi.add_apply,K₁,K₂,K₃]
      rw [dslope_of_ne H (Ne.symm hn),slope_def_field]
      field_simp [sub_ne_zero.mpr hn,sub_ne_zero.mpr (Ne.symm hn)]
      ring
    · simp only [indicator_of_notMem hp]
  have hI₃ := hISum.congr hPoint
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
    dsimp only [K₁]
    simp only [div_eq_mul_inv]
    ring
  have hLift₂ : U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))=
      V.integral (fun v => U.integral (fun u => K₂ (u,v))) := by
    rw [←U.integral_integral_swap_of_integrable_rectangle hab hcd V K₂ hI₂]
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
  rw [hLift₁,hLift₂,U.integral_integral_eq_rectangle hab hcd V K₁ hI₁,
    U.integral_integral_eq_rectangle hab hcd V K₂ hI₂,←integral_add hI₁ hI₂]
  have hAdd : (fun p : ℝ × ℝ =>
      (((Icc a b) ×ˢ (Icc c d)).indicator
        (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*K₁ (U.path p.1,V.path p.2))) p+
      (((Icc a b) ×ˢ (Icc c d)).indicator
        (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*K₂ (U.path p.1,V.path p.2))) p)=
      J.indicator (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*(K₁+K₂) (U.path p.1,V.path p.2)) := by
    funext p
    by_cases hp : p ∈ J
    · change p ∈ (Icc a b) ×ˢ (Icc c d) at hp
      simp only [J,indicator_of_mem hp,Pi.add_apply]
      ring
    · change p ∉ (Icc a b) ×ˢ (Icc c d) at hp
      simp only [J,indicator_of_notMem hp,Pi.add_apply,add_zero]
  rw [hAdd,integral_congr_ae hPoint,←U.integral_integral_eq_rectangle hab hcd V K₃ hI₃]
  simp only [K₃,DysonContourArc.integral,mul_neg,intervalIntegral.integral_neg]

end
end AggarwalHuang
