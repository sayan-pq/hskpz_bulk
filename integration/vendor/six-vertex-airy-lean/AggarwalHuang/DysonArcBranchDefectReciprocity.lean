import AggarwalHuang.DysonReflectedCauchyReciprocity

/-! # Finite branch-defect reciprocity with every endpoint term explicit -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

def nativeSimplePoleLogDefect {a b : ℝ} (U : DysonContourArc a b) (v : ℂ) : ℂ :=
  U.integral (fun u => (u-v)⁻¹)-(Complex.log (v-U.path b)-Complex.log (v-U.path a))

def nativeEndpointLogPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  V.integral (fun v => H v*(Complex.log (v-U.path b)-Complex.log (v-U.path a)))

theorem DysonContourArc.intervalIntegrable_outer_of_parameter_continuous_kernel
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (K : ℂ × ℂ → ℂ)
    (hK : Measurable K)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => K (U.path p.1,V.path p.2))
      ((Icc a b) ×ˢ (Icc c d))) :
    IntervalIntegrable (fun r => V.velocity r*U.integral (fun u => K (u,V.path r))) volume c d := by
  let F (p : ℝ × ℝ) := U.velocity p.1*V.velocity p.2*K (U.path p.1,V.path p.2)
  have hI := U.integrable_product_of_parameter_continuous_kernel hab hcd V K hK hCont
  have hJ : MeasurableSet ((Icc a b) ×ˢ (Icc c d)) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hI
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hcd enorm_ne_top).mpr
  apply hFI.integral_prod_right.congr
  exact ae_of_all _ fun r => by
    change (∫ q in Icc a b,U.velocity q*V.velocity r*K (U.path q,V.path r))=
      V.velocity r*(∫ q in a..b,U.velocity q*K (U.path q,V.path r))
    rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by ring

theorem DysonContourArc.intervalIntegrable_weighted_cauchy_outer
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hH : Measurable H) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,U.path q ≠ V.path r) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*U.integral (fun u => (u-V.path r)⁻¹))) volume c d := by
  let J := (Icc a b) ×ˢ (Icc c d)
  let K : ℂ × ℂ → ℂ := fun p => H p.2/(p.1-p.2)
  have hKU : ContinuousOn (fun p : ℝ × ℝ => U.path p.1) J :=
    U.continuousOn_path.comp continuousOn_fst (fun _ hp => hp.1)
  have hKV : ContinuousOn (fun p : ℝ × ℝ => V.path p.2) J :=
    V.continuousOn_path.comp continuousOn_snd (fun _ hp => hp.2)
  have hHVC : ContinuousOn (fun p : ℝ × ℝ => H (V.path p.2)) J :=
    hHV.comp hKV (fun p hp => mem_image_of_mem _ hp.2)
  have hKC : ContinuousOn (fun p : ℝ × ℝ => K (U.path p.1,V.path p.2)) J :=
    hHVC.div (hKU.sub hKV) (fun p hp => sub_ne_zero.mpr (hNo p.1 hp.1 p.2 hp.2))
  have hKM : Measurable K := (hH.comp measurable_snd).div (measurable_fst.sub measurable_snd)
  apply (U.intervalIntegrable_outer_of_parameter_continuous_kernel hab hcd V K hKM hKC).congr
  intro r _
  dsimp only
  congr 1
  unfold DysonContourArc.integral
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only [K]
  simp only [div_eq_mul_inv]
  ring

theorem native_branch_defect_reciprocity_finite_of_log_integrable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,U.path q ≠ V.path r)
    (hLogUV : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*
      (Complex.log (V.path r-U.path b)-Complex.log (V.path r-U.path a)))) volume c d)
    (hLogVU : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*
      (Complex.log (U.path q-V.path d)-Complex.log (U.path q-V.path c)))) volume a b) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d ∧
    IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q))) volume a b ∧
    V.integral (fun v => H v*nativeSimplePoleLogDefect U v)+
      U.integral (fun u => H u*nativeSimplePoleLogDefect V u)=
      -nativeDividedDifferencePair U V H-nativeEndpointLogPair U V H-nativeEndpointLogPair V U H := by
  have hC₁ := U.intervalIntegrable_weighted_cauchy_outer hab hcd V H hH hHV hNo
  have hC₂ := V.intervalIntegrable_weighted_cauchy_outer hcd hab U H hH hHU
    (fun r hr q hq => Ne.symm (hNo q hq r hr))
  have hD₁ : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d :=
    (hC₁.sub hLogUV).congr (fun r _ => by dsimp only [Pi.sub_apply,nativeSimplePoleLogDefect];ring)
  have hD₂ : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q))) volume a b :=
    (hC₂.sub hLogVU).congr (fun q _ => by dsimp only [Pi.sub_apply,nativeSimplePoleLogDefect];ring)
  have hEq₁ : V.integral (fun v => H v*nativeSimplePoleLogDefect U v)=
      V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))-nativeEndpointLogPair U V H := by
    change (∫ r in c..d,V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r)))=
      (∫ r in c..d,V.velocity r*(H (V.path r)*U.integral (fun u => (u-V.path r)⁻¹)))-
      ∫ r in c..d,V.velocity r*(H (V.path r)*(Complex.log (V.path r-U.path b)-Complex.log (V.path r-U.path a)))
    rw [←intervalIntegral.integral_sub hC₁ hLogUV]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [nativeSimplePoleLogDefect]
    ring
  have hEq₂ : U.integral (fun u => H u*nativeSimplePoleLogDefect V u)=
      U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))-nativeEndpointLogPair V U H := by
    change (∫ q in a..b,U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q)))=
      (∫ q in a..b,U.velocity q*(H (U.path q)*V.integral (fun v => (v-U.path q)⁻¹)))-
      ∫ q in a..b,U.velocity q*(H (U.path q)*(Complex.log (U.path q-V.path d)-Complex.log (U.path q-V.path c)))
    rw [←intervalIntegral.integral_sub hC₂ hLogVU]
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only [nativeSimplePoleLogDefect]
    ring
  refine ⟨hD₁,hD₂,?_⟩
  rw [hEq₁,hEq₂]
  have hRec := U.cauchy_reciprocity_finite hab hcd V H hH hHU hHV hNo
  unfold nativeDividedDifferencePair
  linear_combination hRec

end
end AggarwalHuang
