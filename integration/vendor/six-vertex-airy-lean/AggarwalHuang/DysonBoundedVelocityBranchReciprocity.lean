import AggarwalHuang.DysonArcBoundedVelocityCauchy
import AggarwalHuang.DysonFiniteBranchDefectReciprocity

/-! # Shared-endpoint branch reciprocity for genuine bounded piecewise velocities -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonContourArc.intervalIntegrable_weighted_cauchy_outer_of_ae_bounded_velocity
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.velocity q‖ ≤ B)
    (hVB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc c d),‖V.velocity q‖ ≤ B)
    (H : ℂ → ℂ) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*U.integral (fun u => (u-V.path r)⁻¹))) volume c d := by
  let J := (Icc a b) ×ˢ (Icc c d)
  have hHC : ContinuousOn (fun p : ℝ × ℝ => H (V.path p.2)) J :=
    (hHV.comp V.continuousOn_path (mapsTo_image _ _)).comp continuousOn_snd (fun _ hp => hp.2)
  have hKI := U.integrable_cauchy_weight_of_ae_bounded_velocity hab hcd V hUB hVB _ hHC hBase
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hcd enorm_ne_top).mpr
  apply hKI.integral_prod_right.congr
  exact ae_of_all _ fun r => by
    change (∫ q in Icc a b,U.velocity q*V.velocity r*H (V.path r)*(U.path q-V.path r)⁻¹)=
      V.velocity r*(H (V.path r)*(∫ q in a..b,U.velocity q*(U.path q-V.path r)⁻¹))
    rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by ring

theorem native_branch_defect_reciprocity_finite_of_bounded_velocity_and_log_integrable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.velocity q‖ ≤ B)
    (hVB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc c d),‖V.velocity q‖ ≤ B)
    (H : ℂ → ℂ)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hBase : Integrable (fun p : ℝ × ℝ => (U.path p.1-V.path p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNo : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),U.path p.1 ≠ V.path p.2)
    (hLog₁ : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*
      (Complex.log (V.path r-U.path b)-Complex.log (V.path r-U.path a)))) volume c d)
    (hLog₂ : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*
      (Complex.log (U.path q-V.path d)-Complex.log (U.path q-V.path c)))) volume a b) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d ∧
    IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q))) volume a b ∧
    nativeBranchDefectPair U V H=
      -nativeDividedDifferencePair U V H-nativeEndpointLogPair U V H-nativeEndpointLogPair V U H := by
  have hBaseVU : Integrable (fun p : ℝ × ℝ => (V.path p.1-U.path p.2)⁻¹)
      ((volume.restrict (Icc c d)).prod (volume.restrict (Icc a b))) := by
    apply hBase.swap.neg.congr
    exact ae_of_all _ fun p => by
      change -((U.path p.2-V.path p.1)⁻¹)=(V.path p.1-U.path p.2)⁻¹
      rw [show V.path p.1-U.path p.2=-(U.path p.2-V.path p.1) by ring,inv_neg]
  have hC₁ := U.intervalIntegrable_weighted_cauchy_outer_of_ae_bounded_velocity hab hcd V hUB hVB H hHV hBase
  have hC₂ := V.intervalIntegrable_weighted_cauchy_outer_of_ae_bounded_velocity hcd hab U hVB hUB H hHU hBaseVU
  have hD₁ : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d :=
    (hC₁.sub hLog₁).congr (fun r _ => by dsimp only [Pi.sub_apply,nativeSimplePoleLogDefect];ring)
  have hD₂ : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q))) volume a b :=
    (hC₂.sub hLog₂).congr (fun q _ => by dsimp only [Pi.sub_apply,nativeSimplePoleLogDefect];ring)
  have hEq₁ : V.integral (fun v => H v*nativeSimplePoleLogDefect U v)=
      V.integral (fun v => H v*U.integral (fun u => (u-v)⁻¹))-nativeEndpointLogPair U V H := by
    change (∫ r in c..d,V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r)))=
      (∫ r in c..d,V.velocity r*(H (V.path r)*U.integral (fun u => (u-V.path r)⁻¹)))-
      ∫ r in c..d,V.velocity r*(H (V.path r)*(Complex.log (V.path r-U.path b)-Complex.log (V.path r-U.path a)))
    rw [←intervalIntegral.integral_sub hC₁ hLog₁]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [nativeSimplePoleLogDefect]
    ring
  have hEq₂ : U.integral (fun u => H u*nativeSimplePoleLogDefect V u)=
      U.integral (fun u => H u*V.integral (fun v => (v-u)⁻¹))-nativeEndpointLogPair V U H := by
    change (∫ q in a..b,U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q)))=
      (∫ q in a..b,U.velocity q*(H (U.path q)*V.integral (fun v => (v-U.path q)⁻¹)))-
      ∫ q in a..b,U.velocity q*(H (U.path q)*(Complex.log (U.path q-V.path d)-Complex.log (U.path q-V.path c)))
    rw [←intervalIntegral.integral_sub hC₂ hLog₂]
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only [nativeSimplePoleLogDefect]
    ring
  refine ⟨hD₁,hD₂,?_⟩
  rw [nativeBranchDefectPair,hEq₁,hEq₂]
  have hRec := U.cauchy_reciprocity_finite_of_ae_bounded_velocity hab hcd V hUB hVB H hHU hHV hBase hNo
  unfold nativeDividedDifferencePair
  linear_combination hRec


end
end AggarwalHuang
