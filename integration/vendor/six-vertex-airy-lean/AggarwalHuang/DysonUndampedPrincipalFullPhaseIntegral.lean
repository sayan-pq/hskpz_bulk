import AggarwalHuang.DysonGaInnerEndpointLogIntegral
import AggarwalHuang.DysonColoredEndpointLogWholeDescent
import AggarwalHuang.DysonUndampedSignedKernel
import AggarwalHuang.DysonSeparatedKernelIntegrability

/-! # The full-phase undamped principal kernel retains both neighboring endpoint logs -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem dysonUndampedSignedGraphResiduePhaseKernel_eq_four_endpoint_logs
    {n : ℕ} (x : Fin n → ℝ) (t a : ℝ) (W Z : C(Ioi (0:ℝ),ℂ)) (s z₀ : ℂ)
    (e f : Bool) (p : ℝ×ℝ)
    (hw : 0 < (positiveCurveExtension W s p.1).im)
    (hz : 0 < (positiveCurveExtension Z s p.2).im) :
    dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s z₀ e f p=
      -(dysonGaussianPairInnerEndpointLogKernel x t a a a W Z s s z₀ e f false p-
        dysonColoredEndpointLogPhaseKernel x t a a a W Z s s z₀ e f false p-
        dysonGaussianPairInnerEndpointLogKernel x t a a a W Z s s z₀ e f true p+
        dysonColoredEndpointLogPhaseKernel x t a a a W Z s s z₀ e f true p) := by
  have hRatio := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a a
    (fun i => dysonConjugateIf_ne_real_of_upper hw e (x i))
    (fun i => dysonConjugateIf_ne_real_of_upper hz f (x i))
  dsimp only [dysonUndampedSignedGraphResiduePhaseKernel,dysonUndampedSignedGraphResiduePointKernel]
  rw [hRatio]
  dsimp only [dysonGaussianPairInnerEndpointLogKernel,dysonColoredEndpointLogPhaseKernel,
    dysonColoredGaussianPairPhaseKernel,rationalArmLogCut]
  cases e <;> cases f <;>
    simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,map_neg,div_eq_mul_inv] <;> ring

private theorem integral_norm_le_four_log_sum {μ : Measure (ℝ×ℝ)}
    (F I₀ O₀ I₁ O₁ : ℝ×ℝ → ℂ) {BI₀ BO₀ BI₁ BO₁ : ℝ}
    (hI₀ : Integrable I₀ μ) (hO₀ : Integrable O₀ μ) (hI₁ : Integrable I₁ μ) (hO₁ : Integrable O₁ μ)
    (hBI₀ : (∫ p,‖I₀ p‖ ∂μ) ≤ BI₀) (hBO₀ : (∫ p,‖O₀ p‖ ∂μ) ≤ BO₀)
    (hBI₁ : (∫ p,‖I₁ p‖ ∂μ) ≤ BI₁) (hBO₁ : (∫ p,‖O₁ p‖ ∂μ) ≤ BO₁)
    (hEq : F =ᵐ[μ] (fun p => -(I₀ p-O₀ p-I₁ p+O₁ p))) :
    Integrable F μ ∧ (∫ p,‖F p‖ ∂μ) ≤ BI₀+BO₀+BI₁+BO₁ := by
  have hFI : Integrable F μ := (((hI₀.sub hO₀).sub hI₁).add hO₁).neg.congr hEq.symm
  have hSumI := ((hI₀.norm.add hO₀.norm).add hI₁.norm).add hO₁.norm
  have hDom : ∀ᵐ p ∂μ,‖F p‖ ≤ ‖I₀ p‖+‖O₀ p‖+‖I₁ p‖+‖O₁ p‖ := by
    filter_upwards [hEq] with p hp
    rw [hp,norm_neg]
    exact (norm_add_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
  have hB := integral_mono_ae hFI.norm hSumI hDom
  simp only [Pi.add_apply] at hB
  rw [integral_add (f:=fun p => ‖I₀ p‖+‖O₀ p‖+‖I₁ p‖) (g:=fun p => ‖O₁ p‖)
      ((hI₀.norm.add hO₀.norm).add hI₁.norm) hO₁.norm,
    integral_add (f:=fun p => ‖I₀ p‖+‖O₀ p‖) (g:=fun p => ‖I₁ p‖) (hI₀.norm.add hO₀.norm) hI₁.norm,
    integral_add hI₀.norm hO₀.norm] at hB
  exact ⟨hFI,hB.trans (by linarith only [hBI₀,hBO₀,hBI₁,hBO₁])⟩

theorem dyson_undamped_signed_graph_residue_full_phase_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))

    (z₀ : ℂ) (hz₀ : 0 < z₀.im)
    (hEndpointPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) :
    let a := dysonGraphEdge t x u₁ v₁
    let s := stieltjesSpectralPoint u₁ v₁
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    ∀ e f : Bool,
      IntegrableOn (dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s z₀ e f)
        T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s z₀ e f p‖
        ∂((volume : Measure ℝ).prod volume)) ≤ (10^31:ℝ)*(Real.log P)^5 := by
  intro a s T e f
  have hInner := dyson_own_gaussian_pair_inner_neighbor_endpoint_log_integrable_bound x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint z₀ hz₀ hEndpointPhase
  let D := dyson_ascent_endpoint_log_data_of_source x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl k₂ k₁
    hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha
    (by simpa only [abs_sub_comm] using hShift) hz₀ hEndpointPhase Z hZUpper hZPhase hZEndpoint
  have hZeroShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  have hOuter := dyson_colored_endpointLog_whole_descent_far_ascent_integrable_of_source_data x ht hv₁ hv₁
    hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hZeroShift
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint z₀ D a (Or.inl rfl)
  let μ := ((volume : Measure ℝ).prod volume).restrict T
  have hEq : dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s z₀ e f =ᵐ[μ]
      (fun p => -(dysonGaussianPairInnerEndpointLogKernel x t a a a W Z s s z₀ e f false p-
        dysonColoredEndpointLogPhaseKernel x t a a a W Z s s z₀ e f false p-
        dysonGaussianPairInnerEndpointLogKernel x t a a a W Z s s z₀ e f true p+
        dysonColoredEndpointLogPhaseKernel x t a a a W Z s s z₀ e f true p)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have hP0 : 0 < P := by linarith only [hP]
    have hε : 0 < (P^2)⁻¹ := by positivity
    have hq : 0 < p.1 := hp.1
    have hr : 0 < p.2 := hε.trans hp.2
    apply dysonUndampedSignedGraphResiduePhaseKernel_eq_four_endpoint_logs
    · rw [positiveCurveExtension_of_pos W s hq]
      exact hWUpper _
    · rw [positiveCurveExtension_of_pos Z s hr]
      exact hZUpper _
  have h := integral_norm_le_four_log_sum _ _ _ _ _
    (hInner e f false).1 (hOuter e f false).1 (hInner e f true).1 (hOuter e f true).1
    (hInner e f false).2 (hOuter e f false).2 (hInner e f true).2 (hOuter e f true).2 hEq
  refine ⟨h.1,h.2.trans ?_⟩
  have hLog0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  nlinarith only [pow_nonneg hLog0 5]

end
end AggarwalHuang
