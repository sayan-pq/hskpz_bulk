import AggarwalHuang.DysonGraphEndpointLogCappedFarIntegral
import AggarwalHuang.DysonRadialCutoffEndpointLogData
import AggarwalHuang.DysonHybridCappedCountEndpointIdentity
import AggarwalHuang.NativeOppositeEndpointLogNormBound

/-! # Source bounds for the hybrid capped opposite-arm count difference -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3600000

theorem eventually_dyson_hybrid_capped_opposite_count_difference_norm_le_of_source {m : ℕ}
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
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (S₁ S₂ : ℝ → ℂ)
    (hDiff₁ : Differentiable ℝ S₁) (hVel₁ : Continuous (deriv S₁))
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hUpper₁ : ∀ r,0 < (S₁ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hDiff₂ : Differentiable ℝ S₂) (hVel₂ : Continuous (deriv S₂))
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ᶠ T : ℝ in atTop,∀ cL cR : ℝ,
      ∀ C₁ : DysonRealCappedFarArcPair S₁ DB.graph DA.graph r₁ T,
      ∀ C₂ : DysonRealCappedFarArcPair S₂ DA.graph DB.graph r₂ T,
      DysonCommonCappedResidueWindow x S₁ S₂ DA.graph DB.graph r₁ r₂ T P cL cR C₁ C₂ →
      ‖nativeReflectedDividedDifferencePair C₂.leftArc C₁.rightArc
        (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₁ v₁) cR z-
          I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₂ v₂) cR z)‖ ≤
        16*((10^31:ℝ)*(Real.log P)^5+1)+1 := by
  intro r₁ r₂
  let E₁ := dysonGraphEdge t x u₁ v₁
  let E₂ := dysonGraphEdge t x u₂ v₂
  let B := (10^31:ℝ)*(Real.log P)^5+1
  let H : Bool → ℂ → ℂ := fun i => if i then dysonGraphCountIntegrand x t E₂ DB.graph
    else dysonGraphCountIntegrand x t E₁ DA.graph
  have hShift' : |E₂-E₁| ≤ (10000*P^10)⁻¹ := by rw [abs_sub_comm];exact hShift.le
  have hSelf₁ : |E₁-E₁| ≤ (10000*P^10)⁻¹ := by rw [sub_self,abs_zero];positivity
  have hSelf₂ : |E₂-E₂| ≤ (10000*P^10)⁻¹ := by rw [sub_self,abs_zero];positivity
  let D₁ (left : Bool) := dyson_radial_cutoff_endpoint_log_data_of_source x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le S₁ S₂ hUpper₁ hPhase₁
    hDiff₂.continuous hZero₂ hUpper₂ hPhase₂ false left
  let D₂ (left : Bool) := dyson_radial_cutoff_endpoint_log_data_of_source x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShift' S₂ S₁ hUpper₂ hPhase₂
    hDiff₁.continuous hZero₁ hUpper₁ hPhase₁ true left
  have hLA := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le DA S₂ hDiff₂ hVel₂ hZero₂
      hUpper₂ hPhase₂ true (S₁ r₁) (D₁ true) E₁ (Or.inl rfl) e j true
  have hLB := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₂ hv₂ hMass₂ hMass₂
      k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hSelf₂ DB S₂ hDiff₂ hVel₂ hZero₂
      hUpper₂ hPhase₂ true (S₁ r₁) (D₁ true) E₂ (Or.inl rfl) e j true
  have hRA := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₁ hv₁ hMass₁ hMass₁
      k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hSelf₁ DA S₁ hDiff₁ hVel₁ hZero₁
      hUpper₁ hPhase₁ false (S₂ (-r₂)) (D₂ false) E₁ (Or.inl rfl) e j false
  have hRB := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₂ hv₁ hMass₂ hMass₁
      k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShift' DB S₁ hDiff₁ hVel₁ hZero₁
      hUpper₁ hPhase₁ false (S₂ (-r₂)) (D₂ false) E₂ (Or.inl rfl) e j false
  filter_upwards [hLA,hLB,hRA,hRB] with T hLA hLB hRA hRB
  intro cL cR C₁ C₂ W
  have hab : -T-1 ≤ -r₂ := by linarith only [C₂.order]
  have hcd : r₁ ≤ T+1 := by linarith only [C₁.order]
  have hEndpoint : ‖nativeOppositeEndpointLogPair C₂.leftArc C₁.rightArc
      (fun z => H false z-H true z)‖ ≤ 16*B := by
    apply norm_nativeOppositeEndpointLogPair_sub_le_sixteen hab hcd C₂.leftArc C₁.rightArc H
    · intro i e j
      cases i
      · have h := hLA e j DA.graph DB.graph C₂
        cases e <;> cases j <;> simpa only [H,E₁,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
          Bool.false_eq_true,if_false,if_true,C₁.right_start] using! h.1
      · have h := hLB e j DA.graph DB.graph C₂
        cases e <;> cases j <;> simpa only [H,E₂,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
          Bool.false_eq_true,if_false,if_true,C₁.right_start] using! h.1
    · intro i e j
      cases i
      · have h := hLA e j DA.graph DB.graph C₂
        cases e <;> cases j <;> simpa only [H,E₁,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
          Bool.false_eq_true,if_false,if_true,C₁.right_start] using! h.2
      · have h := hLB e j DA.graph DB.graph C₂
        cases e <;> cases j <;> simpa only [H,E₂,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
          Bool.false_eq_true,if_false,if_true,C₁.right_start] using! h.2
    · intro i e j
      cases i
      · have h := hRA e j DB.graph DA.graph C₁
        cases e <;> cases j <;> simpa only [H,E₁,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
          Bool.false_eq_true,if_false,if_true,C₂.left_end] using! h.1
      · have h := hRB e j DB.graph DA.graph C₁
        cases e <;> cases j <;> simpa only [H,E₂,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
          Bool.false_eq_true,if_false,if_true,C₂.left_end] using! h.1
    · intro i e j
      cases i
      · have h := hRA e j DB.graph DA.graph C₁
        cases e <;> cases j <;> simpa only [H,E₁,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
          Bool.false_eq_true,if_false,if_true,C₂.left_end] using! h.2
      · have h := hRB e j DB.graph DA.graph C₁
        cases e <;> cases j <;> simpa only [H,E₂,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
          Bool.false_eq_true,if_false,if_true,C₂.left_end] using! h.2
  have hJump := dyson_hybrid_capped_opposite_arm_count_difference_jump_norm_le_one x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv ha hb hShift S₁ S₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ DB.graph DA.graph C₁ C₂
  rw [reflected_cauchy_two_color_real_caps_eq_cutoff_corner C₁ C₂] at hJump
  have hId := dyson_hybrid_capped_opposite_count_eq_endpoint_logs_add_jump DA DB C₁ C₂ W
  rw [hId]
  exact (norm_add_le _ _).trans (add_le_add hEndpoint hJump)

end
end AggarwalHuang
