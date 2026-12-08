import AggarwalHuang.DysonGraphEndpointLogCappedFarIntegral
import AggarwalHuang.DysonRadialCutoffEndpointLogData
import AggarwalHuang.DysonCommonCappedResidueWindow
import AggarwalHuang.DysonCappedGraphCountLogRegularity
import AggarwalHuang.NativeRealStartedReflectedEndpointLogs

/-! # Full source fixed-endpoint logarithms on the two actual capped LEFT arms -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000

theorem eventually_dyson_capped_left_branch_endpoint_data {m : ℕ}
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
    let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) DA.graph
    ∀ᶠ T : ℝ in atTop,∀ cL cR : ℝ,
      ∀ C₁ : DysonRealCappedFarArcPair S₁ DB.graph DA.graph r₁ T,
      ∀ C₂ : DysonRealCappedFarArcPair S₂ DA.graph DB.graph r₂ T,
      DysonCommonCappedResidueWindow x S₁ S₂ DA.graph DB.graph r₁ r₂ T P cL cR C₁ C₂ →
      (S₁ (-T)).re≠(S₂ (-T)).re →
      ‖nativeReflectedEndpointLogPair C₁.leftArc C₂.leftArc H‖≤8*((10^31:ℝ)*(Real.log P)^5+1) ∧
      ∀e f : Bool,
        let X := if e then C₁.leftArc.conjugate else C₁.leftArc
        let Y := if f then C₂.leftArc.conjugate else C₂.leftArc
        IntervalIntegrable (fun r=>Y.velocity r*(H (Y.path r)*
          (Complex.log (Y.path r-X.path (-r₁))-Complex.log (Y.path r-X.path (-T-1))))) volume (-T-1) (-r₂) ∧
        IntervalIntegrable (fun q=>X.velocity q*(H (X.path q)*
          (Complex.log (X.path q-Y.path (-r₂))-Complex.log (X.path q-Y.path (-T-1))))) volume (-T-1) (-r₁) := by
  intro r₁ r₂ H
  let B := (10^31:ℝ)*(Real.log P)^5+1
  have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|≤(10000*P^10)⁻¹ := by
    simpa only [abs_sub_comm] using hShift.le
  have hSelf : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁|≤(10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  let DataA := dyson_radial_cutoff_endpoint_log_data_of_source x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le S₁ S₂ hUpper₁ hPhase₁
    hDiff₂.continuous hZero₂ hUpper₂ hPhase₂ true true
  let DataB := dyson_radial_cutoff_endpoint_log_data_of_source x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShift' S₂ S₁ hUpper₂ hPhase₂
    hDiff₁.continuous hZero₁ hUpper₁ hPhase₁ true true
  have hAAll := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le DA S₂ hDiff₂ hVel₂ hZero₂
      hUpper₂ hPhase₂ true (S₁ (-r₁)) DataA (dysonGraphEdge t x u₁ v₁) (Or.inl rfl) e j false
  have hBAll := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₁ hv₁ hMass₁ hMass₁
      k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hSelf DA S₁ hDiff₁ hVel₁ hZero₁
      hUpper₁ hPhase₁ true (S₂ (-r₂)) DataB (dysonGraphEdge t x u₁ v₁) (Or.inl rfl) e j false
  filter_upwards [hAAll,hBAll] with T hAAll hBAll
  intro cL cR C₁ C₂ W hDistinct
  have hL₁ : -T-1≤ -r₁ := by linarith only [C₁.order]
  have hL₂ : -T-1≤ -r₂ := by linarith only [C₂.order]
  have hI (e f : Bool) :
      let X := if e then C₁.leftArc.conjugate else C₁.leftArc
      let Y := if f then C₂.leftArc.conjugate else C₂.leftArc
      IntervalIntegrable (fun r=>Y.velocity r*(H (Y.path r)*Complex.log (Y.path r-X.path (-r₁)))) volume (-T-1) (-r₂) ∧
      IntervalIntegrable (fun q=>X.velocity q*(H (X.path q)*Complex.log (X.path q-Y.path (-r₂)))) volume (-T-1) (-r₁) := by
    have hV:=hAAll f e DA.graph DB.graph C₂
    have hU:=hBAll e f DB.graph DA.graph C₁
    cases e <;> cases f <;> simpa only [H,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
      DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
      Bool.false_eq_true,if_false,if_true,C₁.left_end,C₂.left_end] using! And.intro hV.1 hU.1
  have hMass (e f : Bool) :
      let X := if e then C₁.leftArc.conjugate else C₁.leftArc
      let Y := if f then C₂.leftArc.conjugate else C₂.leftArc
      (∫r in (-T-1)..(-r₂),‖Y.velocity r*(H (Y.path r)*Complex.log (Y.path r-X.path (-r₁)))‖)≤B ∧
      (∫q in (-T-1)..(-r₁),‖X.velocity q*(H (X.path q)*Complex.log (X.path q-Y.path (-r₂)))‖)≤B := by
    have hV:=hAAll f e DA.graph DB.graph C₂
    have hU:=hBAll e f DB.graph DA.graph C₁
    cases e <;> cases f <;> simpa only [H,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
      DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
      Bool.false_eq_true,if_false,if_true,C₁.left_end,C₂.left_end] using! And.intro hV.2 hU.2
  have hRI (e : Bool) :
      IntervalIntegrable (fun r=>(if e then C₂.leftArc.conjugate else C₂.leftArc).velocity r*
        (H ((if e then C₂.leftArc.conjugate else C₂.leftArc).path r)*Complex.log
          ((if e then C₂.leftArc.conjugate else C₂.leftArc).path r-((S₁ (-T)).re:ℂ)))) volume (-T-1) (-r₂) ∧
      IntervalIntegrable (fun q=>(if e then C₁.leftArc.conjugate else C₁.leftArc).velocity q*
        (H ((if e then C₁.leftArc.conjugate else C₁.leftArc).path q)*Complex.log
          ((if e then C₁.leftArc.conjugate else C₁.leftArc).path q-((S₂ (-T)).re:ℂ)))) volume (-T-1) (-r₁) := by
    constructor
    · apply (if e then C₂.leftArc.conjugate else C₂.leftArc).intervalIntegrable_mul_principalLog_sub_of_separated
        hL₂ H (measurable_dysonGraphCountIntegrand x t _ DA.graph)
        (continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht _ DA.graph DA.bounded_re
          DA.velocity_measurable DA.velocity_bound DA.reflection C₂.leftArc (W.nodes₂ true)
          (fun q hq=>(C₂.left_data q hq).2.1.ne') e) ((S₁ (-T)).re:ℂ)
      rintro ⟨q,hq,he⟩
      have hR:=C₂.signed_left_real_point hUpper₂ hq e (by rw [he];exact Complex.ofReal_im _)
      have hE:=congrArg Complex.re he
      rw [Complex.ofReal_re] at hE
      exact hDistinct (hE.symm.trans hR)
    · apply (if e then C₁.leftArc.conjugate else C₁.leftArc).intervalIntegrable_mul_principalLog_sub_of_separated
        hL₁ H (measurable_dysonGraphCountIntegrand x t _ DA.graph)
        (continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht _ DA.graph DA.bounded_re
          DA.velocity_measurable DA.velocity_bound DA.reflection C₁.leftArc (W.nodes₁ true)
          (fun q hq=>(C₁.left_data q hq).2.2.ne') e) ((S₂ (-T)).re:ℂ)
      rintro ⟨q,hq,he⟩
      have hR:=C₁.signed_left_real_point hUpper₁ hq e (by rw [he];exact Complex.ofReal_im _)
      have hE:=congrArg Complex.re he
      rw [Complex.ofReal_re] at hE
      exact hDistinct (hR.symm.trans hE)
  refine ⟨norm_nativeReflectedEndpointLogPair_real_started_le_eight hL₁ hL₂ C₁.leftArc C₂.leftArc H
    C₁.left_start C₂.left_start hI hMass hRI,?_⟩
  intro e f
  let X := if e then C₁.leftArc.conjugate else C₁.leftArc
  let Y := if f then C₂.leftArc.conjugate else C₂.leftArc
  have hXS : X.path (-T-1)=((S₁ (-T)).re:ℂ) := by
    cases e <;> simp only [X,Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate,
      C₁.left_start,Complex.conj_ofReal]
  have hYS : Y.path (-T-1)=((S₂ (-T)).re:ℂ) := by
    cases f <;> simp only [Y,Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate,
      C₂.left_start,Complex.conj_ofReal]
  have hVReal : IntervalIntegrable (fun r=>Y.velocity r*(H (Y.path r)*
      Complex.log (Y.path r-X.path (-T-1)))) volume (-T-1) (-r₂) := by
    rw [hXS]
    exact (hRI f).1
  have hUReal : IntervalIntegrable (fun q=>X.velocity q*(H (X.path q)*
      Complex.log (X.path q-Y.path (-T-1)))) volume (-T-1) (-r₁) := by
    rw [hYS]
    exact (hRI e).2
  exact ⟨((hI e f).1.sub hVReal).congr (fun q _=>by dsimp only [X,Y];ring),
    ((hI e f).2.sub hUReal).congr (fun q _=>by dsimp only [X,Y];ring)⟩

end
end AggarwalHuang
