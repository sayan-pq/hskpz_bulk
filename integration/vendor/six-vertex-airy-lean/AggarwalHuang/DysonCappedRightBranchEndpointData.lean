import AggarwalHuang.DysonCappedLeftEndpointLogPairBound
import AggarwalHuang.NativeRealFinishedReflectedEndpointLogs
import AggarwalHuang.DysonNegConjugateEndpointLogMass
import AggarwalHuang.DysonDistinctAscentRightCorrection

/-! # The rotated RIGHT endpoint error has the same actual source bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4200000

private theorem signed_right_real_point {S : ℝ→ℂ}
    {GA GB : VerticalGraph} {r T q : ℝ} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hUpper : ∀p,0<(S p).im) (hq : q∈Icc r (T+1)) (e : Bool)
    (hIm : ((if e then C.rightArc.conjugate else C.rightArc).path q).im=0) :
    ((if e then C.rightArc.conjugate else C.rightArc).path q).re=(S T).re := by
  have hi : (C.rightArc.path q).im=0 := by
    cases e
    · exact hIm
    · change -(C.rightArc.path q).im=0 at hIm
      linarith only [hIm]
  have hRe : (C.rightArc.path q).re=(S T).re := by
    by_cases hqT : T≤q
    · rw [C.right_cap q ⟨hqT,hq.2⟩]
      simp only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
        Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    · have hh:=hUpper q
      rw [C.right_radial q ⟨hq.1,le_of_not_ge hqT⟩] at hi
      exact (hh.ne' hi).elim
  cases e <;> exact hRe

theorem eventually_dyson_capped_right_branch_endpoint_data {m : ℕ}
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
    let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u₂ v₂) DB.graph
    ∀ᶠ T : ℝ in atTop,∀ cL cR : ℝ,
      ∀ C₁ : DysonRealCappedFarArcPair S₁ DB.graph DA.graph r₁ T,
      ∀ C₂ : DysonRealCappedFarArcPair S₂ DA.graph DB.graph r₂ T,
      DysonCommonCappedResidueWindow x S₁ S₂ DA.graph DB.graph r₁ r₂ T P cL cR C₁ C₂ →
      (S₁ T).re≠(S₂ T).re →
      ‖nativeRightReflectedEndpointLogPair C₂.rightArc C₁.rightArc H‖≤8*((10^31:ℝ)*(Real.log P)^5+1) ∧
      ∀e f : Bool,
        let X := if e then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj
        let Y := if f then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj
        let HN := dysonNegConjugateFunction H
        IntervalIntegrable (fun r=>Y.velocity r*(HN (Y.path r)*
          (Complex.log (Y.path r-X.path (T+1))-Complex.log (Y.path r-X.path r₂)))) volume r₁ (T+1) ∧
        IntervalIntegrable (fun q=>X.velocity q*(HN (X.path q)*
          (Complex.log (X.path q-Y.path (T+1))-Complex.log (X.path q-Y.path r₁)))) volume r₂ (T+1) := by
  intro r₁ r₂ H
  let B := (10^31:ℝ)*(Real.log P)^5+1
  let HN := dysonNegConjugateFunction H
  have hHM : Measurable H := measurable_dysonGraphCountIntegrand x t _ DB.graph
  have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|≤(10000*P^10)⁻¹ := by
    simpa only [abs_sub_comm] using hShift.le
  have hSelf : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂|≤(10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  let DataB := dyson_radial_cutoff_endpoint_log_data_of_source x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShift' S₂ S₁ hUpper₂ hPhase₂
    hDiff₁.continuous hZero₁ hUpper₁ hPhase₁ false false
  let DataA := dyson_radial_cutoff_endpoint_log_data_of_source x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le S₁ S₂ hUpper₁ hPhase₁
    hDiff₂.continuous hZero₂ hUpper₂ hPhase₂ false false
  have hAAll := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₂ hv₁ hMass₂ hMass₁
      k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShift' DB S₁ hDiff₁ hVel₁ hZero₁
      hUpper₁ hPhase₁ false (S₂ r₂) DataB (dysonGraphEdge t x u₂ v₂) (Or.inl rfl) e j true
  have hBAll := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₂ hv₂ hMass₂ hMass₂
      k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hSelf DB S₂ hDiff₂ hVel₂ hZero₂
      hUpper₂ hPhase₂ false (S₁ r₁) DataA (dysonGraphEdge t x u₂ v₂) (Or.inl rfl) e j true
  filter_upwards [hAAll,hBAll] with T hAAll hBAll
  intro cL cR C₁ C₂ W hDistinct
  have hR₁ : r₁≤T+1 := by linarith only [C₁.order]
  have hR₂ : r₂≤T+1 := by linarith only [C₂.order]
  have hOriginal (e f : Bool) :
      let X := if e then C₂.rightArc.conjugate else C₂.rightArc
      let Y := if f then C₁.rightArc.conjugate else C₁.rightArc
      (IntervalIntegrable (fun r=>Y.velocity r*(H (Y.path r)*Complex.log (X.path r₂-Y.path r))) volume r₁ (T+1) ∧
      (∫r in r₁..(T+1),‖Y.velocity r*(H (Y.path r)*Complex.log (X.path r₂-Y.path r))‖)≤B) ∧
      (IntervalIntegrable (fun q=>X.velocity q*(H (X.path q)*Complex.log (Y.path r₁-X.path q))) volume r₂ (T+1) ∧
      (∫q in r₂..(T+1),‖X.velocity q*(H (X.path q)*Complex.log (Y.path r₁-X.path q))‖)≤B) := by
    have hV:=hAAll f e DB.graph DA.graph C₁
    have hU:=hBAll e f DA.graph DB.graph C₂
    cases e <;> cases f <;> simpa only [H,B,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
      DysonRealCappedFarArcPair.selectArc,DysonContourArc.conjugate,dysonConjugateIf,
      Bool.false_eq_true,if_false,if_true,C₁.right_start,C₂.right_start] using! And.intro hV hU
  have hMirror (e f : Bool) :
      let X := if e then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj
      let Y := if f then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj
      (IntervalIntegrable (fun r=>Y.velocity r*(HN (Y.path r)*Complex.log (Y.path r-X.path r₂))) volume r₁ (T+1) ∧
      (∫r in r₁..(T+1),‖Y.velocity r*(HN (Y.path r)*Complex.log (Y.path r-X.path r₂))‖)≤B) ∧
      (IntervalIntegrable (fun q=>X.velocity q*(HN (X.path q)*Complex.log (X.path q-Y.path r₁))) volume r₂ (T+1) ∧
      (∫q in r₂..(T+1),‖X.velocity q*(HN (X.path q)*Complex.log (X.path q-Y.path r₁))‖)≤B) := by
    let X := if e then C₂.rightArc.conjugate else C₂.rightArc
    let Y := if f then C₁.rightArc.conjugate else C₁.rightArc
    have hVM := Y.negConj_reverse_endpoint_log_integrable_and_mass_eq hR₁ H hHM (X.path r₂) (hOriginal e f).1.1
    have hUM := X.negConj_reverse_endpoint_log_integrable_and_mass_eq hR₂ H hHM (Y.path r₁) (hOriginal e f).2.1
    have hV := And.intro hVM.1 (hVM.2.trans_le (hOriginal e f).1.2)
    have hU := And.intro hUM.1 (hUM.2.trans_le (hOriginal e f).2.2)
    cases e <;> cases f <;> simpa only [X,Y,HN,DysonContourArc.negConj,DysonContourArc.conjugate,
      map_neg,Complex.conj_conj,Bool.false_eq_true,if_false,if_true] using And.intro hV hU
  have hRemote (e : Bool) :
      IntervalIntegrable (fun r=>(if e then C₁.rightArc.conjugate else C₁.rightArc).velocity r*
        (H ((if e then C₁.rightArc.conjugate else C₁.rightArc).path r)*Complex.log
          (((S₂ T).re:ℂ)-(if e then C₁.rightArc.conjugate else C₁.rightArc).path r))) volume r₁ (T+1) ∧
      IntervalIntegrable (fun q=>(if e then C₂.rightArc.conjugate else C₂.rightArc).velocity q*
        (H ((if e then C₂.rightArc.conjugate else C₂.rightArc).path q)*Complex.log
          (((S₁ T).re:ℂ)-(if e then C₂.rightArc.conjugate else C₂.rightArc).path q))) volume r₂ (T+1) := by
    constructor
    · apply (if e then C₁.rightArc.conjugate else C₁.rightArc).intervalIntegrable_mul_principalLog_of_separated
        hR₁ H hHM
        (continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht _ DB.graph DB.bounded_re
          DB.velocity_measurable DB.velocity_bound DB.reflection C₁.rightArc (W.nodes₁ false)
          (fun q hq=>(C₁.right_data q hq).2.1.ne) e) ((S₂ T).re:ℂ)
      rintro ⟨q,hq,he⟩
      have hR:=signed_right_real_point C₁ hUpper₁ hq e (by rw [he];exact Complex.ofReal_im _)
      have hE:=congrArg Complex.re he
      rw [Complex.ofReal_re] at hE
      exact hDistinct (hR.symm.trans hE)
    · apply (if e then C₂.rightArc.conjugate else C₂.rightArc).intervalIntegrable_mul_principalLog_of_separated
        hR₂ H hHM
        (continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht _ DB.graph DB.bounded_re
          DB.velocity_measurable DB.velocity_bound DB.reflection C₂.rightArc (W.nodes₂ false)
          (fun q hq=>(C₂.right_data q hq).2.2.ne) e) ((S₁ T).re:ℂ)
      rintro ⟨q,hq,he⟩
      have hR:=signed_right_real_point C₂ hUpper₂ hq e (by rw [he];exact Complex.ofReal_im _)
      have hE:=congrArg Complex.re he
      rw [Complex.ofReal_re] at hE
      exact hDistinct (hE.symm.trans hR)
  have hRI (e : Bool) :
      IntervalIntegrable (fun r=>(if e then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj).velocity r*
        (HN ((if e then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj).path r)*Complex.log
          ((if e then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj).path r-((- (S₂ T).re:ℝ):ℂ)))) volume r₁ (T+1) ∧
      IntervalIntegrable (fun q=>(if e then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj).velocity q*
        (HN ((if e then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj).path q)*Complex.log
          ((if e then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj).path q-((- (S₁ T).re:ℝ):ℂ)))) volume r₂ (T+1) := by
    have hVM := (if e then C₁.rightArc.conjugate else C₁.rightArc).negConj_reverse_endpoint_log_integrable_and_mass_eq
      hR₁ H hHM ((S₂ T).re:ℂ) (hRemote e).1
    have hUM := (if e then C₂.rightArc.conjugate else C₂.rightArc).negConj_reverse_endpoint_log_integrable_and_mass_eq
      hR₂ H hHM ((S₁ T).re:ℂ) (hRemote e).2
    cases e <;> simpa only [HN,DysonContourArc.negConj,DysonContourArc.conjugate,map_neg,Complex.conj_conj,
      Complex.conj_ofReal,Complex.ofReal_neg,Bool.false_eq_true,if_false,if_true] using And.intro hVM.1 hUM.1
  have hBound := norm_nativeReflectedEndpointLogPair_real_finished_le_eight hR₂ hR₁ C₂.rightArc.negConj C₁.rightArc.negConj HN
    (A:= -(S₂ T).re) (B:= -(S₁ T).re)
    (by simp only [DysonContourArc.negConj_path,C₂.right_end,Complex.conj_ofReal,Complex.ofReal_neg])
    (by simp only [DysonContourArc.negConj_path,C₁.right_end,Complex.conj_ofReal,Complex.ofReal_neg])
    (fun e f=>⟨(hMirror e f).1.1,(hMirror e f).2.1⟩)
    (fun e f=>⟨(hMirror e f).1.2,(hMirror e f).2.2⟩) hRI
  refine ⟨?_,?_⟩
  · simpa only [nativeRightReflectedEndpointLogPair,Complex.norm_conj,HN] using hBound
  · intro e f
    let X := if e then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj
    let Y := if f then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj
    have hXE : X.path (T+1)=((- (S₂ T).re:ℝ):ℂ) := by
      cases e <;> simp only [X,Bool.false_eq_true,if_false,if_true,DysonContourArc.negConj,
        DysonContourArc.conjugate,C₂.right_end,Complex.conj_ofReal,Complex.ofReal_neg,
        map_neg,Complex.conj_conj]
    have hYE : Y.path (T+1)=((- (S₁ T).re:ℝ):ℂ) := by
      cases f <;> simp only [Y,Bool.false_eq_true,if_false,if_true,DysonContourArc.negConj,
        DysonContourArc.conjugate,C₁.right_end,Complex.conj_ofReal,Complex.ofReal_neg,
        map_neg,Complex.conj_conj]
    have hVReal : IntervalIntegrable (fun r=>Y.velocity r*(HN (Y.path r)*
        Complex.log (Y.path r-X.path (T+1)))) volume r₁ (T+1) := by
      rw [hXE]
      exact (hRI f).1
    have hUReal : IntervalIntegrable (fun q=>X.velocity q*(HN (X.path q)*
        Complex.log (X.path q-Y.path (T+1)))) volume r₂ (T+1) := by
      rw [hYE]
      exact (hRI e).2
    exact ⟨(hVReal.sub (hMirror e f).1.1).congr (fun q _=>by dsimp only [X,Y];ring),
      (hUReal.sub (hMirror e f).2.1).congr (fun q _=>by dsimp only [X,Y];ring)⟩

end
end AggarwalHuang
