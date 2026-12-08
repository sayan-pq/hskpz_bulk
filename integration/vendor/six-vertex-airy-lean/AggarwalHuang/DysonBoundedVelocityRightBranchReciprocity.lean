import AggarwalHuang.DysonBoundedVelocityReflectedBranchReciprocity
import AggarwalHuang.DysonDistinctAscentRightCorrection

/-! # RIGHT capped reciprocity with actual weak native regularity -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

private theorem negConj_continuousOn {P : ℝ→ℂ} {J : Set ℝ} {H : ℂ→ℂ}
    (hH : ContinuousOn H (P '' J)) :
    ContinuousOn (dysonNegConjugateFunction H) ((fun q=> -conj (P q)) '' J) := by
  have hT : Continuous (fun z:ℂ=> -conj z) := Complex.continuous_conj.neg
  have hMaps : MapsTo (fun z:ℂ=> -conj z) ((fun q=> -conj (P q)) '' J) (P '' J) := by
    rintro z ⟨q,hq,rfl⟩
    exact ⟨q,hq,by simp only [map_neg,Complex.conj_conj,neg_neg]⟩
  exact (Complex.continuous_conj.comp_continuousOn (hH.comp hT.continuousOn hMaps)).neg

theorem native_right_reflected_branch_reciprocity_of_bounded_velocity_and_log_integrable
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUB : ∃B:ℝ,∀ᵐq:ℝ∂volume.restrict (Icc a b),‖U.velocity q‖≤B)
    (hVB : ∃B:ℝ,∀ᵐq:ℝ∂volume.restrict (Icc c d),‖V.velocity q‖≤B)
    (H : ℂ→ℂ)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hHUS : ContinuousOn H (U.conjugate.path '' Icc a b))
    (hHVS : ContinuousOn H (V.conjugate.path '' Icc c d))
    (hBase : ∀e f:Bool,Integrable (fun p:ℝ×ℝ=>
      (dysonConjugateIf e (U.path p.1)-dysonConjugateIf f (V.path p.2))⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNo : ∀e f:Bool,∀ᵐp:ℝ×ℝ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),
      dysonConjugateIf e (U.path p.1)≠dysonConjugateIf f (V.path p.2))
    (hLog : ∀e f:Bool,
      let X:=if e then U.negConj.conjugate else U.negConj
      let Y:=if f then V.negConj.conjugate else V.negConj
      let HN:=dysonNegConjugateFunction H
      IntervalIntegrable (fun r=>Y.velocity r*(HN (Y.path r)*
        (Complex.log (Y.path r-X.path b)-Complex.log (Y.path r-X.path a)))) volume c d ∧
      IntervalIntegrable (fun q=>X.velocity q*(HN (X.path q)*
        (Complex.log (X.path q-Y.path d)-Complex.log (X.path q-Y.path c)))) volume a b) :
    nativeRightReflectedBranchCorrectionPair U V H=
      -nativeReflectedDividedDifferencePair U V H-nativeRightReflectedEndpointLogPair U V H := by
  have hUN : ∃B:ℝ,∀ᵐq:ℝ∂volume.restrict (Icc a b),‖U.negConj.velocity q‖≤B := by
    obtain ⟨B,hB⟩:=hUB
    exact ⟨B,hB.mono fun q h=>by simpa only [DysonContourArc.negConj_velocity,norm_neg,Complex.norm_conj] using h⟩
  have hVN : ∃B:ℝ,∀ᵐq:ℝ∂volume.restrict (Icc c d),‖V.negConj.velocity q‖≤B := by
    obtain ⟨B,hB⟩:=hVB
    exact ⟨B,hB.mono fun q h=>by simpa only [DysonContourArc.negConj_velocity,norm_neg,Complex.norm_conj] using h⟩
  have hB (e f:Bool) : Integrable (fun p:ℝ×ℝ=>
      (dysonConjugateIf e (U.negConj.path p.1)-dysonConjugateIf f (V.negConj.path p.2))⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    have h := (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hBase e f)).neg
    apply h.congr
    exact ae_of_all _ fun p=>by
      change -conj ((dysonConjugateIf e (U.path p.1)-dysonConjugateIf f (V.path p.2))⁻¹)=
        (dysonConjugateIf e (U.negConj.path p.1)-dysonConjugateIf f (V.negConj.path p.2))⁻¹
      have hDiff : dysonConjugateIf e (U.negConj.path p.1)-dysonConjugateIf f (V.negConj.path p.2)=
          -conj (dysonConjugateIf e (U.path p.1)-dysonConjugateIf f (V.path p.2)) := by
        cases e <;> cases f <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
          DysonContourArc.negConj_path,map_sub,map_neg,Complex.conj_conj] <;> ring
      rw [hDiff,inv_neg,map_inv₀]
  have hN (e f:Bool) : ∀ᵐp:ℝ×ℝ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),
      dysonConjugateIf e (U.negConj.path p.1)≠dysonConjugateIf f (V.negConj.path p.2) := by
    filter_upwards [hNo e f] with p hp
    intro he
    apply hp
    have h:=congrArg (fun z:ℂ=> -conj z) he
    cases e <;> cases f <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
      DysonContourArc.negConj_path,map_neg,Complex.conj_conj,neg_neg] using h
  have hUC := negConj_continuousOn hHU
  have hVC := negConj_continuousOn hHV
  have hUSC := negConj_continuousOn hHUS
  have hVSC := negConj_continuousOn hHVS
  have h:=native_reflected_branch_reciprocity_of_bounded_velocity_and_log_integrable hab hcd U.negConj V.negConj
    hUN hVN (dysonNegConjugateFunction H) hUC hVC
    (by simpa only [DysonContourArc.negConj,DysonContourArc.conjugate,map_neg,Complex.conj_conj] using hUSC)
    (by simpa only [DysonContourArc.negConj,DysonContourArc.conjugate,map_neg,Complex.conj_conj] using hVSC)
    hB hN hLog
  have hMirror := nativeReflectedBranchCorrectionPair_negConj_eq_conj_right U V H (dysonNegConjugateFunction H)
    (fun q _=>dysonNegConjugateFunction_neg_conj H (U.path q))
    (fun q _=>dysonNegConjugateFunction_neg_conj H (U.conjugate.path q))
    (fun q _=>dysonNegConjugateFunction_neg_conj H (V.path q))
    (fun q _=>dysonNegConjugateFunction_neg_conj H (V.conjugate.path q))
  rw [hMirror,nativeReflectedDividedDifferencePair_negConj] at h
  have hc:=congrArg conj h
  simpa only [map_sub,map_neg,Complex.conj_conj,nativeRightReflectedEndpointLogPair,nativeReflectedEndpointLogPair] using hc

end
end AggarwalHuang
