import AggarwalHuang.DysonCommonRightConnectorData
import AggarwalHuang.DysonRightConnectorDefectTransport
import AggarwalHuang.DysonCommonLeftOtherColorDefectBound
import AggarwalHuang.DysonMorseConnectorDefectCountBound
import AggarwalHuang.DysonNegConjugateAscentArc

/-! # Both genuine graph-count colors and their difference on one right connector -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3500000

theorem DysonCommonRightConnectorData.defect_integrable_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P A : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u₁ v₁| ≤ P)
    (hShift : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    {S₁ S₂ : ℝ → ℂ}
    (C : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P D₁.graph D₂.graph S₁ S₂)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    {Q : ℝ} (hQ : 256*(P^2)⁻¹ ≤ Q)
    (hRight : ∀ q ∈ Icc (P^2)⁻¹ Q,
      (D₁.graph.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re <
        (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re) :
    let U := dysonGlobalAscentArc x ht hv₁ hMass₁ W hUpper hPhase
      (show 0 < (P^2)⁻¹ from inv_pos.mpr (sq_pos_of_pos (by linarith only [hP])))
      (show (P^2)⁻¹ ≤ Q from (show (P^2)⁻¹ ≤ 256*(P^2)⁻¹ from by
        have hε : 0 ≤ (P^2)⁻¹ := inv_nonneg.mpr (sq_nonneg P)
        linarith only [hε]).trans hQ)
    let H₁ := dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) D₁.graph
    let H₂ := dysonGraphCountIntegrand x t (dysonGraphEdge t x u₂ v₂) D₂.graph
    let K₁ := fun z => H₁ z*nativeRightReflectedSimplePoleLogDefect U z
    let K₂ := fun z => H₂ z*nativeRightReflectedSimplePoleLogDefect U z
    let Kdiff := fun z => (H₂ z-H₁ z)*nativeRightReflectedSimplePoleLogDefect U z
    (IntervalIntegrable (fun q => C.arc.velocity q*K₁ (C.arc.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖C.arc.velocity q*K₁ (C.arc.path q)‖) ≤ 86016 ∧
      ‖C.arc.integral K₁‖ ≤ 86016) ∧
    (IntervalIntegrable (fun q => C.arc.velocity q*K₂ (C.arc.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖C.arc.velocity q*K₂ (C.arc.path q)‖) ≤ 86017 ∧
      ‖C.arc.integral K₂‖ ≤ 86017) ∧
    (IntervalIntegrable (fun q => C.arc.velocity q*Kdiff (C.arc.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖C.arc.velocity q*Kdiff (C.arc.path q)‖) ≤ 896000000*(P^6)⁻¹*Real.log P ∧
      ‖C.arc.integral Kdiff‖ ≤ 896000000*(P^6)⁻¹*Real.log P) ∧
    896000000*(P^6)⁻¹*Real.log P ≤ 1 := by
  intro U H₁ H₂ K₁ K₂ Kdiff
  let xn := fun i => -x i
  let DN := D₁.negConj
  let Wm := negConjugatePhaseCurve W
  have hMassN : dysonHeightMass xn (-u₁) v₁=t⁻¹ := by rw [dysonHeightMass_neg_source];exact hMass₁
  have hBandN := dyson_saddle_quarter_band_neg_source x ht hv₁ hMass₁ hX k hBand
  have hUpperM := negConjugatePhaseCurve_upper W hUpper
  have hPhaseM := negConjugatePhaseCurve_ascent_phase x t u₁ v₁ hv₁ W hUpper hPhase
  have hP0 : 0 < P := by linarith only [hP]
  let r := dysonResidueRadialCutoff x u₁ v₁ P
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  have hScaleN : ‖dysonSaddleHessian xn (-u₁) v₁‖*r^2/2=(P^2)⁻¹ := by
    simpa only [xn,r,dysonSaddleHessian_neg_source,Complex.norm_conj] using hScale
  have hH : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hSmall : 8*r ≤ v₁/400 := (phase_radius_budget_of_conditioning hP hH hv₁ hr.le hScale hCondition).2.1
  have hTube : ∀ q ∈ Icc (0:ℝ) 1,
      C.mirror.path q ∈ Metric.ball (stieltjesSpectralPoint (-u₁) v₁) (v₁/400) ∧
      0 < (C.mirror.path q).im ∧ (C.mirror.path q).re < (DN.graph.path (C.mirror.path q).im).re ∧
      (dysonSaddleMorseCoordinate xn t (-u₁) v₁ (C.mirror.path q)/C.direction).re ≤ -r/8 ∧
      ‖dysonSaddleMorseCoordinate xn t (-u₁) v₁ (C.mirror.path q)‖ ≤ 2*r := by
    intro q hq
    rcases C.tube q hq with ⟨hBall,hU,hL,_,hCoord,hNorm,_,_⟩
    exact ⟨hBall,hU,hL,hCoord,hNorm⟩
  have hOtherLeft (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      (C.mirror.path q).re < (D₂.graph.negConj.path (C.mirror.path q).im).re :=
    (C.tube q hq).2.2.2.1
  have hDistance (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      ‖C.mirror.path q-stieltjesSpectralPoint (-u₁) v₁‖ ≤ 4*r := (C.tube q hq).2.2.2.2.2.2.2
  have hLeftM : ∀ q ∈ Icc (P^2)⁻¹ Q,
      (positiveCurveExtension Wm (stieltjesSpectralPoint (-u₁) v₁) q).re <
        (DN.graph.path (positiveCurveExtension Wm (stieltjesSpectralPoint (-u₁) v₁) q).im).re := by
    intro q hq
    have hPoint : positiveCurveExtension Wm (stieltjesSpectralPoint (-u₁) v₁) q=
        -conj (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q) := by
      rw [stieltjesSpectralPoint_neg_re]
      exact positiveCurveExtension_negConjugatePhaseCurve W _ q
    simp only [hPoint,DN,DysonDescentGraphPhaseData.negConj_graph,VerticalGraph.negConj_path,
      Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re]
    exact neg_lt_neg (hRight q hq)
  have hOwn := dysonMorse_connector_graphCount_defect_integrable_bound xn ht hv₁ hMassN
    DN.high DN.low DN.high_upper DN.high_phase DN.high_endpoint DN.high_height
    DN.low_upper DN.low_phase DN.low_endpoint DN.low_mass DN.low_height
    DN.graph DN.bounded_re DN.velocity_measurable DN.velocity_bound DN.reflection DN.velocity_reflection DN.phase
    hP hr hScaleN hSmall C.unit C.hessian ((m+1)-(k+1)) hBandN DN.at_saddle
    Wm hUpperM hPhaseM hQ hLeftM C.mirror hTube C.length hDistance C.phase_avoid DN.high_path DN.low_path
  have hSourceN (i : Fin (m+1)) : |xn i| ≤ A := by simpa only [xn,abs_neg] using hX i
  have hEN : |dysonGraphEdge t xn (-u₁) v₁| ≤ P := by
    simpa only [xn,dysonGraphEdge_neg_source,abs_neg] using hE
  have hShiftN : |-dysonGraphEdge t x u₂ v₂-dysonGraphEdge t xn (-u₁) v₁| ≤ (10000*P^10)⁻¹ := by
    simpa only [xn,dysonGraphEdge_neg_source,neg_sub_neg,abs_sub_comm] using hShift
  have hOther := dyson_common_left_connector_other_color_defect_bound xn ht hv₁ hMassN ((m+1)-(k+1)) hBandN
    hP hN hT hInv hA hAP hSourceN hEN hShiftN DN D₂.graph.negConj
    (D₂.graph.negConj_real_bound D₂.bounded_re) (D₂.graph.negConj_velocity_aestronglyMeasurable D₂.velocity_measurable)
    (D₂.graph.negConj_velocity_bound D₂.velocity_bound) hr hScaleN hSmall C.unit C.hessian
    C.mirror hTube C.length hOtherLeft hDistance C.phase_avoid Wm hUpperM hPhaseM hQ hLeftM
  have hDiff := dyson_common_left_connector_count_difference_defect_bound xn ht hv₁ hMassN ((m+1)-(k+1)) hBandN
    hP hN hT hInv hA hAP hSourceN hEN hShiftN DN D₂.graph.negConj
    (D₂.graph.negConj_real_bound D₂.bounded_re) (D₂.graph.negConj_velocity_aestronglyMeasurable D₂.velocity_measurable)
    (D₂.graph.negConj_velocity_bound D₂.velocity_bound) hr hScaleN hSmall C.unit C.hessian
    C.mirror hTube C.length hOtherLeft hDistance C.phase_avoid Wm hUpperM hPhaseM hQ hLeftM
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hOrder : (P^2)⁻¹ ≤ Q := by linarith only [hQ,hε]
  have hArm := dysonGlobalAscentArc_negConjugate x ht hv₁ hMass₁ W hUpper hPhase hε hOrder
  have hArm' : dysonGlobalAscentArc xn ht hv₁ hMassN Wm hUpperM hPhaseM hε hOrder=U.negConj := hArm
  rw [hArm'] at hOwn hOther hDiff
  simp only [DN,DysonDescentGraphPhaseData.negConj_graph,xn,dysonGraphEdge_neg_source] at hOwn hOther hDiff
  let Hm₁ := dysonGraphCountIntegrand xn t (-dysonGraphEdge t x u₁ v₁) D₁.graph.negConj
  let Hm₂ := dysonGraphCountIntegrand xn t (-dysonGraphEdge t x u₂ v₂) D₂.graph.negConj
  have hMirror₁ (q : ℝ) (hq : q ∈ uIcc (0:ℝ) 1) : H₁ (-conj (C.mirror.path q))= -conj (Hm₁ (C.mirror.path q)) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hq
    have hOff := (C.arc_geometry q hq).2.2.1.ne
    have h := dysonGraphCountIntegrand_neg_conj_source x ht (dysonGraphEdge t x u₁ v₁) D₁.graph
      D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound hOff
    have hh := congrArg (fun z : ℂ => -conj z) h
    simpa only [H₁,Hm₁,xn,DysonCommonRightConnectorData.arc_path,map_neg,Complex.conj_conj,neg_neg] using hh.symm
  have hMirror₂ (q : ℝ) (hq : q ∈ uIcc (0:ℝ) 1) : H₂ (-conj (C.mirror.path q))= -conj (Hm₂ (C.mirror.path q)) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hq
    have hOff := (C.arc_geometry q hq).2.2.2.1.ne
    have h := dysonGraphCountIntegrand_neg_conj_source x ht (dysonGraphEdge t x u₂ v₂) D₂.graph
      D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound hOff
    have hh := congrArg (fun z : ℂ => -conj z) h
    simpa only [H₂,Hm₂,xn,DysonCommonRightConnectorData.arc_path,map_neg,Complex.conj_conj,neg_neg] using hh.symm
  have hMirrorDiff (q : ℝ) (hq : q ∈ uIcc (0:ℝ) 1) :
      H₂ (-conj (C.mirror.path q))-H₁ (-conj (C.mirror.path q))= -conj (Hm₂ (C.mirror.path q)-Hm₁ (C.mirror.path q)) := by
    rw [hMirror₁ q hq,hMirror₂ q hq,map_sub]
    ring
  have hOwnR := native_right_connector_defect_integrable_bound U C.mirror Hm₁ H₁ hMirror₁ (by norm_num) hOwn.1 hOwn.2.1
  have hOtherR := native_right_connector_defect_integrable_bound U C.mirror Hm₂ H₂ hMirror₂ (by norm_num) hOther.1 hOther.2.1
  have hDiffR := native_right_connector_defect_integrable_bound U C.mirror (fun z => Hm₂ z-Hm₁ z)
    (fun z => H₂ z-H₁ z) hMirrorDiff (by norm_num) hDiff.1 hDiff.2.1
  exact ⟨hOwnR,hOtherR,hDiffR,dyson_common_left_count_difference_defect_budget_le_one hP⟩

end
end AggarwalHuang
