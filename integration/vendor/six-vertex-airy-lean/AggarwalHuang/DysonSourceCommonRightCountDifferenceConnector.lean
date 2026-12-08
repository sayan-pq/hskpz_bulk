import AggarwalHuang.DysonCommonRightConnectorData
import AggarwalHuang.DysonSourceCommonLeftCountDifferenceConnector
import AggarwalHuang.DysonActualFarRightFirstCapNativeLimit
import AggarwalHuang.DysonNegConjugateAscentArc

namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 5000000

private theorem reflected_radial_own_cut {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S : ℝ → ℂ) (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hOwn : ∀ r,(D.graph.path (S r).im).re < (S r).re ↔ 0 < r) (r : ℝ) :
    (D.negConj.graph.path (-conj (S (-r))).im).re < (-conj (S (-r))).re ↔ 0 < r := by
  simp only [DysonDescentGraphPhaseData.negConj_graph,VerticalGraph.negConj_path,
    Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re,neg_lt_neg_iff]
  rcases lt_trichotomy 0 r with hr|rfl|hr
  · have hNot : ¬(D.graph.path (S (-r)).im).re < (S (-r)).re := fun hc => by
      have hp := (hOwn (-r)).mp hc
      linarith only [hr,hp]
    have hNe : (D.graph.path (S (-r)).im).re ≠ (S (-r)).re := by
      intro he
      have hz := (dyson_radial_ascent_graph_re_collision_iff_zero x hv D.graph D.at_saddle
        (fun y hy => (D.phase y hy).2) S hZero hUpper hPhase (-r)).mp he
      linarith only [hr,hz]
    exact iff_of_true (lt_of_le_of_ne (not_lt.mp hNot) hNe.symm) hr
  · simp only [neg_zero,hZero,stieltjesSpectralPoint_im,D.at_saddle,lt_self_iff_false]
  · have hOld := (hOwn (-r)).mpr (neg_pos.mpr hr)
    exact iff_of_false (not_lt_of_ge hOld.le) (not_lt_of_ge hr.le)

theorem exists_dyson_source_common_right_connector_with_count_difference_bound {m : ℕ}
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
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hOwnCut₁ : ∀ r,(D₁.graph.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(D₂.graph.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r) :
    let H := fun z => dysonGraphCountIntegrand x t (dysonGraphEdge t x u₂ v₂) D₂.graph z-
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) D₁.graph z
    ∃ C : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P D₁.graph D₂.graph S₁ S₂,
      IntervalIntegrable (fun q => C.arc.velocity q*H (C.arc.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖C.arc.velocity q*H (C.arc.path q)‖) ≤ 16000000*(P^6)⁻¹*Real.log P ∧
      ‖C.arc.integral H‖ ≤ 16000000*(P^6)⁻¹*Real.log P := by
  intro H
  let xn := fun i => -x i
  let SM₁ := fun r => -conj (S₁ (-r))
  let SM₂ := fun r => -conj (S₂ (-r))
  let DM₁ := D₁.negConj
  let DM₂ := D₂.negConj
  have hMassM₁ : dysonHeightMass xn (-u₁) v₁=t⁻¹ := by rw [dysonHeightMass_neg_source];exact hMass₁
  have hMassM₂ : dysonHeightMass xn (-u₂) v₂=t⁻¹ := by rw [dysonHeightMass_neg_source];exact hMass₂
  have hXM (i : Fin (m+1)) : |xn i| ≤ A := by simpa only [xn,abs_neg] using hX i
  have hBandM₁ := dyson_saddle_quarter_band_neg_source x ht hv₁ hMass₁ hX k₁ hBand₁
  have hBandM₂ := dyson_saddle_quarter_band_neg_source x ht hv₂ hMass₂ hX k₂ hBand₂
  have haM : |dysonGraphEdge t xn (-u₁) v₁| ≤ P := by simpa only [xn,dysonGraphEdge_neg_source,abs_neg] using ha
  have hbM : |dysonGraphEdge t xn (-u₂) v₂| ≤ P := by simpa only [xn,dysonGraphEdge_neg_source,abs_neg] using hb
  have hShiftM : |dysonGraphEdge t xn (-u₁) v₁-dysonGraphEdge t xn (-u₂) v₂| ≤ (10000*P^10)⁻¹ := by
    simpa only [xn,dysonGraphEdge_neg_source,neg_sub_neg,abs_sub_comm] using hShift
  have hCentersM : ‖stieltjesSpectralPoint (-u₂) v₂-stieltjesSpectralPoint (-u₁) v₁‖ ≤
      8*P*|dysonGraphEdge t xn (-u₁) v₁-dysonGraphEdge t xn (-u₂) v₂| := by
    rw [stieltjesSpectralPoint_neg_re,stieltjesSpectralPoint_neg_re]
    have hEq : -conj (stieltjesSpectralPoint u₂ v₂)- -conj (stieltjesSpectralPoint u₁ v₁)=
        -conj (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁) := by simp only [map_sub];ring
    rw [hEq,norm_neg,Complex.norm_conj]
    simpa only [xn,dysonGraphEdge_neg_source,neg_sub_neg,abs_sub_comm] using hCenters
  have hSM₁ : Continuous SM₁ := (Complex.continuous_conj.comp (hS₁.comp continuous_neg)).neg
  have hSM₂ : Continuous SM₂ := (Complex.continuous_conj.comp (hS₂.comp continuous_neg)).neg
  have hZM₁ : SM₁ 0=stieltjesSpectralPoint (-u₁) v₁ := by simp only [SM₁,neg_zero,hZero₁,stieltjesSpectralPoint_neg_re]
  have hZM₂ : SM₂ 0=stieltjesSpectralPoint (-u₂) v₂ := by simp only [SM₂,neg_zero,hZero₂,stieltjesSpectralPoint_neg_re]
  have hUM₁ (r : ℝ) : 0 < (SM₁ r).im := by simpa only [SM₁,Complex.neg_im,Complex.conj_im,neg_neg] using hUpper₁ (-r)
  have hUM₂ (r : ℝ) : 0 < (SM₂ r).im := by simpa only [SM₂,Complex.neg_im,Complex.conj_im,neg_neg] using hUpper₂ (-r)
  have hPM₁ := neg_conjugate_radial_phase x hv₁ S₁ hUpper₁ hPhase₁
  have hPM₂ := neg_conjugate_radial_phase x hv₂ S₂ hUpper₂ hPhase₂
  have hCM₁ := reflected_radial_own_cut D₁ S₁ hZero₁ hUpper₁ hPhase₁ hOwnCut₁
  have hCM₂ := reflected_radial_own_cut D₂ S₂ hZero₂ hUpper₂ hPhase₂ hOwnCut₂
  obtain ⟨cm,Um,hcm,hcmRe,hDir,hStart,hEnd,hTube,hLength,hAvoid,hIM,hBM,hNM⟩ :=
    exists_dyson_source_common_left_connector_with_count_difference_bound xn ht hv₁ hv₂ hMassM₁ hMassM₂
      ((m+1)-(k₁+1)) ((m+1)-(k₂+1)) hBandM₁ hBandM₂ hP hN hT hInv hA hAP hXM
      haM hbM hShiftM hCentersM DM₁ DM₂ SM₁ SM₂ hSM₁ hSM₂ hZM₁ hZM₂ hUM₁ hUM₂ hPM₁ hPM₂ hCM₁ hCM₂
  have hCut (u v : ℝ) : dysonResidueRadialCutoff xn (-u) v P=dysonResidueRadialCutoff x u v P := by
    simp only [dysonResidueRadialCutoff,xn,dysonSaddleHessian_neg_source,Complex.norm_conj]
  let C : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P D₁.graph D₂.graph S₁ S₂ := {
    direction := cm,mirror := Um,unit := hcm,direction_re := hcmRe,hessian := hDir
    start := by simpa only [SM₁,hCut,neg_neg] using hStart
    finish := by simpa only [SM₂,hCut,neg_neg] using hEnd
    tube := by simpa only [DM₁,DM₂,DysonDescentGraphPhaseData.negConj_graph,hCut] using hTube
    length := by simpa only [hCut] using hLength
    phase_avoid := hAvoid }
  let HM := fun z => dysonGraphCountIntegrand xn t (dysonGraphEdge t xn (-u₂) v₂) DM₂.graph z-
    dysonGraphCountIntegrand xn t (dysonGraphEdge t xn (-u₁) v₁) DM₁.graph z
  have hReflect (q : ℝ) (hq : q ∈ uIcc (0:ℝ) 1) : H (-conj (Um.path q))= -conj (HM (Um.path q)) := by
    have hqC : q ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hq
    have hData := C.arc_geometry q hqC
    have hOff₁ : (D₁.graph.path (C.arc.path q).im).re ≠ (C.arc.path q).re := hData.2.2.1.ne
    have hOff₂ : (D₂.graph.path (C.arc.path q).im).re ≠ (C.arc.path q).re := hData.2.2.2.1.ne
    have h₁ := dysonGraphCountIntegrand_neg_conj_source x ht (dysonGraphEdge t x u₁ v₁) D₁.graph
      D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound hOff₁
    have h₂ := dysonGraphCountIntegrand_neg_conj_source x ht (dysonGraphEdge t x u₂ v₂) D₂.graph
      D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound hOff₂
    simp only [C,DysonCommonRightConnectorData.arc_path,map_neg,Complex.conj_conj,neg_neg] at h₁ h₂
    have h₁R := congrArg (fun z : ℂ => -conj z) h₁
    have h₂R := congrArg (fun z : ℂ => -conj z) h₂
    simp only [map_neg,Complex.conj_conj,neg_neg] at h₁R h₂R
    dsimp only [H,HM,DM₁,DM₂,xn]
    rw [dysonGraphEdge_neg_source,dysonGraphEdge_neg_source,DysonDescentGraphPhaseData.negConj_graph,
      DysonDescentGraphPhaseData.negConj_graph]
    rw [←h₁R,←h₂R]
    simp only [map_sub]
    ring
  have hI : IntervalIntegrable (fun q => C.arc.velocity q*H (C.arc.path q)) volume 0 1 :=
    (Um.intervalIntegrable_negConj_integrand_iff HM H hReflect).mpr hIM
  have hMassEq : (∫ q in (0:ℝ)..1,‖C.arc.velocity q*H (C.arc.path q)‖)=
      ∫ q in (0:ℝ)..1,‖Um.velocity q*HM (Um.path q)‖ := by
    apply intervalIntegral.integral_congr
    intro q hq
    have h := Um.negConj_integrand_eq_conj HM H hReflect hq
    simpa only [C,DysonCommonRightConnectorData.arc,Complex.norm_conj] using congrArg norm h
  refine ⟨C,hI,hMassEq.trans_le hBM,?_⟩
  exact (Um.norm_integral_negConj_eq HM H hReflect).trans_le hNM

end
end AggarwalHuang
