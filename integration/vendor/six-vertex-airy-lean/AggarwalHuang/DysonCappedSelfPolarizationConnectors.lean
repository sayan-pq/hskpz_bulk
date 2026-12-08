import AggarwalHuang.DysonSourceCommonLeftCountDifferenceConnector
import AggarwalHuang.DysonSourceCommonRightCountDifferenceConnector
import AggarwalHuang.DysonLeftTubeCountSelfPairBound
import AggarwalHuang.DysonRightTubeCountSelfPairBound

/-! # Actual two-color cutoff connectors with complete same-color self-pair bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3200000

theorem exists_dyson_capped_self_polarization_connectors {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 8000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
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
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    ∃ CL CR : DysonContourArc 0 1,
      CL.path 0=S₁ (-r₁) ∧ CL.path 1=S₂ (-r₂) ∧
      CR.path 0=S₂ r₂ ∧ CR.path 1=S₁ r₁ ∧
      (∀q∈Icc (0:ℝ) 1,0<(CL.path q).im ∧
        (CL.path q).re<(D₁.graph.path (CL.path q).im).re ∧
        (CL.path q).re<(D₂.graph.path (CL.path q).im).re) ∧
      (∀q∈Icc (0:ℝ) 1,0<(CR.path q).im ∧
        (D₁.graph.path (CR.path q).im).re<(CR.path q).re ∧
        (D₂.graph.path (CR.path q).im).re<(CR.path q).re) ∧
      ‖nativeReflectedDividedDifferencePair CL CL
        (dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) D₁.graph)‖≤2000000 ∧
      ‖nativeReflectedDividedDifferencePair CR CR
        (dysonGraphCountIntegrand x t (dysonGraphEdge t x u₂ v₂) D₂.graph)‖≤2000000 := by
  intro r₁ r₂
  have hP' : 1000000≤P := by linarith only [hP]
  have hr₁ : 0<r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP] : 0<P)).1
  have hr₂ : 0<r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0<P)).1
  obtain ⟨_,CL,_,_,_,hLS,hLE,hTube,hLength,_,_,_,_⟩ :=
    exists_dyson_source_common_left_connector_with_count_difference_bound x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP' hN hT hInv hA hAP hX ha hb hShift hCenters D₁ D₂
      S₁ S₂ hS₁ hS₂ hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwnCut₁ hOwnCut₂
  have hC : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖≤
      8*P*|dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| := by
    simpa only [norm_sub_rev,abs_sub_comm] using hCenters
  obtain ⟨R,_,_,_⟩ := exists_dyson_source_common_right_connector_with_count_difference_bound
    x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁ hP' hN hT hInv hA hAP hX hb ha
      (by simpa only [abs_sub_comm] using hShift) hC D₂ D₁ S₂ S₁ hS₂ hS₁
      hZero₂ hZero₁ hUpper₂ hUpper₁ hPhase₂ hPhase₁ hOwnCut₂ hOwnCut₁
  have hLeft (q : ℝ) (hq : q∈Icc (0:ℝ) 1) :
      0<(CL.path q).im ∧ (CL.path q).re<(D₁.graph.path (CL.path q).im).re ∧
        (CL.path q).re<(D₂.graph.path (CL.path q).im).re := by
    rcases hTube q hq with ⟨_,hU,hL,hL',_,_,_,_⟩
    exact ⟨hU,hL,hL'⟩
  have hRight (q : ℝ) (hq : q∈Icc (0:ℝ) 1) :
      0<(R.arc.path q).im ∧ (D₁.graph.path (R.arc.path q).im).re<(R.arc.path q).re ∧
        (D₂.graph.path (R.arc.path q).im).re<(R.arc.path q).re := by
    rcases R.arc_geometry q hq with ⟨_,hU,hL,hL',_,_⟩
    exact ⟨hU,hL',hL⟩
  have hLB := D₁.left_tube_count_self_pair_bound k₁ hBand₁ hP CL (by norm_num)
    (fun q hq => by
      rcases hTube q hq with ⟨_,_,_,_,_,_,_,hD⟩
      change _≤4*r₁ at hD
      change _≤12*r₁
      linarith only [hD,hr₁])
    (by change _≤20*r₁;change _≤8*r₁ at hLength;linarith only [hLength,hr₁])
    (fun q hq => (hLeft q hq).2.1)
  have hRB := D₂.right_tube_count_self_pair_bound k₂ hBand₂ hP hX R.arc (by norm_num)
    (fun q hq => by
      have hD := (R.arc_geometry q hq).2.2.2.2.2
      change _≤4*r₂ at hD
      change _≤12*r₂
      linarith only [hD,hr₂])
    (by have hL:=R.arc_length;change _≤8*r₂ at hL;change _≤20*r₂;linarith only [hL,hr₂])
    (fun q hq => (hRight q hq).2.2)
  exact ⟨CL,R.arc,hLS,hLE,R.arc_start,R.arc_finish,hLeft,hRight,hLB,hRB⟩

end
end AggarwalHuang
