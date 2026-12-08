import AggarwalHuang.DysonFiniteAscentPhaseData
import AggarwalHuang.DysonRightGraphCountFourEndpointPolarization
import AggarwalHuang.DysonCovarianceWeightedSelfSources

/-! # Exact finite TOTAL correction with every weighted source term retained

The two colors are the original ones: RIGHT uses the second count transform,
LEFT the first.  All core connectors, remote connectors, analytic remainders
and the distinct right endpoint-log convention remain explicit.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3200000

theorem dyson_total_finite_correction_eq_weighted_sources_and_endpoints
    {m : ℕ} (x : Fin (m+1) → ℝ) (hx : StrictMono x)
    {t uA vA uB vB : ℝ} (ht : 0 < t) (hvA : 0 < vA) (hvB : 0 < vB)
    (hMassA : dysonHeightMass x uA vA=t⁻¹) (hMassB : dysonHeightMass x uB vB=t⁻¹)
    (hObs : dysonGraphEdge t x uA vA ≠ dysonGraphEdge t x uB vB)
    (AL AR : DysonFiniteAscentPhaseData x t uA vA ht hvA hMassA)
    (BL BR : DysonFiniteAscentPhaseData x t uB vB ht hvB hMassB)
    (GA GB : VerticalGraph) {BA BB MA MB c₀ : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB) (hSource : ∀ i,x i < c₀)
    (hReflectA : ∀ y,GA.path (-y)=conj (GA.path y))
    (hReflectB : ∀ y,GB.path (-y)=conj (GB.path y))
    (CL TL CR TR : DysonContourArc 0 1)
    (hLeft : ∀ z ∈ (AL.arc.path '' Icc AL.start AL.finish ∪ BL.arc.path '' Icc BL.start BL.finish) ∪
      (CL.path '' Icc (0:ℝ) 1 ∪ TL.path '' Icc (0:ℝ) 1),
      0 < z.im ∧ z.re < c₀ ∧ z.re < (GA.path z.im).re)
    (hRight : ∀ z ∈ (AR.arc.path '' Icc AR.start AR.finish ∪ BR.arc.path '' Icc BR.start BR.finish) ∪
      (CR.path '' Icc (0:ℝ) 1 ∪ TR.path '' Icc (0:ℝ) 1),
      0 < z.im ∧ z.re < c₀ ∧ (GB.path z.im).re < z.re)
    (hCLS : CL.path 0=AL.arc.path AL.start) (hCLE : CL.path 1=BL.arc.path BL.start)
    (hTLS : TL.path 0=AL.arc.path AL.finish) (hTLE : TL.path 1=BL.arc.path BL.finish)
    (hCRS : CR.path 0=AR.arc.path AR.start) (hCRE : CR.path 1=BR.arc.path BR.start)
    (hTRS : TR.path 0=AR.arc.path AR.finish) (hTRE : TR.path 1=BR.arc.path BR.finish) :
    let a := dysonGraphEdge t x uA vA
    let b := dysonGraphEdge t x uB vB
    let HA := dysonGraphCountIntegrand x t a GA
    let HB := dysonGraphCountIntegrand x t b GB
    let RLeft := finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t a c₀)
    let RRight := dysonCountRightAnalyticRemainder x t b c₀
    2*(nativeRightReflectedBranchCorrectionPair AR.arc BR.arc HB-
      nativeReflectedBranchCorrectionPair BL.arc AL.arc HA)=
      ((nativeReflectedDividedDifferencePair AL.arc AL.arc RLeft+
          nativeReflectedDividedDifferencePair BL.arc BL.arc RLeft)-
        (nativeReflectedDividedDifferencePair AR.arc AR.arc RRight+
          nativeReflectedDividedDifferencePair BR.arc BR.arc RRight))+
      dysonFourArmWeightedSelfSourceTerm x t a b c₀ AL.arc BL.arc AR.arc BR.arc+
      (nativeReflectedDividedDifferencePair CR CR HB-nativeReflectedDividedDifferencePair CL CL HA)+
      (nativeReflectedDividedDifferencePair TR TR HB-nativeReflectedDividedDifferencePair TL TL HA)-
      2*(nativeReflectedDividedDifferencePair CR TR HB-nativeReflectedDividedDifferencePair CL TL HA)+
      2*(nativeReflectedEndpointLogPair AL.arc BL.arc HA-nativeRightReflectedEndpointLogPair AR.arc BR.arc HB) := by
  intro a b HA HB RLeft RRight
  have hAL := fun z hz => hLeft z (Or.inl (Or.inl hz))
  have hBL := fun z hz => hLeft z (Or.inl (Or.inr hz))
  have hAR := fun z hz => hRight z (Or.inl (Or.inl hz))
  have hBR := fun z hz => hRight z (Or.inl (Or.inr hz))
  have hLCorrection := AL.left_correction_eq BL hObs a GA hBA hVA hMA hReflectA
    (fun z hz => ne_of_gt (hAL z hz).2.2) (fun z hz => ne_of_gt (hBL z hz).2.2)
  have hRCorrection := AR.right_correction_eq BR hObs b GB hBB hVB hMB hReflectB
    (fun z hz => ne_of_lt (hAR z hz).2.2) (fun z hz => ne_of_lt (hBR z hz).2.2)
  have hLPolar := dyson_left_graph_count_four_endpoint_polarization x ht a GA hBA hVA hMA hReflectA
    AL.order BL.order (by norm_num) (by norm_num) AL.arc BL.arc CL TL
    (fun z hz => ⟨(hLeft z hz).1,(hLeft z hz).2.2⟩) hCLS hCLE hTLS hTLE
  have hRPolar := dyson_right_graph_count_four_endpoint_polarization x ht b GB hBB hVB hMB hReflectB
    AR.order BR.order (by norm_num) (by norm_num) AR.arc BR.arc CR TR
    (fun z hz => ⟨(hRight z hz).1,(hRight z hz).2.2⟩) hCRS hCRE hTRS hTRE
  have hSelf := dyson_four_arm_self_pairs_eq_analytic_remainders_add_weighted_sources x hx ht a b c₀ GA GB
    hBA hVA hMA hBB hVB hMB hSource hReflectA hReflectB AL.order BL.order AR.order BR.order
    AL.arc BL.arc AR.arc BR.arc hAL hBL hAR hBR
  dsimp only at hLPolar hRPolar hSelf
  have hSwap : nativeReflectedBranchCorrectionPair BL.arc AL.arc HA=
      nativeReflectedBranchCorrectionPair AL.arc BL.arc HA := by
    unfold nativeReflectedBranchCorrectionPair
    ring
  rw [hSwap]
  linear_combination 2*hRCorrection-2*hLCorrection-hRPolar+hLPolar+hSelf

end
end AggarwalHuang
