import AggarwalHuang.DysonSourceBumpedCommonLeftEndpointConnector
import AggarwalHuang.DysonCommonLeftConnectorObservationDifferenceBound

/-! # A source-constructed common-left connector has a tiny two-color count integral -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem exists_dyson_source_common_left_connector_with_count_difference_bound {m : ℕ}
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
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let H := fun z => dysonGraphCountIntegrand x t (dysonGraphEdge t x u₂ v₂) D₂.graph z-
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) D₁.graph z
    ∃ (c : ℂ) (U : DysonContourArc 0 1),‖c‖=1 ∧ (1/2:ℝ) ≤ c.re ∧
      dysonSaddleHessian x u₁ v₁*c^2=(‖dysonSaddleHessian x u₁ v₁‖:ℂ) ∧
      U.path 0=S₁ (-r₁) ∧ U.path 1=S₂ (-r₂) ∧
      (∀ q ∈ Icc (0:ℝ) 1,U.path q ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) ∧
        0 < (U.path q).im ∧ (U.path q).re < (D₁.graph.path (U.path q).im).re ∧
        (U.path q).re < (D₂.graph.path (U.path q).im).re ∧
        (dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)/c).re ≤ -r₁/8 ∧
        ‖dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)‖ ≤ 2*r₁ ∧
        ‖U.velocity q‖ ≤ 8*r₁ ∧ ‖U.path q-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*r₁) ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*r₁ ∧
      (∀ q ∈ Ioo (0:ℝ) 1,
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (U.path q)).im ≠
          (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im) ∧
      IntervalIntegrable (fun q => U.velocity q*H (U.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q*H (U.path q)‖) ≤ 16000000*(P^6)⁻¹*Real.log P ∧
      ‖U.integral H‖ ≤ 16000000*(P^6)⁻¹*Real.log P := by
  intro r₁ r₂ H
  obtain ⟨c,U,hc,hcRe,hDirection,hStart,hEnd,hTube,hLength,hAvoid,hBoth⟩ :=
    exists_dyson_source_bumped_common_left_endpoint_connector x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv ha hb hShift hCenters D₁.graph D₂.graph
      D₁.at_saddle D₂.at_saddle D₁.phase D₂.phase S₁ S₂ hS₁ hS₂ hZero₁ hZero₂
      hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwnCut₁ hOwnCut₂
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ (show 0 < P by linarith only [hP])
  change 0 < r₁ at hr₁
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁
    (hBand₁.trans (by norm_num : (1/4:ℝ)≤1/2))
  have hκ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hSmall := (phase_radius_budget_of_conditioning hP hκ hv₁ hr₁.le hScale₁ hCondition).2.1
  have hRate := dyson_common_left_connector_observation_difference_bound (a:=dysonGraphEdge t x u₂ v₂) x ht hv₁ hMass₁ k₁ hBand₁
    hP hN hT hInv hA hAP hX ha (by simpa only [abs_sub_comm] using hShift) D₁ D₂.graph
    D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound hr₁ hScale₁ hSmall hc hDirection U
    (fun q hq => ⟨(hTube q hq).1,(hTube q hq).2.1,(hTube q hq).2.2.1,
      (hTube q hq).2.2.2.1,(hTube q hq).2.2.2.2.1⟩) hLength hBoth
  refine ⟨c,U,hc,hcRe,hDirection,hStart,hEnd,?_,hLength,hAvoid,hRate.1,hRate.2.1,hRate.2.2⟩
  intro q hq
  exact ⟨(hTube q hq).1,(hTube q hq).2.1,(hTube q hq).2.2.1,hBoth q hq,
    (hTube q hq).2.2.2.1,(hTube q hq).2.2.2.2.1,(hTube q hq).2.2.2.2.2.1,
    (hTube q hq).2.2.2.2.2.2⟩

end
end AggarwalHuang
