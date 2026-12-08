import AggarwalHuang.DysonSourceBumpedLeftEndpointConnector
import AggarwalHuang.DysonMorseConnectorDefectCountBound
import AggarwalHuang.DysonSourceLeftEndpointConnectorInSource
import AggarwalHuang.DysonMorseLeftTubeConnectorCountBound

/-! # Actual neighboring source data construct a left connector with a universal count-kernel budget -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem exists_dyson_source_bumped_left_endpoint_connector_with_defect_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (GA GB : VerticalGraph)
    (hGASaddle : GA.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hGBSaddle : GB.path v₂=stieltjesSpectralPoint u₂ v₂)
    (hGA : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁)
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hOwnCut₁ : ∀ r,(GA.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(GB.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    {Q : ℝ} (hQ : 256*(P^2)⁻¹ ≤ Q)
    (hWLeft : ∀ q ∈ Icc (P^2)⁻¹ Q,(positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re <
      (GA.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re)
    (WH WL : C(Ioi (0:ℝ),ℂ))
    (hHU : ∀ q,0 < (WH q).im)
    (hHP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (WH q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hHHeight : Tendsto (fun q => (WH q).im) atTop atTop)
    (hLU : ∀ q,0 < (WL q).im)
    (hLP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (WL q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hLJ : ∀ q,t⁻¹ < dysonHeightMass x (WL q).re (WL q).im)
    (hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0))
    {B M : ℝ} (hBound : ∀ y,|(GA.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable GA.velocity volume) (hM : ∀ y,‖GA.velocity y‖ ≤ M)
    (hReflect : ∀ y,GA.path (-y)=conj (GA.path y))
    (hVelReflect : ∀ y,0 < y → GA.velocity (-y)= -conj (GA.velocity y)) :
    let DH := dyson_high_descent_height_data x ht hv₁ hMass₁ WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv₁ hMass₁ WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u₁ v₁
    EqOn GA.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v₁) →
    EqOn GA.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v₁) →
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWU hWP
      (show 0 < (P^2)⁻¹ from inv_pos.mpr (sq_pos_of_pos (by linarith only [hP])))
      (show (P^2)⁻¹ ≤ Q from (show (P^2)⁻¹ ≤ 256*(P^2)⁻¹ from by
        have hε : 0 ≤ (P^2)⁻¹ := inv_nonneg.mpr (sq_nonneg P)
        linarith only [hε]).trans hQ)
    let K := fun z => dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) GA z*
      nativeReflectedSimplePoleLogDefect A z
    ∃ (c : ℂ) (U : DysonContourArc 0 1),‖c‖=1 ∧ (1/2:ℝ) ≤ c.re ∧
      dysonSaddleHessian x u₁ v₁*c^2=(‖dysonSaddleHessian x u₁ v₁‖:ℂ) ∧
      U.path 0=S₁ (-r₁) ∧ U.path 1=S₂ (-r₂) ∧
      (∀ q ∈ Icc (0:ℝ) 1,U.path q ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) ∧
        0 < (U.path q).im ∧
        (U.path q).re < (GA.path (U.path q).im).re ∧
        (dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)/c).re ≤ -r₁/8 ∧
        ‖dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)‖ ≤ 2*r₁ ∧
        ‖U.velocity q‖ ≤ 8*r₁ ∧ ‖U.path q-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*r₁) ∧
      ∫ q in (0:ℝ)..1,‖U.velocity q‖ ≤ 8*r₁ ∧
      IntervalIntegrable (fun q => U.velocity q*dysonGraphCountIntegrand x t
        (dysonGraphEdge t x u₁ v₁) GA (U.path q)) volume 0 1 ∧
      ‖U.integral (dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) GA)‖ ≤ 1536 ∧
      (∀ q ∈ Ioo (0:ℝ) 1,
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (U.path q)).im ≠
          (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im) ∧
      IntervalIntegrable (fun q => U.velocity q*K (U.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q*K (U.path q)‖) ≤ 86016 ∧
      ‖U.integral K‖ ≤ 86016 := by
  intro DH DL s hHighPath hLowPath r₁ r₂ A K
  obtain ⟨c,U,hc,hcRe,hDirection,hStart,hEnd,hTube,hLength,hAvoid⟩ :=
    exists_dyson_source_bumped_left_endpoint_connector x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv ha hb hShift hCenters GA GB hGASaddle hGBSaddle hGA hGB S₁ S₂ hS₁ hS₂
      hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwnCut₁ hOwnCut₂
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  have hH : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁
    (hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hSmall := (phase_radius_budget_of_conditioning hP hH hv₁ hr.le hScale hCondition).2.1
  have hData : ∀ q ∈ Icc (0:ℝ) 1,
      U.path q ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) ∧
      0 < (U.path q).im ∧ (U.path q).re < (GA.path (U.path q).im).re ∧
      (dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)/c).re ≤ -r₁/8 ∧
      ‖dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)‖ ≤ 2*r₁ := by
    intro q hq
    have h := hTube q hq
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have hCount := dysonMorse_left_tube_connector_graphCount_integral_bound x ht hv₁ hMass₁ WH WL
    hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight GA hBound hVel hM hReflect hVelReflect hGA
    hP hr hScale hSmall hc hDirection U hData hLength hHighPath hLowPath
  have hDefect := dysonMorse_connector_graphCount_defect_integrable_bound x ht hv₁ hMass₁ WH WL
    hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight GA hBound hVel hM hReflect hVelReflect hGA
    hP hr hScale hSmall hc hDirection k₁ hBand₁ hGASaddle W hWU hWP hQ hWLeft
    U hData hLength (fun q hq => (hTube q hq).2.2.2.2.2.2) hAvoid hHighPath hLowPath
  exact ⟨c,U,hc,hcRe,hDirection,hStart,hEnd,hTube,hLength,hCount.1,hCount.2,hAvoid,hDefect⟩

end
end AggarwalHuang
