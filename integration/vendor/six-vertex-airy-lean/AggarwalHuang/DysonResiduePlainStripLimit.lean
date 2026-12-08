import AggarwalHuang.DysonPlainResidueEndpointBoundaryIntegral
import AggarwalHuang.WeightedPlainStripIntegralLimit
import AggarwalHuang.DysonMixedAscentSmallTailCuts
import AggarwalHuang.VerticalGraphCutSideSeparation

/-! # Plain residue strips selected by the core graph have bounded signed limits -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_selected_plain_residue_strip_limit {m : ℕ}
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
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (GA GB : VerticalGraph) {BA : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA)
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
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁)
    (hGASaddle : GA.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hGBSaddle : GB.path v₂=stieltjesSpectralPoint u₂ v₂)
    (hOwnCut₁ : ∀ r,(GA.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(GB.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hVel₁ : Continuous (deriv S₁))
    (left : Bool)
    (hVel₂ : Continuous (deriv S₂))
    (hRight₂ : Tendsto (fun r => (S₂ r).re) atTop atTop)
    (hLeft₂ : Tendsto (fun r => (S₂ r).re) atBot atBot)
    (hHeightRight₂ : Tendsto (fun r => (S₂ r).im) atTop (𝓝 0))
    (hHeightLeft₂ : Tendsto (fun r => (S₂ r).im) atBot (𝓝 0)) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let rFar := dysonResidueRadialCutoff x u₂ v₂ P
    let τ := fun r => if left then verticalGraphCutValue GA (S₁ r) else 1-verticalGraphCutValue GA (S₁ r)
    let c := fun r => τ r*deriv S₁ r
    let A := fun T r => if left then
      let γ := c1DysonContourArc S₂ hDiff₂ hVel₂ (-T) (-rFar)
      (c r*γ.integral (fun z => (S₁ r-z)⁻¹^2)-
        conj (c r)*γ.integral (fun z => (conj (S₁ r)-z)⁻¹^2)).re
      else
      let γ := c1DysonContourArc S₂ hDiff₂ hVel₂ rFar T
      (c r*γ.integral (fun z => (S₁ r-z)⁻¹^2)-
        conj (c r)*γ.integral (fun z => (conj (S₁ r)-z)⁻¹^2)).re
    ∃ L : ℝ,|L| ≤ 160 ∧
      (∀ᶠ T in atTop,IntegrableOn (A T) (Icc (-R) R) volume) ∧
      Tendsto (fun T => ∫ r in Icc (-R) R,A T r) atTop (𝓝 L) := by
  intro R rFar τ c A
  let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
  let E := fun r => if left then
    (c r*(S₁ r-S₂ (-rFar))⁻¹-
      conj (c r)*(conj (S₁ r)-S₂ (-rFar))⁻¹).re else
    (c r*(S₂ rFar-S₁ r)⁻¹-
      conj (c r)*(S₂ rFar-conj (S₁ r))⁻¹).re
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨hR,hScaleR⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrFar,hScaleFar⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hCore (r : ℝ) (hr : r ∈ Icc (-R) R) : ‖dysonSaddleHessian x u₁ v₁‖*r^2/2 ≤ (P^2)⁻¹ := by
    have hSq := (sq_le_sq₀ (abs_nonneg r) hR.le).mpr (abs_le.mpr hr)
    rw [sq_abs] at hSq
    have h := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u₁ v₁))
    nlinarith only [h,hScaleR]
  have hCutM : Measurable (fun r => verticalGraphCutValue GA (S₁ r)) :=
    (measurable_verticalGraphCutValue GA).comp hDiff₁.continuous.measurable
  have hτM : Measurable τ := by
    cases left
    · exact measurable_const.sub hCutM
    · exact hCutM
  have hCM : Measurable c := hτM.mul (measurable_deriv S₁)
  have hCoeff (r : ℝ) : ‖τ r‖ ≤ 1 := by
    cases left
    · change ‖1-verticalGraphCutValue GA (S₁ r)‖ ≤ 1
      rw [norm_sub_rev]
      exact norm_verticalGraphCutValue_sub_one_le_one GA (S₁ r)
    · exact norm_verticalGraphCutValue_le_one GA (S₁ r)
  have hCBound (r : ℝ) (hr : r ∈ Icc (-R) R) : ‖c r‖ ≤ 2 := by
    have hVel := norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP
      S₁ hDiff₁ hVel₁ hUpper₁ hPhase₁ (hCore r hr)
    change ‖τ r*deriv S₁ r‖ ≤ 2
    rw [norm_mul]
    exact (mul_le_mul (hCoeff r) hVel (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (by ring)
  have hConst : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Icc (-R) R) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hc : Integrable c μ := hConst.mono' hCM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono hCBound)
  have hNormAE : ∀ᵐ r ∂μ,‖S₁ r‖ ≤ 3*P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact norm_dyson_small_ascent_point_le_three_commonCap x ht hv₁ hMass₁ rfl k₁ hBand₁ hP hN hT hInv ha
      (by positivity) (hCore r hr) (hUpper₁ r) (hPhase₁ r)
  have hEndpoint := dyson_own_cut_plain_endpoint_boundaries_integrable x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hInv hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hGA hGB hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂ hCenters
    hVel₁ left
  let η : ℝ := if left then -1 else 1
  let SrcE := fun r =>
    (c r*((η:ℂ)*(S₂ (η*rFar)-S₁ r))⁻¹-
      conj (c r)*((η:ℂ)*(S₂ (η*rFar)-conj (S₁ r)))⁻¹).re
  have hSrcEq : SrcE=E := by
    funext r
    cases left <;> simp only [SrcE,E,η,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,
      Complex.ofReal_one,Complex.ofReal_neg,neg_sub]
  have hEI : Integrable E μ := by
    have h : Integrable SrcE μ := hEndpoint.1
    rwa [hSrcEq] at h
  have hEB : (∫ r,‖E r‖ ∂μ) ≤ 160 := by
    have h : (∫ r,‖SrcE r‖ ∂μ) ≤ 160 := hEndpoint.2
    rwa [hSrcEq] at h
  refine ⟨(∫ r,E r ∂μ),?_,?_⟩
  · exact (show |∫ r,E r ∂μ| ≤ ∫ r,‖E r‖ ∂μ from by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm E).trans hEB
  · have hFarCut (r : ℝ) (hSq : rFar^2 ≤ r^2) :
        (GA.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r := by
      have hCut : ((P^2)⁻¹/1000) ≤ ‖dysonSaddleHessian x u₂ v₂‖*r^2/2 := by
        have h := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u₂ v₂))
        have hε := (inverse_square_phase_cutoff_mem hP1).1
        nlinarith only [h,hScaleFar,hε]
      exact dyson_mixed_radial_graph_rightCut_iff_pos_of_thousandth_cutoff x ht hv₁ hv₂ hMass₁ hMass₂
        hP hN hT hInv hA hAP hX ha hb hShift GA hBA hGA S₂ hDiff₂.continuous hUpper₂ hPhase₂
        hRight₂ hLeft₂ hCut
    cases left
    · have hNo (p : ℝ) (hC : c p ≠ 0) (r : ℝ) (hr : rFar ≤ r) : S₁ p ≠ S₂ r := by
        have hτNe : τ p ≠ 0 := left_ne_zero_of_mul (show τ p*deriv S₁ p ≠ 0 from hC)
        have hNotCore : ¬ (GA.path (S₁ p).im).re < (S₁ p).re := by
          intro h
          apply hτNe
          simp only [τ,Bool.false_eq_true,↓reduceIte,verticalGraphCutValue,if_pos h,sub_self]
        have hSq : rFar^2 ≤ r^2 := (sq_le_sq₀ hrFar.le (hrFar.le.trans hr)).mpr hr
        have hFar : (GA.path (S₂ r).im).re < (S₂ r).re := (hFarCut r hSq).mpr (hrFar.trans_le hr)
        intro he
        apply hNotCore
        rwa [he]
      have h := tendsto_integral_right_weighted_reflected_plain_strip S₁ hDiff₁.continuous.measurable
        hUpper₁ c hc hNormAE S₂ hDiff₂ hVel₂ hRight₂ hHeightRight₂ hUpper₂ rFar hNo hEI
      simpa only [A,E,Bool.false_eq_true,↓reduceIte,μ,IntegrableOn] using h
    · have hNo (p : ℝ) (hC : c p ≠ 0) (r : ℝ) (hr : r ≤ -rFar) : S₁ p ≠ S₂ r := by
        have hτNe : τ p ≠ 0 := left_ne_zero_of_mul (show τ p*deriv S₁ p ≠ 0 from hC)
        have hCoreRight : (GA.path (S₁ p).im).re < (S₁ p).re := by
          by_contra h
          apply hτNe
          simp only [τ,↓reduceIte,verticalGraphCutValue,if_neg h]
        have hSq : rFar^2 ≤ r^2 := by
          have hOrder : rFar ≤ -r := by linarith only [hr]
          have h := (sq_le_sq₀ hrFar.le (by linarith only [hr,hrFar] : 0 ≤ -r)).mpr hOrder
          simpa only [neg_sq] using h
        have hFarNot : ¬ (GA.path (S₂ r).im).re < (S₂ r).re := by
          intro h
          have hPos := (hFarCut r hSq).mp h
          linarith only [hr,hrFar,hPos]
        intro he
        apply hFarNot
        rwa [←he]
      have h := tendsto_integral_left_weighted_reflected_plain_strip S₁ hDiff₁.continuous.measurable
        hUpper₁ c hc hNormAE S₂ hDiff₂ hVel₂ hLeft₂ hHeightLeft₂ hUpper₂ (-rFar) hNo hEI
      simpa only [A,E,↓reduceIte,μ,IntegrableOn] using h

end
end AggarwalHuang
