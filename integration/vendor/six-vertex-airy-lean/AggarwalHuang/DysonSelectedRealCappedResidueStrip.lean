import AggarwalHuang.SelectedRealCappedPoleArc
import AggarwalHuang.DysonPlainResidueEndpointBoundaryIntegral

/-! # Source bounds for selected finite capped residue strips -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_selected_real_capped_plain_strip_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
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
    (GA GB : VerticalGraph)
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
    {α β : ℝ} (hαβ : α ≤ β) (γ : DysonContourArc α β)
    (hNonneg : ∀ q ∈ Icc α β,0 ≤ (γ.path q).im)
    (hEnds : if left then
      γ.path β=S₂ (-dysonResidueRadialCutoff x u₂ v₂ P) ∧ (γ.path α).im=0 else
      γ.path α=S₂ (dysonResidueRadialCutoff x u₂ v₂ P) ∧ (γ.path β).im=0)
    (hSide : ∀ q ∈ Icc α β,if left then
      (γ.path q).re ≤ (GA.path (γ.path q).im).re else
      (GA.path (γ.path q).im).re < (γ.path q).re) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let τ := fun r => if left then verticalGraphCutValue GA (S₁ r) else 1-verticalGraphCutValue GA (S₁ r)
    let c := fun r => τ r*deriv S₁ r
    let I := fun r => (c r*γ.integral (fun z => (S₁ r-z)⁻¹^2)-
      conj (c r)*γ.integral (fun z => (conj (S₁ r)-z)⁻¹^2)).re
    IntegrableOn I (Icc (-R) R) volume ∧ (∫ r in Icc (-R) R,‖I r‖) ≤ 160 := by
  intro R τ c I
  let rFar := dysonResidueRadialCutoff x u₂ v₂ P
  let η : ℝ := if left then -1 else 1
  let E := fun r =>
    (c r*((η:ℂ)*(S₂ (η*rFar)-S₁ r))⁻¹-
      conj (c r)*((η:ℂ)*(S₂ (η*rFar)-conj (S₁ r)))⁻¹).re
  have hEndpoint := dyson_own_cut_plain_endpoint_boundaries_integrable x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hInv hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hGA hGB hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂ hCenters hVel₁ left
  have hEnds' : if left then γ.path β=S₂ (η*rFar) ∧ (γ.path α).im=0 else
      γ.path α=S₂ (η*rFar) ∧ (γ.path β).im=0 := by
    cases left <;> simpa only [η,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] using hEnds
  have hEq : I=E := by
    funext r
    exact selected_real_capped_plain_arc_eq_endpoint hαβ GA γ left (S₁ r) (deriv S₁ r)
      (S₂ (η*rFar)) (hUpper₁ r) hNonneg hEnds' hSide
  rw [hEq]
  exact hEndpoint

theorem dyson_selected_real_capped_exponential_strip_integrable_bound {m : ℕ}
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
    (GA GB : VerticalGraph) {BA BB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hBB : ∀ y,|(GB.path y).re| ≤ BB)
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
    (hRight₁ : Tendsto (fun r => (S₁ r).re) atTop atTop)
    (hLeft₁ : Tendsto (fun r => (S₁ r).re) atBot atBot)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁)
    (hGASaddle : GA.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hGBSaddle : GB.path v₂=stieltjesSpectralPoint u₂ v₂)
    (hOwnCut₁ : ∀ r,(GA.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(GB.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hVel₁ : Continuous (deriv S₁))
    (hNe : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂) (left : Bool)
    {α β : ℝ} (hαβ : α ≤ β) (γ : DysonContourArc α β)
    (hNonneg : ∀ q ∈ Icc α β,0 ≤ (γ.path q).im)
    (hEnds : if left then
      γ.path β=S₂ (-dysonResidueRadialCutoff x u₂ v₂ P) ∧ (γ.path α).im=0 else
      γ.path α=S₂ (dysonResidueRadialCutoff x u₂ v₂ P) ∧ (γ.path β).im=0)
    (hSide : ∀ q ∈ Icc α β,if left then
      (γ.path q).re ≤ (GB.path (γ.path q).im).re else
      (GB.path (γ.path q).im).re < (γ.path q).re) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let δ := |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|/t
    let τ := fun r => if left then verticalGraphCutValue GB (S₁ r) else 1-verticalGraphCutValue GB (S₁ r)
    let c := fun r => τ r*deriv S₁ r
    let K := fun w z => if left then Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2
      else Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2
    let I := fun r => (c r*γ.integral (K (S₁ r))-
      conj (c r)*γ.integral (K (conj (S₁ r)))).re
    IntegrableOn I (Icc (-R) R) volume ∧
      (∫ r in Icc (-R) R,‖I r‖) ≤ 1600*Real.log P := by
  intro R δ τ c K I
  let rFar := dysonResidueRadialCutoff x u₂ v₂ P
  let η : ℝ := if left then -1 else 1
  let E := fun r =>
    (c r*scaledExponentialDoublePolePrimitiveDeriv δ ((η:ℂ)*(S₂ (η*rFar)-S₁ r))-
      conj (c r)*scaledExponentialDoublePolePrimitiveDeriv δ ((η:ℂ)*(S₂ (η*rFar)-conj (S₁ r)))).re
  have hEndpoint := dyson_selected_residue_endpoint_boundaries_integrable_log x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hNe left
  have hEI : IntegrableOn E (Icc (-R) R) volume := hEndpoint.1
  have hEB : (∫ r in Icc (-R) R,‖E r‖) ≤ 1600*Real.log P := hEndpoint.2.1
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hNe)) ht
  have hEnds' : if left then γ.path β=S₂ (η*rFar) ∧ (γ.path α).im=0 else
      γ.path α=S₂ (η*rFar) ∧ (γ.path β).im=0 := by
    cases left <;> simpa only [η,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] using hEnds
  have hEq : I=fun r => -E r := by
    funext r
    exact selected_real_capped_exponential_arc_eq_endpoint hαβ GB γ hδ left (S₁ r) (deriv S₁ r)
      (S₂ (η*rFar)) (hUpper₁ r) hNonneg hEnds' hSide
  rw [hEq]
  refine ⟨hEI.neg,?_⟩
  simpa only [norm_neg] using hEB

end
end AggarwalHuang
