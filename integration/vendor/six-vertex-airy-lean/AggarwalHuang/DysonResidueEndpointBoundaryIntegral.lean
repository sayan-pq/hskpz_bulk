import AggarwalHuang.DysonSelectedCutEndpointGap
import AggarwalHuang.DysonOrientedResidueEndpointBudget
import AggarwalHuang.DysonSmallPhaseRadialVelocity
import AggarwalHuang.DysonNormalizedResidueExpansion
import AggarwalHuang.WeightedExponentialPrimitiveIntegralLimit
import AggarwalHuang.ReflectedPrimitiveCoreBoundaryIntegral

/-! # Genuine selected native core endpoint boundaries have logarithmic integral bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_selected_residue_endpoint_boundaries_integrable_log {m : ℕ}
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
    (hNe : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂) (left : Bool) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let rFar := dysonResidueRadialCutoff x u₂ v₂ P
    let δ := |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|/t
    let η : ℝ := if left then -1 else 1
    let zCut := S₂ (η*rFar)
    let τ := fun r => if left then verticalGraphCutValue GB (S₁ r) else 1-verticalGraphCutValue GB (S₁ r)
    let c := fun r => τ r*deriv S₁ r
    let Aexp := fun r =>
      (c r*scaledExponentialDoublePolePrimitiveDeriv δ ((η:ℂ)*(zCut-S₁ r))-
        conj (c r)*scaledExponentialDoublePolePrimitiveDeriv δ ((η:ℂ)*(zCut-conj (S₁ r)))).re
    let Aplain := fun r =>
      (c r*((η:ℂ)*(zCut-S₁ r))⁻¹-conj (c r)*((η:ℂ)*(zCut-conj (S₁ r)))⁻¹).re
    IntegrableOn Aexp (Icc (-R) R) volume ∧
      (∫ r in Icc (-R) R,‖Aexp r‖) ≤ 1600*Real.log P ∧
      IntegrableOn Aplain (Icc (-R) R) volume ∧
      (∫ r in Icc (-R) R,‖Aplain r‖) ≤ 160 := by
  intro R rFar δ η zCut τ c Aexp Aplain
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  obtain ⟨hR,hScaleR⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrFar,hScaleFar⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hη : |η|=1 := by cases left <;> norm_num [η]
  have hCore (r : ℝ) (hr : r ∈ Icc (-R) R) : ‖dysonSaddleHessian x u₁ v₁‖*r^2/2 ≤ (P^2)⁻¹ := by
    have hSq := (sq_le_sq₀ (abs_nonneg r) hR.le).mpr (abs_le.mpr hr)
    rw [sq_abs] at hSq
    have h := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u₁ v₁))
    nlinarith only [h,hScaleR]
  have hCutM : Measurable (fun r => verticalGraphCutValue GB (S₁ r)) :=
    (measurable_verticalGraphCutValue GB).comp hDiff₁.continuous.measurable
  have hτM : Measurable τ := by
    cases left
    · exact measurable_const.sub hCutM
    · exact hCutM
  have hCM : Measurable c := hτM.mul (measurable_deriv S₁)
  have hCoeff (r : ℝ) : ‖τ r‖ ≤ 1 := by
    cases left
    · change ‖1-verticalGraphCutValue GB (S₁ r)‖ ≤ 1
      rw [norm_sub_rev]
      exact norm_verticalGraphCutValue_sub_one_le_one GB (S₁ r)
    · exact norm_verticalGraphCutValue_le_one GB (S₁ r)
  have hCBound (r : ℝ) (hr : r ∈ Icc (-R) R) : ‖c r‖ ≤ 2 := by
    have hVel := norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP
      S₁ hDiff₁ hVel₁ hUpper₁ hPhase₁ (hCore r hr)
    change ‖τ r*deriv S₁ r‖ ≤ 2
    rw [norm_mul]
    exact (mul_le_mul (hCoeff r) hVel (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (by ring)
  have hSelected := dyson_radial_core_selected_cutoff_real_gaps x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂ hCenters
  have hPointGap (r : ℝ) (hr : r ∈ Icc (-R) R) (hC : c r ≠ 0) : rFar/10 ≤ |zCut.re-(S₁ r).re| := by
    have hτNe : τ r ≠ 0 := left_ne_zero_of_mul (show τ r*deriv S₁ r ≠ 0 from hC)
    cases left
    · have hNotCross : ¬ (GB.path (S₁ r).im).re < (S₁ r).re := by
        intro h
        apply hτNe
        simp only [τ,Bool.false_eq_true,↓reduceIte,verticalGraphCutValue,if_pos h,sub_self]
      have hGap := (hSelected r (hCore r hr)).2 (not_lt.mp hNotCross)
      simp only [zCut,η,Bool.false_eq_true,↓reduceIte,one_mul]
      exact hGap.trans (le_abs_self _)
    · have hCross : (GB.path (S₁ r).im).re < (S₁ r).re := by
        by_contra h
        apply hτNe
        simp only [τ,↓reduceIte,verticalGraphCutValue,if_neg h]
      have hGap := (hSelected r (hCore r hr)).1 hCross
      simp only [zCut,η,↓reduceIte,neg_one_mul]
      rw [abs_sub_comm]
      exact hGap.trans (le_abs_self _)
  have hCutPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x zCut=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ) := by
    have hSq : (η*rFar)^2=rFar^2 := by cases left <;> simp [η]
    change finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ (η*rFar))=_
    rw [hPhase₂,hSq,hScaleFar]
  have hBudget (e : Bool) (r : ℝ) (hr : r ∈ Icc (-R) R) (hC : c r ≠ 0) :
      R*‖scaledExponentialDoublePolePrimitiveDeriv δ ((η:ℂ)*(zCut-poleStripReflection e (S₁ r)))‖ ≤ 200*Real.log P ∧
      R*‖((η:ℂ)*(zCut-poleStripReflection e (S₁ r)))⁻¹‖ ≤ 20 :=
    dyson_oriented_small_ascent_first_primitive_endpoint_budget x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv ha hb hNe hShift hCenters (by positivity) (hCore r hr)
      (hUpper₁ r) (hUpper₂ _) (hPhase₁ r) hCutPhase (hPointGap r hr hC) e hη
  let Z := fun r => (η:ℂ)*S₁ r
  let w := (η:ℂ)*zCut
  have hZM : Measurable Z := measurable_const.mul hDiff₁.continuous.measurable
  have hArg (e : Bool) (r : ℝ) : w-poleStripReflection e (Z r)=(η:ℂ)*(zCut-poleStripReflection e (S₁ r)) := by
    cases e <;> simp only [w,Z,poleStripReflection,Bool.false_eq_true,↓reduceIte,map_mul,Complex.conj_ofReal] <;> ring
  have hArg₁ (r : ℝ) : w-Z r=(η:ℂ)*(zCut-S₁ r) := by simpa only [poleStripReflection,Bool.false_eq_true,↓reduceIte] using hArg false r
  have hArg₂ (r : ℝ) : w-conj (Z r)=(η:ℂ)*(zCut-conj (S₁ r)) := by simpa only [poleStripReflection,↓reduceIte] using hArg true r
  have hExp := reflected_primitive_core_boundary_integrable_integral_norm_le hR (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ 200*Real.log P) (scaledExponentialDoublePolePrimitiveDeriv δ)
    (measurable_scaledExponentialDoublePolePrimitiveDeriv δ) Z hZM c hCM.aestronglyMeasurable w hCBound
    (fun r hr hC => by rw [hArg₁];simpa only [poleStripReflection,Bool.false_eq_true,↓reduceIte] using (hBudget false r hr hC).1)
    (fun r hr hC => by rw [hArg₂];simpa only [poleStripReflection,↓reduceIte] using (hBudget true r hr hC).1)
  have hPlain := reflected_primitive_core_boundary_integrable_integral_norm_le hR (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 20) (fun z : ℂ => z⁻¹) measurable_id.inv Z hZM c hCM.aestronglyMeasurable w hCBound
    (fun r hr hC => by rw [hArg₁];simpa only [poleStripReflection,Bool.false_eq_true,↓reduceIte] using (hBudget false r hr hC).2)
    (fun r hr hC => by rw [hArg₂];simpa only [poleStripReflection,↓reduceIte] using (hBudget true r hr hC).2)
  have hExpEq : (fun r => (c r*scaledExponentialDoublePolePrimitiveDeriv δ (w-Z r)-
      conj (c r)*scaledExponentialDoublePolePrimitiveDeriv δ (w-conj (Z r))).re)=Aexp := by
    funext r
    rw [hArg₁,hArg₂]
  have hPlainEq : (fun r => (c r*(w-Z r)⁻¹-conj (c r)*(w-conj (Z r))⁻¹).re)=Aplain := by
    funext r
    rw [hArg₁,hArg₂]
  change IntegrableOn _ _ _ ∧ _ at hExp hPlain
  rw [hExpEq] at hExp
  rw [hPlainEq] at hPlain
  refine ⟨hExp.1,?_,hPlain.1,?_⟩
  · convert hExp.2 using 1; ring
  · convert hPlain.2 using 1; ring

end
end AggarwalHuang
