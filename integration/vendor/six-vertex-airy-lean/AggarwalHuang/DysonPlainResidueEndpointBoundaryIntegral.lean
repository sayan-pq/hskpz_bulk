import AggarwalHuang.DysonResidueEndpointBoundaryIntegral
import AggarwalHuang.DysonRadialCoreRealDisplacement

/-! # Plain endpoint boundaries selected by the core graph's own cut -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_own_cut_plain_endpoint_boundaries_integrable {m : ℕ}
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
    (left : Bool) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let rFar := dysonResidueRadialCutoff x u₂ v₂ P
    let η : ℝ := if left then -1 else 1
    let zCut := S₂ (η*rFar)
    let τ := fun r => if left then verticalGraphCutValue GA (S₁ r) else 1-verticalGraphCutValue GA (S₁ r)
    let c := fun r => τ r*deriv S₁ r
    let E := fun r =>
      (c r*((η:ℂ)*(zCut-S₁ r))⁻¹-conj (c r)*((η:ℂ)*(zCut-conj (S₁ r)))⁻¹).re
    IntegrableOn E (Icc (-R) R) volume ∧
      (∫ r in Icc (-R) R,‖E r‖) ≤ 160 := by
  intro R rFar η zCut τ c E
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨hR,hScaleR⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrFar,hScaleFar⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hη : |η|=1 := by cases left <;> norm_num [η]
  have hCore (r : ℝ) (hr : r ∈ Icc (-R) R) : ‖dysonSaddleHessian x u₁ v₁‖*r^2/2 ≤ (P^2)⁻¹ := by
    have hSq := (sq_le_sq₀ (abs_nonneg r) hR.le).mpr (abs_le.mpr hr)
    rw [sq_abs] at hSq
    have h := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u₁ v₁))
    nlinarith only [h,hScaleR]
  have hDisp₁ := dyson_radial_core_real_displacement x ht hv₁ hMass₁ k₁ hBand₁ hP GA hGASaddle hGA
    S₁ hDiff₁.continuous hZero₁ hUpper₁ hPhase₁ hOwnCut₁
  have hDisp₂ := dyson_radial_core_real_displacement x ht hv₂ hMass₂ k₂ hBand₂ hP GB hGBSaddle hGB
    S₂ hDiff₂.continuous hZero₂ hUpper₂ hPhase₂ hOwnCut₂
  have hFarLeft : (S₂ (-rFar)).re ≤ u₂-rFar/4 := by
    have h := (hDisp₂ (-rFar) (by simpa only [neg_sq] using hScaleFar.le)).2 (by linarith only [hrFar])
    linarith only [h]
  have hFarRight : u₂+rFar/4 ≤ (S₂ rFar).re := (hDisp₂ rFar hScaleFar.le).1 hrFar.le
  have hκ : ‖dysonSaddleHessian x u₂ v₂‖ ≤ 2*P :=
    (norm_dysonSaddleHessian_le x ht hv₂ hMass₂).trans (by
      rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ) ≤ 2))
  have hCenter := polynomial_window_centers_le_phase_radius_div_hundred hP1 hrFar.le hκ hScaleFar hShift hCenters
  have hReCenter := (Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)).trans hCenter
  simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hReCenter
  have hCenterLo := (abs_le.mp hReCenter).1
  have hCenterHi := (abs_le.mp hReCenter).2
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
  have hPointGap (r : ℝ) (hr : r ∈ Icc (-R) R) (hC : c r ≠ 0) : rFar/10 ≤ |zCut.re-(S₁ r).re| := by
    have hτNe : τ r ≠ 0 := left_ne_zero_of_mul (show τ r*deriv S₁ r ≠ 0 from hC)
    cases left
    · have hNotCross : ¬ (GA.path (S₁ r).im).re < (S₁ r).re := by
        intro h
        apply hτNe
        simp only [τ,Bool.false_eq_true,↓reduceIte,verticalGraphCutValue,if_pos h,sub_self]
      have hrNeg : r ≤ 0 := le_of_not_gt (fun h => hNotCross ((hOwnCut₁ r).mpr h))
      have hPoint := (hDisp₁ r (hCore r hr)).2 hrNeg
      have hGap : rFar/10 ≤ (S₂ rFar).re-(S₁ r).re := by linarith only [hFarRight,hPoint,hrNeg,hCenterLo,hrFar]
      change rFar/10 ≤ |(S₂ (1*rFar)).re-(S₁ r).re|
      simpa only [one_mul] using hGap.trans (le_abs_self _)
    · have hCross : (GA.path (S₁ r).im).re < (S₁ r).re := by
        by_contra h
        apply hτNe
        simp only [τ,↓reduceIte,verticalGraphCutValue,if_neg h]
      have hrPos : 0 < r := (hOwnCut₁ r).mp hCross
      have hPoint := (hDisp₁ r (hCore r hr)).1 hrPos.le
      have hGap : rFar/10 ≤ (S₁ r).re-(S₂ (-rFar)).re := by linarith only [hFarLeft,hPoint,hrPos,hCenterHi,hrFar]
      change rFar/10 ≤ |(S₂ (-1*rFar)).re-(S₁ r).re|
      rw [neg_one_mul,abs_sub_comm]
      exact hGap.trans (le_abs_self _)
  have hCompare := dyson_nearby_residue_cutoff_budgets x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hInv hShift hCenters
  have hBudget (e : Bool) (r : ℝ) (hr : r ∈ Icc (-R) R) (hC : c r ≠ 0) :
      R*‖((η:ℂ)*(zCut-poleStripReflection e (S₁ r)))⁻¹‖ ≤ 20 := by
    have hNorm : ‖(η:ℂ)*(zCut-poleStripReflection e (S₁ r))‖=‖zCut-poleStripReflection e (S₁ r)‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hη,one_mul]
    have hLow : rFar/10 ≤ ‖(η:ℂ)*(zCut-poleStripReflection e (S₁ r))‖ := by
      rw [hNorm]
      refine (hPointGap r hr hC).trans ?_
      have h := Complex.abs_re_le_norm (zCut-poleStripReflection e (S₁ r))
      have hRe : (zCut-poleStripReflection e (S₁ r)).re=zCut.re-(S₁ r).re := by cases e <;> simp [poleStripReflection]
      rwa [hRe] at h
    exact plain_first_primitive_radius_budget hCompare.2.2.1 hrFar hLow
  let Z := fun r => (η:ℂ)*S₁ r
  let w := (η:ℂ)*zCut
  have hZM : Measurable Z := measurable_const.mul hDiff₁.continuous.measurable
  have hArg (e : Bool) (r : ℝ) : w-poleStripReflection e (Z r)=(η:ℂ)*(zCut-poleStripReflection e (S₁ r)) := by
    cases e <;> simp only [w,Z,poleStripReflection,Bool.false_eq_true,↓reduceIte,map_mul,Complex.conj_ofReal] <;> ring
  have hArg₁ (r : ℝ) : w-Z r=(η:ℂ)*(zCut-S₁ r) := by simpa only [poleStripReflection,Bool.false_eq_true,↓reduceIte] using hArg false r
  have hArg₂ (r : ℝ) : w-conj (Z r)=(η:ℂ)*(zCut-conj (S₁ r)) := by simpa only [poleStripReflection,↓reduceIte] using hArg true r
  have h := reflected_primitive_core_boundary_integrable_integral_norm_le hR (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 20) (fun z : ℂ => z⁻¹) measurable_inv Z hZM c hCM.aestronglyMeasurable w
    hCBound (by intro r hr hC;rw [hArg₁];exact hBudget false r hr hC)
    (by intro r hr hC;rw [hArg₂];exact hBudget true r hr hC)
  simpa only [hArg₁,hArg₂,show (4:ℝ)*2*20=160 by norm_num] using h

end
end AggarwalHuang
