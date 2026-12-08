import AggarwalHuang.DysonOrdinaryResidueCoreActual
import AggarwalHuang.DysonFullResidueReflectedCore
import AggarwalHuang.DysonIntrinsicResidueCoreGeometry
import AggarwalHuang.DysonOriginalMixedResidueBlockBounds

/-! # Both genuine normalized native residue core blocks have their proved source bounds -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_normalized_residue_core_native_block_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P cR cL : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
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
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hVel₁ : Continuous (deriv S₁)) (hVel₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hExt₁ : ∀ q ∈ Icc (-dysonResidueRadialCutoff x u₁ v₁ P) (dysonResidueRadialCutoff x u₁ v₁ P),
      cL < (S₁ q).re ∧ (S₁ q).re < cR)
    (hExt₂ : ∀ q ∈ Icc (-dysonResidueRadialCutoff x u₂ v₂ P) (dysonResidueRadialCutoff x u₂ v₂ P),
      cL < (S₂ q).re ∧ (S₂ q).re < cR) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let U := c1DysonContourArc S₂ hDiff₂ hVel₂ (-r₂) r₂
    let V := c1DysonContourArc S₁ hDiff₁ hVel₁ (-r₁) r₁
    let K := dysonNormalizedFullResidueKernel x GA GB t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) cR cL
    (∀ e : Bool,IntegrableOn (dysonNativeProductKernel U (if e then V.conjugate else V) K)
      (Icc (-r₂) r₂ ×ˢ Icc (-r₁) r₁) (volume.prod volume)) ∧
    |(U.integral (fun z => V.integral (K z))-U.integral (fun z => V.conjugate.integral (K z))).re| ≤
      1000000000*Real.log P+256 := by
  intro r₁ r₂ U V K
  let E := Icc (-r₂) r₂ ×ˢ Icc (-r₁) r₁
  let F (e : Bool) := dysonNativeProductKernel U (if e then V.conjugate else V) K
  let C := (2*Real.pi*I:ℂ)^2*(t:ℂ)^2
  let L := fun p : ℝ × ℝ => deriv S₂ p.1*deriv S₁ p.2*
    dysonCovarianceResidueOuterKernel x GA GB t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) cR cL (S₂ p.1) (S₁ p.2)/C
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁,-⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,-⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hReverseShift : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|=(10000*P^10)⁻¹ := by
    simpa only [abs_sub_comm] using hShift
  have hReverseCenters : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤
      8*P*|dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| := by
    simpa only [norm_sub_rev,abs_sub_comm] using hCenters
  have hOrdinary := dyson_ordinary_residue_core_integrable_log x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁
    hP hN hT hInv hb ha hReverseShift hReverseCenters GA GB hGA hGB S₂ S₁ hDiff₂ hDiff₁ hVel₂ hVel₁
    hUpper₂ hUpper₁ hPhase₂ hPhase₁ (by
      intro p hp
      exact ⟨(hExt₂ p.1 hp.1).2,(hExt₁ p.2 hp.2).2,(hExt₂ p.1 hp.1).1,(hExt₁ p.2 hp.2).1⟩)
  change IntegrableOn L E (volume.prod volume) ∧ (∫ p in E,‖L p‖ ∂volume.prod volume) ≤ _ at hOrdinary
  have hC : C ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hEq : L=F false := by
    funext p
    have hNo₂ (i : Fin (m+1)) : S₂ p.1 ≠ (x i:ℂ) := by
      intro he
      have h := congrArg Complex.im he
      simp only [Complex.ofReal_im] at h
      exact (hUpper₂ p.1).ne' h
    have hNo₁ (i : Fin (m+1)) : S₁ p.2 ≠ (x i:ℂ) := by
      intro he
      have h := congrArg Complex.im he
      simp only [Complex.ofReal_im] at h
      exact (hUpper₁ p.2).ne' h
    have h := dysonCovarianceResidueOuterKernel_eq_normalizedFull x GA GB t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) cR cL (S₂ p.1) (S₁ p.2) hNo₂ hNo₁
    simp only [F,U,V,K,dysonNativeProductKernel,c1DysonContourArc,Bool.false_eq_true,if_false]
    dsimp only [L]
    rw [h]
    change _*(C*_)/C=_
    field_simp [hC]
  rw [hEq] at hOrdinary
  have hReflected := dyson_full_residue_reflected_core_integrable_integral_norm_le x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hb ha hReverseShift.le GA GB
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR cL (Or.inr rfl) (Or.inl rfl)
    S₂ S₁ hDiff₂ hDiff₁ hVel₂ hVel₁ hUpper₂ hUpper₁ hPhase₂ hPhase₁
  rw [dysonRadialPhaseCoreRegion_eq_cutoff_box x u₂ u₁ hv₂ hv₁ hP0] at hReflected
  change IntegrableOn (F true) E (volume.prod volume) ∧ (∫ p in E,‖F true p‖ ∂volume.prod volume) ≤ 256 at hReflected
  have hFinal (e : Bool) : IntegrableOn (F e) E (volume.prod volume) := by
    cases e
    · exact hOrdinary.1
    · exact hReflected.1
  refine ⟨hFinal,?_⟩
  rw [U.double_integral_eq_Icc_product V (by linarith only [hr₂]) (by linarith only [hr₁]) K hOrdinary.1,
    U.double_integral_eq_Icc_product V.conjugate (by linarith only [hr₂]) (by linarith only [hr₁]) K hReflected.1]
  change |((∫ p in E,F false p ∂volume.prod volume)-(∫ p in E,F true p ∂volume.prod volume)).re| ≤ _
  calc
    _ ≤ ‖(∫ p in E,F false p ∂volume.prod volume)-(∫ p in E,F true p ∂volume.prod volume)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖∫ p in E,F false p ∂volume.prod volume‖+‖∫ p in E,F true p ∂volume.prod volume‖ := norm_sub_le _ _
    _ ≤ (∫ p in E,‖F false p‖ ∂volume.prod volume)+(∫ p in E,‖F true p‖ ∂volume.prod volume) :=
      add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    _ ≤ _ := add_le_add hOrdinary.2 hReflected.2

end
end AggarwalHuang
