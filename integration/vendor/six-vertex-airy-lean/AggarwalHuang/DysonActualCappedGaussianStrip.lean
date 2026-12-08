import AggarwalHuang.GaussianCappedFarArcTransfer
import AggarwalHuang.QuadraticRadialTailRestriction
import AggarwalHuang.DysonBoundedCutDiscrepancyGaussianStrip
import AggarwalHuang.DysonRadialGaussianResidueCoreCapLimit
import AggarwalHuang.GaussianCoreReflectedPoleProduct

/-! # Actual capped Gaussian core-far products have the source logarithmic bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

def DysonRealCappedFarArcPair.selectArc {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (left : Bool) :
    DysonContourArc (if left then -T-1 else r) (if left then -r else T+1) :=
  match left with
  | false => C.rightArc
  | true => C.leftArc

theorem dyson_actual_capped_gaussian_residue_strip_integrable_log_four {m : ℕ}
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
    (τ : ℂ → ℂ) (hτ : Measurable τ) (hτBound : ∀ z,‖τ z‖ ≤ 1)
    (hDifferent : ∀ z,τ z ≠ 0 → verticalGraphCutValue GA z ≠ verticalGraphCutValue GB z) (left e : Bool)
    (hVel₁ : Continuous (deriv S₁)) (hVel₂ : Continuous (deriv S₂)) (a₀ b₀ : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂)
    let r := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ᶠ T : ℝ in atTop,∀ C : DysonRealCappedFarArcPair S₂ GA GB r T,
      let γ := C.selectArc left
      let K := gaussianCoreReflectedPoleProduct F S₁ (deriv S₁) γ.path γ.velocity (fun p => τ (S₁ p.1)) e
      let E := Icc a₀ b₀ ×ˢ Icc (if left then -T-1 else r) (if left then -r else T+1)
      IntegrableOn K E (volume.prod volume) ∧
        (∫ p in E,‖K p‖ ∂volume.prod volume) ≤ 4000000000000000*(Real.log P)^4+1 := by
  intro F r
  let τ₀ := fun q => τ (S₁ q)
  let KRadial := gaussianPoleStripKernel F S₁ (deriv S₁) S₂ (deriv S₂) (fun p => τ₀ p.1) e
  have hP0 : 0 < P := by linarith only [hP]
  have hκ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hFull := dyson_bounded_cut_discrepancy_gaussian_residue_far_strip_integrable_log_four x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ τ hτ hτBound hDifferent e
  have hτ₀ : Measurable τ₀ := hτ.comp hDiff₁.continuous.measurable
  have hCap := dyson_radial_gaussian_residue_core_cap_l1_tendsto_zero x ht hv₂ A hX S₂ hDiff₂.continuous hUpper₂ hPhase₂
    a₀ b₀ S₁ (deriv S₁) τ₀ hDiff₁.continuous hVel₁ hτ₀ (fun q => hτBound (S₁ q)) left e
  have hCapBound := hCap.2.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hCap.1,hCapBound] with T hCapI hCapMass C
  have hRadial := quadratic_radial_tail_box_integrable_norm_le hκ hr hScale KRadial hFull.1 hFull.2 left (a:=a₀) (b:=b₀) (T:=T)
  have hFar :
      IntegrableOn (gaussianPoleStripKernel F S₁ (deriv S₁) (C.selectArc left).path (C.selectArc left).velocity (fun p => τ₀ p.1) e)
        (Icc a₀ b₀ ×ˢ Icc (if left then -T-1 else r) (if left then -r else T+1)) (volume.prod volume) ∧
      (∫ p in Icc a₀ b₀ ×ˢ Icc (if left then -T-1 else r) (if left then -r else T+1),
        ‖gaussianPoleStripKernel F S₁ (deriv S₁) (C.selectArc left).path (C.selectArc left).velocity (fun p => τ₀ p.1) e p‖ ∂volume.prod volume) ≤
          4000000000000000*(Real.log P)^4+1 := by
    cases left
    · have hCapi : IntegrableOn (gaussianPoleStripKernel F S₁ (deriv S₁) (verticalLinePoint (S₂ T).re) (fun _ => I) (fun p => τ₀ p.1) e)
          (Icc a₀ b₀ ×ˢ Icc (0:ℝ) (S₂ T).im) (volume.prod volume) := hCapI
      obtain ⟨hI,hEq⟩ := gaussianPoleStripKernel_right_capped_far_transfer C hDiff₂ hVel₂ hUpper₂ F S₁ (deriv S₁) τ₀ e hRadial.1 hCapi
      refine ⟨hI,?_⟩
      simp only [DysonRealCappedFarArcPair.selectArc,Bool.false_eq_true,↓reduceIte]
      rw [hEq]
      exact add_le_add hRadial.2 hCapMass.le
    · have hCapi : IntegrableOn (gaussianPoleStripKernel F S₁ (deriv S₁) (verticalLinePoint (S₂ (-T)).re) (fun _ => I) (fun p => τ₀ p.1) e)
          (Icc a₀ b₀ ×ˢ Icc (0:ℝ) (S₂ (-T)).im) (volume.prod volume) := hCapI
      obtain ⟨hI,hEq⟩ := gaussianPoleStripKernel_left_capped_far_transfer C hDiff₂ hVel₂ hUpper₂ F S₁ (deriv S₁) τ₀ e hRadial.1 hCapi
      refine ⟨hI,?_⟩
      simp only [DysonRealCappedFarArcPair.selectArc,↓reduceIte]
      rw [hEq]
      exact add_le_add hRadial.2 hCapMass.le
  exact gaussianCoreReflectedPoleProduct_integrable_integral_norm_le F
    (fun z => gaussianInverseHeatIntegrand_dyson_conj x t (dysonGraphEdge t x u₂ v₂) z)
    S₁ (deriv S₁) (C.selectArc left).path (C.selectArc left).velocity (fun p => τ₀ p.1) e
    ((volume.prod volume).restrict (Icc a₀ b₀ ×ˢ Icc (if left then -T-1 else r) (if left then -r else T+1))) hFar.1 hFar.2

end
end AggarwalHuang
