import AggarwalHuang.DysonFullGaussianResidueStrip
import AggarwalHuang.DysonResidueStripDiscrepancy
import AggarwalHuang.DysonNormalizedResidueExpansion
import AggarwalHuang.IntegrableOnZeroExtension

/-! # The actual residue cut product vanishes outside the tiny ascent core -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_actual_cut_gaussian_residue_far_strip_integrable_log_four {m : ℕ}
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
    (hLeft₁ : Tendsto (fun r => (S₁ r).re) atBot atBot) (e : Bool) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂)
    let τ := fun z => verticalGraphCutValue GA z*(1-verticalGraphCutValue GB z)
    let K := gaussianPoleStripKernel F S₁ (deriv S₁) S₂ (deriv S₂) (fun p => τ (S₁ p.1)) e
    let E : Set (ℝ × ℝ) := {p | (P^2)⁻¹ < ‖dysonSaddleHessian x u₂ v₂‖*p.2^2/2}
    IntegrableOn K E ((volume : Measure ℝ).prod volume) ∧
      (∫ p in E,‖K p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 4000000000000000*(Real.log P)^4 := by
  intro F τ K E
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let D := tinyCoreFarRadialSetAll H₁ H₂ P
  have hτ : Measurable τ := (measurable_verticalGraphCutValue GA).mul
    (measurable_const.sub (measurable_verticalGraphCutValue GB))
  have hτBound (z : ℂ) : ‖τ z‖ ≤ 1 := by
    dsimp only [τ]
    rw [norm_mul,norm_sub_rev (1:ℂ)]
    have h := mul_le_mul (norm_verticalGraphCutValue_le_one GA z)
      (norm_verticalGraphCutValue_sub_one_le_one GB z) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa only [one_mul] using h
  have hBase := dyson_full_radial_gaussian_residue_strip_integrable_log_four x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂
    hZero₂ hPhase₁ hPhase₂ τ hτ hτBound e
  have hD : MeasurableSet D :=
    (measurableSet_le (by fun_prop : Measurable (fun p : ℝ × ℝ => H₁*p.1^2/2)) measurable_const).inter
      (measurableSet_lt measurable_const (by fun_prop : Measurable (fun p : ℝ × ℝ => H₂*p.2^2/2)))
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (by fun_prop : Measurable (fun p : ℝ × ℝ => H₂*p.2^2/2))
  apply integrableOn_integral_norm_le_of_zero_off_subset hD hE (fun _ hp => hp.2) K hBase.1 hBase.2
  intro p hpE hpNotD
  have hNotSmall : ¬ H₁*p.1^2/2 ≤ (P^2)⁻¹/1000 := fun h => hpNotD ⟨h,hpE⟩
  have hτZero : τ (S₁ p.1)=0 := by
    by_contra hNotZero
    have hDiff := cut_product_ne_zero_implies_different_cuts GA GB (S₁ p.1) hNotZero
    have hGap := dyson_radial_different_mixed_cuts_implies_small_phase x ht hv₂ hv₁ hMass₂ hMass₁
      hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift) GB GA hBB hBA hGB hGA
      S₁ hDiff₁.continuous hUpper₁ hPhase₁ hRight₁ hLeft₁ hDiff.symm
    exact hNotSmall hGap.le
  dsimp only [K,gaussianPoleStripKernel]
  rw [hτZero]
  simp only [zero_mul,zero_div]

end
end AggarwalHuang
