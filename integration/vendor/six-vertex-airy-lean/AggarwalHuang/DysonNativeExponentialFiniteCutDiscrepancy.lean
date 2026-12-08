import AggarwalHuang.DysonNativeExponentialFullCutDiscrepancy

/-! # Finite native arm restrictions of the original exponential cut discrepancy -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- The finite left or right radial arm, with `true` selecting the left arm. -/
def dysonFiniteRadialFarInterval (r T : ℝ) (left : Bool) : Set ℝ :=
  if left then Ioc (-T) (-r) else Ioc r T

theorem measurableSet_dysonFiniteRadialFarInterval (r T : ℝ) (left : Bool) :
    MeasurableSet (dysonFiniteRadialFarInterval r T left) := by
  cases left <;> exact measurableSet_Ioc

theorem dysonFiniteRadialFarInterval_subset_abs (r T : ℝ) (left : Bool) :
    dysonFiniteRadialFarInterval r T left ⊆ {s : ℝ | r ≤ |s|} := by
  intro s hs
  cases left
  · exact hs.1.le.trans (le_abs_self s)
  · exact (show r ≤ -s by linarith only [hs.2]).trans (neg_le_abs s)

theorem finite_radial_far_product_restrict_and_swap (ra rb T B : ℝ) (left : Bool) (K : ℝ×ℝ → ℂ)
    (hI : IntegrableOn K (Icc (-ra) ra ×ˢ {s : ℝ | rb ≤ |s|}) (volume.prod volume))
    (hB : (∫ p in Icc (-ra) ra ×ˢ {s : ℝ | rb ≤ |s|},‖K p‖ ∂volume.prod volume) ≤ B) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-ra) ra)
    let ν := (volume : Measure ℝ).restrict (dysonFiniteRadialFarInterval rb T left)
    (Integrable K (μ.prod ν) ∧ (∫ p,‖K p‖ ∂μ.prod ν) ≤ B) ∧
      (Integrable (fun p : ℝ×ℝ => K (p.2,p.1)) (ν.prod μ) ∧
        (∫ p,‖K (p.2,p.1)‖ ∂ν.prod μ) ≤ B) := by
  intro μ ν
  have hSub : Ioc (-ra) ra ×ˢ dysonFiniteRadialFarInterval rb T left ⊆
      Icc (-ra) ra ×ˢ {s : ℝ | rb ≤ |s|} := by
    intro p hp
    exact ⟨⟨hp.1.1.le,hp.1.2⟩,dysonFiniteRadialFarInterval_subset_abs rb T left hp.2⟩
  have hSmallI := hI.mono_set hSub
  have hSmallB := (setIntegral_mono_set hI.norm
    (ae_of_all _ fun p => norm_nonneg (K p)) (ae_of_all _ fun _ hmem => hSub hmem)).trans hB
  have hKI : Integrable K (μ.prod ν) := by
    simpa only [μ,ν,IntegrableOn,Measure.prod_restrict] using hSmallI
  have hKB : (∫ p,‖K p‖ ∂μ.prod ν) ≤ B := by
    simpa only [μ,ν,Measure.prod_restrict] using hSmallB
  refine ⟨⟨hKI,hKB⟩,⟨?_,?_⟩⟩
  · exact hKI.swap
  · exact (integral_prod_swap (fun p => ‖K p‖)).le.trans hKB

theorem DysonDescentGraphPhaseData.native_exponential_finite_far_cut_discrepancy_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s,0 < (Sa s).im)
    (hPhaseA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (hZeroB : Sb 0=stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s,0 < (Sb s).im)
    (hPhaseB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ)) (T : ℝ) (left f g : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb (dysonForeignRadialCutDiscrepancy DB.graph Sa g) f g
    let μ := (volume : Measure ℝ).restrict (Ioc (-ra) ra)
    let ν := (volume : Measure ℝ).restrict (dysonFiniteRadialFarInterval rb T left)
    (Integrable K (μ.prod ν) ∧ (∫ p,‖K p‖ ∂μ.prod ν) ≤ (10^25:ℝ)*(Real.log P)^4) ∧
      (Integrable (fun p : ℝ×ℝ => K (p.2,p.1)) (ν.prod μ) ∧
        (∫ p,‖K (p.2,p.1)‖ ∂ν.prod μ) ≤ (10^25:ℝ)*(Real.log P)^4) := by
  intro ra rb K μ ν
  have hFull := D.native_exponential_full_far_cut_discrepancy_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Sb hDiffB hZeroB hUpperB hPhaseB f g
  exact finite_radial_far_product_restrict_and_swap ra rb T ((10^25:ℝ)*(Real.log P)^4) left K hFull.1 hFull.2

end
end AggarwalHuang
