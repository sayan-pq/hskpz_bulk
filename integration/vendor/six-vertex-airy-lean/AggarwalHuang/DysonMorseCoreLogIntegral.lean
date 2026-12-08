import AggarwalHuang.DysonMorseCoreScaleRange
import AggarwalHuang.DysonMorseWeightedAnnulusIntegral
import AggarwalHuang.DyadicShellCoreLogBudget

/-! # Logarithmic integral of the whole actual four-Morse-ray core -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def dysonMorseFourPoleBoxScale (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) (ρ : ℝ) :
    FourPoleBoxPoint → ℝ := by
  classical
  exact (fourPoleRealBox ρ).piecewise (dysonMorseFourPoleScale G₁ G₂ d e) (fun _ => 0)

section
variable {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)

include ht hv₁ hv₂ hMass₁ hMass₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
  hd hNear he hρ hρ₁ hρ₂ hCenters

omit hNear hρ hCenters in
theorem measurable_dysonMorseFourPoleBoxScale :
    Measurable (dysonMorseFourPoleBoxScale G₁ G₂ d e ρ) := by
  classical
  exact (continuousOn_dysonMorseFourPoleScale x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂
    hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂).measurable_piecewise
    continuous_const.continuousOn (measurableSet_fourPoleRealBox ρ)

set_option maxHeartbeats 1000000 in
theorem dysonMorse_fourPole_core_integrable_integral_le_log
    {κ P a b : ℝ} (hκ : 0 ≤ κ) (hP : 2 ≤ P)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hSep : (10000*P^10)⁻¹ ≤ |a-b|) (hOuter : 6*ρ ≤ 4*P) :
    IntegrableOn (dysonMorseFourWeightedKernel κ G₁ G₂ d e) (fourPoleRealBox ρ) fourPoleRealVolume ∧
      (∫ p in fourPoleRealBox ρ,‖dysonMorseFourWeightedKernel κ G₁ G₂ d e p‖
        ∂fourPoleRealVolume) ≤ 288684000000*Real.log P := by
  classical
  let δ := |a-b|/14
  let R := dysonMorseFourPoleBoxScale G₁ G₂ d e ρ
  let μ := fourPoleRealVolume.restrict (fourPoleRealBox ρ)
  have hBoxM := measurableSet_fourPoleRealBox ρ
  have hRM : Measurable R := measurable_dysonMorseFourPoleBoxScale x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂
  have hRActual (p : FourPoleBoxPoint) (hp : p ∈ fourPoleRealBox ρ) :
      R p=dysonMorseFourPoleScale G₁ G₂ d e p := by
    exact Set.piecewise_eq_of_mem _ _ _ hp
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hδ : 0 < δ := div_pos (lt_of_lt_of_le (by positivity : 0 < (10000*P^10)⁻¹) hSep) (by norm_num)
  have hLower : (140000*P^10)⁻¹ ≤ δ := by
    have h := div_le_div_of_nonneg_right hSep (by norm_num : (0:ℝ) ≤ 14)
    have he : (10000*P^10)⁻¹/14=(140000*P^10)⁻¹ := by field_simp;ring
    simpa only [he,δ] using h
  have hRange (p : FourPoleBoxPoint) (hp : p ∈ fourPoleRealBox ρ) : δ ≤ R p ∧ R p ≤ 6*ρ := by
    rw [hRActual p hp]
    exact ⟨dysonMorse_fourPole_scale_lower x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂ hG₁ hG₂
      hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ₁ hρ₂ hGraph₁ hGraph₂ p hp,
      dysonMorse_fourPole_scale_upper x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂ hG₁ hG₂
      hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ hCenters p hp⟩
  have hδK : δ ≤ 6*ρ := by
    have h0 : (((0:ℝ),(0:ℝ)),((0:ℝ),(0:ℝ))) ∈ fourPoleRealBox ρ := by
      exact ⟨⟨⟨neg_nonpos.mpr hρ.le,hρ.le⟩,⟨neg_nonpos.mpr hρ.le,hρ.le⟩⟩,
        ⟨⟨neg_nonpos.mpr hρ.le,hρ.le⟩,⟨neg_nonpos.mpr hρ.le,hρ.le⟩⟩⟩
    exact (hRange _ h0).1.trans (hRange _ h0).2
  have hShell (i : ℕ) :
      IntegrableOn (fun p => ‖dysonMorseFourWeightedKernel κ G₁ G₂ d e p‖) (dyadicShell R δ i) μ ∧
      (∫ p in dyadicShell R δ i,‖dysonMorseFourWeightedKernel κ G₁ G₂ d e p‖ ∂μ) ≤ 4374000000 := by
    let S := fourPoleRealBox ρ ∩ dyadicShell R δ i
    have hSM : MeasurableSet S := hBoxM.inter (measurableSet_dyadicShell hRM δ i)
    have hSBox : S ⊆ fourPoleRealBox ρ := inter_subset_left
    have hScale : ∀ p ∈ S,δ*2^i ≤ dysonMorseFourPoleScale G₁ G₂ d e p ∧
        dysonMorseFourPoleScale G₁ G₂ d e p ≤ 2*(δ*2^i) := by
      intro p hp
      have h := hp.2
      change δ*2^i ≤ R p ∧ R p < δ*2^(i+1) at h
      rw [hRActual p hp.1] at h
      refine ⟨h.1,?_⟩
      have he : δ*(2:ℝ)^(i+1)=2*(δ*2^i) := by rw [pow_succ];ring
      exact h.2.le.trans_eq he
    obtain ⟨hI,hB⟩ := dysonMorse_fourPole_weighted_annulus_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
      G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
      hκ (by positivity : 0 < δ*(2:ℝ)^i) hSM hSBox hScale
    have he : μ.restrict (dyadicShell R δ i)=fourPoleRealVolume.restrict S := by
      dsimp only [μ]
      rw [Measure.restrict_restrict (measurableSet_dyadicShell hRM δ i),Set.inter_comm]
    change Integrable _ (μ.restrict _) ∧ _
    rw [he]
    exact ⟨hI.norm,hB⟩
  obtain ⟨hI,hB⟩ := integrable_and_integral_le_core_log_of_dyadic_shell_bounds μ R hRM hP hδ hδK
    (by norm_num : (0:ℝ) ≤ 4374000000) hLower hOuter
    ((ae_restrict_mem hBoxM).mono fun p hp => hRange p hp)
    (fun i _ => (hShell i).1) (fun i _ => (hShell i).2)
  have hD := continuousOn_dysonMorseFourPoleDenominator x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ (Subset.refl _)
  have hK : AEStronglyMeasurable (dysonMorseFourPoleKernel G₁ G₂ d e) μ :=
    ((measurable_dysonMorseFourPoleNumerator G₁ G₂ d e).aemeasurable.div
      (hD.aestronglyMeasurable hBoxM).aemeasurable).aestronglyMeasurable
  have hWK : AEStronglyMeasurable (dysonMorseFourWeightedKernel κ G₁ G₂ d e) μ :=
    (measurable_dysonMorseFourGaussianWeight κ).aestronglyMeasurable.mul hK
  refine ⟨(integrable_norm_iff hWK).mp hI,?_⟩
  convert hB using 1; norm_num

theorem dysonMorse_fourPole_phase_core_integrable_integral_le_log
    {κ P a b : ℝ} (hκ : 0 ≤ κ) (hP : 2 ≤ P)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hSep : (10000*P^10)⁻¹ ≤ |a-b|) (hOuter : 6*ρ ≤ 4*P)
    (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ)) :
    let K := fun p => dysonMorseFourPhaseWeight x t a b G₁ G₂ d e p*
      dysonMorseFourPoleKernel G₁ G₂ d e p
    IntegrableOn K (fourPoleRealBox ρ) fourPoleRealVolume ∧
      (∫ p in fourPoleRealBox ρ,‖K p‖ ∂fourPoleRealVolume) ≤ 288684000000*Real.log P := by
  intro K
  obtain ⟨hI,hB⟩ := dysonMorse_fourPole_core_integrable_integral_le_log x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
    hκ hP hGraph₁ hGraph₂ hSep hOuter
  have hEq (p : FourPoleBoxPoint) (hp : p ∈ fourPoleRealBox ρ) :
      K p=dysonMorseFourWeightedKernel κ G₁ G₂ d e p := by
    dsimp only [K,dysonMorseFourWeightedKernel,dysonMorseFourGaussianWeight]
    rw [←hGraph₁,←hGraph₂,dysonMorseFourPhaseWeight_eq_gaussian x ht hv₁ hv₂ hMass₁ hMass₂
      G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ (by rw [hd];norm_num) he hρ₁ hρ₂ hD hE p hp]
  have hAE : K=ᵐ[fourPoleRealVolume.restrict (fourPoleRealBox ρ)]
      dysonMorseFourWeightedKernel κ G₁ G₂ d e :=
    (ae_restrict_mem (measurableSet_fourPoleRealBox ρ)).mono hEq
  refine ⟨(integrable_congr hAE).mpr hI,?_⟩
  exact (integral_congr_ae (hAE.mono fun p hp => congrArg norm hp)).trans_le hB

end
end
end AggarwalHuang
