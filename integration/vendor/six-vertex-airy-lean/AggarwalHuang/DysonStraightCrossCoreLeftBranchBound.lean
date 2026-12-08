import AggarwalHuang.DysonCappedStraightCrossCoreDefectZero
import AggarwalHuang.NativeProjectedCrossCoreBranchBound
import AggarwalHuang.DysonCappedLeftExteriorCountMass

/-! # The source-selected straight mixed core has a complete bounded branch interaction with its actual left capped arm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000

theorem eventually_dyson_straight_cross_core_left_exterior_branch_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 8000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hOwn₁ : ∀ p,(D₁.graph.path (S₁ p).im).re<(S₁ p).re ↔ 0 < p)
    (hOwn₂ : ∀ p,(D₂.graph.path (S₂ p).im).re<(S₂ p).re ↔ 0 < p)
    {A : ℝ} (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hLeft₂ : Tendsto (fun p => (S₂ p).re) atBot atBot) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    ∀ᶠ T : ℝ in atTop,
      ∀ (_C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ c : ℝ,(∀ q ∈ Icc (-T-1) (-r₂),(C₂.leftArc.path q).re<c) →
      ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ →
      ‖nativeReflectedBranchCorrectionPair K C₂.leftArc (fun z => I*dysonVerticalCountKernel x t E c z)‖ ≤
        64*((8*10^25:ℝ)*(Real.log P)^4+1) := by
  intro r₁ r₂ K
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hBare := dyson_capped_left_exterior_count_mass_of_two_sources x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP' hN hT hInv hA hAP hX ha hb hShift D₁ D₂ S₂ hS₂ hSD₂ hZero₂ hUpper₂ hPhase₂
  have hGeo := dyson_straight_cross_core_source_geometry x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ k₁ k₂
    hBand₁ hBand₂ hP' hInv hShift hCenters S₁ S₂ hS₁ hS₂.continuous hZero₁ hZero₂ hUpper₁ hUpper₂
    hPhase₁ hPhase₂ hOwn₁ hOwn₂
  have hr₁ : 0 < r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP] : 0 < P)).1
  have hr₂ : 0 < r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0 < P)).1
  have hGap := hGeo.2.2.2.1
  change (r₁+r₂)/5 ≤ (S₁ r₁).re-(S₂ (-r₂)).re at hGap
  have hRe : (S₂ (-r₂)).re<(S₁ r₁).re := by linarith only [hGap,hr₁,hr₂]
  have hLocal : ‖S₁ r₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*r₂ := by
    simpa only [K,straightDysonContourArc_end] using (hGeo.1 1 ⟨by norm_num,le_rfl⟩).2.2
  have hRemote := (hLeft₂.comp tendsto_neg_atTop_atBot).eventually (eventually_lt_atBot (S₂ (-r₂)).re)
  filter_upwards [hBare,hRemote] with T hBare hRemote
  intro C₁ C₂ c hExterior E hE
  have hBase (e f : Bool) := D₂.straight_core_left_signed_cauchy_integrable_and_avoidance k₂ hBand₂ hP
    S₂ hS₂.continuous hZero₂ hUpper₂ hPhase₂ hOwn₂ (S₁ r₁) (hUpper₁ r₁) hLocal hRe T D₁.graph D₂.graph C₂ hRemote e f
  have hZero := dyson_capped_left_reflected_defect_zero_on_straight_cross_core x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂
    k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hS₂.continuous hZero₁ hZero₂ hUpper₁ hUpper₂
    hPhase₁ hPhase₂ hOwn₁ hOwn₂ C₁ C₂ hRemote
  have hAvoid (q : ℝ) (hq : q ∈ Ioo (-T-1) (-r₂)) (e f : Bool) :
      dysonConjugateIf e (C₂.leftArc.path q) ∉ (if f then K.conjugate else K).path '' Icc (0:ℝ) 1 := by
    rintro ⟨p,hp,he⟩
    have hNot := (hBase f e).2.2 p hp q ⟨hq.1.le,hq.2.le⟩ (Or.inr hq.2)
    have hPath : (if f then K.conjugate else K).path p=dysonConjugateIf f (K.path p) := by cases f <;> rfl
    rw [hPath] at he
    exact hNot he
  have hMass (e : Bool) : let A := if e then C₂.leftArc.conjugate else C₂.leftArc
      IntervalIntegrable (fun q => A.velocity q*(I*dysonVerticalCountKernel x t E c (A.path q))) volume (-T-1) (-r₂) ∧
      (∫ q in (-T-1)..(-r₂),‖A.velocity q*(I*dysonVerticalCountKernel x t E c (A.path q))‖) ≤
        (8*10^25:ℝ)*(Real.log P)^4+1 := by
    cases e
    · exact hBare C₂ c hExterior E hE false
    · exact hBare C₂ c hExterior E hE true
  exact (native_projected_core_branch_correction_bound (B := (8*10^25:ℝ)*(Real.log P)^4+1)
    (by norm_num) (by linarith only [C₂.order]) K C₂.leftArc
    hGeo.2.2.2.2.injOn (fun q hq e => hZero q ⟨hq.1,hq.2.le⟩ e) hAvoid
    (fun z => I*dysonVerticalCountKernel x t E c z) hMass).2.2

end
end AggarwalHuang
