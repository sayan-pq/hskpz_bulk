import AggarwalHuang.DysonStraightCoreLeftDefectZero
import AggarwalHuang.DysonStraightCoreLeftCauchy

/-! # The actual common-window left arm has exactly zero defect along its genuine straight cross-core -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_capped_left_reflected_defect_zero_on_straight_cross_core {m : ℕ}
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
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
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
    {T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph (dysonResidueRadialCutoff x u₁ v₁ P) T)
    (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph (dysonResidueRadialCutoff x u₂ v₂ P) T)
    (hRemote : (S₂ (-T)).re<(S₂ (-dysonResidueRadialCutoff x u₂ v₂ P)).re) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    ∀ q ∈ Ioc (0:ℝ) 1,∀ e : Bool,
      nativeReflectedSimplePoleLogDefect C₂.leftArc (dysonConjugateIf e (K.path q))=0 := by
  intro r₁ r₂ K
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hr₁ : 0 < r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP] : 0 < P)).1
  have hr₂ : 0 < r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0 < P)).1
  have hGeo := dyson_straight_cross_core_source_geometry x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ k₁ k₂
    hBand₁ hBand₂ hP' hInv hShift hCenters S₁ S₂ hS₁ hS₂ hZero₁ hZero₂ hUpper₁ hUpper₂
    hPhase₁ hPhase₂ hOwn₁ hOwn₂
  have hGap := hGeo.2.2.2.1
  change (r₁+r₂)/5 ≤ (S₁ r₁).re-(S₂ (-r₂)).re at hGap
  have hRe : (S₂ (-r₂)).re<(S₁ r₁).re := by linarith only [hGap,hr₁,hr₂]
  have hLocal : ‖S₁ r₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*r₂ := by
    simpa only [K,straightDysonContourArc_end] using (hGeo.1 1 ⟨by norm_num,le_rfl⟩).2.2
  have hBase (e f : Bool) := D₂.straight_core_left_signed_cauchy_integrable_and_avoidance k₂ hBand₂ hP
    S₂ hS₂ hZero₂ hUpper₂ hPhase₂ hOwn₂ (S₁ r₁) (hUpper₁ r₁) hLocal hRe T D₁.graph D₂.graph C₂ hRemote e f
  apply native_reflected_left_defect_zero_on_straight_core (by linarith only [C₂.order]) C₂.leftArc D₂.graph
    D₂.reflection (fun q hq => (C₂.left_data q hq).2.2) C₂.left_end
    (by rw [C₂.left_start];exact Complex.ofReal_im _) hRe
    (by
      have h := (C₁.right_data r₁ ⟨le_rfl,by linarith only [C₁.order]⟩).2.1
      rw [C₁.right_start] at h
      exact h.le)
    (fun q hq => (hGeo.1 q hq).1)
  intro q hq e f
  rintro ⟨p,hp,he⟩
  have hNot := (hBase e f).2.2 q ⟨hq.1.le,hq.2⟩ p hp (Or.inl hq.1)
  have hPath : (if f then C₂.leftArc.conjugate else C₂.leftArc).path p=
      dysonConjugateIf f (C₂.leftArc.path p) := by cases f <;> rfl
  rw [hPath] at he
  exact hNot he.symm

end
end AggarwalHuang
