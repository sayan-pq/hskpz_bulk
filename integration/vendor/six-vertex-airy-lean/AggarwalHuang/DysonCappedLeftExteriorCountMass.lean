import AggarwalHuang.DysonGraphEndpointLogCappedFarIntegral
import AggarwalHuang.DysonLeftGraphCountHolomorphic

/-! # Original-colored exterior counts inherit the actual common-left capped native mass bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

private theorem transfer_left_mass {m : ℕ} (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) (G : VerticalGraph) {B M Z : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hV : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T)
    (hSide : ∀ q ∈ Icc (-T-1) (-r),(C.leftArc.path q).re<(G.path (C.leftArc.path q).im).re)
    (hExterior : ∀ q ∈ Icc (-T-1) (-r),(C.leftArc.path q).re<c)
    (e : Bool)
    (hBase : IntervalIntegrable (cappedFarSignedKernel C true e (dysonGraphCountIntegrand x t E G)) volume (-T-1) (-r) ∧
      (∫ q in (-T-1)..(-r),‖cappedFarSignedKernel C true e (dysonGraphCountIntegrand x t E G) q‖) ≤ Z) :
    IntervalIntegrable (cappedFarSignedKernel C true e (fun z => I*dysonVerticalCountKernel x t E c z)) volume (-T-1) (-r) ∧
      (∫ q in (-T-1)..(-r),‖cappedFarSignedKernel C true e (fun z => I*dysonVerticalCountKernel x t E c z) q‖) ≤ Z := by
  have hOrder : -T-1 ≤ -r := by linarith only [C.order]
  have hQH (q : ℝ) (hq : q ∈ Icc (-T-1) (-r)) :
      I*dysonVerticalCountKernel x t E c (dysonConjugateIf e (C.leftArc.path q))=
      dysonGraphCountIntegrand x t E G (dysonConjugateIf e (C.leftArc.path q)) := by
    apply (dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E c G hB hV hM _ _).symm
    · cases e
      · exact hSide q hq
      · simpa only [dysonConjugateIf,if_true,Complex.conj_re,Complex.conj_im,hReflect] using hSide q hq
    · cases e <;> simpa [dysonConjugateIf] using hExterior q hq
  have hEq (q : ℝ) (hq : q ∈ Icc (-T-1) (-r)) :
      cappedFarSignedKernel C true e (fun z => I*dysonVerticalCountKernel x t E c z) q=
      cappedFarSignedKernel C true e (dysonGraphCountIntegrand x t E G) q := by
    change dysonConjugateIf e (C.leftArc.velocity q)*(I*dysonVerticalCountKernel x t E c (dysonConjugateIf e (C.leftArc.path q)))=_
    rw [hQH q hq]
    rfl
  refine ⟨hBase.1.congr (fun q hq => ?_),?_⟩
  · have hMem := uIoc_subset_uIcc hq
    rw [uIcc_of_le hOrder] at hMem
    exact (hEq q hMem).symm
  · calc
    _ = ∫ q in (-T-1)..(-r),‖cappedFarSignedKernel C true e (dysonGraphCountIntegrand x t E G) q‖ := by
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hOrder] at hq
      exact congrArg norm (hEq q hq)
    _ ≤ Z := hBase.2

theorem dyson_capped_left_exterior_count_mass_of_two_sources {m : ℕ}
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
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (S₂ : ℝ → ℂ) (hDiff₂ : Differentiable ℝ S₂) (hVel₂ : Continuous (deriv S₂))
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) :
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ᶠ T : ℝ in atTop,∀ C : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T,
      ∀ c : ℝ,(∀ q ∈ Icc (-T-1) (-r₂),(C.leftArc.path q).re<c) →
      ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ → ∀ e : Bool,
      IntervalIntegrable (cappedFarSignedKernel C true e (fun z => I*dysonVerticalCountKernel x t E c z)) volume (-T-1) (-r₂) ∧
      (∫ q in (-T-1)..(-r₂),‖cappedFarSignedKernel C true e (fun z => I*dysonVerticalCountKernel x t E c z) q‖) ≤
        (8*10^25:ℝ)*(Real.log P)^4+1 := by
  intro r₂
  have hFirst (e : Bool) := dyson_descentGraph_count_capped_far_integrable_of_source x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift D₁ S₂ hDiff₂ hVel₂ hZero₂ hUpper₂ hPhase₂
    true (dysonGraphEdge t x u₁ v₁) (Or.inl rfl) e
  have hShiftZero : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  have hSecond (e : Bool) := dyson_descentGraph_count_capped_far_integrable_of_source x ht hv₂ hv₂ hMass₂ hMass₂
    k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hShiftZero D₂ S₂ hDiff₂ hVel₂ hZero₂ hUpper₂ hPhase₂
    true (dysonGraphEdge t x u₂ v₂) (Or.inl rfl) e
  have hAll₁ := Filter.eventually_all.mpr hFirst
  have hAll₂ := Filter.eventually_all.mpr hSecond
  filter_upwards [hAll₁,hAll₂] with T hAll₁ hAll₂
  intro C c hExterior E hE e
  rcases hE with rfl|rfl
  · exact transfer_left_mass x ht _ c D₁.graph D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₁.reflection C
      (fun q hq => (C.left_data q hq).2.1) hExterior e (hAll₁ e D₁.graph D₂.graph C)
  · exact transfer_left_mass x ht _ c D₂.graph D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound D₂.reflection C
      (fun q hq => (C.left_data q hq).2.2) hExterior e (hAll₂ e D₁.graph D₂.graph C)

end
end AggarwalHuang
