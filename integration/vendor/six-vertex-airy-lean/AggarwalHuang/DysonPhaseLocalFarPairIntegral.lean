import AggarwalHuang.DysonMorseLocalFarPairIntegral
import AggarwalHuang.DysonBandPhaseBranchMorseCoordinate
import AggarwalHuang.DysonMorseRayPhaseJacobian
import AggarwalHuang.QuadraticPhasePairTransfer

/-!
# Actual global steep pairs with one phase inside the Morse cutoff

The constant signed physical coordinate and its exact velocity
Jacobian transfer the genuine local Morse integral to phase variables.
-/

namespace AggarwalHuang

open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem dyson_phase_local_far_pair_integrable_integral_le_log_four {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ σ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 100000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hdLower : (6/7:ℝ) ≤ ‖d‖) (hdUpper : ‖d‖ ≤ 8/7)
    (hr : 0 < r) (hκ : 0 < κ) (hσ : σ=1 ∨ σ= -1)
    (hDirection : dysonSaddleHessian x u₁ v₁*d^2=((σ*κ:ℝ):ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall : 10*r ≤ v₁/6400)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)*(σ:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-((σ*q.val:ℝ):ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let F := dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let Q := 100*(P^2)⁻¹
    IntegrableOn F (Ioo 0 Q ×ˢ Ioi Q) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioi Q,F p ∂(volume : Measure ℝ).prod volume) ≤
        100000000000000*(Real.log P)^4 := by
  intro F Q
  let R := 10*r
  let T := Ioi Q
  let K := dysonMorseLocalFarWeightedPair x t (dysonGraphEdge t x u₂ v₂) κ G d Z (stieltjesSpectralPoint u₂ v₂)
  have hR : 0 < R := by dsimp only [R];positivity
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hQEq : κ*R^2/2=Q := by dsimp only [R,Q];nlinarith only [hScale]
  have hQBound : Q ≤ κ*R^2/2 := hQEq.ge
  have hBand₁Strict : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := hBand₁.trans_lt (by norm_num)
  obtain ⟨ε,hε,hRay⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hBand₁Strict hσ
    hG hSrc hTarget hκ hDirection hdUpper hR.le hSmall hQ hQBound W hWUpper hWPhase
  have hPhaseBound (p : ℝ) (hp : p ∈ Icc (-R) R) : κ*p^2/2 ≤ Q := by
    have hκHalf : 0 ≤ κ/2 := by positivity
    have hS : (κ/2)*r^2=(P^2)⁻¹ := by nlinarith only [hScale]
    have h := local_quadratic_phase_mem_Icc hκHalf hr.le hS (abs_le.mpr hp)
    have hUpper : (κ/2)*p^2 ≤ Q := h.2
    nlinarith only [hUpper]
  have hNonzero (e : Bool) (p : ℝ) (hp : p ∈ morseSignedOpenInterval R e) : p ≠ 0 := by
    cases e
    · change p ∈ Ioo (-R) 0 at hp
      exact hp.2.ne
    · change p ∈ Ioo 0 R at hp
      exact hp.1.ne'
  have hChoice : ∃ e : Bool,∀ (p : ℝ) (hp : p ∈ morseSignedOpenInterval R e),
      W ⟨κ*p^2/2,by
        have hpNe : p ≠ 0 := hNonzero e p hp
        change 0 < κ*p^2/2
        positivity⟩=dysonMorseRay G d p := by
    rcases hε with rfl|rfl
    · refine ⟨true,?_⟩
      intro p hp
      change p ∈ Ioo 0 R at hp
      have hBox : p ∈ Icc (-R) R := ⟨by linarith only [hp.1,hR],hp.2.le⟩
      have h := hRay p hp.1 (hPhaseBound p hBox)
      simpa only [one_mul] using h
    · refine ⟨false,?_⟩
      intro p hp
      change p ∈ Ioo (-R) 0 at hp
      have hBox : -p ∈ Icc (-R) R := ⟨by linarith only [hp.2,hR],by linarith only [hp.1]⟩
      have h := hRay (-p) (neg_pos.mpr hp.2) (hPhaseBound (-p) hBox)
      simpa only [neg_sq,neg_one_mul,neg_neg] using h
  obtain ⟨e,hAgree⟩ := hChoice
  have hPhysical := dysonMorse_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d hdLower hdUpper
    hr hκ hσ hDirection hScale hSmall Z hZUpper hZPhase hZEndpoint
  have hKInt : IntegrableOn K (Icc (-R) R ×ˢ T) ((volume : Measure ℝ).prod volume) := by
    simpa only [K,R,T,Q,IntegrableOn,Measure.prod_restrict] using hPhysical.1
  have hKN (p : ℝ×ℝ) : 0 ≤ K p :=
    localFarPhaseWeightedPair_nonneg _ _ _ _ _ p
  have hKBound : (∫ p in Icc (-R) R ×ˢ T,‖K p‖ ∂(volume : Measure ℝ).prod volume) ≤
      100000000000000*(Real.log P)^4 := by
    have hNorm : (fun p : ℝ×ℝ => ‖K p‖)=K := funext fun p => Real.norm_of_nonneg (hKN p)
    rw [hNorm]
    simpa only [K,R,T,Q,Measure.prod_restrict] using hPhysical.2
  have hFWMeas := measurable_positiveComplexCurveExtension W (stieltjesSpectralPoint u₁ v₁)
  have hFZMeas := measurable_positiveComplexCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
  have hDa := measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x)
  have hDb := measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)
  have hFMeas : Measurable F := by
    dsimp only [F]
    unfold dysonSteepPhaseWeightedPair dysonMixedSteepPolePairKernel
    fun_prop
  have hJacMeas : AEStronglyMeasurable (fun p : ℝ×ℝ => |κ*p.1| •
      F (dysonRadialPhaseParameter κ p.1,p.2))
      (((volume : Measure ℝ).prod volume).restrict (morseSignedOpenInterval R e ×ˢ T)) := by
    apply Measurable.aestronglyMeasurable
    have hMap : Measurable (fun p : ℝ×ℝ => (dysonRadialPhaseParameter κ p.1,p.2)) := by
      unfold dysonRadialPhaseParameter
      fun_prop
    exact (by fun_prop : Measurable (fun p : ℝ×ℝ => |κ*p.1|)).smul (hFMeas.comp hMap)
  have hDom (p : ℝ×ℝ) (hp : p ∈ morseSignedOpenInterval R e ×ˢ T) :
      ‖|κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2)‖ ≤ ‖K p‖ := by
    have hpBox := morseSignedOpenInterval_subset_Icc hR.le e hp.1
    have hpNe : p.1 ≠ 0 := hNonzero e p.1 hp.1
    have hqLocal : 0 < κ*p.1^2/2 := by positivity
    have hWPoint : positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) (κ*p.1^2/2)=
        dysonMorseRay G d p.1 := by
      rw [positiveCurveExtension_of_pos W _ hqLocal]
      exact hAgree p.1 hp.1
    have hVelocity := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget
      hdUpper hSmall (abs_le.mpr hpBox) hκ hσ hDirection hpNe
    have hEq : |κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2)=K p := by
      dsimp only [F,K,dysonMorseLocalFarWeightedPair,localFarPhaseWeightedPair,dysonSteepPhaseWeightedPair,
        dysonMixedSteepPolePairKernel,dysonRadialPhaseParameter]
      rw [hWPoint,hVelocity]
      simp only [smul_eq_mul,abs_mul,abs_of_pos hκ]
      ring
    rw [hEq]
  obtain ⟨hI,hB⟩ := quadraticPhase_pair_image_integrable_norm_le hκ hR e measurableSet_Ioi F K
    hKInt hKBound hJacMeas hDom
  rw [hQEq] at hI hB
  refine ⟨hI,?_⟩
  have hNormF : (fun p : ℝ×ℝ => ‖F p‖)=F := funext fun p => Real.norm_of_nonneg
    (dysonSteepPhaseWeightedPair_nonneg x t _ _ W Z _ _ p)
  rwa [hNormF] at hB

end
end AggarwalHuang
