import AggarwalHuang.DysonColoredEndpointLogFarIntegral

/-! # Endpoint geometry is independent of the original Gaussian observation colors -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

theorem dyson_colored_endpointLog_far_phase_integrable_of_endpoint_geometry {m : ℕ}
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
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (z₀ : ℂ) (c : ℝ) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hLog : ∀ r : Ioi (0:ℝ),r.val ≠ c → ∀ f j : Bool,
      ‖Complex.log (dysonConjugateIf f (Z r)-dysonConjugateIf j z₀)‖ ≤
        2*(dysonNearFarLogConstant P+11*r.val+|Real.log (|r.val-c|)|)) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let T := Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)
    ∀ (E : ℝ),E=a ∨ E=b → ∀ e f j : Bool,
      IntegrableOn (dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          (2*10^29:ℝ)*(Real.log P)^5 := by
  intro a b T E hE e f j
  let F := dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) z₀ e f j
  let C := dysonNearFarLogConstant P
  let A := 2000000000000*(Real.log P)^2
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hDomainM : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioi
  have hSub : T ⊆ Ioi ((P^2)⁻¹/10000) ×ˢ Ioi ((P^2)⁻¹/10000) := by
    intro p hp
    change (P^2)⁻¹ < p.1 ∧ (P^2)⁻¹ < p.2 at hp
    change (P^2)⁻¹/10000 < p.1 ∧ (P^2)⁻¹/10000 < p.2
    constructor <;> linarith only [hp.1,hp.2,hε]
  have hC := dysonNearFarLogConstant_bounds hP2
  have hNeR : ∀ᵐ r : ℝ ∂volume,r ≠ c := by
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton c).ae_notMem (volume : Measure ℝ)
  have hNePair : ∀ᵐ p : ℝ×ℝ ∂((volume : Measure ℝ).prod volume),p.2 ≠ c :=
    Measure.quasiMeasurePreserving_snd.ae hNeR
  have hBound : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,
      ‖F p‖ ≤ A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
        (C+11*p.2+|Real.log (|p.2-c|)|) := by
    filter_upwards [ae_restrict_mem hDomainM,ae_restrict_of_ae hNePair] with p hp hNe
    change (P^2)⁻¹ < p.1 ∧ (P^2)⁻¹ < p.2 at hp
    let q : Ioi (0:ℝ) := ⟨p.1,hε.trans hp.1⟩
    let r : Ioi (0:ℝ) := ⟨p.2,hε.trans hp.2⟩
    have hCut : (P^2)⁻¹ ≤ q.val+r.val := by
      change (P^2)⁻¹ ≤ p.1+p.2
      linarith only [hp.1,hp.2,hε]
    have hPair := dyson_mixed_steep_reflected_gaussian_pole_pair_point_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP2 hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper hWPhase hZPhase
        hWEndpoint hZEndpoint q r hCut e f
    let K := dysonConjugateIf e ((deriv (finiteDysonPhase t a x) (W q))⁻¹)*
      dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (Z r))⁻¹)*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e (W q))/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f (Z r)))/
        (dysonConjugateIf e (W q)-dysonConjugateIf f (Z r))^2
    have hK : ‖K‖ ≤ 1000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
        halfExponentialQuarticPoleWeight r.val := by
      rcases hE with hE|hE
      · subst E
        exact hPair.1
      · subst E
        exact hPair.2
    have hWeightQ := halfExponentialQuarticPoleWeight_nonneg q.prop.le
    have hWeightR := halfExponentialQuarticPoleWeight_nonneg r.prop.le
    have hScaled := mul_le_mul hK (hLog r hNe f j) (norm_nonneg _)
      (by positivity : 0 ≤ 1000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
        halfExponentialQuarticPoleWeight r.val)
    dsimp only [F,dysonColoredEndpointLogPhaseKernel]
    rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop,norm_mul]
    exact hScaled.trans_eq (by dsimp only [A,C];ring)
  have hFI : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) :=
    (measurable_dysonColoredEndpointLogPhaseKernel x t a b E W Z _ _ z₀ e f j).aestronglyMeasurable
  have hIntegral := halfQuartic_endpointLog_pair_subset_integrable_integral_norm_le (P:=P) (c:=c) (C:=C) (A:=A) hP
    hcLower hcUpper hcOne (by dsimp only [C];linarith only [hC.1])
      hC.2 (by dsimp only [A];positivity) hDomainM hSub F hFI hBound
  refine ⟨hIntegral.1,hIntegral.2.trans_eq ?_⟩
  dsimp only [A]
  ring

end
end AggarwalHuang
