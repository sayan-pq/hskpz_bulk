import AggarwalHuang.DysonBareGaussianPairKernel
import AggarwalHuang.HalfExponentialQuarticPairMajorant

/-! # Actual source bounds for the colored bare Gaussian pair on the far quadrant -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem dyson_colored_gaussian_pair_far_phase_integrable_of_source {m : ℕ}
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
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let T := Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)
    ∀ (E : ℝ),E=a ∨ E=b → ∀ e f : Bool,
      IntegrableOn (dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          (36*10^18:ℝ)*(Real.log P)^4 := by
  intro a b T E hE e f
  let F := dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) e f
  let coefficient := (10^12:ℝ)*(Real.log P)^2
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hDom (p : ℝ × ℝ) (hp : p ∈ T) : ‖F p‖ ≤
      coefficient*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2 := by
    change (P^2)⁻¹ < p.1 ∧ (P^2)⁻¹ < p.2 at hp
    let q : Ioi (0:ℝ) := ⟨p.1,hε.trans hp.1⟩
    let r : Ioi (0:ℝ) := ⟨p.2,hε.trans hp.2⟩
    have hCut : (P^2)⁻¹ ≤ q.val+r.val := by
      change (P^2)⁻¹ ≤ p.1+p.2
      linarith only [hp.1,hp.2,hε]
    have hPair := dyson_mixed_steep_reflected_gaussian_pole_pair_point_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP2 hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper hWPhase hZPhase
        hWEndpoint hZEndpoint q r hCut e f
    dsimp only [F,dysonColoredGaussianPairPhaseKernel]
    rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop]
    rcases hE with hE|hE
    · subst E
      simpa only [a,b,coefficient,q,r,show (10^12:ℝ)=1000000000000 by norm_num] using hPair.1
    · subst E
      simpa only [a,b,coefficient,q,r,show (10^12:ℝ)=1000000000000 by norm_num] using hPair.2
  have hFM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) :=
    (measurable_dysonColoredGaussianPairPhaseKernel x t a b E W Z _ _ e f).aestronglyMeasurable
  obtain ⟨hI,hBound⟩ := halfExponentialQuarticPair_integrable_integral_norm_le hP2
    (show 0 ≤ coefficient by dsimp only [coefficient];positivity) hFM hDom
  refine ⟨hI,hBound.trans_eq ?_⟩
  dsimp only [coefficient]
  ring

end
end AggarwalHuang
