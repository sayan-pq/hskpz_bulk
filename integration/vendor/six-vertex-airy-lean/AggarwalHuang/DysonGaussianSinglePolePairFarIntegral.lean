import AggarwalHuang.DysonGaussianSinglePoleKernel
import AggarwalHuang.HalfQuarticLinearPairMajorant

/-! # Genuine source bounds for the far Gaussian single-pole pair -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_colored_gaussian_singlePole_pair_far_phase_integrable_of_source {m : ℕ}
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
      IntegrableOn (dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          (10^12:ℝ)*(Real.log P)^2*
            (72000000*dysonMixedSourceRadius x ht a b A*(Real.log P)^2+3000000000*Real.log P) := by
  intro a b T E hE e f
  let F := dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) e f
  let B := dysonMixedSourceRadius x ht a b A
  let coefficient := (10^12:ℝ)*(Real.log P)^2
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hB : 0 ≤ B := by
    exact (by norm_num : (0:ℝ) ≤ 1).trans (dysonMixedSourceRadius_bounds x ht (a:=a) (b:=b) hA).1
  have hBaseA : dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a) ≤ B :=
    le_max_left _ _
  have hBaseB : dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b) ≤ B :=
    le_max_right _ _
  have hDom (p : ℝ×ℝ) (hp : p ∈ T) : ‖F p‖ ≤
      coefficient*(2*B+p.1+p.2)*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2 := by
    change (P^2)⁻¹ < p.1 ∧ (P^2)⁻¹ < p.2 at hp
    let q : Ioi (0:ℝ) := ⟨p.1,hε.trans hp.1⟩
    let r : Ioi (0:ℝ) := ⟨p.2,hε.trans hp.2⟩
    have hCut : (P^2)⁻¹ ≤ q.val+r.val := by
      change (P^2)⁻¹ ≤ p.1+p.2
      linarith only [hp.1,hp.2,hε]
    have hPair := dyson_mixed_steep_reflected_gaussian_pole_pair_point_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP2 hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper hWPhase hZPhase
        hWEndpoint hZEndpoint q r hCut e f
    have hDouble : ‖dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f p‖ ≤
        coefficient*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2 := by
      dsimp only [dysonColoredGaussianPairPhaseKernel]
      rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop]
      rcases hE with hE|hE
      · subst E
        simpa only [a,b,coefficient,q,r,show (10^12:ℝ)=1000000000000 by norm_num] using hPair.1
      · subst E
        simpa only [a,b,coefficient,q,r,show (10^12:ℝ)=1000000000000 by norm_num] using hPair.2
    have hWPhase' : finiteDysonPhase t a x (W q)=dysonCriticalPhase x ht a+(((-1:ℝ)*q.val:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hWPhase q
    have hZPhase' : finiteDysonPhase t b x (Z r)=dysonCriticalPhase x ht b+(((1:ℝ)*r.val:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      simpa only [one_mul] using hZPhase r
    have hWNorm := (norm_steep_point_le_source_radius x ht hA hX q.prop.le
      (show |(-1:ℝ)|=1 by norm_num) hWPhase').trans (add_le_add_right hBaseA q.val)
    have hZNorm := (norm_steep_point_le_source_radius x ht hA hX r.prop.le
      (show |(1:ℝ)|=1 by norm_num) hZPhase').trans (add_le_add_right hBaseB r.val)
    have hDistance : ‖dysonConjugateIf e (W q)-dysonConjugateIf f (Z r)‖ ≤ 2*B+p.1+p.2 := by
      have h := norm_sub_le (dysonConjugateIf e (W q)) (dysonConjugateIf f (Z r))
      simp only [norm_dysonConjugateIf] at h
      change ‖W q‖ ≤ B+p.1 at hWNorm
      change ‖Z r‖ ≤ B+p.2 at hZNorm
      linarith only [h,hWNorm,hZNorm]
    have hScale0 : 0 ≤ coefficient*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2 := by
      exact mul_nonneg (mul_nonneg (by dsimp only [coefficient];positivity)
        (halfExponentialQuarticPoleWeight_nonneg q.prop.le)) (halfExponentialQuarticPoleWeight_nonneg r.prop.le)
    dsimp only [F]
    rw [norm_dysonColoredGaussianSinglePolePairPhaseKernel]
    rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop]
    exact (mul_le_mul_of_nonneg_right hDouble (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hDistance hScale0).trans_eq (by ring))
  have hFM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) :=
    (measurable_dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z _ _ e f).aestronglyMeasurable
  obtain ⟨hI,hBound⟩ := halfQuartic_linear_pair_integrable_integral_norm_le hP2
    (show 0 ≤ coefficient by dsimp only [coefficient];positivity) (show 0 ≤ 2*B by positivity) hFM hDom
  refine ⟨hI,hBound.trans_eq ?_⟩
  dsimp only [coefficient,B]
  ring

end
end AggarwalHuang
