import AggarwalHuang.DysonTinyMorseFarGaussianPoint
import AggarwalHuang.MorseEndpointLogKernel
import AggarwalHuang.FiniteMorseEndpointLogMajorant

/-! # Tiny descent Morse intervals and actual far-ascent endpoint logarithms -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_tiny_morse_far_endpointLog_integrable_integral_norm_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ A P r : ℝ}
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
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u₁ v₁*d^2= -(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u₁ v₁‖*r^2/2=(P^2)⁻¹)

    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) (z₀ : ℂ) (D : DysonAscentEndpointLogData P Z z₀) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let T := Icc (-r) r ×ˢ Ioi ((P^2)⁻¹)
    ∀ E : ℝ,E=a ∨ E=b → ∀ e f j : Bool,
      IntegrableOn (morseColoredEndpointLogKernel x t b E (dysonMorseRay G d) Z
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖morseColoredEndpointLogKernel x t b E (dysonMorseRay G d) Z
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          (10^25:ℝ)*(Real.log P)^4 := by
  intro a b T E hE e f j
  let C := dysonNearFarLogConstant P
  let B := 320*C^2
  let F := morseColoredEndpointLogKernel x t b E (dysonMorseRay G d) Z
    (stieltjesSpectralPoint u₂ v₂) z₀ e f j
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hC := dysonNearFarLogConstant_bounds (show 2 ≤ P by linarith only [hP])
  have hC0 : 0 ≤ C := by dsimp only [C];linarith only [hC.1]
  obtain ⟨-,-,hSmall,-,-⟩ := dyson_tiny_morse_descent_point_data x ht hv₁ hMass₁ k₁ hBand₁ hP
    G hG hSrc hTarget hd hDirection hr hScale (show |(0:ℝ)| ≤ r by simpa only [abs_zero] using hr.le)
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hCont := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G hG hSrc hTarget hdU hSmall
    id continuous_id (fun p (hp : p ∈ Icc (-r) r) => abs_le.mpr hp)
  have hFM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) :=
    aestronglyMeasurable_morseColoredEndpointLogKernel x t b E r ((P^2)⁻¹) _ hCont Z _ z₀ e f j
  have hMT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Ioi
  have hSub : T ⊆ Icc (-r) r ×ˢ Ioi ((P^2)⁻¹/10000) := by
    intro p hp
    change p ∈ Icc (-r) r ×ˢ Ioi ((P^2)⁻¹) at hp
    exact ⟨hp.1,(div_lt_self hε (by norm_num : (1:ℝ) < 10000)).trans hp.2⟩
  have hNeQ : ∀ᵐ q : ℝ ∂volume,q ≠ D.phaseOffset := by
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton D.phaseOffset).ae_notMem (volume : Measure ℝ)
  have hNe : ∀ᵐ p : ℝ×ℝ ∂((volume : Measure ℝ).prod volume),p.2 ≠ D.phaseOffset :=
    Measure.quasiMeasurePreserving_snd.ae hNeQ
  have hBound : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,
      ‖F p‖ ≤ (B/r)*halfExponentialQuarticPoleWeight p.2*
        (C+11*p.2+|Real.log (|p.2-D.phaseOffset|)|) := by
    filter_upwards [ae_restrict_mem hMT,ae_restrict_of_ae hNe] with p hp hNe
    have hq : 0 < p.2 := hε.trans hp.2
    let q : Ioi (0:ℝ) := ⟨p.2,hq⟩
    have hHeight : Real.sqrt t/8*Real.exp (-4*p.2) ≤ (Z q).im := by
      have hPhase' (s : Ioi (0:ℝ)) : finiteDysonPhase t b x (Z s)=
          finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(s.val:ℂ)*((1:ℝ):ℂ) := by
        simpa only [Complex.ofReal_one,mul_one] using hPhase s
      have h := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂
        (hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1)
        Z hUpper hPhase' hEndpoint q
      exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
        (Real.exp_nonneg _)).trans h
    have hBare := dyson_tiny_morse_far_reflected_gaussian_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget hd hDirection hr hScale
      (abs_le.mpr hp.1) hp.2.le (hUpper q) (hPhase q) hHeight e f
    let K (E₀ : ℝ) := dysonConjugateIf e (deriv (dysonMorseRay G d) p.1)*
      dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (Z q))⁻¹)*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₀ (dysonConjugateIf e (dysonMorseRay G d p.1))/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₀ (dysonConjugateIf f (Z q)))/
      (dysonConjugateIf e (dysonMorseRay G d p.1)-dysonConjugateIf f (Z q))^2
    have hK : r*‖K E‖ ≤ 160*C^2*halfExponentialQuarticPoleWeight p.2 := by
      rcases hE with rfl|rfl
      · exact hBare.1
      · exact hBare.2
    have hLog := D.bound q hNe f j
    have hWeight := halfExponentialQuarticPoleWeight_nonneg hq.le
    have hProd := mul_le_mul hK hLog (norm_nonneg _)
      (by positivity : 0 ≤ 160*C^2*halfExponentialQuarticPoleWeight p.2)
    have hScaled : r*‖F p‖ ≤ B*halfExponentialQuarticPoleWeight p.2*
        (C+11*p.2+|Real.log (|p.2-D.phaseOffset|)|) := by
      have hEq : F p=K E*Complex.log (dysonConjugateIf f (Z q)-dysonConjugateIf j z₀) := by
        dsimp only [F,morseColoredEndpointLogKernel,K]
        rw [positiveCurveExtension_of_pos Z _ hq]
      rw [hEq,norm_mul]
      dsimp only [B]
      nlinarith only [hProd]
    have hDiv := (le_div_iff₀ hr).mpr (show ‖F p‖*r ≤ B*halfExponentialQuarticPoleWeight p.2*
        (C+11*p.2+|Real.log (|p.2-D.phaseOffset|)|) by simpa only [mul_comm] using hScaled)
    exact hDiv.trans_eq (by ring)
  obtain ⟨hI,hB⟩ := finiteMorse_endpointLog_subset_integrable_integral_norm_le hP D.lower D.upper D.le_one
    hC0 hC.2 (show 0 ≤ B by dsimp only [B];positivity) hr hMT hSub F hFM hBound
  refine ⟨hI,hB.trans ?_⟩
  have hSq := pow_le_pow_left₀ hC0 hC.2 2
  have hMul := mul_le_mul_of_nonneg_right hSq (sq_nonneg (Real.log P))
  dsimp only [B,C] at hB ⊢
  nlinarith only [hMul,sq_nonneg (Real.log P)]

end
end AggarwalHuang
