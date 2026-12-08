import AggarwalHuang.DysonGaInnerEndpointLogIntegral

/-! # Both actual observation colors with an own-descent cutoff logarithm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem dyson_colored_gaussian_pair_inner_log_integrable_of_linear_bound {m : ℕ}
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

    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂)
    (z₀ : ℂ)
    (hInnerLog : ∀ q : Ioi (0:ℝ),∀ e j : Bool,
      ‖Complex.log (dysonConjugateIf e (W q)-dysonConjugateIf j z₀)‖ ≤
        30000*Real.log P+30*q.val) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let s := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    ∀ e f j : Bool,
      IntegrableOn (dysonGaussianPairInnerEndpointLogKernel x t a b E W Z s s₂ z₀ e f j)
        T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonGaussianPairInnerEndpointLogKernel x t a b E W Z s s₂ z₀ e f j p‖
        ∂((volume : Measure ℝ).prod volume)) ≤ (2*10^30:ℝ)*(Real.log P)^5 := by
  intro a b s s₂ T e f j
  let ε := (P^2)⁻¹
  let K := dysonColoredGaussianPairPhaseKernel x t a b E W Z s s₂ e f
  let F := dysonGaussianPairInnerEndpointLogKernel x t a b E W Z s s₂ z₀ e f j
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hε1 : ε ≤ 1 := inverse_square_phase_cutoff_mem (show 1 ≤ P by linarith only [hP]) |>.2
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr
    (by linarith only [hP,Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hFMeas : Measurable F := measurable_dysonGaussianPairInnerEndpointLogKernel x t a b E W Z s s₂ z₀ e f j
  have hLogPoint (p : ℝ×ℝ) (hp : 0 < p.1) :
      ‖Complex.log (dysonConjugateIf e (positiveCurveExtension W s p.1)-dysonConjugateIf j z₀)‖ ≤
        30000*Real.log P+30*p.1 := by
    rw [positiveCurveExtension_of_pos W s hp]
    exact hInnerLog ⟨p.1,hp⟩ e j
  have hTinySource := dyson_source_tiny_phase_far_gaussian_pair_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hZEndpoint E hE e f
  have hTinyK : IntegrableOn K (Ioo 0 ε ×ˢ Ioi ε) (volume.prod volume) := hTinySource.1
  have hTinyKB : (∫ p in Ioo 0 ε ×ˢ Ioi ε,‖K p‖ ∂volume.prod volume) ≤ (10^25:ℝ)*(Real.log P)^4 :=
    hTinySource.2
  have hTinyDom : ∀ᵐ p ∂(volume.prod volume).restrict (Ioo 0 ε ×ˢ Ioi ε),
      ‖F p‖ ≤ (30030*Real.log P)*‖K p‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
    have hLP := hLogPoint p hp.1.1
    have hBound : 30000*Real.log P+30*p.1 ≤ 30030*Real.log P := by
      nlinarith only [hp.1.2,hε1,hLog]
    dsimp only [F,dysonGaussianPairInnerEndpointLogKernel]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hLP.trans hBound) (norm_nonneg (K p))).trans_eq (mul_comm _ _)
  have hTinyI : IntegrableOn F (Ioo 0 ε ×ˢ Ioi ε) (volume.prod volume) :=
    (hTinyK.norm.const_mul (30030*Real.log P)).mono' hFMeas.aestronglyMeasurable hTinyDom
  have hTinyB : (∫ p in Ioo 0 ε ×ˢ Ioi ε,‖F p‖ ∂volume.prod volume) ≤ (10^30:ℝ)*(Real.log P)^5 := by
    have hB := integral_mono_ae hTinyI.norm (hTinyK.norm.const_mul (30030*Real.log P)) hTinyDom
    rw [integral_const_mul] at hB
    have hB' := hB.trans (mul_le_mul_of_nonneg_left hTinyKB (by positivity : 0 ≤ 30030*Real.log P))
    nlinarith only [hB',pow_nonneg hLog0 5]
  have hFarDom (p : ℝ×ℝ) (hp : p ∈ Ioi ε ×ˢ Ioi ε) :
      ‖F p‖ ≤ ((10^12:ℝ)*(Real.log P)^2)*halfExponentialQuarticPoleWeight p.1*
        halfExponentialQuarticPoleWeight p.2*(30000*Real.log P+30*p.1) := by
    change ε < p.1 ∧ ε < p.2 at hp
    let q : Ioi (0:ℝ) := ⟨p.1,hε.trans hp.1⟩
    let r : Ioi (0:ℝ) := ⟨p.2,hε.trans hp.2⟩
    have hCut : (P^2)⁻¹ ≤ q.val+r.val := by
      change ε ≤ p.1+p.2
      linarith only [hp.1,hp.2,hε]
    have hPair := dyson_mixed_steep_reflected_gaussian_pole_pair_point_bound x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP2 hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper
      hWPhase hZPhase hWEndpoint hZEndpoint q r hCut e f
    have hK : ‖K p‖ ≤ ((10^12:ℝ)*(Real.log P)^2)*halfExponentialQuarticPoleWeight p.1*
        halfExponentialQuarticPoleWeight p.2 := by
      dsimp only [K,dysonColoredGaussianPairPhaseKernel]
      rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop]
      rcases hE with rfl|rfl
      · simpa only [a,b,s,s₂,q,r,show (10^12:ℝ)=1000000000000 by norm_num] using hPair.1
      · simpa only [a,b,s,s₂,q,r,show (10^12:ℝ)=1000000000000 by norm_num] using hPair.2
    have hLP := hLogPoint p q.prop
    dsimp only [F,dysonGaussianPairInnerEndpointLogKernel]
    rw [norm_mul]
    exact mul_le_mul hK hLP (norm_nonneg _) ((norm_nonneg (K p)).trans hK)
  have hFarFM : AEStronglyMeasurable F ((volume.prod volume).restrict (Ioi ε ×ˢ Ioi ε)) := hFMeas.aestronglyMeasurable
  obtain ⟨hFarI,hFarB⟩ := halfQuartic_inner_linear_pair_integrable_integral_norm_le hP2
    (show 0 ≤ (10^12:ℝ)*(Real.log P)^2 by positivity) (show 0 ≤ 30000*Real.log P by positivity)
    (by norm_num : (0:ℝ) ≤ 30) hFarFM hFarDom
  have hPow : (Real.log P)^3 ≤ (Real.log P)^5 := by
    have hh := le_mul_of_one_le_right (pow_nonneg hLog0 3) (one_le_pow₀ hLog : 1 ≤ (Real.log P)^2)
    convert hh using 1
    ring
  have hFarB' : (∫ p in Ioi ε ×ˢ Ioi ε,‖F p‖ ∂volume.prod volume) ≤ (2*10^24:ℝ)*(Real.log P)^5 := by
    nlinarith only [hFarB,hPow,pow_nonneg hLog0 5]
  obtain ⟨hI,hB⟩ := integrableOn_positive_far_strip_integral_norm_le_of_split hε.le F
    hTinyI hFarI hTinyB hFarB'
  exact ⟨hI,hB.trans (by nlinarith only [pow_nonneg hLog0 5])⟩


theorem dyson_mixed_colored_gaussian_pair_inner_own_endpoint_log_integrable_bound {m : ℕ}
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

    (z₀ : ℂ) (hz₀ : 0 < z₀.im)
    (hEndpointPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    ∀ E : ℝ,E=a ∨ E=b → ∀ e f j : Bool,
      IntegrableOn (dysonGaussianPairInnerEndpointLogKernel x t a b E W Z s₁ s₂ z₀ e f j)
        T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonGaussianPairInnerEndpointLogKernel x t a b E W Z s₁ s₂ z₀ e f j p‖
        ∂((volume : Measure ℝ).prod volume)) ≤ (2*10^30:ℝ)*(Real.log P)^5 := by
  intro a b s₁ s₂ T E hE e f j
  have hZeroShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  have hInner := dyson_descent_neighbor_endpoint_complex_log_bound x ht hv₁ hv₁ hMass₁ hMass₁
    rfl rfl k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hZeroShift
    hz₀ hEndpointPhase W hWUpper hWPhase hWEndpoint
  exact dyson_colored_gaussian_pair_inner_log_integrable_of_linear_bound x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper
    hWPhase hZPhase hWEndpoint hZEndpoint E hE z₀ hInner e f j

end
end AggarwalHuang
