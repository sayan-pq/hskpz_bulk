import AggarwalHuang.DysonMorseTwoAdjacentLocalIntegral

/-! # Adjacent local points at one observation and far points at the other -/
namespace AggarwalHuang
open Set Complex Metric Filter MeasureTheory
open scoped Topology
noncomputable section

section Actual
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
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
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hTarget : Metric.closedBall 0 (v₁/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖=1) (hr : 0 < r) (hκ : 0 < κ)
    (hD : dysonSaddleHessian x u₁ v₁*d^2=((-κ:ℝ):ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall : 10*r ≤ v₁/6400)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hWE : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
include ht hv₁ hv₂ hMass₁ hMass₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
 hG hSrc hTarget hd hr hκ hD hScale hSmall hWU hZU hWP hZP hWE hZE

set_option maxHeartbeats 1600000 in
theorem norm_dysonMorseSameObservationAdjacentGaussianCycle_le
    {p : (ℝ×ℝ)×(ℝ×ℝ)} (hp₁ : |p.1.1| ≤ 10*r) (hp₂ : |p.1.2| ≤ 10*r)
    (hq : 100*(P^2)⁻¹ ≤ p.2.1) (hu : 100*(P^2)⁻¹ ≤ p.2.2) :
    ‖dysonMorseTwoAdjacentLocalGaussianCycle x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂)
      κ G G d d W Z (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) p‖ ≤
      (48*(8*dysonNearFarLogConstant P)^4/r)*
        curvedPoleBoxKernel (dysonMorseRay G d) (dysonMorseRay G (I*d)) p.1*
        (exponentialQuarticPoleWeight p.2.1*exponentialQuarticPoleWeight p.2.2) := by
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hQ0 : 0 < 100*(P^2)⁻¹ := by positivity
  have hq0 : 0 < p.2.1 := hQ0.trans_le hq
  have hu0 : 0 < p.2.2 := hQ0.trans_le hu
  have hdL : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIeL : (6/7:ℝ) ≤ ‖I*d‖ := by simpa only [norm_mul,norm_I,one_mul] using hdL
  have hIeU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hAsc : dysonSaddleHessian x u₁ v₁*(I*d)^2=((1*κ:ℝ):ℂ) := by
    rw [mul_pow,I_sq]
    push_cast at hD ⊢
    linear_combination -hD
  have hDesc : dysonSaddleHessian x u₁ v₁*d^2=((-1*κ:ℝ):ℂ) := by simpa only [neg_one_mul] using hD
  have hZero₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hLF₁₂ := dysonMorse_near_far_scaled_real_pair_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d hdL hdU hr hκ (Or.inr rfl)
    hDesc hScale hSmall Z hZU
    (by intro q;simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZP q) hZE hp₁ hu
  have hLF₂₁ := dysonMorse_near_far_scaled_real_pair_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget (I*d) hIeL hIeU hr hκ (Or.inl rfl)
    hAsc hScale hSmall W hWU
    (by intro q;simpa only [one_mul] using hWP q) hWE hp₂ hq
  have hFF := dyson_global_far_far_scaled_pair_uniform_log_bound x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂ hBand₂ hBand₂
    hP2 hN hT hInv hA hAP hX hb hb hZero₂ W Z hWU hZU hWP hZP ⟨p.2.1,hq0⟩ ⟨p.2.2,hu0⟩ hq hu
  have hWPoint : positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂) p.2.1=W ⟨p.2.1,hq0⟩ :=
    positiveCurveExtension_of_pos W _ hq0
  have hZPoint : positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2.2=Z ⟨p.2.2,hu0⟩ :=
    positiveCurveExtension_of_pos Z _ hu0
  let C := dysonNearFarLogConstant P
  have hC : 1 ≤ C := by have h := (dysonNearFarLogConstant_bounds hP2).1;dsimp only [C];linarith only [h]
  have hCu : (4*C*(1+p.2.2))^2 ≤ (8*C*(1+p.2.1)*(1+p.2.2))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1+p.2.1) by linarith only [hq0])
      (by positivity : 0 ≤ 4*C*(1+p.2.2))
    nlinarith only [h]
  have hCq : (4*C*(1+p.2.1))^2 ≤ (8*C*(1+p.2.1)*(1+p.2.2))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1+p.2.2) by linarith only [hu0])
      (by positivity : 0 ≤ 4*C*(1+p.2.1))
    nlinarith only [h]
  obtain ⟨V,hV,hVB⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G hG hSrc hTarget hdU hSmall hp₁
  obtain ⟨U,hU,hUB⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G hG hSrc hTarget hIeU hSmall hp₂
  let E : ℂ := Complex.exp (((-κ*(p.1.1^2+p.1.2^2)/2-p.2.1-p.2.2:ℝ):ℂ))
  have hE : ‖E‖ ≤ Real.exp (-(p.2.1+p.2.2)) := by
    dsimp only [E]
    rw [Complex.norm_exp,Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg hκ.le (show 0 ≤ p.1.1^2+p.1.2^2 by positivity)
    nlinarith only [h]
  have hPoint := norm_weighted_fourPole_two_adjacent_local_le E
    (deriv (dysonMorseRay G d) p.1.1)
    (-(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)
      (positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂) p.2.1))⁻¹)
    (deriv (dysonMorseRay G (I*d)) p.1.2)
    ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)
      (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2.2))⁻¹)
    (dysonMorseRay G d p.1.1) (positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂) p.2.1)
    (dysonMorseRay G (I*d) p.1.2) (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2.2)
    hr hq0 hu0 hC (hV.deriv ▸ hVB) (hU.deriv ▸ hUB)
    (hLF₁₂.trans hCu)
    (by simpa only [norm_neg,norm_sub_rev,mul_comm,mul_left_comm,mul_assoc] using hLF₂₁.trans hCq)
    (by simpa only [norm_neg,hWPoint,hZPoint] using hFF) hE
  simpa only [dysonMorseTwoAdjacentLocalGaussianCycle,dysonMorseTwoAdjacentLocalNumerator,
    dysonMorseTwoAdjacentLocalDenominator,E,C,curvedPoleBoxKernel,mul_div_assoc,mul_assoc] using hPoint

set_option maxHeartbeats 1600000 in
theorem dysonMorse_same_observation_adjacent_cycle_integrable_integral_le_log_eight :
    let K := dysonMorseTwoAdjacentLocalGaussianCycle x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂)
      κ G G d d W Z (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂)
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
    Integrable K ((μ.prod μ).prod (ν.prod ν)) ∧
      (∫ p,‖K p‖ ∂(μ.prod μ).prod (ν.prod ν)) ≤
        1000000000000000000000000000000000000*(Real.log P)^8 := by
  intro K μ ν
  let U := curvedPoleBoxKernel (dysonMorseRay G d) (dysonMorseRay G (I*d))
  let V := fun p : ℝ×ℝ => exponentialQuarticPoleWeight p.1*exponentialQuarticPoleWeight p.2
  let C := dysonNearFarLogConstant P
  let D := 48*(8*C)^4/r
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hQ0 : 0 < 100*(P^2)⁻¹ := by positivity
  have hCut : (P^2)⁻¹ ≤ 100*(P^2)⁻¹ := by
    have hε : 0 ≤ (P^2)⁻¹ := by positivity
    linarith only [hε]
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hKMeas : AEStronglyMeasurable K ((μ.prod μ).prod (ν.prod ν)) :=
    aestronglyMeasurable_dysonMorseTwoAdjacentLocalGaussianCycle x ht hv₁ hv₁ hMass₁ hMass₁ G G
      hG hG hSrc hSrc hTarget hTarget hdU hdU hSmall hSmall hQ0.le W Z
      (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) κ _ _
  have hDom : ∀ᵐ p ∂(μ.prod μ).prod (ν.prod ν),‖K p‖ ≤ D*U p.1*V p.2 := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_Icc.prod measurableSet_Icc).prod
      (measurableSet_Ioi.prod measurableSet_Ioi))] with p hp
    exact norm_dysonMorseSameObservationAdjacentGaussianCycle_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget hd hr hκ hD hScale hSmall W Z hWU hZU hWP hZP hWE hZE
      (abs_le.mpr hp.1.1) (abs_le.mpr hp.1.2) hp.2.1.le hp.2.2.le
  have hNear : ‖d-d‖ ≤ (1/7:ℝ) := by simp
  have hCenters : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₁ v₁‖ ≤ 10*r := by
    rw [sub_self,norm_zero]
    positivity
  have hLocal := (dysonMorse_local_unsquared_poles_integrable_integral_le x ht hv₁ hv₁ hMass₁ hMass₁ G G
    hG hG hSrc hSrc hTarget hTarget hd hNear hdU (by positivity : 0 < 10*r) hSmall hSmall hCenters).1
  obtain ⟨hV,hVN,hVB⟩ := integrable_and_integral_exponentialQuarticPoleWeight_two_larger_cutoff hP2 hCut
  obtain ⟨hI,hB⟩ := integrable_and_integral_norm_le_prod_majorant (μ.prod μ) (ν.prod ν)
    hLocal.1 hV hKMeas hDom
  have hC0 : 0 ≤ C := by
    have h := (dysonNearFarLogConstant_bounds hP2).1
    dsimp only [C]
    linarith only [h]
  have hD0 : 0 ≤ D := by dsimp only [D];positivity
  have hCompare := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLocal.2 hD0) hVN
  have hCancel : D*(750*(10*r))=360000*(8*C)^4 := by
    dsimp only [D]
    field_simp [hr.ne']
    ring
  rw [hCancel] at hCompare
  have hRate := mul_le_mul_of_nonneg_left hVB (by positivity : 0 ≤ 360000*(8*C)^4)
  exact ⟨hI,((hB.trans hCompare).trans hRate).trans (nearFar_two_adjacent_local_integral_log_eight_budget hP2)⟩

end Actual
end
end AggarwalHuang
