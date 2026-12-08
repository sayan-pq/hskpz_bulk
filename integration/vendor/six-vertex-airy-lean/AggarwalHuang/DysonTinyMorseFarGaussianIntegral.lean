import AggarwalHuang.DysonTinyMorseFarGaussianPoint
import AggarwalHuang.DysonBareGaussianPairKernel
import AggarwalHuang.FiniteMorseEndpointLogMajorant
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Bare original Gaussian pairs on a tiny Morse and far-ascent strip -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_tiny_morse_far_gaussian_pair_integrable_integral_norm_le {m : ℕ} (x : Fin (m+1) → ℝ)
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
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let T := Icc (-r) r ×ˢ Ioi ((P^2)⁻¹)
    ∀ E : ℝ,E=a ∨ E=b → ∀ e f : Bool,
      IntegrableOn (morseColoredGaussianPairKernel x t b E (dysonMorseRay G d) Z
        (stieltjesSpectralPoint u₂ v₂) e f) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖morseColoredGaussianPairKernel x t b E (dysonMorseRay G d) Z
        (stieltjesSpectralPoint u₂ v₂) e f p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          (10^25:ℝ)*(Real.log P)^4 := by
  intro a b T E hE e f
  let C := dysonNearFarLogConstant P
  let B := 160*C^2
  let c := (P^2)⁻¹
  let F := morseColoredGaussianPairKernel x t b E (dysonMorseRay G d) Z (stieltjesSpectralPoint u₂ v₂) e f
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hc : 0 < c := hε
  have hC := dysonNearFarLogConstant_bounds (show 2 ≤ P by linarith only [hP])
  have hC0 : 0 ≤ C := by dsimp only [C];linarith only [hC.1]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  obtain ⟨-,-,hSmall,-,-⟩ := dyson_tiny_morse_descent_point_data x ht hv₁ hMass₁ k₁ hBand₁ hP
    G hG hSrc hTarget hd hDirection hr hScale (show |(0:ℝ)| ≤ r by simpa only [abs_zero] using hr.le)
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hCont := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G hG hSrc hTarget hdU hSmall
    id continuous_id (fun p (hp : p ∈ Icc (-r) r) => abs_le.mpr hp)
  have hFM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) :=
    aestronglyMeasurable_morseColoredGaussianPairKernel x t b E r ((P^2)⁻¹) _ hCont Z _ e f
  have hMT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Ioi
  have hSub : T ⊆ Icc (-r) r ×ˢ Ioi ((P^2)⁻¹/10000) := by
    intro p hp
    exact ⟨hp.1,(div_lt_self hε (by norm_num : (1:ℝ) < 10000)).trans hp.2⟩
  have hBound : ∀ p ∈ T,‖F p‖ ≤ (B/r)*halfExponentialQuarticPoleWeight p.2*
      (1+11*p.2+|Real.log (|p.2-c|)|) := by
    intro p hp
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
    have hK : r*‖F p‖ ≤ B*halfExponentialQuarticPoleWeight p.2 := by
      dsimp only [F,morseColoredGaussianPairKernel]
      rw [positiveCurveExtension_of_pos Z _ hq]
      rcases hE with rfl|rfl
      · exact hBare.1
      · exact hBare.2
    have hWeight := halfExponentialQuarticPoleWeight_nonneg hq.le
    have hUnit : 1 ≤ 1+11*p.2+|Real.log (|p.2-c|)| := by linarith only [hq,abs_nonneg (Real.log (|p.2-c|))]
    have hScaled : r*‖F p‖ ≤ B*halfExponentialQuarticPoleWeight p.2*
        (1+11*p.2+|Real.log (|p.2-c|)|) :=
      hK.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hUnit (by dsimp only [B];positivity))
    have hDiv := (le_div_iff₀ hr).mpr (show ‖F p‖*r ≤ B*halfExponentialQuarticPoleWeight p.2*
        (1+11*p.2+|Real.log (|p.2-c|)|) by simpa only [mul_comm] using hScaled)
    exact hDiv.trans_eq (by ring)
  have hcOne : c ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hP,sq_nonneg (P-1)])
  obtain ⟨hI,hB⟩ := finiteMorse_endpointLog_subset_integrable_integral_norm_le_of_pointwise
    (P:=P) (c:=c) (C:=1) (A:=B) hP (by dsimp only [c];linarith only [hε])
    (by dsimp only [c];linarith only [hε]) hcOne (by norm_num) (by linarith only [hLog])
    (show 0 ≤ B by dsimp only [B];positivity) hr hMT hSub F hFM hBound
  refine ⟨hI,hB.trans ?_⟩
  have hSq := pow_le_pow_left₀ hC0 hC.2 2
  have hMul := mul_le_mul_of_nonneg_right hSq (sq_nonneg (Real.log P))
  dsimp only [B,C] at hB ⊢
  nlinarith only [hMul,sq_nonneg (Real.log P)]

end
end AggarwalHuang
