import AggarwalHuang.DysonMorseNearFarLogBound
import AggarwalHuang.DysonMorseRawKernelBound
import AggarwalHuang.DysonMorseRayRegularityBounds
import AggarwalHuang.HalfExponentialQuarticPoleMoment
import AggarwalHuang.DysonBandGlobalSteepHeight
import AggarwalHuang.DysonSteepPhaseCycle
import AggarwalHuang.DysonBandSaddleSensitivity

/-! # Uniform far-descent Gaussian pole masses at a fixed local ascent point -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem farGaussianPole_le_halfQuartic_of_pair_log
    {P r q V D L B β : ℝ} (hP : 2 ≤ P) (hr : 0 < r) (hq : 0 < q)
    (hV : 1/2 ≤ V) (hB : 0 ≤ B)
    (hβ : β ≤ 100*(P^2)⁻¹)
    (hPair : r*V*B/D^2 ≤ 16*(1+q⁻¹)*(1+L^2))
    (hLog : |L| ≤ 2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(β+q)) :
    Real.exp (-q/2)*B/D^2 ≤ (32*(dysonNearFarLogConstant P)^2/r)*halfExponentialQuarticPoleWeight q := by
  have hSq := nearFar_log_square_le_factorized hP hq.le hβ hLog
  have hNonneg : 0 ≤ B/D^2 := by positivity
  have hLower := mul_le_mul_of_nonneg_right hV (mul_nonneg hr.le hNonneg)
  have hPair' : r*V*(B/D^2) ≤ 16*(1+q⁻¹)*(1+L^2) := by convert hPair using 1; ring
  have hUpper := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 16*(1+q⁻¹))
  have hBase : r*(B/D^2) ≤ 32*(1+q⁻¹)*(dysonNearFarLogConstant P)^2*(1+q)^2 := by
    nlinarith only [hLower,hPair',hUpper]
  have hPower : (1+q)^2 ≤ (1+q)^4 := by
    nlinarith only [mul_nonneg (sq_nonneg (1+q)) (mul_nonneg hq.le (by linarith only [hq] : 0 ≤ 2+q))]
  have hBase' := hBase.trans (mul_le_mul_of_nonneg_left hPower (by positivity : 0 ≤ 32*(1+q⁻¹)*(dysonNearFarLogConstant P)^2))
  have hWeighted := mul_le_mul_of_nonneg_left hBase' (Real.exp_nonneg (-q/2))
  calc
    _ ≤ (32*(dysonNearFarLogConstant P)^2*halfExponentialQuarticPoleWeight q)/r := by
      apply (le_div_iff₀ hr).mpr
      dsimp only [halfExponentialQuarticPoleWeight]
      convert hWeighted using 1 <;> ring
    _ = _ := by ring

theorem dysonMorse_near_far_gaussian_inverse_gradient_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r p q₁ q₂ σ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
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
    (d z : ℂ) (hdl : (6/7:ℝ) ≤ ‖d‖) (hdu : ‖d‖ ≤ (8/7:ℝ)) (hr : 0 < r) (hp : |p| ≤ 10*r)
    (hSmall : 10*r ≤ v₁/6400)
    (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹)
    (hq₁ : 0 ≤ q₁) (hq₁Upper : q₁ ≤ 100*(P^2)⁻¹) (hFar : 100*(P^2)⁻¹ ≤ q₂)
    (hσ : |σ|=1)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((σ*q₁:ℝ):ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-((σ*q₂:ℝ):ℂ))
    (hwHeight : Real.sqrt t/8*Real.exp (-4*q₁) ≤ (G.symm ((p:ℂ)*d)).im)
    (hzHeight : Real.sqrt t/8*Real.exp (-4*q₂) ≤ z.im) :
    Real.exp (-q₂/2)*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-z‖^2 ≤
      (3200000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q₂ := by
  have hP2 : 2 ≤ P := (by norm_num : (2:ℝ) ≤ 100000).trans hP
  have hP1 : 1 ≤ P := (by norm_num : (1:ℝ) ≤ 100000).trans hP
  have hε : 0 < (P^2)⁻¹ := by have hP0 : 0 < P := zero_lt_one.trans_le hP1;positivity
  have hq₂ : 0 < q₂ := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hFar
  have hz : 0 < z.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*q₂)).trans_le hzHeight
  have hPair := dysonMorse_near_far_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hG hSrc hTarget hr hdl hdu
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hp) hScale hq₁ hFar hσ hz hW hZ
  have hDeriv := dysonMorseRay_real_deriv_eq_complex x ht hv₁ hMass₁ G hG hSrc hTarget hdu hSmall hp
  have hVelocity : (1/2:ℝ) ≤ ‖deriv (fun ζ : ℂ => G.symm (ζ*d)) (p:ℂ)‖ := by
    rw [←hDeriv,dysonMorseRay_deriv_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdu hSmall hp]
    let C := dysonSaddleMorseCoordinate x t u₁ v₁
    let z₀ := dysonMorseRay G d p
    have hNear := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv₁ hMass₁
      (dysonMorseRay_point_data x hv₁ G hG hSrc hTarget hdu hSmall hp).2.1
    have hCN : ‖deriv C z₀‖ ≤ 9/8 := by
      have h := norm_add_le (deriv C z₀-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at h
      change ‖deriv C z₀-1‖ ≤ (1/8:ℝ) at hNear
      linarith only [h,hNear]
    have hNZ : deriv C z₀ ≠ 0 := by
      intro he
      change ‖deriv C z₀-1‖ ≤ (1/8:ℝ) at hNear
      rw [he,zero_sub,norm_neg,norm_one] at hNear
      norm_num at hNear
    have hProduct : ‖(deriv C z₀)⁻¹‖*‖deriv C z₀‖=1 := by
      rw [←norm_mul,inv_mul_cancel₀ hNZ,norm_one]
    have hInv : (8/9:ℝ) ≤ ‖(deriv C z₀)⁻¹‖ := by
      nlinarith only [hProduct,mul_le_mul_of_nonneg_left hCN (norm_nonneg ((deriv C z₀)⁻¹))]
    rw [norm_mul]
    change (1/2:ℝ) ≤ ‖d‖*‖(deriv C z₀)⁻¹‖
    nlinarith only [mul_le_mul hdl hInv (by norm_num : (0:ℝ) ≤ 8/9) (norm_nonneg d)]
  have hCut : (P^2)⁻¹ ≤ q₁+q₂ := by linarith only [hε,hFar,hq₁]
  have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+((σ*q₁:ℝ):ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
  have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)-((σ*q₂:ℝ):ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
  have hLog := (dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hq₁ hq₂.le hCut hσ hW' hZ' hwHeight hzHeight).2.2
  have hBound := farGaussianPole_le_halfQuartic_of_pair_log hP2 hr hq₂ hVelocity
    (norm_nonneg _) hq₁Upper hPair hLog
  have hC := (dysonNearFarLogConstant_bounds hP2).2
  have hC0 : 0 ≤ dysonNearFarLogConstant P := by have h := (dysonNearFarLogConstant_bounds hP2).1;linarith only [h]
  have hL : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hSq := pow_le_pow_left₀ hC0 hC 2
  have hRate : 32*(dysonNearFarLogConstant P)^2/r ≤ 3200000000*(Real.log P)^2/r := by
    apply div_le_div_of_nonneg_right _ hr.le
    nlinarith only [hSq]
  exact hBound.trans (mul_le_mul_of_nonneg_right hRate (halfExponentialQuarticPoleWeight_nonneg hq₂.le))


theorem farGaussianPoleSection_integrable_integral_le_log_three
    {P r : ℝ} (hP : 2 ≤ P) (hr : 0 < r) (z : ℂ) (Z W : ℝ → ℂ)
    (hZ : Measurable Z) (hW : Measurable W)
    (hPoint : ∀ q ∈ Ioi (100*(P^2)⁻¹),
      Real.exp (-q/2)*‖W q‖/‖z-Z q‖^2 ≤
        (3200000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q) :
    let K := fun q : ℝ => Real.exp (-q/2)*‖W q‖/‖z-Z q‖^2
    IntegrableOn K (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),K q) ≤ 20000000000000*(Real.log P)^3/r := by
  intro K
  let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
  let C := 3200000000*(Real.log P)^2/r
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    nlinarith only [hP,sq_nonneg (P-2)]
  have hFull := (halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1).1
  have hCut : (P^2)⁻¹ ≤ 100*(P^2)⁻¹ := by linarith only [hε]
  have hGI : Integrable halfExponentialQuarticPoleWeight ν :=
    hFull.mono_set (fun _ hq => hCut.trans_lt hq)
  have hGB : (∫ q,halfExponentialQuarticPoleWeight q ∂ν) ≤ 6000*Real.log P := by
    have hNonneg : ∀ᵐ q ∂volume.restrict (Ioi ((P^2)⁻¹)),0 ≤ halfExponentialQuarticPoleWeight q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le
    exact (setIntegral_mono_set hFull hNonneg
      (Filter.Eventually.of_forall fun _ hq => hCut.trans_lt hq)).trans
        (halfExponentialQuarticPoleWeight_integral_le_log hP)
  have hKM : Measurable K := by dsimp only [K];fun_prop
  have hDom : ∀ᵐ q ∂ν,K q ≤ C*halfExponentialQuarticPoleWeight q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact hPoint q hq
  have hI : Integrable K ν := (hGI.const_mul C).mono' hKM.aestronglyMeasurable (by
    filter_upwards [hDom] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [K];positivity)]
    exact hq)
  refine ⟨hI,?_⟩
  have hCompare := integral_mono_ae hI (hGI.const_mul C) hDom
  rw [integral_const_mul] at hCompare
  have hC0 : 0 ≤ C := by dsimp only [C];positivity
  have hScaled := hCompare.trans (mul_le_mul_of_nonneg_left hGB hC0)
  have hL : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  change (∫ q,K q ∂ν) ≤ _
  calc
    _ ≤ C*(6000*Real.log P) := hScaled
    _ = 19200000000000*(Real.log P)^3/r := by dsimp only [C];ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hL 3]) hr.le


theorem dysonMorse_fixed_local_far_descent_gaussian_mass {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r p β : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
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
    (d : ℂ) (hdl : (6/7:ℝ) ≤ ‖d‖) (hdu : ‖d‖ ≤ (8/7:ℝ)) (hr : 0 < r) (hp : |p| ≤ 10*r)
    (hSmall : 10*r ≤ v₁/6400)
    (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹)
    (hβ : 0 ≤ β) (hβUpper : β ≤ 100*(P^2)⁻¹)
    (hLocalPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(β:ℂ))
    (hLocalHeight : Real.sqrt t/8*Real.exp (-4*β) ≤ (G.symm ((p:ℂ)*d)).im)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂)
    let K := fun q : ℝ => Real.exp (-q/2)*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-W₀ q‖^2
    IntegrableOn K (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),K q) ≤ 20000000000000*(Real.log P)^3/r := by
  intro W₀ K
  have hP2 : 2 ≤ P := (by norm_num : (2:ℝ)≤100000).trans hP
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hWM : Measurable W₀ := measurable_positiveComplexCurveExtension W _
  have hVM : Measurable (fun q : ℝ =>
      (deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹) :=
    ((measurable_deriv _).comp hWM).inv
  apply farGaussianPoleSection_integrable_integral_le_log_three hP2 hr _ W₀ _ hWM hVM
  intro q hq
  have hq0 : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans hq
  have hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W₀ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q:ℂ) := by
    rw [show W₀ q=W ⟨q,hq0⟩ from positiveCurveExtension_of_pos W _ hq0]
    exact hWP _
  have hBandHalf := hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hNegativePhase (z : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W z)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        (z.val:ℂ)*((-1:ℝ):ℂ) := by rw [hWP];push_cast;ring
  have hHeight := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂ hBandHalf
    (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) W hWU hNegativePhase hWEndpoint ⟨q,hq0⟩
  have hHeight' : Real.sqrt t/8*Real.exp (-4*q) ≤ (W₀ q).im := by
    rw [show W₀ q=W ⟨q,hq0⟩ from positiveCurveExtension_of_pos W _ hq0]
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
      (Real.exp_nonneg _)).trans hHeight
  exact dysonMorse_near_far_gaussian_inverse_gradient_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d (W₀ q) hdl hdu hr hp hSmall
    hScale hβ hβUpper hq.le (by norm_num : |(1:ℝ)|=1)
    (by simpa only [one_mul] using hLocalPhase) (by simpa only [one_mul] using hPhase)
    hLocalHeight hHeight'


theorem dysonMorse_local_ascent_far_descent_gaussian_mass {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r p κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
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
    (d : ℂ) (hdl : (6/7:ℝ) ≤ ‖d‖) (hdu : ‖d‖ ≤ (8/7:ℝ)) (hr : 0 < r) (hp : |p| ≤ 10*r)
    (hSmall : 10*r ≤ v₁/6400)
    (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u₁ v₁*d^2=(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂)
    let K := fun q : ℝ => Real.exp (-q/2)*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-W₀ q‖^2
    IntegrableOn K (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),K q) ≤ 20000000000000*(Real.log P)^3/r := by
  intro W₀ K
  let β := κ*p^2/2
  have hBandHalf := hBand₁
  have hβ : 0 ≤ β := by dsimp only [β];positivity
  have hβUpper : β ≤ 100*(P^2)⁻¹ := by
    have h := local_quadratic_phase_mem_Icc (by positivity : 0 ≤ κ/2) hr.le
      (show (κ/2)*r^2=(P^2)⁻¹ by nlinarith only [hScale]) hp
    dsimp only [β]
    nlinarith only [h.2]
  have hLocalPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(β:ℂ) := by
    have h := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdu hSmall hp
    rw [hDirection] at h
    change finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=_ at h
    dsimp only [β]
    push_cast at h ⊢
    linear_combination h
  have hLocalHeight : Real.sqrt t/8*Real.exp (-4*β) ≤ (G.symm ((p:ℂ)*d)).im := by
    have hHeight := sqrt_time_div_eight_le_im_dysonMorseRay x hv₁ G hG hSrc hTarget hdu hSmall hp
      (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k₁ hBandHalf).le
    have hExp : Real.exp (-4*β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hβ])
    exact ((mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ Real.sqrt t/8)).trans_eq (mul_one _)).trans hHeight
  have hScaleNorm : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹ := by
    rw [norm_div,hDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ,Complex.norm_ofNat]
    nlinarith only [hScale]
  exact dysonMorse_fixed_local_far_descent_gaussian_mass x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d hdl hdu hr hp hSmall hScaleNorm
    hβ hβUpper hLocalPhase hLocalHeight W hWU hWP hWEndpoint

end
end AggarwalHuang
