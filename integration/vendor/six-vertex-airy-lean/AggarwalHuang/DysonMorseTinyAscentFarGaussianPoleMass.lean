import AggarwalHuang.DysonBandPhaseCriticalEndpoint
import AggarwalHuang.DysonMorseFarGaussianPoleMass
import AggarwalHuang.DysonMorseSmallAscentFarLogBound

/-! # Uniform far-ascent Gaussian pole masses at a tiny own ascent point -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dysonMorse_small_ascent_far_gaussian_inverse_gradient_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r q₁ q₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d z : ℂ) (p : ℝ) (hr : 0 < r) (hd : ‖d‖=1)
    (hp : |p| ≤ r/30) (hSmall : 10*r ≤ v₁/6400) (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹)
    (hq₁ : 0 ≤ q₁) (hCore : q₁ ≤ (P^2)⁻¹/1000) (hFar : 100*(P^2)⁻¹ ≤ q₂)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q₁:ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q₂:ℂ))
    (hwHeight : Real.sqrt t/8*Real.exp (-4*q₁) ≤ (G.symm ((p:ℂ)*d)).im)
    (hzHeight : Real.sqrt t/8*Real.exp (-4*q₂) ≤ z.im) :
    Real.exp (-q₂/2)*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-z‖^2 ≤
      (300000000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q₂ := by
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hq₂ : 0 < q₂ := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hFar
  have hFar' : (P^2)⁻¹ ≤ q₂ := by linarith only [hε,hFar]
  have hdl : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have hdu : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hp10 : |p| ≤ 10*r := by linarith only [hp,hr]
  have hz : 0 < z.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*q₂)).trans_le hzHeight
  have hPair := dysonMorse_small_ascent_far_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hG hSrc hTarget hr hdl hdu
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hp) hScale hq₁ hCore hFar' hz hW hZ
  have hDeriv := dysonMorseRay_real_deriv_eq_complex x ht hv₁ hMass₁ G hG hSrc hTarget hdu hSmall hp10
  have hVelocity : (1/2:ℝ) ≤ ‖deriv (fun ζ : ℂ => G.symm (ζ*d)) (p:ℂ)‖ := by
    rw [←hDeriv,dysonMorseRay_deriv_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdu hSmall hp10]
    have hAbs : |p| ≤ v₁/1600 := by linarith only [hp,hSmall,hr,hv₁]
    have hMem : p ∈ Icc (-v₁/1600) (v₁/1600) := by
      rw [Set.mem_Icc, neg_div]
      exact abs_le.mp hAbs
    exact dysonMorse_inverse_ray_velocity_norm_lower x ht hv₁ hMass₁ G hSrc hTarget d hd hMem
  let B := ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖
  let V := ‖deriv (fun ζ : ℂ => G.symm (ζ*d)) (p:ℂ)‖
  let D := ‖G.symm ((p:ℂ)*d)-z‖
  let L := Real.log (‖G.symm ((p:ℂ)*d)-conj z‖/D)
  have hPair64 : r*V*(B/64)/D^2 ≤ 16*(1+q₂⁻¹)*(1+L^2) := by
    calc
      _ = (r*V*B/D^2)/64 := by ring
      _ ≤ (1024*(1+q₂⁻¹)*(1+L^2))/64 := div_le_div_of_nonneg_right hPair (by norm_num)
      _ = _ := by ring
  have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+(q₁:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
  have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)+(q₂:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
  have hLog := (dyson_same_ascent_small_core_far_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP hN hT hInv hA hAP hX ha hb hShift hq₁ hCore hFar' hW' hZ' hwHeight hzHeight).2.2
  have hCore100 : q₁ ≤ 100*(P^2)⁻¹ := by linarith only [hCore,hε]
  have hBase := farGaussianPole_le_halfQuartic_of_pair_log hP2 hr hq₂ hVelocity
    (by dsimp only [B];positivity : 0 ≤ B/64) hCore100 hPair64 hLog
  have h64 := mul_le_mul_of_nonneg_left hBase (by norm_num : (0:ℝ) ≤ 64)
  have hC := (dysonNearFarLogConstant_bounds hP2).2
  have hC0 : 0 ≤ dysonNearFarLogConstant P := by have h := (dysonNearFarLogConstant_bounds hP2).1;linarith only [h]
  have hSq := pow_le_pow_left₀ hC0 hC 2
  have hRate : 2048*(dysonNearFarLogConstant P)^2/r ≤ 300000000000*(Real.log P)^2/r := by
    apply div_le_div_of_nonneg_right _ hr.le
    nlinarith only [hSq,sq_nonneg (Real.log P)]
  calc
    _ ≤ (2048*(dysonNearFarLogConstant P)^2/r)*halfExponentialQuarticPoleWeight q₂ := by
      convert h64 using 1 <;> (try dsimp only [B,V,D,L]) <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRate (halfExponentialQuarticPoleWeight_nonneg hq₂.le)


theorem tinyAscentFarGaussianPoleSection_integrable_integral_le_log_three
    {P r : ℝ} (hP : 2 ≤ P) (hr : 0 < r) (z : ℂ) (Z W : ℝ → ℂ)
    (hZ : Measurable Z) (hW : Measurable W)
    (hPoint : ∀ q ∈ Ioi (100*(P^2)⁻¹),
      Real.exp (-q/2)*‖W q‖/‖z-Z q‖^2 ≤
        (300000000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q) :
    let K := fun q : ℝ => Real.exp (-q/2)*‖W q‖/‖z-Z q‖^2
    IntegrableOn K (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),K q) ≤ 2000000000000000*(Real.log P)^3/r := by
  intro K
  let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
  let C := 300000000000*(Real.log P)^2/r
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
    _ = 1800000000000000*(Real.log P)^3/r := by dsimp only [C];ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hL 3]) hr.le


theorem dysonMorse_fixed_tiny_ascent_far_ascent_gaussian_mass {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r p β : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hr : 0 < r) (hp : |p| ≤ r/30)
    (hSmall : 10*r ≤ v₁/6400)
    (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹)
    (hβ : 0 ≤ β) (hβUpper : β ≤ (P^2)⁻¹/1000)
    (hLocalPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(β:ℂ))
    (hLocalHeight : Real.sqrt t/8*Real.exp (-4*β) ≤ (G.symm ((p:ℂ)*d)).im)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂)
    let K := fun q : ℝ => Real.exp (-q/2)*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-W₀ q‖^2
    IntegrableOn K (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),K q) ≤ 2000000000000000*(Real.log P)^3/r := by
  intro W₀ K
  have hP2 : 2 ≤ P := (by norm_num : (2:ℝ)≤1000000).trans hP
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hWM : Measurable W₀ := measurable_positiveComplexCurveExtension W _
  have hVM : Measurable (fun q : ℝ =>
      (deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹) :=
    ((measurable_deriv _).comp hWM).inv
  apply tinyAscentFarGaussianPoleSection_integrable_integral_le_log_three hP2 hr _ W₀ _ hWM hVM
  intro q hq
  have hq0 : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans hq
  have hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W₀ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ) := by
    rw [show W₀ q=W ⟨q,hq0⟩ from positiveCurveExtension_of_pos W _ hq0]
    exact hWP _
  have hBandHalf := hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hPositivePhase (z : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W z)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        (z.val:ℂ)*((1:ℝ):ℂ) := by rw [hWP];push_cast;ring
  have hHeight := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂ hBandHalf
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) W hWU hPositivePhase hWEndpoint ⟨q,hq0⟩
  have hHeight' : Real.sqrt t/8*Real.exp (-4*q) ≤ (W₀ q).im := by
    rw [show W₀ q=W ⟨q,hq0⟩ from positiveCurveExtension_of_pos W _ hq0]
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
      (Real.exp_nonneg _)).trans hHeight
  exact dysonMorse_small_ascent_far_gaussian_inverse_gradient_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hG hSrc hTarget d (W₀ q) p hr hd hp hSmall
    hScale hβ hβUpper hq.le hLocalPhase hPhase hLocalHeight hHeight'



theorem dysonMorse_tiny_ascent_far_ascent_gaussian_mass {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r p κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hr : 0 < r) (hp : |p| ≤ r/30)
    (hSmall : 10*r ≤ v₁/6400)
    (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u₁ v₁*d^2=(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hCore : κ*p^2/2 ≤ (P^2)⁻¹/1000)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    :
    let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂)
    let K := fun q : ℝ => Real.exp (-q/2)*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-W₀ q‖^2
    IntegrableOn K (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),K q) ≤ 2000000000000000*(Real.log P)^3/r := by
  intro W₀ K
  let β := κ*p^2/2
  have hdl : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have hdu : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hp10 : |p| ≤ 10*r := by linarith only [hp,hr]
  have hWEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₂ hMass₂ k₂
    (hBand₂.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) 1 W hWU
    (fun q => by simpa only [Complex.ofReal_one,mul_one] using hWP q)
  have hBandHalf := hBand₁
  have hβ : 0 ≤ β := by dsimp only [β];positivity
  have hβUpper : β ≤ (P^2)⁻¹/1000 := hCore
  have hLocalPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(β:ℂ) := by
    have h := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdu hSmall hp10
    rw [hDirection] at h
    change finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=_ at h
    dsimp only [β]
    push_cast at h ⊢
    linear_combination h
  have hLocalHeight : Real.sqrt t/8*Real.exp (-4*β) ≤ (G.symm ((p:ℂ)*d)).im := by
    have hHeight := sqrt_time_div_eight_le_im_dysonMorseRay x hv₁ G hG hSrc hTarget hdu hSmall hp10
      (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k₁ hBandHalf).le
    have hExp : Real.exp (-4*β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hβ])
    exact ((mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ Real.sqrt t/8)).trans_eq (mul_one _)).trans hHeight
  have hScaleNorm : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹ := by
    rw [norm_div,hDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ,Complex.norm_ofNat]
    nlinarith only [hScale]
  exact dysonMorse_fixed_tiny_ascent_far_ascent_gaussian_mass x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d hd hr hp hSmall hScaleNorm
    hβ hβUpper hLocalPhase hLocalHeight W hWU hWP hWEndpoint

end
end AggarwalHuang
