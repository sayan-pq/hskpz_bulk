import AggarwalHuang.DysonMorseNearFarLogBound
import AggarwalHuang.DysonMorseRayRegularityBounds
import AggarwalHuang.DysonMorseCyclePhaseWeight
import AggarwalHuang.DysonResidueCutoffBudgets

/-! # A fixed one-tenth Morse disk controls the tiny-descent and far-ascent strip -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 2100000

theorem dyson_tiny_morse_far_ascent_pair_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ A P r p q : ℝ}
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
    (hp : |p| ≤ r) (hq : (P^2)⁻¹ ≤ q) {z : ℂ} (hz : 0 < z.im)
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ))
    (hZHeight : Real.sqrt t/8*Real.exp (-4*q) ≤ z.im) :
    r*‖deriv (dysonMorseRay G d) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖dysonMorseRay G d p-z‖^2 ≤
      160*(1+q⁻¹)*(dysonNearFarLogConstant P*(1+q))^2 := by
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let ε := (P^2)⁻¹
  let β := κ*p^2/2
  let w := dysonMorseRay G d p
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε : 0 < ε := inv_pos.mpr (sq_pos_of_pos hP0)
  have hq0 : 0 < q := hε.trans_le hq
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hCond := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁
    (hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hSmall := (phase_radius_budget_of_conditioning hP hκ hv₁ hr.le hScale hCond).1
  have hρ : r ≤ v₁/6400 := by linarith only [hSmall,hv₁]
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hPhaseRay := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdU hρ hp
  have hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(β:ℂ) := by
    change finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=
        (dysonSaddleHessian x u₁ v₁*d^2)*(p:ℂ)^2/2 at hPhaseRay
    rw [hDirection] at hPhaseRay
    have hCast : -(κ:ℂ)*(p:ℂ)^2/2= -(β:ℂ) := by dsimp only [β,κ];push_cast;ring
    rw [hCast] at hPhaseRay
    exact sub_eq_iff_eq_add.mp hPhaseRay |>.trans (by ring)
  have hβ : 0 ≤ β := by dsimp only [β];positivity
  have hβUpper : β ≤ ε := by
    have hSq := (sq_le_sq₀ (abs_nonneg p) hr.le).mpr hp
    rw [sq_abs] at hSq
    have hMul := mul_le_mul_of_nonneg_left hSq hκ.le
    change κ*r^2/2=ε at hScale
    dsimp only [β]
    nlinarith only [hMul,hScale]
  have hCut : ε ≤ β+q := by linarith only [hq,hβ]
  have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+(((-1:ℝ)*β:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl,hW]
    push_cast
    ring
  have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)-(((-1:ℝ)*q:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl,hZ]
    push_cast
    ring
  have hGap := dyson_mixed_steep_commonCap_sum_phase_gap x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hβ hq0.le hCut (by norm_num : |(-1:ℝ)|=1) hW' hZ'
  have hGapA : (β+q)/2 ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z‖ := hGap.1
  have hGapB : (β+q)/2 ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G.symm ((p:ℂ)*d))-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z‖ := hGap.2
  have hScaleDisk : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*(r/10)^2=ε/100 := by
    rw [norm_div,norm_mul,norm_pow,hd,one_pow,mul_one,Complex.norm_ofNat]
    change κ*r^2/2=ε at hScale
    nlinarith only [hScale]
  have hSmallDisk : (‖(p:ℂ)‖+r/10)*‖d‖ ≤ v₁/1600 := by
    rw [Complex.norm_real,Real.norm_eq_abs,hd,mul_one]
    linarith only [hp,hSmall,hv₁]
  have hBandZ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4 := by
    rw [hZ]
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hBand₂
  have hCritical : ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖=q := by
    rw [hZ,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0]
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
  have hPair := dysonMorse_far_phase_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ hG hSrc hTarget
    (by positivity : 0 < r/10) hd0 hz hSmallDisk
    (by rw [Complex.norm_real,Real.norm_eq_abs];linarith only [hp] : ‖(p:ℂ)‖ ≤ 10*(r/10)) hScaleDisk
    (by rw [norm_sub_rev];linarith only [hGapA,hq,hβ])
    k₂ hq0 hBandZ hCritical (by rw [norm_sub_rev];linarith only [hGapB,hβ])
  have hHeight := sqrt_time_div_eight_le_im_dysonMorseRay x hv₁ G hG hSrc hTarget hdU hρ hp
    (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k₁ (hBand₁.trans (by norm_num))).le
  have hWHeight : Real.sqrt t/8*Real.exp (-4*β) ≤ w.im := by
    have hExp : Real.exp (-4*β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hβ])
    have hMul := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ Real.sqrt t/8)
    change _ ≤ w.im at hHeight
    linarith only [hMul,hHeight]
  have hLog := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hβ hq0.le hCut (by norm_num : |(-1:ℝ)|=1) hW' hZ' hWHeight hZHeight
  have hSquare := nearFar_log_square_le_factorized hP2 hq0.le (hβUpper.trans (by
    change ε ≤ 100*ε
    linarith only [hε])) hLog.2.2
  rw [←dysonMorseRay_real_deriv_eq_complex x ht hv₁ hMass₁ G hG hSrc hTarget hdU hρ hp] at hPair
  change (r/10)*‖deriv (dysonMorseRay G d) p‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖w-z‖^2 ≤
      16*(1+q⁻¹)*(1+(Real.log (‖w-star z‖/‖w-z‖))^2) at hPair
  let K := ‖deriv (dysonMorseRay G d) p‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖w-z‖^2
  have hPair' : (r/10)*K ≤ 16*(1+q⁻¹)*(1+(Real.log (‖w-star z‖/‖w-z‖))^2) := by
    dsimp only [K]
    convert hPair using 1
    ring
  have hFinal := hPair'.trans (mul_le_mul_of_nonneg_left hSquare (by positivity : 0 ≤ 16*(1+q⁻¹)))
  have hFull : r*K ≤ 160*(1+q⁻¹)*(dysonNearFarLogConstant P*(1+q))^2 := by nlinarith only [hFinal]
  convert hFull using 1
  dsimp only [K,w]
  ring

end
end AggarwalHuang
