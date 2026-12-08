import AggarwalHuang.DysonSmallAscentComplexOffset
import AggarwalHuang.DysonMorseOwnLeftEndpoint
import AggarwalHuang.DysonRadialCoreRealDisplacement
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds

/-! # The neighboring negative radial endpoint in the first actual Morse chart -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_neighbor_left_radial_endpoint_small_square_defect {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    {c : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u₁ v₁*c^2=(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (γ : VerticalGraph) (hγSaddle : γ.path v₂=stieltjesSpectralPoint u₂ v₂)
    (hγPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hOwnCut : ∀ r,(γ.path (S r).im).re < (S r).re ↔ 0 < r) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let w := S (-r₂)
    w ∈ G.source ∧ w.re ≤ u₁ ∧ ‖(G w/c)^2-((r₁:ℂ)^2)‖ ≤ r₁^2/100 := by
  intro r₁ r₂ w
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let H := dysonSaddleHessian x u₁ v₁
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change ‖H‖*r₁^2/2=(P^2)⁻¹ at hScale₁
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hScale₂
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hHUpper₁ : ‖H‖ ≤ 2*P := (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hHUpper₂ : ‖dysonSaddleHessian x u₂ v₂‖ ≤ 2*P := (norm_dysonSaddleHessian_le x ht hv₂ hMass₂).trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hCenters₁ := polynomial_window_centers_le_phase_radius_div_hundred hP1 hr₁.le hHUpper₁ hScale₁ hShift hCenters
  have hCenters₂ := polynomial_window_centers_le_phase_radius_div_hundred hP1 hr₂.le hHUpper₂ hScale₂ hShift hCenters
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁
    (hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hSmallRadius := (phase_radius_budget_of_conditioning hP hH hv₁ hr₁.le hScale₁ hCondition).1
  have hOwnPhase : finiteDysonPhase t b x w=
      finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ) := by
    dsimp only [w,b]
    rw [hPhase,neg_sq,hScale₂]
  have hwUpper : 0 < w.im := hUpper (-r₂)
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le (σ:=1) x ht hv₂ hMass₂ k₂ hBand₂ hP
    (Or.inl rfl) (inv_nonneg.mpr (sq_nonneg P)) le_rfl hwUpper
    (by simpa only [Complex.ofReal_one,mul_one] using hOwnPhase)
  have hHeight := Complex.abs_im_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)
  simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hHeight
  have hHeightUpper : v₂ ≤ 2*v₁ := by
    have h := (abs_le.mp (hHeight.trans hCenters₁)).2
    linarith only [h,hSmallRadius,hv₁]
  have hTri := norm_sub_le_norm_sub_add_norm_sub w (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
  have hwBall : w ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    linarith only [hTri,hSmall,hCenters₁,hSmallRadius,hHeightUpper,hv₁]
  have hwSource : w ∈ G.source := by rwa [hSrc]
  have hReal := dyson_radial_core_real_displacement x ht hv₂ hMass₂ k₂ hBand₂ hP γ hγSaddle hγPhase
    S hS hZero hUpper hPhase hOwnCut (-r₂) (by simpa only [neg_sq] using hScale₂.le)
  have hRealLeft : w.re ≤ u₂-r₂/4 := by
    have h := hReal.2 (by linarith only [hr₂] : -r₂ ≤ 0)
    simpa only [w,neg_div,sub_eq_add_neg] using h
  have hRealCenters := (Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)).trans hCenters₂
  simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hRealCenters
  have hwLeft : w.re ≤ u₁ := by linarith only [hRealLeft,(abs_le.mp hRealCenters).2,hr₂]
  have hwOwnBall : w ∈ Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400) := Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    linarith only [hSmall,hv₂])
  have hNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₂ hMass₂ rfl k₂
    (hBand₂.trans (by norm_num)) hP1 hN hT hInv hb hwOwnBall).1
  have hOwnPhase' : finiteDysonPhase t b x w=dysonCriticalPhase x ht b+(((P^2)⁻¹:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
    exact hOwnPhase
  have hError := dyson_small_ascent_mixed_complex_phase_offset_error x ht hP hN hInv ha hb hShift hNorm hOwnPhase'
  rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl] at hError
  have hwLarge : w ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/100) := Metric.mem_ball.mpr (by
    have h := Metric.mem_ball.mp hwBall
    linarith only [h,hv₁])
  have hNF := (dysonSaddleMorseCoordinate_properties x ht hv₁ hMass₁).2.2.1 w hwLarge
  change finiteDysonPhase t a x w-finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)=
      H*(dysonSaddleMorseCoordinate x t u₁ v₁ w)^2/2 at hNF
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  have hNormal : (‖H‖:ℂ)*(G w/c)^2/2=finiteDysonPhase t a x w-finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁) := by
    rw [hNF]
    rw [←hDirection]
    have hAt : G w=dysonSaddleMorseCoordinate x t u₁ v₁ w := congrFun hG w
    rw [hAt]
    field_simp [hc0]
    dsimp only [H]
    ring
  have hScaleC : (‖H‖:ℂ)*(r₁:ℂ)^2/2=(((P^2)⁻¹:ℝ):ℂ) := by exact_mod_cast hScale₁
  have hIdentity : (‖H‖:ℂ)*((G w/c)^2-(r₁:ℂ)^2)/2=
      finiteDysonPhase t a x w-finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(((P^2)⁻¹:ℝ):ℂ) := by
    rw [←hNormal,←hScaleC]
    ring
  rw [←hIdentity,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH,Complex.norm_ofNat] at hError
  refine ⟨hwSource,hwLeft,?_⟩
  have hBound : ‖(G w/c)^2-(r₁:ℂ)^2‖ ≤ r₁^2/4000 := by
    apply (mul_le_mul_iff_left₀ hH).mp
    calc
      ‖(G w/c)^2-(r₁:ℂ)^2‖*‖H‖=2*(‖H‖*‖(G w/c)^2-(r₁:ℂ)^2‖/2) := by ring
      _ ≤ 2*((P^2)⁻¹/4000) := mul_le_mul_of_nonneg_left hError (by norm_num)
      _ = (r₁^2/4000)*‖H‖ := by rw [←hScale₁];ring
  nlinarith only [hBound,sq_nonneg r₁]

end
end AggarwalHuang
