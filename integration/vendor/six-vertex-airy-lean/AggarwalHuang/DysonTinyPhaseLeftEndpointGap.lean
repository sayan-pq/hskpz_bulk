import AggarwalHuang.DysonMorseGraphCutOrientation
import AggarwalHuang.DysonResidueCutoffBudgets
import AggarwalHuang.DysonSmallPhasePointLocalization

/-! # Actual tiny-phase points are to the right of the left residue endpoint -/
namespace AggarwalHuang
open Set Complex
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_thousandth_phase_point_distance_le_cutoff_div_fifteen {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P q σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hσ : σ=1 ∨ σ= -1) (hq : 0 ≤ q) (hqSmall : q ≤ (P^2)⁻¹/1000)
    {w : ℂ} (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)*(σ:ℂ)) :
    ‖w-stieltjesSpectralPoint u v‖ ≤ dysonResidueRadialCutoff x u v P/15 := by
  let s := stieltjesSpectralPoint u v
  let C := dysonSaddleMorseCoordinate x t u v
  let H := ‖dysonSaddleHessian x u v‖
  let r := dysonResidueRadialCutoff x u v P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change H*r^2/2=(P^2)⁻¹ at hScale
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hqP : q ≤ (P^2)⁻¹ := hqSmall.trans (div_le_self (inv_nonneg.mpr (sq_nonneg P)) (by norm_num : (1:ℝ) ≤ 1000))
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le x ht hv hMass k hBand hP hσ hq hqP hw hPhase
  have hBall : w ∈ Metric.ball s (v/400) := Metric.mem_ball.mpr (by rw [dist_eq_norm];linarith only [hSmall,hv])
  have hLarge : w ∈ Metric.ball s (v/100) := Metric.mem_ball.mpr (by rw [dist_eq_norm];linarith only [hSmall,hv])
  have hNF := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 w hLarge
  change finiteDysonPhase t (dysonGraphEdge t x u v) x w-
    finiteDysonPhase t (dysonGraphEdge t x u v) x s=dysonSaddleHessian x u v*(C w)^2/2 at hNF
  rw [hPhase,add_sub_cancel_left] at hNF
  have hAbs : |σ|=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hNorm : q=H*‖C w‖^2/2 := by
    have h := congrArg norm hNF
    simpa only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hq,hAbs,mul_one,Complex.norm_ofNat] using h
  have hCSq : 1000*‖C w‖^2 ≤ r^2 := by
    apply (mul_le_mul_iff_left₀ hH).mp
    nlinarith only [hNorm,hScale,hqSmall]
  have hC : ‖C w‖ ≤ r/30 := by nlinarith only [hCSq,hr,norm_nonneg (C w),sq_nonneg (C w |> norm)]
  have hs : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
  have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hBall).2
  have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  change ‖w-s‖ ≤ 2*‖C w-C s‖ at hInv
  rw [hZero,sub_zero] at hInv
  exact hInv.trans (by linarith only [hC])

theorem polynomial_window_centers_le_phase_radius_div_hundred
    {s₁ s₂ : ℂ} {P κ r a b : ℝ} (hP : 1 ≤ P) (hr : 0 ≤ r)
    (hκ : κ ≤ 2*P) (hScale : κ*r^2/2=(P^2)⁻¹)
    (hWindow : |a-b| ≤ (10000*P^10)⁻¹) (hCenters : ‖s₂-s₁‖ ≤ 8*P*|a-b|) :
    ‖s₂-s₁‖ ≤ r/100 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPow : P^3 ≤ P^10 := pow_le_pow_right₀ hP (by norm_num)
  have hBudget : 8*P*(10000*P^10)⁻¹ ≤ (P^2)⁻¹/100 := by
    have hEq : (P^2)⁻¹/100=1/(100*P^2) := by field_simp
    rw [hEq,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity : 0 < 10000*P^10) (by positivity : 0 < 100*P^2)).mpr
    nlinarith only [hPow,pow_nonneg hP0.le 10]
  have hWindowBound := mul_le_mul_of_nonneg_left hWindow (show 0 ≤ 8*P by positivity)
  have hε := inverse_square_le_morse_phase_radius hP hr hκ hScale
  exact hCenters.trans (hWindowBound.trans (hBudget.trans (div_le_div_of_nonneg_right hε (by norm_num))))

theorem dyson_tiny_phase_real_gap_of_left_endpoint {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P q σ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    {z₀ w : ℂ} (hLeft : z₀.re ≤ u₁-dysonResidueRadialCutoff x u₁ v₁ P/4)
    (hσ : σ=1 ∨ σ= -1) (hq : 0 ≤ q) (hqSmall : q ≤ (P^2)⁻¹/1000) (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ)*(σ:ℂ)) :
    dysonResidueRadialCutoff x u₁ v₁ P/10 ≤ w.re-z₀.re := by
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  have hκ : ‖dysonSaddleHessian x u₁ v₁‖ ≤ 2*P :=
    (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by
      rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ) ≤ 2))
  have hCenterSmall := polynomial_window_centers_le_phase_radius_div_hundred hP1 hr₁.le hκ hScale₁ hShift hCenters
  obtain ⟨-,-,-,hCompare,-,-,-,-,-,-⟩ := dyson_nearby_residue_cutoff_budgets x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  have hW := dyson_thousandth_phase_point_distance_le_cutoff_div_fifteen x ht hv₂ hMass₂ k₂ hBand₂
    hP hσ hq hqSmall hw hPhase
  have hReW := Complex.abs_re_le_norm (w-stieltjesSpectralPoint u₂ v₂)
  simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hReW
  have hReCenters := Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)
  simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hReCenters
  change r₂ ≤ 2*r₁ at hCompare
  change ‖w-stieltjesSpectralPoint u₂ v₂‖ ≤ r₂/15 at hW
  change ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₁/100 at hCenterSmall
  change z₀.re ≤ u₁-r₁/4 at hLeft
  change r₁/10 ≤ w.re-z₀.re
  nlinarith only [hLeft,(abs_le.mp (hReW.trans hW)).1,
    (abs_le.mp (hReCenters.trans hCenterSmall)).1,hCompare,hr₁]


theorem dyson_tiny_phase_real_gap_of_left_radial_cutoff {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P q σ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hTarget : Metric.closedBall 0 (v₁/1600) ⊆ G.target) {c : ℂ}
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u₁ v₁*c^2=(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (γ : VerticalGraph) (hγSaddle : γ.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hγPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u₁ v₁)
    (hUpper : ∀ r,0 < (S r).im)
    (hRadialPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hOwnCut : ∀ r,(γ.path (S r).im).re < (S r).re ↔ 0 < r) {w : ℂ}
    (hσ : σ=1 ∨ σ= -1) (hq : 0 ≤ q) (hqSmall : q ≤ (P^2)⁻¹/1000) (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ)*(σ:ℂ)) :
    dysonResidueRadialCutoff x u₁ v₁ P/10 ≤ w.re-(S (-dysonResidueRadialCutoff x u₁ v₁ P)).re := by
  let r := dysonResidueRadialCutoff x u₁ v₁ P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u₁ v₁‖*r^2/2=(P^2)⁻¹ at hScale
  have hH : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := hBand₁.trans_lt (by norm_num)
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁ hBand'.le
  have hRSmall := (phase_radius_budget_of_conditioning hP hH hv₁ hr.le hScale hCondition).1
  have hρMax : r ≤ v₁/6400 := by linarith only [hRSmall,hv₁]
  have hCore : ‖dysonSaddleHessian x u₁ v₁‖*(-r)^2/2 ≤ (P^2)⁻¹ := by simpa only [neg_sq] using hScale.le
  have hDisplace := dyson_band_radial_real_displacement_on_core x ht hv₁ hMass₁ k₁ hBand' hG hSrc hTarget
    hc hcRe hDirection hr.le hρMax (by positivity : 0 < (P^2)⁻¹) hScale.symm.le γ hγSaddle hγPhase
    S hS hZero hUpper hRadialPhase hOwnCut (-r) hCore
  have hLeft : (S (-r)).re ≤ u₁-r/4 := by
    have h := hDisplace.2 (neg_nonpos.mpr hr.le)
    linarith only [h]
  exact dyson_tiny_phase_real_gap_of_left_endpoint x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hInv hShift hCenters hLeft hσ hq hqSmall hw hPhase


theorem dyson_tiny_phase_real_gap_of_right_endpoint {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P q σ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    {z₀ w : ℂ} (hRight : u₁+dysonResidueRadialCutoff x u₁ v₁ P/4 ≤ z₀.re)
    (hσ : σ=1 ∨ σ= -1) (hq : 0 ≤ q) (hqSmall : q ≤ (P^2)⁻¹/1000) (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ)*(σ:ℂ)) :
    dysonResidueRadialCutoff x u₁ v₁ P/10 ≤ z₀.re-w.re := by
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  have hκ : ‖dysonSaddleHessian x u₁ v₁‖ ≤ 2*P :=
    (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by
      rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ) ≤ 2))
  have hCenterSmall := polynomial_window_centers_le_phase_radius_div_hundred hP1 hr₁.le hκ hScale₁ hShift hCenters
  obtain ⟨-,-,-,hCompare,-,-,-,-,-,-⟩ := dyson_nearby_residue_cutoff_budgets x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  have hW := dyson_thousandth_phase_point_distance_le_cutoff_div_fifteen x ht hv₂ hMass₂ k₂ hBand₂
    hP hσ hq hqSmall hw hPhase
  have hReW := Complex.abs_re_le_norm (w-stieltjesSpectralPoint u₂ v₂)
  simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hReW
  have hReCenters := Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)
  simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hReCenters
  change r₂ ≤ 2*r₁ at hCompare
  change ‖w-stieltjesSpectralPoint u₂ v₂‖ ≤ r₂/15 at hW
  change ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₁/100 at hCenterSmall
  change u₁+r₁/4 ≤ z₀.re at hRight
  change r₁/10 ≤ z₀.re-w.re
  nlinarith only [hRight,(abs_le.mp (hReW.trans hW)).2,
    (abs_le.mp (hReCenters.trans hCenterSmall)).2,hCompare,hr₁]


theorem dyson_tiny_phase_real_gap_of_right_radial_cutoff {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P q σ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hTarget : Metric.closedBall 0 (v₁/1600) ⊆ G.target) {c : ℂ}
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u₁ v₁*c^2=(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (γ : VerticalGraph) (hγSaddle : γ.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hγPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u₁ v₁)
    (hUpper : ∀ r,0 < (S r).im)
    (hRadialPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hOwnCut : ∀ r,(γ.path (S r).im).re < (S r).re ↔ 0 < r) {w : ℂ}
    (hσ : σ=1 ∨ σ= -1) (hq : 0 ≤ q) (hqSmall : q ≤ (P^2)⁻¹/1000) (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ)*(σ:ℂ)) :
    dysonResidueRadialCutoff x u₁ v₁ P/10 ≤ (S (dysonResidueRadialCutoff x u₁ v₁ P)).re-w.re := by
  let r := dysonResidueRadialCutoff x u₁ v₁ P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u₁ v₁‖*r^2/2=(P^2)⁻¹ at hScale
  have hH : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := hBand₁.trans_lt (by norm_num)
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁ hBand'.le
  have hRSmall := (phase_radius_budget_of_conditioning hP hH hv₁ hr.le hScale hCondition).1
  have hρMax : r ≤ v₁/6400 := by linarith only [hRSmall,hv₁]
  have hCore : ‖dysonSaddleHessian x u₁ v₁‖*r^2/2 ≤ (P^2)⁻¹ := hScale.le
  have hDisplace := dyson_band_radial_real_displacement_on_core x ht hv₁ hMass₁ k₁ hBand' hG hSrc hTarget
    hc hcRe hDirection hr.le hρMax (by positivity : 0 < (P^2)⁻¹) hScale.symm.le γ hγSaddle hγPhase
    S hS hZero hUpper hRadialPhase hOwnCut r hCore
  have hRight : u₁+r/4 ≤ (S r).re := hDisplace.1 hr.le
  exact dyson_tiny_phase_real_gap_of_right_endpoint x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hInv hShift hCenters hRight hσ hq hqSmall hw hPhase

end
end AggarwalHuang
