import AggarwalHuang.DysonUndampedPrincipalFullPhaseIntegral
import AggarwalHuang.DysonGraphInnerRemoteEndpointLogLimit
import AggarwalHuang.DysonGraphOwnAscentMovingEndpointLogIntegral
import AggarwalHuang.DysonFiniteLeftPrincipalCorrection
import AggarwalHuang.DysonAnnularRadialNativeFourTransfer
import AggarwalHuang.DysonRadialRemoteEndpointParameter

/-! # Finite native undamped principal arm bounds on annular phase arcs -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000

theorem norm_reflected_log_diff_bounded_on_verticalGraph
    (G : VerticalGraph) {B : ℝ} (hB : ∀ y, |(G.path y).re| ≤ B)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y))
    {z₀ : ℂ} (hAvoid : (G.path z₀.im).re ≠ z₀.re) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ,
      ‖Complex.log (G.path y - z₀) - Complex.log (G.path y - conj z₀)‖ ≤ M := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hNe (y : ℝ) : G.path y ≠ z₀ ∧ G.path y ≠ conj z₀ := by
    constructor
    · intro h
      have him : y = z₀.im := by
        have := congrArg Complex.im h
        rwa [G.im_path] at this
      subst him
      exact hAvoid (congrArg Complex.re h)
    · intro h
      have him : y = -z₀.im := by
        have := congrArg Complex.im h
        rwa [G.im_path, Complex.conj_im] at this
      subst him
      have hre := congrArg Complex.re h
      rw [hReflect, Complex.conj_re, Complex.conj_re] at hre
      exact hAvoid hre
  let R₀ : ℝ := 2 * (B + ‖z₀‖ + 1)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  let g : ℝ → ℝ := fun y =>
    |Real.log ‖G.path y - z₀‖| + |Real.log ‖G.path y - conj z₀‖| + 2 * Real.pi
  have hCont : Continuous g := by
    have h1 : Continuous (fun y => ‖G.path y - z₀‖) :=
      (G.continuous_path.sub continuous_const).norm
    have h2 : Continuous (fun y => ‖G.path y - conj z₀‖) :=
      (G.continuous_path.sub continuous_const).norm
    exact (((h1.log fun y => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hNe y).1)).abs).add
      ((h2.log fun y => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hNe y).2)).abs)).add continuous_const
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨max (max M₁ 0) (Real.log 4 + 2 * Real.pi),
    (le_max_right M₁ 0).trans (le_max_left _ _), fun y => ?_⟩
  by_cases hy : |y| ≤ R₀
  · have hMem : y ∈ Icc (-R₀) R₀ := abs_le.mp hy
    have hgB : g y ≤ M₁ := (le_abs_self (g y)).trans (hM₁ y hMem)
    have hL1 : ‖Complex.log (G.path y - z₀)‖ ≤ |Real.log ‖G.path y - z₀‖| + Real.pi := by
      have h := Complex.norm_le_abs_re_add_abs_im (Complex.log (G.path y - z₀))
      rw [Complex.log_re, Complex.log_im] at h
      linarith only [h, Complex.abs_arg_le_pi (G.path y - z₀)]
    have hL2 : ‖Complex.log (G.path y - conj z₀)‖ ≤ |Real.log ‖G.path y - conj z₀‖| + Real.pi := by
      have h := Complex.norm_le_abs_re_add_abs_im (Complex.log (G.path y - conj z₀))
      rw [Complex.log_re, Complex.log_im] at h
      linarith only [h, Complex.abs_arg_le_pi (G.path y - conj z₀)]
    have hTri := (norm_sub_le (Complex.log (G.path y - z₀)) (Complex.log (G.path y - conj z₀))).trans
      (add_le_add hL1 hL2)
    have hG : ‖Complex.log (G.path y - z₀) - Complex.log (G.path y - conj z₀)‖ ≤ g y := by
      dsimp only [g]; linarith only [hTri]
    exact hG.trans (hgB.trans ((le_max_left M₁ 0).trans (le_max_left _ _)))
  · have hgt : R₀ < |y| := lt_of_not_ge hy
    have hIm1 : |y| - ‖z₀‖ ≤ ‖G.path y - z₀‖ := by
      have h1 : |y| ≤ ‖G.path y‖ := by
        simpa only [G.im_path] using Complex.abs_im_le_norm (G.path y)
      have h2 := norm_sub_norm_le (G.path y) z₀
      linarith only [h1, h2]
    have hIm2 : |y| - ‖z₀‖ ≤ ‖G.path y - conj z₀‖ := by
      have h1 : |y| ≤ ‖G.path y‖ := by
        simpa only [G.im_path] using Complex.abs_im_le_norm (G.path y)
      have h2 := norm_sub_norm_le (G.path y) (conj z₀)
      rw [Complex.norm_conj] at h2
      linarith only [h1, h2]
    have hGN : ‖G.path y‖ ≤ B + |y| := by
      have h := Complex.norm_le_abs_re_add_abs_im (G.path y)
      rw [G.im_path] at h
      linarith only [h, hB y]
    have hUp1 : ‖G.path y - z₀‖ ≤ 2 * |y| := by
      have h := norm_sub_le (G.path y) z₀
      dsimp only [R₀] at hgt
      linarith only [h, hGN, hgt, hB0, norm_nonneg z₀]
    have hUp2 : ‖G.path y - conj z₀‖ ≤ 2 * |y| := by
      have h := norm_sub_le (G.path y) (conj z₀)
      rw [Complex.norm_conj] at h
      dsimp only [R₀] at hgt
      linarith only [h, hGN, hgt, hB0, norm_nonneg z₀]
    have hLo1 : |y| / 2 ≤ ‖G.path y - z₀‖ := by
      dsimp only [R₀] at hgt; linarith only [hIm1, hgt, hB0]
    have hLo2 : |y| / 2 ≤ ‖G.path y - conj z₀‖ := by
      dsimp only [R₀] at hgt; linarith only [hIm2, hgt, hB0]
    have hy0 : 0 < |y| := hR₀.trans hgt
    have hn1 : 0 < ‖G.path y - z₀‖ := lt_of_lt_of_le (half_pos hy0) hLo1
    have hn2 : 0 < ‖G.path y - conj z₀‖ := lt_of_lt_of_le (half_pos hy0) hLo2
    have hRatioUp : ‖G.path y - z₀‖ / ‖G.path y - conj z₀‖ ≤ 4 := by
      rw [div_le_iff₀ hn2]
      linarith only [hUp1, hLo2]
    have hRatioLo : (4 : ℝ)⁻¹ ≤ ‖G.path y - z₀‖ / ‖G.path y - conj z₀‖ := by
      rw [le_div_iff₀ hn2]
      linarith only [hLo1, hUp2]
    have hLogAbs : |Real.log ‖G.path y - z₀‖ - Real.log ‖G.path y - conj z₀‖| ≤ Real.log 4 := by
      rw [← Real.log_div hn1.ne' hn2.ne', abs_le]
      constructor
      · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4⁻¹) hRatioLo
        rwa [Real.log_inv] at h
      · exact Real.log_le_log (div_pos hn1 hn2) hRatioUp
    have hNorm := Complex.norm_le_abs_re_add_abs_im
      (Complex.log (G.path y - z₀) - Complex.log (G.path y - conj z₀))
    simp only [Complex.sub_re, Complex.sub_im, Complex.log_re, Complex.log_im] at hNorm
    have hImB : |Complex.arg (G.path y - z₀) - Complex.arg (G.path y - conj z₀)| ≤ 2 * Real.pi := by
      have h := abs_sub_le (Complex.arg (G.path y - z₀)) 0 (Complex.arg (G.path y - conj z₀))
      simp only [sub_zero, zero_sub, abs_neg] at h
      linarith only [h, Complex.abs_arg_le_pi (G.path y - z₀), Complex.abs_arg_le_pi (G.path y - conj z₀)]
    exact (hNorm.trans (add_le_add hLogAbs hImB)).trans (le_max_right _ _)

def dysonUndampedPrincipalCutoffTransform {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (G : VerticalGraph) (z₀ v : ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  (F v)⁻¹ * ∫ y, -G.velocity y * F (G.path y) / (G.path y - v) ^ 2 *
    rationalArmLogCut (G.path y) v z₀

theorem DysonDescentGraphPhaseData.undamped_principal_cutoff_slice_identity {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Z : C(Ioi (0 : ℝ), ℂ)) (z₀ : ℂ) (f : Bool) (r : ℝ)
    (hAvoidZ₀ : (D.graph.path z₀.im).re ≠ z₀.re)
    (hr : 0 < r) (hZUpper : ∀ q, 0 < (Z q).im)
    (hAvoidV : (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) r)).im).re ≠
      (dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) r)).re) :
    let a := dysonGraphEdge t x u₁ v₁
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let v₀ := positiveCurveExtension Z s₁ r
    let K := fun low e => dysonUndampedSignedGraphResiduePhaseKernel x t a (D.sheet low) Z s₁ z₀ e f
    dysonConjugateIf f ((deriv (finiteDysonPhase t a x) v₀)⁻¹) *
        dysonUndampedPrincipalCutoffTransform x t a D.graph z₀ (dysonConjugateIf f v₀) =
      -(∫ q in Ioi (0 : ℝ), K false false (q, r)) + (∫ q in Ioi (0 : ℝ), K true false (q, r)) +
        (∫ q in Ioi (0 : ℝ), K false true (q, r)) - (∫ q in Ioi (0 : ℝ), K true true (q, r)) := by
  intro a s₁ v₀ K
  let sv := dysonConjugateIf f v₀
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fw := fun w : ℂ => -(F w / (w - sv) ^ 2 * rationalArmLogCut w sv z₀)
  let C := dysonConjugateIf f ((deriv (finiteDysonPhase t a x) v₀)⁻¹) * (F sv)⁻¹
  have hBare : Integrable (fun y => D.graph.velocity y * (F (D.graph.path y) / (D.graph.path y - sv) ^ 2)) :=
    D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht a sv hAvoidV 2
  obtain ⟨M, hM0, hMB⟩ := norm_reflected_log_diff_bounded_on_verticalGraph D.graph
    D.bounded_re D.reflection hAvoidZ₀
  let M_all : ℝ := M + ‖Complex.log (sv - z₀) - Complex.log (sv - conj z₀)‖
  have hCutB (y : ℝ) : ‖rationalArmLogCut (D.graph.path y) sv z₀‖ ≤ M_all := by
    rw [show rationalArmLogCut (D.graph.path y) sv z₀ =
      (Complex.log (D.graph.path y - z₀) - Complex.log (D.graph.path y - conj z₀)) -
        (Complex.log (sv - z₀) - Complex.log (sv - conj z₀)) by unfold rationalArmLogCut; ring]
    exact (norm_sub_le _ _).trans (add_le_add_left (hMB y) _)
  have hFwM : Measurable Fw := by
    have hFM : Measurable F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
    dsimp only [Fw, rationalArmLogCut]
    fun_prop
  have hRawMeas : AEStronglyMeasurable (fun y => D.graph.velocity y * Fw (D.graph.path y)) volume :=
    D.velocity_measurable.mul (hFwM.comp D.graph.continuous_path.measurable).aestronglyMeasurable
  have hRawI : Integrable (fun y => D.graph.velocity y * Fw (D.graph.path y)) := by
    apply (hBare.norm.const_mul M_all).mono' hRawMeas
    exact ae_of_all _ fun y => by
      have h := mul_le_mul_of_nonneg_left (hCutB y)
        (norm_nonneg (D.graph.velocity y * (F (D.graph.path y) / (D.graph.path y - sv) ^ 2)))
      simpa only [Fw, mul_neg, norm_neg, norm_mul, mul_assoc, mul_comm, mul_left_comm] using h
  have hTransfer := D.weighted_descent_phase_transfer Fw hRawI
  have hvU : 0 < v₀.im := by
    dsimp only [v₀]
    rw [positiveCurveExtension_of_pos Z s₁ hr]
    exact hZUpper ⟨r, hr⟩
  have hPoint (low e : Bool) (q : ℝ) (hq : q ∈ Ioi (0 : ℝ)) :
      C * dysonWeightedDescentPhaseIntegrand D Fw low e q = -K low e (q, r) := by
    have hwU : 0 < (positiveCurveExtension (D.sheet low) s₁ q).im := by
      rw [positiveCurveExtension_of_pos (D.sheet low) s₁ hq]
      exact D.sheet_upper low ⟨q, hq⟩
    have hRatio := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a a
      (fun i => dysonConjugateIf_ne_real_of_upper hwU e (x i))
      (fun i => dysonConjugateIf_ne_real_of_upper hvU f (x i))
    dsimp only [C, dysonWeightedDescentPhaseIntegrand, Fw, K,
      dysonUndampedSignedGraphResiduePhaseKernel, dysonUndampedSignedGraphResiduePointKernel, F, sv, v₀, a, s₁]
    rw [hRatio]
    ring
  have hSlice (low e : Bool) :
      C * (∫ q in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D Fw low e q) =
        -(∫ q in Ioi (0 : ℝ), K low e (q, r)) := by
    rw [← integral_const_mul, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun q hq => hPoint low e q hq
  have hLHS : dysonConjugateIf f ((deriv (finiteDysonPhase t a x) v₀)⁻¹) *
      dysonUndampedPrincipalCutoffTransform x t a D.graph z₀ sv =
      C * ∫ y, D.graph.velocity y * Fw (D.graph.path y) := by
    dsimp only [dysonUndampedPrincipalCutoffTransform, C, Fw, F]
    rw [mul_assoc]
    congr 1; congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hLHS, hTransfer.2, mul_add, mul_sub, mul_sub, hSlice, hSlice, hSlice, hSlice]
  ring

theorem DysonDescentGraphPhaseData.undamped_principal_cutoff_slice_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P ^ 10)⁻¹)
    (Z : C(Ioi (0 : ℝ), ℂ)) (hZUpper : ∀ r, 0 < (Z r).im)
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) + (r.val : ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (z₀ : ℂ) (hz₀ : 0 < z₀.im) (hAvoidZ₀ : (D.graph.path z₀.im).re ≠ z₀.re)
    (hEndpointPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀ =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (((P ^ 2)⁻¹ : ℝ) : ℂ))
    (f : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let H := fun r => dysonConjugateIf f ((deriv (finiteDysonPhase t a x) (positiveCurveExtension Z s₁ r))⁻¹) *
      dysonUndampedPrincipalCutoffTransform x t a D.graph z₀
        (dysonConjugateIf f (positiveCurveExtension Z s₁ r))
    IntegrableOn H (Ioi ((P ^ 2)⁻¹)) volume ∧
      (∫ r in Ioi ((P ^ 2)⁻¹), ‖H r‖) ≤ (4 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
  intro a s₁ H
  let ε := (P ^ 2)⁻¹
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hFull (low e : Bool) := dyson_undamped_signed_graph_residue_full_phase_integrable_bound
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    (D.sheet low) Z (D.sheet_upper low) hZUpper (D.sheet_phase low) hZPhase
    (D.sheet_endpoint low) hZEndpoint z₀ hz₀ hEndpointPhase e f
  let K := fun low e => dysonUndampedSignedGraphResiduePhaseKernel x t a (D.sheet low) Z s₁ z₀ e f
  have hFour := fourPhaseSlice_integrable_integral_norm_le
    (K false false) (K true false) (K false true) (K true true)
    (hFull false false).1 (hFull true false).1 (hFull false true).1 (hFull true true).1
    (hFull false false).2 (hFull true false).2 (hFull false true).2 (hFull true true).2
  have hReal (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).re ≤ (dysonCriticalPhase x ht a).re := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).2
  have hImag (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).im = (dysonCriticalPhase x ht a).im := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).1
  have hSelfShift : |a - a| ≤ (10000 * P ^ 10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  have hAvoid (r : ℝ) (hr : r ∈ Ioi ε) :
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z s₁ r)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z s₁ r)).re := by
    have hr0 : 0 < r := hε.trans hr
    have hCrit : finiteDysonPhase t a x (Z ⟨r, hr0⟩) = dysonCriticalPhase x ht a + (r : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      exact hZPhase ⟨r, hr0⟩
    have hAv := dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₁ hMass₁ hMass₁ rfl rfl hP1
      hN hT hInv hA hAP hX ha ha hSelfShift D.graph hReal hImag hr.le (hZUpper ⟨r, hr0⟩) hCrit
    rw [positiveCurveExtension_of_pos Z s₁ hr0]
    cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true,
      Complex.conj_im, Complex.conj_re, D.reflection] using hAv
  have hAE : (fun r => -(∫ q in Ioi (0 : ℝ), K false false (q, r)) +
      (∫ q in Ioi (0 : ℝ), K true false (q, r)) +
      (∫ q in Ioi (0 : ℝ), K false true (q, r)) -
      (∫ q in Ioi (0 : ℝ), K true true (q, r))) =ᵐ[(volume : Measure ℝ).restrict (Ioi ε)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (D.undamped_principal_cutoff_slice_identity Z z₀ f r hAvoidZ₀ (hε.trans hr) hZUpper (hAvoid r hr)).symm
  refine ⟨hFour.1.congr hAE, ?_⟩
  exact (integral_congr_ae (hAE.mono fun _ h => congrArg norm h)).symm.trans_le
    (hFour.2.trans_eq (by ring))

def dysonFiniteGraphInnerRemoteLogTransform {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (G : VerticalGraph) (remote v : ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  (F v)⁻¹ * ∫ y, G.velocity y * (F (G.path y) / (G.path y - v) ^ 2 *
    (Complex.log (G.path y - remote) - Complex.log (G.path y - conj remote)))

theorem nativePrincipalRationalGraphArm_eq_remote_sub_cutoff {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    {l u : ℝ} (A : DysonContourArc l u) (v : ℂ)
    (hAvoidV : (D.graph.path v.im).re ≠ v.re)
    (hAvoidL : (D.graph.path (A.path l).im).re ≠ (A.path l).re)
    (hAvoidU : (D.graph.path (A.path u).im).re ≠ (A.path u).re) :
    let a := dysonGraphEdge t x u₁ v₁
    nativePrincipalRationalGraphArm x t a D.graph A v =
      -(dysonFiniteGraphInnerRemoteLogTransform x t a D.graph (A.path u) v) +
        dysonGraphCountIntegrand x t a D.graph v *
          (Complex.log (v - A.path u) - Complex.log (v - conj (A.path u))) -
        dysonUndampedPrincipalCutoffTransform x t a D.graph (A.path l) v := by
  intro a
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let R := A.path u
  let z₀ := A.path l
  let gBase := fun y => D.graph.velocity y * (F (D.graph.path y) / (D.graph.path y - v) ^ 2)
  have hBare : Integrable gBase :=
    D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht a v hAvoidV 2
  obtain ⟨ML, _, hMBL⟩ := norm_reflected_log_diff_bounded_on_verticalGraph D.graph
    D.bounded_re D.reflection hAvoidL
  obtain ⟨MU, _, hMBU⟩ := norm_reflected_log_diff_bounded_on_verticalGraph D.graph
    D.bounded_re D.reflection hAvoidU
  let f1 := fun y => -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
    (Complex.log (D.graph.path y - R) - Complex.log (D.graph.path y - conj R))
  let f2 := fun y => D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
    (Complex.log (v - R) - Complex.log (v - conj R))
  let f3 := fun y => -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
    rationalArmLogCut (D.graph.path y) v z₀
  have h1Eq (y : ℝ) : f1 y = -(gBase y * (Complex.log (D.graph.path y - R) - Complex.log (D.graph.path y - conj R))) := by
    dsimp only [f1, gBase]; ring
  have h3Eq (y : ℝ) : f3 y = -(gBase y * rationalArmLogCut (D.graph.path y) v z₀) := by
    dsimp only [f3, gBase]; ring
  have h1M : AEStronglyMeasurable f1 volume := by
    have hL : Measurable (fun y => Complex.log (D.graph.path y - R) - Complex.log (D.graph.path y - conj R)) :=
      ((D.graph.continuous_path.sub continuous_const).measurable.clog).sub
        ((D.graph.continuous_path.sub continuous_const).measurable.clog)
    exact (hBare.aestronglyMeasurable.mul hL.aestronglyMeasurable).neg.congr (ae_of_all _ fun y => (h1Eq y).symm)
  have h1I : Integrable f1 := by
    apply (hBare.norm.const_mul MU).mono' h1M
    exact ae_of_all _ fun y => by
      rw [h1Eq y, norm_neg, norm_mul, mul_comm MU]
      exact mul_le_mul_of_nonneg_left (hMBU y) (norm_nonneg (gBase y))
  have h2I : Integrable f2 := by
    apply (hBare.mul_const (Complex.log (v - R) - Complex.log (v - conj R))).congr
    exact ae_of_all _ fun y => by dsimp only [f2, gBase]; ring
  have h3M : AEStronglyMeasurable f3 volume := by
    have hC : Measurable (fun w : ℂ => rationalArmLogCut w v z₀) := by
      unfold rationalArmLogCut; fun_prop
    exact (hBare.aestronglyMeasurable.mul (hC.comp D.graph.continuous_path.measurable).aestronglyMeasurable).neg.congr
      (ae_of_all _ fun y => (h3Eq y).symm)
  have h3I : Integrable f3 := by
    let M_all := ML + ‖Complex.log (v - z₀) - Complex.log (v - conj z₀)‖
    apply (hBare.norm.const_mul M_all).mono' h3M
    exact ae_of_all _ fun y => by
      have hC : ‖rationalArmLogCut (D.graph.path y) v z₀‖ ≤ M_all := by
        rw [show rationalArmLogCut (D.graph.path y) v z₀ =
          (Complex.log (D.graph.path y - z₀) - Complex.log (D.graph.path y - conj z₀)) -
            (Complex.log (v - z₀) - Complex.log (v - conj z₀)) by unfold rationalArmLogCut; ring]
        exact (norm_sub_le _ _).trans (add_le_add_left (hMBL y) _)
      rw [h3Eq y, norm_neg, norm_mul, mul_comm M_all]
      exact mul_le_mul_of_nonneg_left hC (norm_nonneg (gBase y))
  have hPt (y : ℝ) : -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      (rationalArmLogCut (D.graph.path y) v R - rationalArmLogCut (D.graph.path y) v z₀) =
      f1 y + f2 y - f3 y := by
    dsimp only [f1, f2, f3, rationalArmLogCut]
    ring
  have hInt1 : ∫ y, f1 y = -(∫ y, D.graph.velocity y * (F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      (Complex.log (D.graph.path y - R) - Complex.log (D.graph.path y - conj R)))) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [f1]; ring)
  have hInt2 : ∫ y, f2 y = (∫ y, D.graph.velocity y * (deriv F (D.graph.path y) / (D.graph.path y - v))) *
      (Complex.log (v - R) - Complex.log (v - conj R)) := by
    rw [← integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole D.graph D.bounded_re
      D.velocity_measurable D.velocity_bound (dysonStartingPolynomial x) ht a v hAvoidV]
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [f2]; ring)
  dsimp only [nativePrincipalRationalGraphArm, dysonFiniteGraphInnerRemoteLogTransform,
    dysonGraphCountIntegrand, dysonUndampedPrincipalCutoffTransform, R, z₀, F]
  have hSplit : (∫ y, -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      (rationalArmLogCut (D.graph.path y) v R - rationalArmLogCut (D.graph.path y) v z₀)) =
      (∫ y, f1 y) + (∫ y, f2 y) - (∫ y, f3 y) := by
    rw [← integral_add h1I h2I, ← integral_sub (f := fun y => f1 y + f2 y) (g := f3) (h1I.add h2I) h3I]
    exact integral_congr_ae (ae_of_all _ hPt)
  change (F v)⁻¹ * (∫ y, -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      (rationalArmLogCut (D.graph.path y) v R - rationalArmLogCut (D.graph.path y) v z₀)) = _
  rw [hSplit, hInt1, hInt2]
  dsimp only [f3, F]
  ring

theorem DysonDescentGraphPhaseData.eventually_native_principal_rational_arm_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P ^ 10)⁻¹)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hZero₁ : S₁ 0 = stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0 = stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r, 0 < (S₁ r).im) (hUpper₂ : ∀ r, 0 < (S₂ r).im)
    (hPhase₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hPhase₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ)) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₁ v₁
    ∀ᶠ T : ℝ in atTop,
      ∀ (hTa : ra ≤ T) (hTb : rb ≤ T),
      let H₁ := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁
        (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP])).1 hTa
      let H₂ := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂
        (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP])).1 hTb
      ‖H₁.integral (nativePrincipalRationalGraphArm x t a D.graph H₂) -
        H₁.conjugate.integral (nativePrincipalRationalGraphArm x t a D.graph H₂)‖ ≤
        (9 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
  intro ra rb a
  let ε := (P ^ 2)⁻¹
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let κ₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let κ₂ := ‖dysonSaddleHessian x u₂ v₂‖
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hκ₁ : 0 < κ₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hκ₂ : 0 < κ₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hra, hScaleA⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrb, hScaleB⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < ra at hra; change 0 < rb at hrb
  change κ₁ * ra ^ 2 / 2 = ε at hScaleA
  change κ₂ * rb ^ 2 / 2 = ε at hScaleB
  let Z₁ := dysonRadialPhaseBranch S₁ hDiff₁.continuous κ₁
  let Z₂ := dysonRadialPhaseBranch S₂ hDiff₂.continuous κ₂
  have hZ₁ := dysonRadialPhaseBranch_properties x hv₁ S₁ hDiff₁.continuous hUpper₁ hPhase₁
  have hZ₂ := dysonRadialPhaseBranch_properties x hv₂ S₂ hDiff₂.continuous hUpper₂ hPhase₂
  have hZ₁E : Tendsto Z₁ (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0)) (𝓝 s₁) := by
    simpa only [hZero₁] using dysonRadialPhaseBranch_endpoint S₁ hDiff₁.continuous κ₁
  have hReal (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).re ≤ (dysonCriticalPhase x ht a).re := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).2
  have hImag (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).im = (dysonCriticalPhase x ht a).im := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).1
  have hAvoidZ₂ (q : ℝ) (hq : ε ≤ q) :
      (D.graph.path (positiveCurveExtension Z₂ s₂ q).im).re ≠
        (positiveCurveExtension Z₂ s₂ q).re := by
    have hq0 : 0 < q := hε.trans_le hq
    rw [positiveCurveExtension_of_pos Z₂ s₂ hq0]
    have hCrit : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₂ ⟨q, hq0⟩) =
        dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂) + (q : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      exact hZ₂.2 ⟨q, hq0⟩
    exact dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP1
      hN hT hInv hA hAP hX ha hb hShift D.graph hReal hImag hq (hZ₂.1 ⟨q, hq0⟩) hCrit
  have hSelfShift : |a - a| ≤ (10000 * P ^ 10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  have hAvoidZ₁ (f : Bool) (r : ℝ) (hr : ε < r) :
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r)).re := by
    have hr0 : 0 < r := hε.trans hr
    rw [positiveCurveExtension_of_pos Z₁ s₁ hr0]
    have hCrit : finiteDysonPhase t a x (Z₁ ⟨r, hr0⟩) = dysonCriticalPhase x ht a + (r : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      exact hZ₁.2 ⟨r, hr0⟩
    have hAv := dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₁ hMass₁ hMass₁ rfl rfl hP1
      hN hT hInv hA hAP hX ha ha hSelfShift D.graph hReal hImag hr.le (hZ₁.1 ⟨r, hr0⟩) hCrit
    cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true,
      Complex.conj_im, Complex.conj_re, D.reflection] using hAv
  let z₀ := positiveCurveExtension Z₂ s₂ ε
  have hz₀U : 0 < z₀.im := by
    dsimp only [z₀]; rw [positiveCurveExtension_of_pos Z₂ s₂ hε]; exact hZ₂.1 ⟨ε, hε⟩
  have hz₀P : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀ =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s₂ + (ε : ℂ) := by
    dsimp only [z₀]; rw [positiveCurveExtension_of_pos Z₂ s₂ hε]; exact hZ₂.2 ⟨ε, hε⟩
  have hCut (f : Bool) := D.undamped_principal_cutoff_slice_bound (hv₂ := hv₂) (hMass₂ := hMass₂) k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift Z₁ hZ₁.1 hZ₁.2 hZ₁E z₀ hz₀U (hAvoidZ₂ ε le_rfl) hz₀P f
  have hQTop : Tendsto (fun T : ℝ => κ₂ * T ^ 2 / 2) atTop atTop := by
    have hsq : Tendsto (fun T : ℝ => T ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
    exact (hsq.const_mul_atTop hκ₂).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hInner (f : Bool) := D.graph_inner_remote_endpoint_log_tendsto_zero_of_real_height_ends
    ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hSelfShift
    Z₁ hZ₁.1 hZ₁.2 hZ₁E (fun q : Ioi (0 : ℝ) => Z₂ q)
    (tendsto_abs_re_shifted_ascent_atTop x ht (dysonGraphEdge t x u₂ v₂) _ Z₂ hZ₂.1 hZ₂.2)
    (tendsto_shifted_dyson_ascent_height_zero x ht (dysonGraphEdge t x u₂ v₂) _ Z₂ hZ₂.1 hZ₂.2)
    a (Or.inl rfl) f
  have hOuter (f : Bool) := dyson_descentGraph_own_ascent_moving_endpoint_log_integral_tendsto_zero
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    D Z₂ Z₁ hZ₂.1 hZ₁.1 hZ₂.2 hZ₁.2 hZ₁E f
  let qMap : ℝ → Ioi (0 : ℝ) := fun T => ⟨max 1 (κ₂ * T ^ 2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))⟩
  have hQSub : Tendsto qMap atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hQTop.eventually_ge_atTop b.val] with T hT
    exact hT.trans (le_max_right _ _)
  have hInnerSmall (f : Bool) : ∀ᶠ T : ℝ in atTop,
      IntegrableOn (dysonGraphInnerRemoteLogPhaseKernel x t a a D.graph Z₁ s₁ (Z₂ (qMap T)) f) (Ioi ε) volume ∧
      (∫ r in Ioi ε, ‖dysonGraphInnerRemoteLogPhaseKernel x t a a D.graph Z₁ s₁ (Z₂ (qMap T)) f r‖) ≤ 1 / 4 := by
    have hLim := (hInner f).2.1.comp hQSub
    filter_upwards [hQSub.eventually (hInner f).1,
      (Metric.tendsto_nhds.mp hLim) (1 / 4) (by norm_num)] with T hI hM
    refine ⟨hI, ?_⟩
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hM
    exact hM.le
  have hOuterSmall (f : Bool) : ∀ᶠ T : ℝ in atTop,
      IntegrableOn (fun r => dysonGraphCountPhaseKernel x t a a D.graph Z₁ s₁ f r *
        (Complex.log (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r) - Z₂ (qMap T)) -
          Complex.log (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r) - conj (Z₂ (qMap T))))) (Ioi ε) volume ∧
      (∫ r in Ioi ε, ‖dysonGraphCountPhaseKernel x t a a D.graph Z₁ s₁ f r *
        (Complex.log (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r) - Z₂ (qMap T)) -
          Complex.log (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r) - conj (Z₂ (qMap T))))‖) ≤ 1 / 4 := by
    have hLim := (hOuter f).2.1.comp hQSub
    filter_upwards [hQSub.eventually (hOuter f).1,
      (Metric.tendsto_nhds.mp hLim) (1 / 4) (by norm_num)] with T hI hM
    refine ⟨hI, ?_⟩
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hM
    exact hM.le
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog5 : 1 ≤ (Real.log P) ^ 5 := one_le_pow₀ hLog
  filter_upwards [hQTop.eventually_ge_atTop 1,
    hInnerSmall false, hInnerSmall true, hOuterSmall false, hOuterSmall true] with T hQ1 hInF hInT hOutF hOutT
  intro hTa hTb H₁ H₂
  have hEqQ : (qMap T).val = κ₂ * T ^ 2 / 2 := max_eq_right hQ1
  have hOrdA : κ₁ * ra ^ 2 / 2 ≤ κ₁ * T ^ 2 / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hra.le (hra.trans_le hTa).le).mpr hTa) hκ₁.le) (by norm_num)
  have hOrdB : κ₂ * rb ^ 2 / 2 ≤ κ₂ * T ^ 2 / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hrb.le (hrb.trans_le hTb).le).mpr hTb) hκ₂.le) (by norm_num)
  have hU_eq : H₂.path (κ₂ * T ^ 2 / 2) = Z₂ (qMap T) := by
    change positiveCurveExtension Z₂ s₂ (κ₂ * T ^ 2 / 2) = Z₂ (qMap T)
    rw [← hEqQ]
    exact positiveCurveExtension_of_pos Z₂ s₂ (qMap T).prop
  have hL_eq : H₂.path (κ₂ * rb ^ 2 / 2) = z₀ := by
    simp only [H₂, dysonRadialAnnularPhaseArc_path, z₀, Z₂, κ₂, s₂, hScaleB]
  have hAvoidU : (D.graph.path (H₂.path (κ₂ * T ^ 2 / 2)).im).re ≠ (H₂.path (κ₂ * T ^ 2 / 2)).re := by
    simpa only [H₂, dysonRadialAnnularPhaseArc_path, Z₂, κ₂, s₂] using hAvoidZ₂ (κ₂ * T ^ 2 / 2) (hScaleB ▸ hOrdB)
  have hAvoidL : (D.graph.path (H₂.path (κ₂ * rb ^ 2 / 2)).im).re ≠ (H₂.path (κ₂ * rb ^ 2 / 2)).re := by
    rw [hL_eq]; exact hAvoidZ₂ ε le_rfl
  have hSub : Ioc (κ₁ * ra ^ 2 / 2) (κ₁ * T ^ 2 / 2) ⊆ Ioi ε := by
    rw [hScaleA]; exact fun _ hr => hr.1
  have hBranch (f : Bool) :
      ‖(if f then H₁.conjugate else H₁).integral (nativePrincipalRationalGraphArm x t a D.graph H₂)‖ ≤
        (4 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 + 1 / 2 := by
    let F_in := dysonGraphInnerRemoteLogPhaseKernel x t a a D.graph Z₁ s₁ (Z₂ (qMap T)) f
    let F_out := fun r => dysonGraphCountPhaseKernel x t a a D.graph Z₁ s₁ f r *
      (Complex.log (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r) - Z₂ (qMap T)) -
        Complex.log (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r) - conj (Z₂ (qMap T))))
    let F_cut := fun r => dysonConjugateIf f ((deriv (finiteDysonPhase t a x) (positiveCurveExtension Z₁ s₁ r))⁻¹) *
      dysonUndampedPrincipalCutoffTransform x t a D.graph z₀ (dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r))
    have hIn : IntegrableOn F_in (Ioi ε) volume ∧ (∫ r in Ioi ε, ‖F_in r‖) ≤ 1 / 4 := by
      cases f
      · exact hInF
      · exact hInT
    have hOut : IntegrableOn F_out (Ioi ε) volume ∧ (∫ r in Ioi ε, ‖F_out r‖) ≤ 1 / 4 := by
      cases f
      · exact hOutF
      · exact hOutT
    have hC := hCut f
    have hAllI : IntegrableOn (fun r => -F_in r + F_out r - F_cut r) (Ioc (κ₁ * ra ^ 2 / 2) (κ₁ * T ^ 2 / 2)) volume :=
      IntegrableOn.mono_set ((hIn.1.neg.add hOut.1).sub hC.1) hSub
    have hEqInt : (if f then H₁.conjugate else H₁).integral (nativePrincipalRationalGraphArm x t a D.graph H₂) =
        ∫ r in Ioc (κ₁ * ra ^ 2 / 2) (κ₁ * T ^ 2 / 2), (-F_in r + F_out r - F_cut r) := by
      unfold DysonContourArc.integral
      rw [intervalIntegral.integral_of_le hOrdA]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrε : ε < r := hSub hr
      have hVeq : (if f then H₁.conjugate else H₁).path r = dysonConjugateIf f (positiveCurveExtension Z₁ s₁ r) := by
        cases f <;> rfl
      have hVelEq : (if f then H₁.conjugate else H₁).velocity r =
          dysonConjugateIf f ((deriv (finiteDysonPhase t a x) (positiveCurveExtension Z₁ s₁ r))⁻¹) := by
        cases f <;> simp only [H₁, DysonContourArc.conjugate, dysonRadialAnnularPhaseArc_velocity,
          dysonConjugateIf, Bool.false_eq_true, if_false, if_true, a, Z₁, κ₁, s₁]
      dsimp only
      rw [hVeq, hVelEq, nativePrincipalRationalGraphArm_eq_remote_sub_cutoff D H₂ _ (hAvoidZ₁ f r hrε) hAvoidL hAvoidU,
        hU_eq, hL_eq]
      dsimp only [F_in, F_out, F_cut, dysonGraphInnerRemoteLogPhaseKernel, dysonFiniteGraphInnerRemoteLogTransform,
        dysonGraphCountPhaseKernel]
      ring
    rw [hEqInt]
    have hTri : ‖∫ r in Ioc (κ₁ * ra ^ 2 / 2) (κ₁ * T ^ 2 / 2), (-F_in r + F_out r - F_cut r)‖ ≤
        ∫ r in Ioc (κ₁ * ra ^ 2 / 2) (κ₁ * T ^ 2 / 2), (‖F_in r‖ + ‖F_out r‖ + ‖F_cut r‖) := by
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_ae hAllI.norm (IntegrableOn.mono_set ((hIn.1.norm.add hOut.1.norm).add hC.1.norm) hSub)
      exact ae_of_all _ fun r => by
        calc
          ‖-F_in r + F_out r - F_cut r‖ ≤ ‖-F_in r + F_out r‖ + ‖F_cut r‖ := norm_sub_le _ _
          _ ≤ ‖-F_in r‖ + ‖F_out r‖ + ‖F_cut r‖ := add_le_add_left (norm_add_le _ _) _
          _ = ‖F_in r‖ + ‖F_out r‖ + ‖F_cut r‖ := by rw [norm_neg]
    have hMono : (∫ r in Ioc (κ₁ * ra ^ 2 / 2) (κ₁ * T ^ 2 / 2), (‖F_in r‖ + ‖F_out r‖ + ‖F_cut r‖)) ≤
        ∫ r in Ioi ε, (‖F_in r‖ + ‖F_out r‖ + ‖F_cut r‖) :=
      setIntegral_mono_set ((hIn.1.norm.add hOut.1.norm).add hC.1.norm)
        (ae_of_all _ fun r => by positivity) (ae_of_all _ fun _ hmem => hSub hmem)
    have hSplitSum : (∫ r in Ioi ε, (‖F_in r‖ + ‖F_out r‖ + ‖F_cut r‖)) =
        (∫ r in Ioi ε, ‖F_in r‖) + (∫ r in Ioi ε, ‖F_out r‖) + (∫ r in Ioi ε, ‖F_cut r‖) := by
      rw [integral_add (f := fun r => ‖F_in r‖ + ‖F_out r‖) (g := fun r => ‖F_cut r‖)
          (hIn.1.norm.add hOut.1.norm) hC.1.norm,
        integral_add (f := fun r => ‖F_in r‖) (g := fun r => ‖F_out r‖) hIn.1.norm hOut.1.norm]
    have hCB := hC.2
    linarith only [hTri, hMono, hSplitSum, hIn.2, hOut.2, hCB]
  have hB0 := hBranch false
  have hB1 := hBranch true
  simp only [Bool.false_eq_true, if_false, if_true] at hB0 hB1
  exact (norm_sub_le _ _).trans (by nlinarith only [hB0, hB1, hLog5])

end
end AggarwalHuang
