import AggarwalHuang.DysonOffDiagonalFarCornersBound
import AggarwalHuang.DysonCappedOneColorFarSelfBound
import AggarwalHuang.DysonFarStripGaussianExactBound
import AggarwalHuang.DysonFarVerticalStripGaussianBound
import AggarwalHuang.DysonSourceFirstCapFullWindowNativeLimit
import AggarwalHuang.DysonSourceSecondCapFullWindowNativeLimit
import AggarwalHuang.DysonCapCorners
import AggarwalHuang.DysonCappedCombinedCovarianceData
import AggarwalHuang.DysonBoundedVelocityReflectedBranchReciprocity
import AggarwalHuang.DysonCappedLeftBranchEndpointData
import AggarwalHuang.DysonCappedRightBranchEndpointData
import AggarwalHuang.DysonCappedDistinctAscentCauchy
import AggarwalHuang.DysonCappedFarVelocityBound
import AggarwalHuang.DysonCappedColoredBranchCorrection
import AggarwalHuang.DysonCappedGraphResidueKernels
import AggarwalHuang.DysonGraphCountSourceReflection
import AggarwalHuang.DysonNativeProductSubarcIntegrability
import AggarwalHuang.DysonAffineProductIntegrability
import AggarwalHuang.DysonMixedRadialNineIntegral
import AggarwalHuang.DysonFiniteRightCrossReflection

/-! # Uniform bounds for the diagonal far corners `(0,0) + (2,2)` and all four far corners -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem rationalArmLogCut_of_real (w v : ℂ) (r : ℝ) :
    rationalArmLogCut w v (r : ℂ) = 0 := by
  unfold rationalArmLogCut
  simp only [Complex.conj_ofReal]
  ring

theorem exponentialArmLogCut_of_real (δ : ℝ) (w v : ℂ) (r : ℝ) :
    exponentialArmLogCut δ w v (r : ℂ) = 0 := by
  unfold exponentialArmLogCut
  simp only [Complex.conj_ofReal]
  ring

/-- Helper: quadratic Gaussian decay beats any polynomial × linear exponential as `U → -∞`. -/
private theorem tendsto_poly_exp_quadratic_neg_atBot {t a c₁ c₂ c₃ : ℝ} (ht : 0 < t) :
    Tendsto (fun U : ℝ => (c₁ + c₂ * |U|) * Real.exp (c₃ * |U| + (1 - (U - a) ^ 2) / (2 * t)))
      atBot (𝓝 0) := by
  have hQuad : Tendsto (fun U : ℝ => (U - a) ^ 2 / (4 * t)) atBot atTop := by
    have hNeg : Tendsto (fun U : ℝ => -(U - a)) atBot atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := -a)))
    have hSq : Tendsto (fun U : ℝ => (-(U - a)) ^ 2 / (4 * t)) atBot atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hNeg).atTop_div_const (by positivity)
    simpa only [neg_sq] using hSq
  have hExpZero : Tendsto (fun U : ℝ => Real.exp (-((U - a) ^ 2 / (4 * t)))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hQuad)
  have hDom : ∀ᶠ U : ℝ in atBot,
      ‖(c₁ + c₂ * |U|) * Real.exp (c₃ * |U| + (1 - (U - a) ^ 2) / (2 * t))‖ ≤
        Real.exp (-((U - a) ^ 2 / (4 * t))) := by
    let K : ℝ := |c₁| + |c₂| + |c₃| + 1 / (2 * t) + 1
    have hK0 : 0 ≤ K := by dsimp only [K]; positivity
    filter_upwards [eventually_le_atBot (-(4 * t * (4 * K + 1) + 2 * |a| + 2))] with U hU
    have hUNeg : U ≤ 0 := by
      have h0 : 0 ≤ 4 * t * (4 * K + 1) + 2 * |a| + 2 := by positivity
      linarith only [hU, h0]
    have hAbsU : |U| = -U := abs_of_nonpos hUNeg
    have haLe : a ≤ |a| := le_abs_self a
    have haGe : -|a| ≤ a := neg_abs_le a
    have hUa1 : 1 ≤ -(U - a) := by
      have h0 : 0 ≤ 4 * t * (4 * K + 1) := by positivity
      linarith only [hU, h0, haGe, abs_nonneg a]
    have hU2 : |U| ≤ 2 * -(U - a) := by
      rw [hAbsU]
      have h0 : 0 ≤ 4 * t * (4 * K + 1) := by positivity
      linarith only [hU, h0, haLe, haGe, abs_nonneg a]
    have hUaBig : 4 * t * (4 * K) ≤ -(U - a) := by
      have h0 : 0 ≤ 4 * t := by positivity
      linarith only [hU, h0, haGe, abs_nonneg a]
    have hLin : |c₁| + |c₂| * |U| + |c₃| * |U| + 1 / (2 * t) ≤ 4 * K * -(U - a) := by
      have h1 : |c₁| + 1 / (2 * t) ≤ K := by dsimp only [K]; linarith only [abs_nonneg c₂, abs_nonneg c₃]
      have h2 : |c₂| + |c₃| ≤ K := by dsimp only [K]; linarith only [abs_nonneg c₁, (by positivity : 0 ≤ 1 / (2 * t))]
      have h3 : (|c₂| + |c₃|) * |U| ≤ K * (2 * -(U - a)) :=
        mul_le_mul h2 hU2 (abs_nonneg U) hK0
      have h4 : K ≤ K * -(U - a) := by nlinarith only [hK0, hUa1]
      nlinarith only [h1, h3, h4, hK0, hUa1]
    have hQuadDom : |c₁| + |c₂| * |U| + |c₃| * |U| + 1 / (2 * t) ≤ (U - a) ^ 2 / (4 * t) := by
      refine hLin.trans ?_
      rw [le_div_iff₀ (by positivity : 0 < 4 * t)]
      have hSq : (-(U - a)) ^ 2 = (U - a) ^ 2 := neg_sq _
      have hMul := mul_le_mul_of_nonneg_right hUaBig (by linarith only [hUa1] : 0 ≤ -(U - a))
      nlinarith only [hMul, hSq]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hPolyExp : abs (c₁ + c₂ * |U|) ≤ Real.exp (|c₁| + |c₂| * |U|) := by
      have h1 : abs (c₁ + c₂ * |U|) ≤ |c₁| + |c₂| * |U| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_abs])
      exact h1.trans (by linarith only [Real.add_one_le_exp (|c₁| + |c₂| * |U|)])
    calc
      abs (c₁ + c₂ * |U|) * Real.exp (c₃ * |U| + (1 - (U - a) ^ 2) / (2 * t))
        ≤ Real.exp (|c₁| + |c₂| * |U|) * Real.exp (|c₃| * |U| + (1 - (U - a) ^ 2) / (2 * t)) :=
          mul_le_mul hPolyExp (Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_right (le_abs_self c₃) (abs_nonneg U)
            linarith only [this])) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((|c₁| + |c₂| * |U| + |c₃| * |U| + 1 / (2 * t)) - (U - a) ^ 2 / (2 * t)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((U - a) ^ 2 / (4 * t))) := by
          apply Real.exp_le_exp.mpr
          have hSplit : (U - a) ^ 2 / (2 * t) = (U - a) ^ 2 / (4 * t) + (U - a) ^ 2 / (4 * t) := by ring
          linarith only [hQuadDom, hSplit]
  exact squeeze_zero_norm' hDom hExpZero

/-- Helper: the vertical-cap height `(S (-T)).im` tends to `0` as `T → ∞`. -/
private theorem tendsto_left_radial_im_zero {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (_hMass : dysonHeightMass x u v = t⁻¹)
    (S : ℝ → ℂ) (hCont : Continuous S) (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * r ^ 2 / 2 : ℝ) : ℂ)) :
    Tendsto (fun T : ℝ => (S (-T)).im) atTop (𝓝 0) := by
  let b := dysonGraphEdge t x u v
  let SRev : ℝ → ℂ := fun r => S (-r)
  let κ := ‖dysonSaddleHessian x u v‖
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hProps := dysonRadialPhaseBranch_properties x hv SRev (hCont.comp continuous_neg)
    (fun r => hUpper (-r)) (fun r => by simpa only [SRev, neg_sq] using hPhase (-r))
  let Z := dysonRadialPhaseBranch SRev (hCont.comp continuous_neg) κ
  have hH := tendsto_shifted_dyson_ascent_height_zero x ht b
    (finiteDysonPhase t b x (stieltjesSpectralPoint u v)) Z hProps.1 hProps.2
  have hLin : Tendsto (fun T : ℝ => κ * T ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hκ).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hQ : Tendsto (fun T : ℝ => (⟨max (κ * T ^ 2 / 2) 1,
      mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))⟩ : Ioi (0 : ℝ))) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hLin.eventually_ge_atTop (max M.val 1))
    exact Filter.eventually_atTop.mpr ⟨max T₀ 1, fun T hT =>
      (le_max_left M.val 1).trans ((hT₀ T ((le_max_left T₀ 1).trans hT)).trans (le_max_left _ _))⟩
  refine (hH.comp hQ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLin.eventually_ge_atTop 1] with T hT0 hT1
  have hMax : max (κ * T ^ 2 / 2) 1 = κ * T ^ 2 / 2 := max_eq_left hT1
  have hAt : Z ⟨max (κ * T ^ 2 / 2) 1, mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))⟩ = S (-T) := by
    have h1 : (⟨max (κ * T ^ 2 / 2) 1, mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))⟩ : Ioi (0 : ℝ)) =
        ⟨κ * T ^ 2 / 2, mem_Ioi.mpr (by positivity)⟩ := Subtype.ext hMax
    rw [h1]
    exact dysonRadialPhaseBranch_at_quadratic SRev (hCont.comp continuous_neg) hκ hT0
  dsimp only [Function.comp_apply]
  rw [hAt]

/-- Vertical-cap contribution of the undamped fixed-cutoff principal transform tends to `0` as `T → ∞`. -/
theorem DysonDescentGraphPhaseData.vertical_cap_undamped_fixed_cutoff_principal_tendsto_zero {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hSource : ∀ i, |x i| ≤ A)
    (S : ℝ → ℂ) (hCont : Continuous S) (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot)
    (z₀ : ℂ) (hAvoidZ₀ : (D.graph.path z₀.im).re ≠ z₀.re)
    (e : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let capPath := fun T q => verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T - 1) (-T) q)
    let capVel := fun T => dysonConjugateIf e (((S (-T)).im : ℂ) * I)
    Tendsto (fun T : ℝ => ∫ q in (-T - 1)..(-T),
      capVel T * dysonUndampedPrincipalCutoffTransform x t a D.graph z₀ (dysonConjugateIf e (capPath T q)))
      atTop (𝓝 0) := by
  intro a capPath capVel
  have hLeftT : Tendsto (fun T : ℝ => (S (-T)).re) atTop atBot := hLeft.comp tendsto_neg_atTop_atBot
  have hImT : Tendsto (fun T : ℝ => (S (-T)).im) atTop (𝓝 0) :=
    tendsto_left_radial_im_zero x ht hv₂ hMass₂ S hCont hUpper hPhase
  obtain ⟨ML, _, hML⟩ := norm_reflected_log_diff_bounded_on_verticalGraph D.graph D.bounded_re D.reflection hAvoidZ₀
  have hGraphA : Integrable (fun y => D.graph.velocity y *
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path y)) volume := by
    have h := D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht a ((D.realBound + 1 : ℝ) : ℂ) (by
        have h1 := (abs_le.mp (D.bounded_re ((D.realBound + 1 : ℝ) : ℂ).im)).2
        simp only [Complex.ofReal_re]; linarith only [h1]) 0
    simpa only [pow_zero, div_one] using h
  let CA := ∫ y, ‖D.graph.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path y)‖
  let R₀ : ℝ := max (max (|A| + 1) (D.realBound + 1)) (max (‖z₀‖ + 1) (|a| + 1))
  have hEvFar : ∀ᶠ T : ℝ in atTop, (S (-T)).re ≤ -R₀ ∧ (S (-T)).im ≤ 1 :=
    (hLeftT.eventually_le_atBot (-R₀)).and (hImT.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hUndampBound : ∀ᶠ T : ℝ in atTop,
      ‖∫ q in (-T - 1)..(-T),
        capVel T * dysonUndampedPrincipalCutoffTransform x t a D.graph z₀ (dysonConjugateIf e (capPath T q))‖ ≤
        (CA * (ML + 2 * (1 + ‖z₀‖ + Real.pi)) + (2 * CA) * |(S (-T)).re|) *
          Real.exp (0 * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := by
    filter_upwards [hEvFar] with T ⟨hU, hH⟩
    have hOrd : -T - 1 ≤ -T := by linarith
    have hDistA : A + 1 ≤ |(S (-T)).re| := by
      have h1 : |A| + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
      linarith only [hU, h1, le_abs_self A, neg_le_abs (S (-T)).re]
    have hDistG : D.realBound + 1 ≤ -(S (-T)).re := by
      have h1 : D.realBound + 1 ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
      linarith only [hU, h1]
    have hDistZ : ‖z₀‖ + 1 ≤ |(S (-T)).re| := by
      have h1 : ‖z₀‖ + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
      linarith only [hU, h1, neg_le_abs (S (-T)).re]
    have hVelNorm : ‖capVel T‖ ≤ 1 := by
      dsimp only [capVel]
      rw [norm_dysonConjugateIf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hUpper (-T)),
        Complex.norm_I, mul_one]
      exact hH
    have hPt (q : ℝ) (hq : q ∈ uIoc (-T - 1) (-T)) :
        ‖capVel T * dysonUndampedPrincipalCutoffTransform x t a D.graph z₀ (dysonConjugateIf e (capPath T q))‖ ≤
          (CA * (ML + 2 * (1 + ‖z₀‖ + Real.pi)) + (2 * CA) * |(S (-T)).re|) *
            Real.exp (0 * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := by
      rw [uIoc_of_le hOrd] at hq
      let y := affineIntervalParameter 0 (S (-T)).im (-T - 1) (-T) q
      have hyMem : y ∈ Icc 0 (S (-T)).im := by
        have := affineIntervalParameter_mapsTo_uIcc (a := 0) (b := (S (-T)).im) (by linarith : -T - 1 < -T) ⟨hq.1.le, hq.2⟩
        rwa [uIcc_of_le (hUpper (-T)).le] at this
      have hyAbs : |y| ≤ 1 := by rw [abs_of_nonneg hyMem.1]; exact hyMem.2.trans hH
      let v := dysonConjugateIf e (verticalLinePoint (S (-T)).re y)
      have hInvB : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v)⁻¹‖ ≤
          Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := by
        have hC : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v)⁻¹‖ =
            ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (verticalLinePoint (S (-T)).re y))⁻¹‖ := by
          cases e
          · rfl
          · simp only [v, dysonConjugateIf, if_true, gaussianInverseHeatIntegrand_dyson_conj, norm_inv, Complex.norm_conj]
        rw [hC]
        exact norm_inverse_gaussian_dyson_far_strip_sharp_le x ht a (S (-T)).re A y hSource hDistA hyAbs
      have hWDist (w : ℝ) : 1 ≤ ‖D.graph.path w - v‖ := by
        have h1 := (abs_le.mp (D.bounded_re w)).1
        have hvRe : v.re = (S (-T)).re := by cases e <;> simp [v, dysonConjugateIf, verticalLinePoint]
        have hRe : 1 ≤ (D.graph.path w - v).re := by
          rw [Complex.sub_re, hvRe]; linarith only [h1, hDistG]
        exact hRe.trans (Complex.re_le_norm _)
      have hLogV : ‖Complex.log (v - z₀) - Complex.log (v - conj z₀)‖ ≤ 2 * (|(S (-T)).re| + 1 + ‖z₀‖ + Real.pi) := by
        have h1 := norm_complex_log_reflected_vertical_sub_le (S (-T)).re y z₀ hyAbs hDistZ e false
        have h2 := norm_complex_log_reflected_vertical_sub_le (S (-T)).re y z₀ hyAbs hDistZ e true
        simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true] at h1 h2
        change ‖Complex.log (v - z₀)‖ ≤ _ at h1
        change ‖Complex.log (v - conj z₀)‖ ≤ _ at h2
        exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
      have hIntB : ‖∫ w, -D.graph.velocity w * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path w) /
            (D.graph.path w - v) ^ 2 * rationalArmLogCut (D.graph.path w) v z₀‖ ≤
          CA * (ML + 2 * (|(S (-T)).re| + 1 + ‖z₀‖ + Real.pi)) := by
        have hDom (w : ℝ) : ‖-D.graph.velocity w *
            gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path w) /
              (D.graph.path w - v) ^ 2 * rationalArmLogCut (D.graph.path w) v z₀‖ ≤
            ‖D.graph.velocity w * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path w)‖ *
              (ML + 2 * (|(S (-T)).re| + 1 + ‖z₀‖ + Real.pi)) := by
          have hCutB : ‖rationalArmLogCut (D.graph.path w) v z₀‖ ≤ ML + 2 * (|(S (-T)).re| + 1 + ‖z₀‖ + Real.pi) := by
            rw [show rationalArmLogCut (D.graph.path w) v z₀ =
              (Complex.log (D.graph.path w - z₀) - Complex.log (D.graph.path w - conj z₀)) -
              (Complex.log (v - z₀) - Complex.log (v - conj z₀)) by unfold rationalArmLogCut; ring]
            exact (norm_sub_le _ _).trans (add_le_add (hML w) hLogV)
          rw [norm_mul, norm_div, neg_mul, norm_neg, norm_pow]
          have hSq : 1 ≤ ‖D.graph.path w - v‖ ^ 2 := one_le_pow₀ (hWDist w)
          have hDiv : ‖D.graph.velocity w * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path w)‖ /
              ‖D.graph.path w - v‖ ^ 2 ≤
              ‖D.graph.velocity w * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path w)‖ :=
            div_le_self (norm_nonneg _) hSq
          exact mul_le_mul hDiv hCutB (norm_nonneg _) (norm_nonneg _)
        have hI' : Integrable (fun w => -D.graph.velocity w *
            gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path w) /
              (D.graph.path w - v) ^ 2 * rationalArmLogCut (D.graph.path w) v z₀) volume := by
          have hMeas : AEStronglyMeasurable (fun w => -D.graph.velocity w *
              gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path w) /
                (D.graph.path w - v) ^ 2 * rationalArmLogCut (D.graph.path w) v z₀) volume := by
            have hF : Measurable (fun w : ℂ => gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w /
                (w - v) ^ 2 * rationalArmLogCut w v z₀) := by
              have hG : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a) :=
                (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
              unfold rationalArmLogCut; fun_prop
            have hM := D.velocity_measurable.neg.mul (hF.comp D.graph.continuous_path.measurable).aestronglyMeasurable
            exact hM.congr (ae_of_all _ fun w => by
              dsimp only [Pi.neg_apply, Pi.mul_apply, Function.comp_apply]; ring)
          exact (hGraphA.norm.mul_const _).mono' hMeas (ae_of_all _ hDom)
        apply (norm_integral_le_integral_norm _).trans
        exact (integral_mono hI'.norm (hGraphA.norm.mul_const _) hDom).trans_eq (integral_mul_const _ _)
      change ‖capVel T * dysonUndampedPrincipalCutoffTransform x t a D.graph z₀ v‖ ≤ _
      rw [norm_mul, dysonUndampedPrincipalCutoffTransform, norm_mul]
      have hProd := mul_le_mul hVelNorm
        (mul_le_mul hInvB hIntB (norm_nonneg _) (Real.exp_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      refine hProd.trans_eq ?_
      simp only [zero_mul, zero_add]; ring
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hPt
    refine hInt.trans_eq ?_
    rw [show |-T - (-T - 1)| = (1 : ℝ) by norm_num, mul_one]
  exact squeeze_zero_norm' hUndampBound ((tendsto_poly_exp_quadratic_neg_atBot ht).comp hLeftT)

/-- Vertical-cap contribution of the damped fixed-cutoff principal transform tends to `0` as `T → ∞`. -/
theorem DysonDescentGraphPhaseData.vertical_cap_damped_fixed_cutoff_principal_tendsto_zero {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hSource : ∀ i, |x i| ≤ A)
    (S : ℝ → ℂ) (hCont : Continuous S) (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot)
    (z₀ : ℂ) (hAvoidZ₀ : (D.graph.path z₀.im).re ≠ z₀.re)
    (e : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let capPath := fun T q => verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T - 1) (-T) q)
    let capVel := fun T => dysonConjugateIf e (((S (-T)).im : ℂ) * I)
    Tendsto (fun T : ℝ => ∫ q in (-T - 1)..(-T),
      capVel T * dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ (dysonConjugateIf e (capPath T q)))
      atTop (𝓝 0) := by
  intro a b capPath capVel
  let δ := (a - b) / t
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hLeftT : Tendsto (fun T : ℝ => (S (-T)).re) atTop atBot := hLeft.comp tendsto_neg_atTop_atBot
  have hImT : Tendsto (fun T : ℝ => (S (-T)).im) atTop (𝓝 0) :=
    tendsto_left_radial_im_zero x ht hv₂ hMass₂ S hCont hUpper hPhase
  obtain ⟨ME, hME0, hME⟩ := norm_reflected_exponentialLogPrimitive_diff_bounded_on_verticalGraph D.graph
    D.bounded_re D.reflection hδ hAvoidZ₀
  have hGraphA : Integrable (fun y => D.graph.velocity y *
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path y)) volume := by
    have h := D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht a ((D.realBound + 1 : ℝ) : ℂ) (by
        have h1 := (abs_le.mp (D.bounded_re ((D.realBound + 1 : ℝ) : ℂ).im)).2
        simp only [Complex.ofReal_re]; linarith only [h1]) 0
    simpa only [pow_zero, div_one] using h
  have hGraphB : Integrable (fun y => D.graph.velocity y *
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (D.graph.path y)) volume := by
    have h := D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht b ((D.realBound + 1 : ℝ) : ℂ) (by
        have h1 := (abs_le.mp (D.bounded_re ((D.realBound + 1 : ℝ) : ℂ).im)).2
        simp only [Complex.ofReal_re]; linarith only [h1]) 0
    simpa only [pow_zero, div_one] using h
  let CA := ∫ y, ‖D.graph.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (D.graph.path y)‖
  let CB := ∫ y, ‖D.graph.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (D.graph.path y)‖
  have hCA0 : 0 ≤ CA := integral_nonneg fun _ => norm_nonneg _
  have hCB0 : 0 ≤ CB := integral_nonneg fun _ => norm_nonneg _
  let R₀ : ℝ := max (max (|A| + 1) (D.realBound + 1)) (max (‖z₀‖ + 1) (|a| + |b| + 1))
  have hEvFar : ∀ᶠ T : ℝ in atTop, (S (-T)).re ≤ -R₀ ∧ (S (-T)).im ≤ 1 :=
    (hLeftT.eventually_le_atBot (-R₀)).and (hImT.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  -- Damped bound
  have hDampBound : ∀ᶠ T : ℝ in atTop,
      ‖∫ q in (-T - 1)..(-T),
        capVel T * dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ (dysonConjugateIf e (capPath T q))‖ ≤
        (CB * ME + CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)) +
          (2 * CA) * |(S (-T)).re|) *
          (Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - b) ^ 2) / (2 * t)) +
           Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t))) := by
    filter_upwards [hEvFar] with T ⟨hU, hH⟩
    have hOrd : -T - 1 ≤ -T := by linarith
    have hDistA : A + 1 ≤ |(S (-T)).re| := by
      have h1 : |A| + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
      linarith only [hU, h1, le_abs_self A, neg_le_abs (S (-T)).re]
    have hDistG : D.realBound + 1 ≤ -(S (-T)).re := by
      have h1 : D.realBound + 1 ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
      linarith only [hU, h1]
    have hDistZ : ‖z₀‖ + 1 ≤ |(S (-T)).re| := by
      have h1 : ‖z₀‖ + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
      linarith only [hU, h1, neg_le_abs (S (-T)).re]
    have hVelNorm : ‖capVel T‖ ≤ 1 := by
      dsimp only [capVel]
      rw [norm_dysonConjugateIf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hUpper (-T)),
        Complex.norm_I, mul_one]
      exact hH
    have hPt (q : ℝ) (hq : q ∈ uIoc (-T - 1) (-T)) :
        ‖capVel T * dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ (dysonConjugateIf e (capPath T q))‖ ≤
          (CB * ME + CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)) +
            (2 * CA) * |(S (-T)).re|) *
            (Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - b) ^ 2) / (2 * t)) +
             Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t))) := by
      rw [uIoc_of_le hOrd] at hq
      let y := affineIntervalParameter 0 (S (-T)).im (-T - 1) (-T) q
      have hyMem : y ∈ Icc 0 (S (-T)).im := by
        have := affineIntervalParameter_mapsTo_uIcc (a := 0) (b := (S (-T)).im) (by linarith : -T - 1 < -T) ⟨hq.1.le, hq.2⟩
        rwa [uIcc_of_le (hUpper (-T)).le] at this
      have hyAbs : |y| ≤ 1 := by rw [abs_of_nonneg hyMem.1]; exact hyMem.2.trans hH
      let v := dysonConjugateIf e (verticalLinePoint (S (-T)).re y)
      have hvRe : v.re = (S (-T)).re := by cases e <;> simp [v, dysonConjugateIf, verticalLinePoint]
      have hvNodes : ∀ i, v ≠ (x i : ℂ) := fun i he => by
        have h1 := congrArg Complex.re he
        rw [hvRe, Complex.ofReal_re] at h1
        have h2 := abs_le.mp (hSource i)
        have h3 : |A| + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
        linarith only [h1, h2.1, hU, h3, le_abs_self A]
      have hAvV : (D.graph.path v.im).re ≠ v.re := by
        have h1 := (abs_le.mp (D.bounded_re v.im)).1
        linarith only [h1, hDistG, hvRe]
      have hInvB (E : ℝ) : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E v)⁻¹‖ ≤
          Real.exp ((1 - ((S (-T)).re - E) ^ 2) / (2 * t)) := by
        have hC : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E v)⁻¹‖ =
            ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (verticalLinePoint (S (-T)).re y))⁻¹‖ := by
          cases e
          · rfl
          · simp only [v, dysonConjugateIf, if_true, gaussianInverseHeatIntegrand_dyson_conj, norm_inv, Complex.norm_conj]
        rw [hC]
        exact norm_inverse_gaussian_dyson_far_strip_sharp_le x ht E (S (-T)).re A y hSource hDistA hyAbs
      have hWDist (w : ℝ) : 1 ≤ ‖D.graph.path w - v‖ := by
        have h1 := (abs_le.mp (D.bounded_re w)).1
        have hRe : 1 ≤ (D.graph.path w - v).re := by
          rw [Complex.sub_re, hvRe]; linarith only [h1, hDistG]
        exact hRe.trans (Complex.re_le_norm _)
      let EV : ℂ := exponentialLogPrimitive ((δ : ℂ) * (v - z₀)) -
        exponentialLogPrimitive ((δ : ℂ) * (v - conj z₀))
      have hvNe : v ≠ z₀ ∧ v ≠ conj z₀ := by
        constructor <;> intro he <;> have h1 := congrArg Complex.re he <;> rw [hvRe] at h1
        · have h2 := Complex.abs_re_le_norm z₀
          have h3 : ‖z₀‖ + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
          linarith only [h1, (abs_le.mp h2).1, hU, h3]
        · rw [Complex.conj_re] at h1
          have h2 := Complex.abs_re_le_norm z₀
          have h3 : ‖z₀‖ + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
          linarith only [h1, (abs_le.mp h2).1, hU, h3]
      have hEVB : ‖EV‖ ≤ 2 * (|(S (-T)).re| + 1 + ‖z₀‖ + Real.pi) +
          2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|) * Real.exp (δ * |(S (-T)).re|) := by
        have hSplit : EV = (Complex.log (v - z₀) - Complex.log (v - conj z₀)) +
            (exponentialLogRemainder ((δ : ℂ) * (v - z₀)) - exponentialLogRemainder ((δ : ℂ) * (v - conj z₀))) := by
          dsimp only [EV, exponentialLogPrimitive]
          rw [show Complex.log ((δ : ℂ) * (v - z₀)) + exponentialLogRemainder ((δ : ℂ) * (v - z₀)) -
              (Complex.log ((δ : ℂ) * (v - conj z₀)) + exponentialLogRemainder ((δ : ℂ) * (v - conj z₀))) =
              (Complex.log ((δ : ℂ) * (v - z₀)) - Complex.log ((δ : ℂ) * (v - conj z₀))) +
              (exponentialLogRemainder ((δ : ℂ) * (v - z₀)) -
                exponentialLogRemainder ((δ : ℂ) * (v - conj z₀))) by ring,
            complex_log_pos_mul_sub_eq hδ (sub_ne_zero.mpr hvNe.1) (sub_ne_zero.mpr hvNe.2)]
        have hLogV : ‖Complex.log (v - z₀) - Complex.log (v - conj z₀)‖ ≤ 2 * (|(S (-T)).re| + 1 + ‖z₀‖ + Real.pi) := by
          have h1 := norm_complex_log_reflected_vertical_sub_le (S (-T)).re y z₀ hyAbs hDistZ e false
          have h2 := norm_complex_log_reflected_vertical_sub_le (S (-T)).re y z₀ hyAbs hDistZ e true
          simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true] at h1 h2
          change ‖Complex.log (v - z₀)‖ ≤ _ at h1
          change ‖Complex.log (v - conj z₀)‖ ≤ _ at h2
          exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
        let K := δ * (|(S (-T)).re| + |z₀.re|)
        have hK0 : 0 ≤ K := by dsimp only [K]; positivity
        have hRe1 : -K ≤ ((δ : ℂ) * (v - z₀)).re := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, hvRe]
          have h1 := (abs_le.mp (le_refl |(S (-T)).re|)).1
          have h2 := (abs_le.mp (le_refl |z₀.re|)).2
          dsimp only [K]; nlinarith only [hδ, h1, h2]
        have hRe2 : -K ≤ ((δ : ℂ) * (v - conj z₀)).re := by
          simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.sub_re, Complex.conj_re, hvRe] using hRe1
        have hRem := norm_exponentialLogRemainder_sub_le_of_re_lower hK0 hRe1 hRe2
        have hD : ‖(δ : ℂ) * (v - z₀) - (δ : ℂ) * (v - conj z₀)‖ = 2 * δ * |z₀.im| := by
          rw [show (δ : ℂ) * (v - z₀) - (δ : ℂ) * (v - conj z₀) = (δ : ℂ) * (conj z₀ - z₀) by ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_conj_sub_self]; ring
        rw [hD, show K = δ * |z₀.re| + δ * |(S (-T)).re| by dsimp only [K]; ring, Real.exp_add] at hRem
        rw [hSplit]
        exact (norm_add_le _ _).trans (add_le_add hLogV (hRem.trans_eq (by ring)))
      -- Bound `dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ v` via the two-color split
      have hDampB : ‖dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ v‖ ≤
          CB * ME * Real.exp ((1 - ((S (-T)).re - b) ^ 2) / (2 * t)) +
            CA * ‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := by
        let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
        let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
        have hI := D.integrable_damped_exponentialArmLogCut_on_graph hOrder z₀ v hvNodes hAvV hAvoidZ₀
        have hI' : Integrable (fun w => Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb v)⁻¹ *
            (-D.graph.velocity w * Fa (D.graph.path w) / (D.graph.path w - v) ^ 2 *
              exponentialArmLogCut δ (D.graph.path w) v z₀)) volume :=
          (hI.congr (ae_of_all _ fun w => by ring)).const_mul _
        have hDom : ∀ᵐ w : ℝ ∂volume,
            ‖Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb v)⁻¹ *
              (-D.graph.velocity w * Fa (D.graph.path w) / (D.graph.path w - v) ^ 2 *
                exponentialArmLogCut δ (D.graph.path w) v z₀)‖ ≤
            ‖D.graph.velocity w * Fb (D.graph.path w)‖ * (ME * Real.exp ((1 - ((S (-T)).re - b) ^ 2) / (2 * t))) +
            ‖D.graph.velocity w * Fa (D.graph.path w)‖ * (‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t))) := by
          filter_upwards [ae_iff.mpr (by simp : volume {w : ℝ | ¬ w ≠ 0} = 0)] with w hw
          have hwNodes : ∀ i, D.graph.path w ≠ (x i : ℂ) := fun i he =>
            hw (by have := congrArg Complex.im he; rwa [D.graph.im_path, Complex.ofReal_im] at this)
          have hTwo := dyson_normalized_exponential_cut_eq_two_original_colors x ht a b hwNodes hvNodes z₀
          have hEq : Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb v)⁻¹ *
              (-D.graph.velocity w * Fa (D.graph.path w) / (D.graph.path w - v) ^ 2 *
                exponentialArmLogCut δ (D.graph.path w) v z₀) =
              -(D.graph.velocity w * Fb (D.graph.path w) / (D.graph.path w - v) ^ 2 * (Fb v)⁻¹ *
                (exponentialLogPrimitive ((δ : ℂ) * (D.graph.path w - z₀)) -
                  exponentialLogPrimitive ((δ : ℂ) * (D.graph.path w - conj z₀)))) +
              (D.graph.velocity w * Fa (D.graph.path w) / (D.graph.path w - v) ^ 2 * (Fa v)⁻¹ * EV) := by
            have h1 : (Fa (D.graph.path w) / Fb v * Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ))) *
                exponentialArmLogCut δ (D.graph.path w) v z₀ =
                (Fb (D.graph.path w) / Fb v) *
                  (exponentialLogPrimitive ((δ : ℂ) * (D.graph.path w - z₀)) -
                    exponentialLogPrimitive ((δ : ℂ) * (D.graph.path w - conj z₀))) -
                (Fa (D.graph.path w) / Fa v) * EV := hTwo
            calc
              _ = -(D.graph.velocity w / (D.graph.path w - v) ^ 2) *
                  ((Fa (D.graph.path w) / Fb v * Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ))) *
                    exponentialArmLogCut δ (D.graph.path w) v z₀) := by ring
              _ = _ := by rw [h1]; ring
          rw [hEq]
          have hSq : 1 ≤ ‖D.graph.path w - v‖ ^ 2 := one_le_pow₀ (hWDist w)
          have hB1 : ‖-(D.graph.velocity w * Fb (D.graph.path w) / (D.graph.path w - v) ^ 2 * (Fb v)⁻¹ *
              (exponentialLogPrimitive ((δ : ℂ) * (D.graph.path w - z₀)) -
                exponentialLogPrimitive ((δ : ℂ) * (D.graph.path w - conj z₀))))‖ ≤
              ‖D.graph.velocity w * Fb (D.graph.path w)‖ * (ME * Real.exp ((1 - ((S (-T)).re - b) ^ 2) / (2 * t))) := by
            rw [norm_neg, norm_mul, norm_mul, norm_div, norm_pow]
            have hD := div_le_self (norm_nonneg (D.graph.velocity w * Fb (D.graph.path w))) hSq
            have hP := mul_le_mul (mul_le_mul hD (hInvB b) (norm_nonneg _) (norm_nonneg _)) (hME w)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
            exact hP.trans_eq (by ring)
          have hB2 : ‖D.graph.velocity w * Fa (D.graph.path w) / (D.graph.path w - v) ^ 2 * (Fa v)⁻¹ * EV‖ ≤
              ‖D.graph.velocity w * Fa (D.graph.path w)‖ * (‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t))) := by
            rw [norm_mul, norm_mul, norm_div, norm_pow]
            have hD := div_le_self (norm_nonneg (D.graph.velocity w * Fa (D.graph.path w))) hSq
            have hP := mul_le_mul_of_nonneg_right (mul_le_mul hD (hInvB a) (norm_nonneg _) (norm_nonneg _))
              (norm_nonneg EV)
            exact hP.trans_eq (by ring)
          exact (norm_add_le _ _).trans (add_le_add hB1 hB2)
        dsimp only [dysonDampedPrincipalCutoffTransform]
        rw [← integral_const_mul]
        apply (norm_integral_le_integral_norm _).trans
        have hMaj := (hGraphB.norm.mul_const (ME * Real.exp ((1 - ((S (-T)).re - b) ^ 2) / (2 * t)))).add
          (hGraphA.norm.mul_const (‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t))))
        have hM := integral_mono_ae hI'.norm hMaj hDom
        have hAddEq : (∫ w, (‖D.graph.velocity w * Fb (D.graph.path w)‖ *
              (ME * Real.exp ((1 - ((S (-T)).re - b) ^ 2) / (2 * t))) +
            ‖D.graph.velocity w * Fa (D.graph.path w)‖ *
              (‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t))))) =
            CB * (ME * Real.exp ((1 - ((S (-T)).re - b) ^ 2) / (2 * t))) +
            CA * (‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t))) := by
          rw [integral_add (hGraphB.norm.mul_const _) (hGraphA.norm.mul_const _),
            integral_mul_const, integral_mul_const]
        exact (hM.trans_eq hAddEq).trans_eq (by ring)
      change ‖capVel T * dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ v‖ ≤ _
      rw [norm_mul]
      have h1 : 1 ≤ Real.exp (δ * |(S (-T)).re|) := Real.one_le_exp (by positivity)
      have hEB : Real.exp ((1 - ((S (-T)).re - b) ^ 2) / (2 * t)) ≤
          Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - b) ^ 2) / (2 * t)) :=
        Real.exp_le_exp.mpr (by linarith only [(by positivity : 0 ≤ δ * |(S (-T)).re|)])
      have hEA : Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)) ≤
          Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t)) :=
        Real.exp_le_exp.mpr (by linarith only [(by positivity : 0 ≤ δ * |(S (-T)).re|)])
      have hEVMul : ‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)) ≤
          (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|) + 2 * |(S (-T)).re|) *
            Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := by
        have h1' := mul_le_mul_of_nonneg_right hEVB (Real.exp_nonneg ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)))
        have hEqA : Real.exp (δ * |(S (-T)).re|) * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)) =
            Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := (Real.exp_add _ _).symm
        have hC1 : 0 ≤ 2 * (|(S (-T)).re| + 1 + ‖z₀‖ + Real.pi) := by positivity
        have hP1 := mul_le_mul_of_nonneg_left hEA hC1
        have hP2 : 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|) * Real.exp (δ * |(S (-T)).re|) *
            Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)) =
            2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|) *
              Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := by
          rw [mul_assoc _ (Real.exp (δ * |(S (-T)).re|)), hEqA]
        linarith only [h1', hP1, hP2]
      have hTotal : ‖dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ v‖ ≤
          (CB * ME + CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)) +
            (2 * CA) * |(S (-T)).re|) *
            (Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - b) ^ 2) / (2 * t)) +
             Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t))) := by
        have hT1 := mul_le_mul_of_nonneg_left hEB (mul_nonneg hCB0 hME0)
        have hT2 := mul_le_mul_of_nonneg_left hEVMul hCA0
        have hE10 : 0 ≤ Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - b) ^ 2) / (2 * t)) := Real.exp_nonneg _
        have hE20 : 0 ≤ Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := Real.exp_nonneg _
        have hC10 : 0 ≤ CB * ME := mul_nonneg hCB0 hME0
        have hC20 : 0 ≤ CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)) +
            2 * CA * |(S (-T)).re| :=
          add_nonneg
            (mul_nonneg hCA0 (add_nonneg
              (mul_nonneg zero_le_two (add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) Real.pi_pos.le))
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hδ.le) (abs_nonneg _)) (Real.exp_nonneg _))))
            (mul_nonneg (mul_nonneg zero_le_two hCA0) (abs_nonneg _))
        have hTerm1 : CB * ME * Real.exp ((1 - ((S (-T)).re - b) ^ 2) / (2 * t)) ≤
            CB * ME * (Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - b) ^ 2) / (2 * t)) +
              Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t))) :=
          hT1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE20) hC10)
        have hTerm2 : CA * ‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)) ≤
            (CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)) +
              2 * CA * |(S (-T)).re|) *
            (Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - b) ^ 2) / (2 * t)) +
              Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t))) := by
          have hLHS : CA * ‖EV‖ * Real.exp ((1 - ((S (-T)).re - a) ^ 2) / (2 * t)) ≤
              (CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)) +
                2 * CA * |(S (-T)).re|) *
              Real.exp (δ * |(S (-T)).re| + (1 - ((S (-T)).re - a) ^ 2) / (2 * t)) := by
            linarith only [hT2]
          exact hLHS.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hE10) hC20)
        linarith only [hDampB, hTerm1, hTerm2]
      exact (mul_le_mul hVelNorm hTotal (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hPt
    refine hInt.trans_eq ?_
    rw [show |-T - (-T - 1)| = (1 : ℝ) by norm_num, mul_one]
  have hSumZero : Tendsto (fun U : ℝ =>
      (CB * ME + CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)) +
        (2 * CA) * |U|) *
        (Real.exp (δ * |U| + (1 - (U - b) ^ 2) / (2 * t)) +
         Real.exp (δ * |U| + (1 - (U - a) ^ 2) / (2 * t)))) atBot (𝓝 0) := by
    have h1 := tendsto_poly_exp_quadratic_neg_atBot (t := t) (a := b)
      (c₁ := CB * ME + CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)))
      (c₂ := 2 * CA) (c₃ := δ) ht
    have h2 := tendsto_poly_exp_quadratic_neg_atBot (t := t) (a := a)
      (c₁ := CB * ME + CA * (2 * (1 + ‖z₀‖ + Real.pi) + 2 * δ * |z₀.im| * Real.exp (δ * |z₀.re|)))
      (c₂ := 2 * CA) (c₃ := δ) ht
    simpa only [mul_add, add_zero] using h1.add h2
  exact squeeze_zero_norm' hDampBound (hSumZero.comp hLeftT)

/-- Exact principal + branch decomposition for ANY two bounded-velocity capped left arcs. -/
theorem dyson_capped_left_graph_residue_eq_principal_add_branch {n : ℕ}
    (x : Fin n → ℝ) {t a b cL l₁ u₁ l₂ u₂ B M : ℝ}
    (ht : 0 < t) (hOrder : b < a) (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂)
    (GA GB : VerticalGraph)
    (hBA : ∀ y, |(GA.path y).re| ≤ B) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y, ‖GA.velocity y‖ ≤ M) (hReflectA : ∀ y, GA.path (-y) = conj (GA.path y))
    (hReflectB : ∀ y, GB.path (-y) = conj (GB.path y))
    (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hUB : ∃ K : ℝ, ∀ᵐ q : ℝ ∂volume.restrict (Icc l₁ u₁), ‖U.velocity q‖ ≤ K)
    (hVB : ∃ K : ℝ, ∀ᵐ r : ℝ ∂volume.restrict (Icc l₂ u₂), ‖V.velocity r‖ ≤ K)
    (hNodesU : ∀ q ∈ Icc l₁ u₁, ∀ i, U.path q ≠ (x i : ℂ))
    (hNodesV : ∀ r ∈ Icc l₂ u₂, ∀ i, V.path r ≠ (x i : ℂ))
    (hLineU : ∀ q ∈ Icc l₁ u₁, cL < (U.path q).re)
    (hLineV : ∀ r ∈ Icc l₂ u₂, cL < (V.path r).re)
    (hLeftUA : ∀ q ∈ Icc l₁ u₁, (U.path q).re < (GA.path (U.path q).im).re)
    (hLeftUB : ∀ q ∈ Icc l₁ u₁, (U.path q).re < (GB.path (U.path q).im).re)
    (hLeftVA : ∀ r ∈ Icc l₂ u₂, (V.path r).re < (GA.path (V.path r).im).re)
    (hLeftVB : ∀ r ∈ Icc l₂ u₂, (V.path r).re < (GB.path (V.path r).im).re)
    (hCauchy : ∀ e f : Bool, Integrable (fun p : ℝ × ℝ =>
      (dysonConjugateIf e (U.path p.1) - dysonConjugateIf f (V.path p.2))⁻¹)
      ((volume.restrict (Icc l₁ u₁)).prod (volume.restrict (Icc l₂ u₂))))
    (hAvoidV : ∀ e f : Bool, ∀ᵐ r ∂volume.restrict (Icc l₂ u₂),
      ∀ q ∈ Icc l₁ u₁, dysonConjugateIf e (U.path q) ≠ dysonConjugateIf f (V.path r))
    (hAvoidU : ∀ e f : Bool, ∀ᵐ q ∂volume.restrict (Icc l₁ u₁),
      ∀ r ∈ Icc l₂ u₂, dysonConjugateIf e (U.path q) ≠ dysonConjugateIf f (V.path r))
    (hNoPair : ∀ e f : Bool, ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc l₁ u₁)).prod (volume.restrict (Icc l₂ u₂)),
      dysonConjugateIf e (U.path p.1) ≠ dysonConjugateIf f (V.path p.2))
    (hLog : ∀ e f : Bool,
      let X := if e then U.conjugate else U
      let Y := if f then V.conjugate else V
      let H := dysonGraphCountIntegrand x t a GA
      IntervalIntegrable (fun r => Y.velocity r * (H (Y.path r) *
        (Complex.log (Y.path r - X.path u₁) - Complex.log (Y.path r - X.path l₁)))) volume l₂ u₂ ∧
      IntervalIntegrable (fun q => X.velocity q * (H (X.path q) *
        (Complex.log (X.path q - Y.path u₂) - Complex.log (X.path q - Y.path l₂)))) volume l₁ u₁) :
    let K := dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL
    (∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) K)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) ∧
    (∀ f : Bool, IntervalIntegrable (fun r => (if f then V.conjugate else V).velocity r *
      nativePrincipalRationalGraphArm x t a GA U ((if f then V.conjugate else V).path r)) volume l₂ u₂) ∧
    (∀ e : Bool, IntervalIntegrable (fun q => (if e then U.conjugate else U).velocity q *
      nativePrincipalExponentialGraphArm x t a b GA V ((if e then U.conjugate else U).path q)) volume l₁ u₁) ∧
    nativeFourReflectedDoubleIntegral U V K =
      -(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
        (nativeOriginalColoredPrincipalPair x t a b GA U V +
          nativeOriginalColoredBranchCorrectionPair x t a b GA U V) := by
  intro K
  obtain ⟨dU, hdU, hGU⟩ := exists_pos_dist_verticalGraph_of_strict_side GA h₁ U hBA hMA
    (fun q hq => Or.inl (hLeftUA q hq))
  obtain ⟨dV, hdV, hGV⟩ := exists_pos_dist_verticalGraph_of_strict_side GA h₂ V hBA hMA
    (fun r hr => Or.inl (hLeftVA r hr))
  obtain ⟨KU, hKU⟩ := hUB
  obtain ⟨KV, hKV⟩ := hVB
  let MU := max KU 0
  let MV := max KV 0
  have hMU0 : 0 ≤ MU := le_max_right _ _
  have hMV0 : 0 ≤ MV := le_max_right _ _
  have hKUM : ∀ᵐ q ∂volume.restrict (Icc l₁ u₁), ‖U.velocity q‖ ≤ MU :=
    hKU.mono fun _ h => h.trans (le_max_left _ _)
  have hKVM : ∀ᵐ r ∂volume.restrict (Icc l₂ u₂), ‖V.velocity r‖ ≤ MV :=
    hKV.mono fun _ h => h.trans (le_max_left _ _)
  have hInvVCont : ContinuousOn
      (fun r => (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (V.path r))⁻¹) (Icc l₂ u₂) :=
    ((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.comp_continuousOn V.continuousOn_path).inv₀
      fun r hr => gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a (V.path r) (hNodesV r hr)
  have hInvUCont : ContinuousOn
      (fun q => (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (U.path q))⁻¹) (Icc l₁ u₁) :=
    ((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.comp_continuousOn U.continuousOn_path).inv₀
      fun q hq => gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b (U.path q) (hNodesU q hq)
  obtain ⟨MFa, hMFa⟩ := isCompact_Icc.exists_bound_of_continuousOn hInvVCont
  obtain ⟨MFb, hMFb⟩ := isCompact_Icc.exists_bound_of_continuousOn hInvUCont
  have hMFa0 : 0 ≤ MFa := (norm_nonneg _).trans (hMFa l₂ ⟨le_rfl, h₂⟩)
  have hMFb0 : 0 ≤ MFb := (norm_nonneg _).trans (hMFb l₁ ⟨le_rfl, h₁⟩)
  let δ := (a - b) / t
  have hExpCont : ContinuousOn (fun r => Complex.exp ((δ : ℂ) * V.path r)) (Icc l₂ u₂) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul V.continuousOn_path)
  obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn hExpCont
  have hME0 : 0 ≤ ME := (norm_nonneg _).trans (hME l₂ ⟨le_rfl, h₂⟩)
  have hGraphBase : Integrable (fun y => GA.velocity y *
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (GA.path y)) volume := by
    have h := GA.integrable_gaussian_div_pole hBA hVA hMA (dysonStartingPolynomial x) ht a
      ((B + 1 : ℝ) : ℂ) (by
        have h1 := (abs_le.mp (hBA (((B + 1 : ℝ) : ℂ)).im)).2; simp only [Complex.ofReal_re]; linarith only [h1]) 0
    simpa only [pow_zero, div_one] using h
  let CG := ∫ y, ‖GA.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (GA.path y)‖
  have hCG0 : 0 ≤ CG := integral_nonneg fun _ => norm_nonneg _
  have hGDistConj (e : Bool) {z : ℂ} {d : ℝ} (h : ∀ y, d ≤ ‖GA.path y - z‖) (y : ℝ) :
      d ≤ ‖GA.path y - dysonConjugateIf e z‖ := by
    cases e
    · exact h y
    · have h1 := h (-y)
      have hEq : GA.path y - conj z = conj (GA.path (-y) - z) := by
        rw [map_sub, ← hReflectA (-y), neg_neg]
      simpa only [dysonConjugateIf, if_true, hEq, Complex.norm_conj] using h1
  have hTwoPoleBound (e f : Bool) (q : ℝ) (hq : q ∈ Icc l₁ u₁) (r : ℝ) (hr : r ∈ Icc l₂ u₂)
      (hNe : dysonConjugateIf e (U.path q) ≠ dysonConjugateIf f (V.path r)) :
      ‖gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a
        (dysonConjugateIf e (U.path q)) (dysonConjugateIf f (V.path r))‖ ≤ CG / (dU * dV) := by
    unfold gaussianTwoPoleGraphIntegral
    apply (norm_integral_le_integral_norm _).trans
    have hDom (y : ℝ) :
        ‖GA.velocity y * (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (GA.path y) /
          ((GA.path y - dysonConjugateIf e (U.path q)) * (GA.path y - dysonConjugateIf f (V.path r))))‖ ≤
        ‖GA.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (GA.path y)‖ / (dU * dV) := by
      rw [← mul_div_assoc, norm_div, norm_mul (GA.path y - _) (GA.path y - _)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hdU hdV)
        (mul_le_mul (hGDistConj e (hGU q hq) y) (hGDistConj f (hGV r hr) y) hdV.le (norm_nonneg _))
    have hAvU : (GA.path (dysonConjugateIf e (U.path q)).im).re ≠ (dysonConjugateIf e (U.path q)).re := by
      cases e
      · exact (hLeftUA q hq).ne'
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, hReflectA, Complex.conj_re] using (hLeftUA q hq).ne'
    have hAvV : (GA.path (dysonConjugateIf f (V.path r)).im).re ≠ (dysonConjugateIf f (V.path r)).re := by
      cases f
      · exact (hLeftVA r hr).ne'
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, hReflectA, Complex.conj_re] using (hLeftVA r hr).ne'
    have hInt := (GA.integrable_gaussian_twoPole hBA hVA hMA (dysonStartingPolynomial x) ht a _ _ hAvU hAvV hNe).norm
    exact (integral_mono hInt (hGraphBase.norm.div_const _) hDom).trans_eq (integral_div _ _)
  have hNormInvConj (E : ℝ) (e : Bool) (z : ℂ) :
      ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e z))⁻¹‖ =
        ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹‖ := by
    cases e
    · rfl
    · simp only [dysonConjugateIf, if_true, gaussianInverseHeatIntegrand_dyson_conj, norm_inv, Complex.norm_conj]
  have hNormExpConj (f : Bool) (z : ℂ) :
      ‖Complex.exp ((δ : ℂ) * dysonConjugateIf f z)‖ = ‖Complex.exp ((δ : ℂ) * z)‖ := by
    cases f
    · rfl
    · simp only [dysonConjugateIf, if_true, Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
  have hVelM {c d : ℝ} (_hcd : c ≤ d) (W : DysonContourArc c d) (e : Bool) :
      AEMeasurable (if e then W.conjugate else W).velocity (volume.restrict (Ioc c d)) := by
    have h1 : AEStronglyMeasurable W.velocity (volume.restrict (Ioc c d)) :=
      W.intervalIntegrable_velocity.aestronglyMeasurable
    cases e
    · exact h1.aemeasurable
    · exact Complex.continuous_conj.measurable.comp_aemeasurable h1.aemeasurable
  have hPathM {c d : ℝ} (W : DysonContourArc c d) (e : Bool) :
      AEMeasurable (if e then W.conjugate else W).path (volume.restrict (Ioc c d)) :=
    ((if e then W.conjugate else W).continuousOn_path.aemeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hMeasRat : Measurable (fun z : ℂ × ℂ => dysonRationalGraphCrossKernel x t a GA z.1 z.2) := by
    unfold dysonRationalGraphCrossKernel
    have h1 : Measurable (fun z : ℂ × ℂ =>
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z.2)⁻¹) :=
      ((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable.comp measurable_snd).inv
    exact (h1.mul (measurable_gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a)).div
      (measurable_fst.sub measurable_snd)
  have hMeasExp : Measurable (fun z : ℂ × ℂ => dysonExponentialGraphCrossKernel x t a b GA z.1 z.2) := by
    unfold dysonExponentialGraphCrossKernel
    have h1 : Measurable (fun z : ℂ × ℂ =>
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z.2)⁻¹) :=
      ((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable.comp measurable_snd).inv
    have h2 : Measurable (fun z : ℂ × ℂ => Complex.exp ((((a - b) / t : ℝ) : ℂ) * z.1)) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)
    exact (((measurable_const.mul h1).mul h2).mul
      (measurable_gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a)).div
      (measurable_fst.sub measurable_snd)
  have hSubUV : (volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)) ≤
      (volume.restrict (Icc l₁ u₁)).prod (volume.restrict (Icc l₂ u₂)) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl
  -- Joint integrability of `dysonRationalGraphCrossKernel` on `U × V`
  have hRInt (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V)
      (dysonRationalGraphCrossKernel x t a GA))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) := by
    let CR : ℝ := MU * MV * (MFa * (CG / (dU * dV)))
    have hDomI : Integrable (fun p : ℝ × ℝ => CR * ‖(dysonConjugateIf e (U.path p.1) -
        dysonConjugateIf f (V.path p.2))⁻¹‖)
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) :=
      ((hCauchy e f).mono_measure hSubUV).norm.const_mul CR
    have hPairM : AEMeasurable (fun p : ℝ × ℝ =>
        ((if e then U.conjugate else U).path p.1, (if f then V.conjugate else V).path p.2))
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) :=
      ((hPathM U e).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        ((hPathM V f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hVelProdM : AEMeasurable (fun p : ℝ × ℝ =>
        (if e then U.conjugate else U).velocity p.1 * (if f then V.conjugate else V).velocity p.2)
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) :=
      ((hVelM h₁ U e).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        ((hVelM h₂ V f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    refine hDomI.mono' (hVelProdM.mul (hMeasRat.comp_aemeasurable hPairM)).aestronglyMeasurable ?_
    have hMem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)),
        p ∈ Ioc l₁ u₁ ×ˢ Ioc l₂ u₂ := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    have hV1AE : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)),
        ‖U.velocity p.1‖ ≤ MU :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hKUM)
    have hV2AE : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)),
        ‖V.velocity p.2‖ ≤ MV :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hKVM)
    have hNeAE : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)),
        dysonConjugateIf e (U.path p.1) ≠ dysonConjugateIf f (V.path p.2) :=
      ae_mono hSubUV (hNoPair e f)
    filter_upwards [hMem, hV1AE, hV2AE, hNeAE] with p hp hV1 hV2 hNe
    have hq : p.1 ∈ Icc l₁ u₁ := ⟨hp.1.1.le, hp.1.2⟩
    have hr : p.2 ∈ Icc l₂ u₂ := ⟨hp.2.1.le, hp.2.2⟩
    have hP1 : (if e then U.conjugate else U).path p.1 = dysonConjugateIf e (U.path p.1) := by cases e <;> rfl
    have hP2 : (if f then V.conjugate else V).path p.2 = dysonConjugateIf f (V.path p.2) := by cases f <;> rfl
    have hV1' : ‖(if e then U.conjugate else U).velocity p.1‖ ≤ MU := by
      cases e; · exact hV1
      · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hV1
    have hV2' : ‖(if f then V.conjugate else V).velocity p.2‖ ≤ MV := by
      cases f; · exact hV2
      · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hV2
    dsimp only [dysonNativeProductKernel, dysonRationalGraphCrossKernel]
    rw [hP1, hP2, norm_mul, norm_mul, norm_div, norm_mul, hNormInvConj, div_eq_mul_inv, ← norm_inv]
    have hTP := hTwoPoleBound e f p.1 hq p.2 hr hNe
    have hKer : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (V.path p.2))⁻¹‖ *
        ‖gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a
          (dysonConjugateIf e (U.path p.1)) (dysonConjugateIf f (V.path p.2))‖ ≤
        MFa * (CG / (dU * dV)) := mul_le_mul (hMFa p.2 hr) hTP (norm_nonneg _) hMFa0
    have hP := mul_le_mul (mul_le_mul hV1' hV2' (norm_nonneg _) hMU0)
      (mul_le_mul_of_nonneg_right hKer
        (norm_nonneg (dysonConjugateIf e (U.path p.1) - dysonConjugateIf f (V.path p.2))⁻¹))
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      (mul_nonneg hMU0 hMV0)
    exact hP.trans_eq (by dsimp only [CR]; ring)
  -- Joint integrability of `dysonExponentialGraphCrossKernel` on `V × U`
  have hEInt (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then V.conjugate else V) (if f then U.conjugate else U)
      (dysonExponentialGraphCrossKernel x t a b GA))
      ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁))) := by
    let cE := ‖Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ))‖
    let CE : ℝ := MV * MU * (cE * MFb * ME * (CG / (dU * dV)))
    have hCauchySwap : Integrable (fun p : ℝ × ℝ =>
        (dysonConjugateIf e (V.path p.1) - dysonConjugateIf f (U.path p.2))⁻¹)
        ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁))) := by
      have h := ((hCauchy f e).mono_measure hSubUV).swap.neg
      exact h.congr (ae_of_all _ fun p => by
        change -(dysonConjugateIf f (U.path p.2) - dysonConjugateIf e (V.path p.1))⁻¹ = _
        rw [← inv_neg, neg_sub])
    have hDomI : Integrable (fun p : ℝ × ℝ => CE * ‖(dysonConjugateIf e (V.path p.1) -
        dysonConjugateIf f (U.path p.2))⁻¹‖)
        ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁))) :=
      hCauchySwap.norm.const_mul CE
    have hPairM : AEMeasurable (fun p : ℝ × ℝ =>
        ((if e then V.conjugate else V).path p.1, (if f then U.conjugate else U).path p.2))
        ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁))) :=
      ((hPathM V e).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        ((hPathM U f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hVelProdM : AEMeasurable (fun p : ℝ × ℝ =>
        (if e then V.conjugate else V).velocity p.1 * (if f then U.conjugate else U).velocity p.2)
        ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁))) :=
      ((hVelM h₂ V e).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        ((hVelM h₁ U f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    refine hDomI.mono' (hVelProdM.mul (hMeasExp.comp_aemeasurable hPairM)).aestronglyMeasurable ?_
    have hMem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁)),
        p ∈ Ioc l₂ u₂ ×ˢ Ioc l₁ u₁ := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    have hV1AE : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁)),
        ‖V.velocity p.1‖ ≤ MV :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hKVM)
    have hV2AE : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁)),
        ‖U.velocity p.2‖ ≤ MU :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hKUM)
    have hNeAE : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁)),
        dysonConjugateIf f (U.path p.2) ≠ dysonConjugateIf e (V.path p.1) :=
      (Measure.measurePreserving_swap (μ := volume.restrict (Ioc l₂ u₂))
        (ν := volume.restrict (Ioc l₁ u₁))).quasiMeasurePreserving.ae (ae_mono hSubUV (hNoPair f e))
    filter_upwards [hMem, hV1AE, hV2AE, hNeAE] with p hp hV1 hV2 hNe
    have hr : p.1 ∈ Icc l₂ u₂ := ⟨hp.1.1.le, hp.1.2⟩
    have hq : p.2 ∈ Icc l₁ u₁ := ⟨hp.2.1.le, hp.2.2⟩
    have hP1 : (if e then V.conjugate else V).path p.1 = dysonConjugateIf e (V.path p.1) := by cases e <;> rfl
    have hP2 : (if f then U.conjugate else U).path p.2 = dysonConjugateIf f (U.path p.2) := by cases f <;> rfl
    have hV1' : ‖(if e then V.conjugate else V).velocity p.1‖ ≤ MV := by
      cases e; · exact hV1
      · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hV1
    have hV2' : ‖(if f then U.conjugate else U).velocity p.2‖ ≤ MU := by
      cases f; · exact hV2
      · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hV2
    dsimp only [dysonNativeProductKernel, dysonExponentialGraphCrossKernel]
    rw [hP1, hP2, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul,
      hNormInvConj, hNormExpConj, div_eq_mul_inv, ← norm_inv,
      gaussianTwoPoleGraphIntegral_swap GA (dysonStartingPolynomial x) t a]
    have hTP := hTwoPoleBound f e p.2 hq p.1 hr hNe
    have hNum : cE * ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (U.path p.2))⁻¹‖ *
        ‖Complex.exp ((δ : ℂ) * V.path p.1)‖ *
        ‖gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a
          (dysonConjugateIf f (U.path p.2)) (dysonConjugateIf e (V.path p.1))‖ ≤
        cE * MFb * ME * (CG / (dU * dV)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMFb p.2 hq) (norm_nonneg _)) (hME p.1 hr)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) hMFb0)) hTP (norm_nonneg _)
        (mul_nonneg (mul_nonneg (norm_nonneg _) hMFb0) hME0)
    have hP := mul_le_mul (mul_le_mul hV1' hV2' (norm_nonneg _) hMV0)
      (mul_le_mul_of_nonneg_right hNum
        (norm_nonneg (dysonConjugateIf e (V.path p.1) - dysonConjugateIf f (U.path p.2))⁻¹))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
      (mul_nonneg hMV0 hMU0)
    exact hP.trans_eq (by dsimp only [CE]; ring)
  -- Express `K` as `-(2πi t^2) * (Ra(z₁, z₂) + Ea(z₂, z₁))` on `U × V`
  have hNodeConj (w : ℂ) (e : Bool) (h : ∀ i, w ≠ (x i : ℂ)) (i : Fin n) :
      dysonConjugateIf e w ≠ (x i : ℂ) := by
    cases e; · exact h i
    · intro he; apply h i
      have hC := congrArg conj he
      simpa only [dysonConjugateIf, if_true, Complex.conj_conj, Complex.conj_ofReal] using hC
  have hKEq (e f : Bool) : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))),
      K ((if e then U.conjugate else U).path p.1) ((if f then V.conjugate else V).path p.2) =
        (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2) *
          (dysonRationalGraphCrossKernel x t a GA
              ((if e then U.conjugate else U).path p.1) ((if f then V.conjugate else V).path p.2) +
            dysonExponentialGraphCrossKernel x t a b GA
              ((if f then V.conjugate else V).path p.2) ((if e then U.conjugate else U).path p.1)) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hq : p.1 ∈ Icc l₁ u₁ := ⟨hp.1.1.le, hp.1.2⟩
    have hr : p.2 ∈ Icc l₂ u₂ := ⟨hp.2.1.le, hp.2.2⟩
    have hP1 : (if e then U.conjugate else U).path p.1 = dysonConjugateIf e (U.path p.1) := by cases e <;> rfl
    have hP2 : (if f then V.conjugate else V).path p.2 = dysonConjugateIf f (V.path p.2) := by cases f <;> rfl
    rw [hP1, hP2]
    dsimp only [K]
    rw [dysonCovarianceGraphResidueCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cL _ _
      (hNodeConj _ e (hNodesU p.1 hq)) (hNodeConj _ f (hNodesV p.2 hr))
      (by simpa only [re_dysonConjugateIf] using hLineU p.1 hq)
      (by simpa only [re_dysonConjugateIf] using hLineV p.2 hr)]
    have hCutU : ¬(GB.path (dysonConjugateIf e (U.path p.1)).im).re < (dysonConjugateIf e (U.path p.1)).re := by
      apply not_lt_of_ge
      cases e
      · exact (hLeftUB p.1 hq).le
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, hReflectB, Complex.conj_re] using (hLeftUB p.1 hq).le
    have hCutV : ¬(GB.path (dysonConjugateIf f (V.path p.2)).im).re < (dysonConjugateIf f (V.path p.2)).re := by
      apply not_lt_of_ge
      cases f
      · exact (hLeftVB p.2 hr).le
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, hReflectB, Complex.conj_re] using (hLeftVB p.2 hr).le
    rw [if_neg hCutU, if_neg hCutV, mul_one, mul_one]
  have hPairEq := nativeFourReflectedDoubleIntegral_eq_original_colored_pair_of_ae x t a b GA U V h₁ h₂
    K (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2) hRInt hEInt hKEq
  -- Prove `IntervalIntegrable` of the branch correction terms via `native_branch_defect_reciprocity_finite_of_bounded_velocity_and_log_integrable`
  let H := dysonGraphCountIntegrand x t a GA
  have hHU (e : Bool) : ContinuousOn H ((if e then U.conjugate else U).path '' Icc l₁ u₁) :=
    continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht a GA hBA hVA hMA hReflectA U
      hNodesU (fun q hq => (hLeftUA q hq).ne') e
  have hHV (f : Bool) : ContinuousOn H ((if f then V.conjugate else V).path '' Icc l₂ u₂) :=
    continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht a GA hBA hVA hMA hReflectA V
      hNodesV (fun r hr => (hLeftVA r hr).ne') f
  have hUB_b (e : Bool) : ∃ B' : ℝ, ∀ᵐ q : ℝ ∂volume.restrict (Icc l₁ u₁),
      ‖(if e then U.conjugate else U).velocity q‖ ≤ B' := by
    refine ⟨MU, hKUM.mono fun q hq => ?_⟩
    cases e; · exact hq
    · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hq
  have hVB_b (f : Bool) : ∃ B' : ℝ, ∀ᵐ r : ℝ ∂volume.restrict (Icc l₂ u₂),
      ‖(if f then V.conjugate else V).velocity r‖ ≤ B' := by
    refine ⟨MV, hKVM.mono fun r hr => ?_⟩
    cases f; · exact hr
    · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hr
  have hRec (e f : Bool) := native_branch_defect_reciprocity_finite_of_bounded_velocity_and_log_integrable
    h₁ h₂ (if e then U.conjugate else U) (if f then V.conjugate else V)
    (hUB_b e) (hVB_b f) H (hHU e) (hHV f)
    (by
      convert hCauchy e f using 1
      funext p; cases e <;> cases f <;> rfl)
    (by
      filter_upwards [hNoPair e f] with p hp
      cases e <;> cases f <;> exact hp)
    (hLog e f).1 (hLog e f).2
  -- Split rational inner slices on `V` and `V.conjugate`
  have hRatSlice (f : Bool) :
      IntervalIntegrable (fun r => (if f then V.conjugate else V).velocity r *
        nativePrincipalRationalGraphArm x t a GA U ((if f then V.conjugate else V).path r)) volume l₂ u₂ ∧
      (if f then V.conjugate else V).integral (nativeReflectedInnerSlice U (dysonRationalGraphCrossKernel x t a GA)) =
        (if f then V.conjugate else V).integral (nativePrincipalRationalGraphArm x t a GA U) +
          (if f then V.conjugate else V).integral (normalizedRationalGraphBranchCorrection x t a GA U) := by
    have hCorrInt : IntervalIntegrable (fun r => (if f then V.conjugate else V).velocity r *
        normalizedRationalGraphBranchCorrection x t a GA U ((if f then V.conjugate else V).path r)) volume l₂ u₂ := by
      have hSub := (hRec false f).1.sub (hRec true f).1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₂] at hSub ⊢
      refine hSub.congr_fun (fun r hr => ?_) measurableSet_Ioc
      have hAv : (GA.path ((if f then V.conjugate else V).path r).im).re ≠
          ((if f then V.conjugate else V).path r).re := by
        have hrC : r ∈ Icc l₂ u₂ := ⟨hr.1.le, hr.2⟩
        cases f
        · exact (hLeftVA r hrC).ne'
        · simpa only [if_true, DysonContourArc.conjugate, Complex.conj_im, hReflectA, Complex.conj_re]
            using (hLeftVA r hrC).ne'
      rw [normalizedRationalGraphBranchCorrection_eq_count x ht a GA hBA hVA hMA U hAv]
      simp only [H, Bool.false_eq_true, if_false, if_true,
        nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference]
      ring
    have hAE : ∀ᵐ r ∂volume.restrict (Ioc l₂ u₂),
        nativeReflectedInnerSlice U (dysonRationalGraphCrossKernel x t a GA)
          ((if f then V.conjugate else V).path r) =
        nativePrincipalRationalGraphArm x t a GA U ((if f then V.conjugate else V).path r) +
          normalizedRationalGraphBranchCorrection x t a GA U ((if f then V.conjugate else V).path r) := by
      have hA0 := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hAvoidV false f)
      have hA1 := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hAvoidV true f)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hA0, hA1] with r hr h0 h1
      have hrC : r ∈ Icc l₂ u₂ := ⟨hr.1.le, hr.2⟩
      have hAv : (GA.path ((if f then V.conjugate else V).path r).im).re ≠
          ((if f then V.conjugate else V).path r).re := by
        cases f
        · exact (hLeftVA r hrC).ne'
        · simpa only [if_true, DysonContourArc.conjugate, Complex.conj_im, hReflectA, Complex.conj_re]
            using (hLeftVA r hrC).ne'
      have hAv0 : (if f then V.conjugate else V).path r ∉ U.path '' Icc l₁ u₁ := by
        rintro ⟨q, hq, he⟩
        have hP : (if f then V.conjugate else V).path r = dysonConjugateIf f (V.path r) := by cases f <;> rfl
        exact h0 q hq (by rw [← hP]; exact he)
      have hAv1 : (if f then V.conjugate else V).path r ∉ U.conjugate.path '' Icc l₁ u₁ := by
        rintro ⟨q, hq, he⟩
        have hP : (if f then V.conjugate else V).path r = dysonConjugateIf f (V.path r) := by cases f <;> rfl
        exact h1 q hq (by rw [← hP]; exact he)
      exact native_rational_graph_cross_slice_eq_principal_add_correction x ht a h₁ GA U
        hBA hVA hMA hReflectA _ hAv hLeftUA hAv0 hAv1
    exact U.reflected_principal_integrable_and_integral_eq_of_ae_slice (if f then V.conjugate else V)
      h₁ h₂ (dysonRationalGraphCrossKernel x t a GA)
      (nativePrincipalRationalGraphArm x t a GA U)
      (normalizedRationalGraphBranchCorrection x t a GA U)
      (hRInt false f) (hRInt true f) hCorrInt hAE
  -- Split exponential inner slices on `U` and `U.conjugate`
  have hExpSlice (e : Bool) :
      IntervalIntegrable (fun q => (if e then U.conjugate else U).velocity q *
        nativePrincipalExponentialGraphArm x t a b GA V ((if e then U.conjugate else U).path q)) volume l₁ u₁ ∧
      (if e then U.conjugate else U).integral (nativeReflectedInnerSlice V (dysonExponentialGraphCrossKernel x t a b GA)) =
        (if e then U.conjugate else U).integral (nativePrincipalExponentialGraphArm x t a b GA V) +
          (if e then U.conjugate else U).integral (normalizedExponentialGraphBranchCorrection x t a b GA V) := by
    have hCorrInt : IntervalIntegrable (fun q => (if e then U.conjugate else U).velocity q *
        normalizedExponentialGraphBranchCorrection x t a b GA V ((if e then U.conjugate else U).path q)) volume l₁ u₁ := by
      have hSub := (hRec e false).2.1.sub (hRec e true).2.1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₁] at hSub ⊢
      refine hSub.congr_fun (fun q hq => ?_) measurableSet_Ioc
      have hqC : q ∈ Icc l₁ u₁ := ⟨hq.1.le, hq.2⟩
      have hAv : (GA.path ((if e then U.conjugate else U).path q).im).re ≠
          ((if e then U.conjugate else U).path q).re := by
        cases e
        · exact (hLeftUA q hqC).ne'
        · simpa only [if_true, DysonContourArc.conjugate, Complex.conj_im, hReflectA, Complex.conj_re]
            using (hLeftUA q hqC).ne'
      have hNodes : ∀ i, (if e then U.conjugate else U).path q ≠ (x i : ℂ) := by
        have hP : (if e then U.conjugate else U).path q = dysonConjugateIf e (U.path q) := by cases e <;> rfl
        rw [hP]; exact hNodeConj _ e (hNodesU q hqC)
      rw [normalizedExponentialGraphBranchCorrection_eq_count x ht a b GA hBA hVA hMA V hAv hNodes]
      simp only [H, Bool.false_eq_true, if_false, if_true,
        nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference]
      ring
    have hAE : ∀ᵐ q ∂volume.restrict (Ioc l₁ u₁),
        nativeReflectedInnerSlice V (dysonExponentialGraphCrossKernel x t a b GA)
          ((if e then U.conjugate else U).path q) =
        nativePrincipalExponentialGraphArm x t a b GA V ((if e then U.conjugate else U).path q) +
          normalizedExponentialGraphBranchCorrection x t a b GA V ((if e then U.conjugate else U).path q) := by
      have hA0 := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hAvoidU e false)
      have hA1 := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hAvoidU e true)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hA0, hA1] with q hq h0 h1
      have hqC : q ∈ Icc l₁ u₁ := ⟨hq.1.le, hq.2⟩
      have hAv : (GA.path ((if e then U.conjugate else U).path q).im).re ≠
          ((if e then U.conjugate else U).path q).re := by
        cases e
        · exact (hLeftUA q hqC).ne'
        · simpa only [if_true, DysonContourArc.conjugate, Complex.conj_im, hReflectA, Complex.conj_re]
            using (hLeftUA q hqC).ne'
      have hAv0 : (if e then U.conjugate else U).path q ∉ V.path '' Icc l₂ u₂ := by
        rintro ⟨r, hr, he⟩
        have hP : (if e then U.conjugate else U).path q = dysonConjugateIf e (U.path q) := by cases e <;> rfl
        exact h0 r hr (by rw [← hP]; exact he.symm)
      have hAv1 : (if e then U.conjugate else U).path q ∉ V.conjugate.path '' Icc l₂ u₂ := by
        rintro ⟨r, hr, he⟩
        have hP : (if e then U.conjugate else U).path q = dysonConjugateIf e (U.path q) := by cases e <;> rfl
        exact h1 r hr (by rw [← hP]; exact he.symm)
      exact native_exponential_graph_cross_slice_eq_principal_add_correction x ht a b hOrder h₂ GA V
        hBA hVA hMA hReflectA _ hAv hLeftVA hAv0 hAv1
    exact V.reflected_principal_integrable_and_integral_eq_of_ae_slice (if e then U.conjugate else U)
      h₂ h₁ (dysonExponentialGraphCrossKernel x t a b GA)
      (nativePrincipalExponentialGraphArm x t a b GA V)
      (normalizedExponentialGraphBranchCorrection x t a b GA V)
      (hEInt false e) (hEInt true e) hCorrInt hAE
  refine ⟨hPairEq.1, fun f => (hRatSlice f).1, fun e => (hExpSlice e).1, ?_⟩
  rw [hPairEq.2]
  congr 1
  have hR0 := (hRatSlice false).2; have hR1 := (hRatSlice true).2
  have hE0 := (hExpSlice false).2; have hE1 := (hExpSlice true).2
  simp only [Bool.false_eq_true, if_false, if_true] at hR0 hR1 hE0 hE1
  unfold nativeOriginalColoredGraphCrossPair nativeOriginalColoredPrincipalPair
    nativeOriginalColoredBranchCorrectionPair
  rw [hR0, hR1, hE0, hE1]
  ring

/-- Signed affine vertical cap integral equals the canonical vertical arc integral (no continuity needed). -/
private theorem affineVerticalDysonContourArc_signed_integral_any (U h₀ h₁ a b : ℝ) (hab : a < b)
    (e : Bool) (f : ℂ → ℂ) :
    (if e then (affineVerticalDysonContourArc U h₀ h₁ a b hab).conjugate
      else affineVerticalDysonContourArc U h₀ h₁ a b hab).integral f =
    (if e then ((VerticalGraph.vertical U).arc h₀ h₁).conjugate
      else (VerticalGraph.vertical U).arc h₀ h₁).integral f := by
  let k := (h₁ - h₀) / (b - a)
  let j := h₀ - k * a
  let G : ℝ → ℂ := fun q => dysonConjugateIf e I * f (dysonConjugateIf e (verticalLinePoint U q))
  have hQ (r : ℝ) : affineIntervalParameter h₀ h₁ a b r = k * r + j := by
    dsimp only [k, j, affineIntervalParameter]; ring
  have hA : k * a + j = h₀ := by dsimp only [j]; ring
  have hB : k * b + j = h₁ := by
    have h := affineIntervalParameter_right h₀ h₁ a b hab.ne
    rw [hQ] at h; exact h
  have hKernel : (fun r =>
      (if e then (affineVerticalDysonContourArc U h₀ h₁ a b hab).conjugate
        else affineVerticalDysonContourArc U h₀ h₁ a b hab).velocity r *
        f ((if e then (affineVerticalDysonContourArc U h₀ h₁ a b hab).conjugate
          else affineVerticalDysonContourArc U h₀ h₁ a b hab).path r)) =
      (fun r => k • G (k * r + j)) := by
    funext r
    have hDeriv : deriv (verticalLinePoint U) (affineIntervalParameter h₀ h₁ a b r) = I := by
      rw [deriv_verticalLinePoint]
    cases e
    · change (((h₁ - h₀) / (b - a) : ℝ) : ℂ) * deriv (verticalLinePoint U) (affineIntervalParameter h₀ h₁ a b r) *
        f (verticalLinePoint U (affineIntervalParameter h₀ h₁ a b r)) = _
      rw [hDeriv, hQ]
      simp only [Complex.real_smul, G, dysonConjugateIf, Bool.false_eq_true, if_false, k]; ring
    · change conj ((((h₁ - h₀) / (b - a) : ℝ) : ℂ) * deriv (verticalLinePoint U) (affineIntervalParameter h₀ h₁ a b r)) *
        f (conj (verticalLinePoint U (affineIntervalParameter h₀ h₁ a b r))) = _
      rw [hDeriv, hQ, map_mul, Complex.conj_ofReal]
      simp only [Complex.real_smul, G, dysonConjugateIf, if_true, k]; ring
  have hTarget : (fun q =>
      (if e then ((VerticalGraph.vertical U).arc h₀ h₁).conjugate
        else (VerticalGraph.vertical U).arc h₀ h₁).velocity q *
        f ((if e then ((VerticalGraph.vertical U).arc h₀ h₁).conjugate
          else (VerticalGraph.vertical U).arc h₀ h₁).path q)) = G := by
    funext q
    cases e <;> rfl
  unfold DysonContourArc.integral
  rw [hKernel, hTarget, intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_add, hA, hB]

/-- Parameter reversal `r ↦ -r` on a `C^1` signed contour arc. -/
private theorem c1DysonContourArc_signed_integral_neg_param
    (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (hDRev : Differentiable ℝ (fun r => S (-r))) (hDCRev : Continuous (deriv (fun r => S (-r))))
    {l u l' u' : ℝ} (hl' : l' = -u) (hu' : u' = -l) (e : Bool) (f : ℂ → ℂ) :
    (if e then (c1DysonContourArc S hD hDC l u).conjugate else c1DysonContourArc S hD hDC l u).integral f =
      -((if e then (c1DysonContourArc (fun r => S (-r)) hDRev hDCRev l' u').conjugate
          else c1DysonContourArc (fun r => S (-r)) hDRev hDCRev l' u').integral f) := by
  subst hl'; subst hu'
  have hDerivRev (r : ℝ) : deriv (fun q => S (-q)) r = -deriv S (-r) := by
    have h1 := (hD (-r)).hasDerivAt.scomp r (hasDerivAt_neg r)
    simpa only [Function.comp_def, neg_smul, one_smul] using h1.deriv
  unfold DysonContourArc.integral
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_comp_neg (a := l) (b := u)]
  congr 1; funext r
  cases e
  · change deriv S r * f (S r) = -(deriv (fun q => S (-q)) (-r) * f (S (-(-r))))
    rw [hDerivRev (-r), neg_neg]; ring
  · change conj (deriv S r) * f (conj (S r)) = -(conj (deriv (fun q => S (-q)) (-r)) * f (conj (S (-(-r)))))
    rw [hDerivRev (-r), neg_neg, map_neg]; ring

/-- Splitting a jointly integrable double contour integral into four subarc rectangles. -/
private theorem double_integral_eq_four_subarcs {a m₁ b c m₂ d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (ha : a ≤ m₁) (hb : m₁ ≤ b) (hc : c ≤ m₂) (hd : m₂ ≤ d)
    (U₁ : DysonContourArc a m₁) (U₂ : DysonContourArc m₁ b)
    (V₁ : DysonContourArc c m₂) (V₂ : DysonContourArc m₂ d)
    (hU₁ : EqOn U₁.path U.path (Icc a m₁)) (hU₂ : EqOn U₂.path U.path (Icc m₁ b))
    (hV₁ : EqOn V₁.path V.path (Icc c m₂)) (hV₂ : EqOn V₂.path V.path (Icc m₂ d))
    (K : ℂ → ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    U.integral (fun z => V.integral (K z)) =
      U₁.integral (fun z => V₁.integral (K z)) +
      U₁.integral (fun z => V₂.integral (K z)) +
      U₂.integral (fun z => V₁.integral (K z)) +
      U₂.integral (fun z => V₂.integral (K z)) := by
  have hI11 := U.product_integrable_of_subarc_paths V U₁ V₁ le_rfl ha hb le_rfl hc hd hU₁ hV₁ K hI
  have hI12 := U.product_integrable_of_subarc_paths V U₁ V₂ le_rfl ha hb hc hd le_rfl hU₁ hV₂ K hI
  have hI21 := U.product_integrable_of_subarc_paths V U₂ V₁ ha hb le_rfl le_rfl hc hd hU₂ hV₁ K hI
  have hI22 := U.product_integrable_of_subarc_paths V U₂ V₂ ha hb le_rfl hc hd le_rfl hU₂ hV₂ K hI
  rw [U.double_integral_eq_product V (ha.trans hb) (hc.trans hd) K hI,
    U₁.double_integral_eq_product V₁ ha hc K hI11,
    U₁.double_integral_eq_product V₂ ha hd K hI12,
    U₂.double_integral_eq_product V₁ hb hc K hI21,
    U₂.double_integral_eq_product V₂ hb hd K hI22]
  have hEqSub {l₁ u₁ l₂ u₂ : ℝ} (P : DysonContourArc l₁ u₁) (Q : DysonContourArc l₂ u₂)
      (hl₁ : a ≤ l₁) (hlu₁ : l₁ ≤ u₁) (hu₁ : u₁ ≤ b)
      (hl₂ : c ≤ l₂) (hlu₂ : l₂ ≤ u₂) (hu₂ : u₂ ≤ d)
      (hP : EqOn P.path U.path (Icc l₁ u₁)) (hQ : EqOn Q.path V.path (Icc l₂ u₂)) :
      (∫ p, dysonNativeProductKernel P Q K p ∂(volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) =
        ∫ p in Ioc l₁ u₁ ×ˢ Ioc l₂ u₂, dysonNativeProductKernel U V K p ∂(volume.prod volume) := by
    rw [Measure.prod_restrict]
    apply integral_congr_ae
    have h1 := U.ae_path_velocity_eq_of_piece P hl₁ hlu₁ hu₁ hP
    have h2 := V.ae_path_velocity_eq_of_piece Q hl₂ hlu₂ hu₂ hQ
    rw [← Measure.prod_restrict]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h2] with p hp hq
    simp only [dysonNativeProductKernel, hp.1, hp.2, hq.1, hq.2]
  rw [hEqSub U₁ V₁ le_rfl ha hb le_rfl hc hd hU₁ hV₁,
    hEqSub U₁ V₂ le_rfl ha hb hc hd le_rfl hU₁ hV₂,
    hEqSub U₂ V₁ ha hb le_rfl le_rfl hc hd hU₂ hV₁,
    hEqSub U₂ V₂ ha hb le_rfl hc hd le_rfl hU₂ hV₂,
    Measure.prod_restrict]
  have hUeq : Ioc a b = Ioc a m₁ ∪ Ioc m₁ b := (Ioc_union_Ioc_eq_Ioc ha hb).symm
  have hVeq : Ioc c d = Ioc c m₂ ∪ Ioc m₂ d := (Ioc_union_Ioc_eq_Ioc hc hd).symm
  have hDisjU : Disjoint (Ioc a m₁) (Ioc m₁ b) := Ioc_disjoint_Ioc_of_le le_rfl
  have hDisjV : Disjoint (Ioc c m₂) (Ioc m₂ d) := Ioc_disjoint_Ioc_of_le le_rfl
  have hIOn : IntegrableOn (dysonNativeProductKernel U V K) (Ioc a b ×ˢ Ioc c d) (volume.prod volume) := by
    simpa only [IntegrableOn, Measure.prod_restrict] using hI
  have hSplit1 : Ioc a b ×ˢ Ioc c d = (Ioc a m₁ ×ˢ Ioc c d) ∪ (Ioc m₁ b ×ˢ Ioc c d) := by
    rw [hUeq, union_prod]
  have hSplitA : Ioc a m₁ ×ˢ Ioc c d = (Ioc a m₁ ×ˢ Ioc c m₂) ∪ (Ioc a m₁ ×ˢ Ioc m₂ d) := by
    rw [hVeq, prod_union]
  have hSplitB : Ioc m₁ b ×ˢ Ioc c d = (Ioc m₁ b ×ˢ Ioc c m₂) ∪ (Ioc m₁ b ×ˢ Ioc m₂ d) := by
    rw [hVeq, prod_union]
  have hDisj1 : Disjoint (Ioc a m₁ ×ˢ Ioc c d) (Ioc m₁ b ×ˢ Ioc c d) :=
    Set.disjoint_prod.mpr (Or.inl hDisjU)
  have hDisjA : Disjoint (Ioc a m₁ ×ˢ Ioc c m₂) (Ioc a m₁ ×ˢ Ioc m₂ d) :=
    Set.disjoint_prod.mpr (Or.inr hDisjV)
  have hDisjB : Disjoint (Ioc m₁ b ×ˢ Ioc c m₂) (Ioc m₁ b ×ˢ Ioc m₂ d) :=
    Set.disjoint_prod.mpr (Or.inr hDisjV)
  have hIA : IntegrableOn (dysonNativeProductKernel U V K) (Ioc a m₁ ×ˢ Ioc c d) (volume.prod volume) :=
    hIOn.mono_set (by rw [hSplit1]; exact subset_union_left)
  have hIB : IntegrableOn (dysonNativeProductKernel U V K) (Ioc m₁ b ×ˢ Ioc c d) (volume.prod volume) :=
    hIOn.mono_set (by rw [hSplit1]; exact subset_union_right)
  rw [hSplit1, setIntegral_union hDisj1 (measurableSet_Ioc.prod measurableSet_Ioc) hIA hIB,
    hSplitA, setIntegral_union hDisjA (measurableSet_Ioc.prod measurableSet_Ioc)
      (hIA.mono_set (by rw [hSplitA]; exact subset_union_left))
      (hIA.mono_set (by rw [hSplitA]; exact subset_union_right)),
    hSplitB, setIntegral_union hDisjB (measurableSet_Ioc.prod measurableSet_Ioc)
      (hIB.mono_set (by rw [hSplitB]; exact subset_union_left))
      (hIB.mono_set (by rw [hSplitB]; exact subset_union_right))]
  ring

/-- Uniform bound for the original-colored principal pair on the capped LEFT arms `C₂.leftArc × C₁.leftArc`. -/
theorem eventually_dyson_capped_left_principal_pair_bound {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u v ua va ub vb A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2))
    (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va = t⁻¹) (hMassb : dysonHeightMass x ub vb = t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (ha : |dysonGraphEdge t x ua va - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hb : |dysonGraphEdge t x ub vb - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hShift : |dysonGraphEdge t x ua va - dysonGraphEdge t x ub vb| = (10000 * P ^ 10)⁻¹)
    (hA : 0 ≤ A) (hAP : A ≤ P)
    (haCap : |dysonGraphEdge t x ua va| ≤ P) (hbCap : |dysonGraphEdge t x ub vb| ≤ P)
    (hSource : ∀ i, |x i| ≤ A)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (Sa Sb : ℝ → ℂ)
    (hDa : Differentiable ℝ Sa) (hDCa : Continuous (deriv Sa))
    (hDb : Differentiable ℝ Sb) (hDCb : Continuous (deriv Sb))
    (hZa : Sa 0 = stieltjesSpectralPoint ua va) (hZb : Sb 0 = stieltjesSpectralPoint ub vb)
    (hUa : ∀ r, 0 < (Sa r).im) (hUb : ∀ r, 0 < (Sb r).im)
    (hPa : ∀ r, finiteDysonPhase t (dysonGraphEdge t x ua va) x (Sa r) =
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va) +
        ((‖dysonSaddleHessian x ua va‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hPb : ∀ r, finiteDysonPhase t (dysonGraphEdge t x ub vb) x (Sb r) =
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb) +
        ((‖dysonSaddleHessian x ub vb‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hLefta : Tendsto (fun r => (Sa r).re) atBot atBot)
    (hRighta : Tendsto (fun r => (Sa r).re) atTop atTop)
    (hLeftb : Tendsto (fun r => (Sb r).re) atBot atBot)
    (hRightb : Tendsto (fun r => (Sb r).re) atTop atTop) :
    let ra := dysonResidueRadialCutoff x ua va P
    let rb := dysonResidueRadialCutoff x ub vb P
    let a := dysonGraphEdge t x ua va
    let b := dysonGraphEdge t x ub vb
    ∀ᶠ T : ℝ in atTop,
      ∀ (C₁ : DysonRealCappedFarArcPair Sa DB.graph DA.graph ra T)
        (C₂ : DysonRealCappedFarArcPair Sb DA.graph DB.graph rb T),
      (∀ f : Bool, IntervalIntegrable (fun r => (if f then C₁.leftArc.conjugate else C₁.leftArc).velocity r *
        nativePrincipalRationalGraphArm x t a DA.graph C₂.leftArc
          ((if f then C₁.leftArc.conjugate else C₁.leftArc).path r)) volume (-T - 1) (-ra)) →
      (∀ e : Bool, IntervalIntegrable (fun q => (if e then C₂.leftArc.conjugate else C₂.leftArc).velocity q *
        nativePrincipalExponentialGraphArm x t a b DA.graph C₁.leftArc
          ((if e then C₂.leftArc.conjugate else C₂.leftArc).path q)) volume (-T - 1) (-rb)) →
      ‖nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc‖ ≤
        (25 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
  intro ra rb a b
  let ε := (P ^ 2)⁻¹
  let sA := stieltjesSpectralPoint ua va
  let sB := stieltjesSpectralPoint ub vb
  let κA := ‖dysonSaddleHessian x ua va‖
  let κB := ‖dysonSaddleHessian x ub vb‖
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog5 : 1 ≤ (Real.log P) ^ 5 := one_le_pow₀ hLog
  have hκA : 0 < κA := (dysonSaddleHessian_re_pos x ua hva).trans_le (Complex.re_le_norm _)
  have hκB : 0 < κB := (dysonSaddleHessian_re_pos x ub hvb).trans_le (Complex.re_le_norm _)
  obtain ⟨hra, hScaleA⟩ := dysonResidueRadialCutoff_properties x ua hva hP0
  obtain ⟨hrb, hScaleB⟩ := dysonResidueRadialCutoff_properties x ub hvb hP0
  change 0 < ra at hra; change 0 < rb at hrb
  change κA * ra ^ 2 / 2 = ε at hScaleA; change κB * rb ^ 2 / 2 = ε at hScaleB
  have hStrict : b < a := by
    apply lt_of_le_of_ne hab
    intro he
    rw [show dysonGraphEdge t x ua va = dysonGraphEdge t x ub vb from he.symm, sub_self, abs_zero] at hShift
    exact (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hP0 10))).ne' hShift.symm
  obtain ⟨hBandb, hBanda, -⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP1 hN hInv hab hb ha
  have hSelfShift : |a - a| ≤ (10000 * P ^ 10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  have hSideA := dyson_source_far_radial_strict_graph_sides x ht hva hva hMassa hMassa
    hP hN hTime hInv hA hAP hSource haCap haCap hSelfShift DA.graph DA.bounded_re DA.phase
    Sa hDa.continuous hUa hPa hRighta hLefta
  have hSideB := dyson_source_far_radial_strict_graph_sides x ht hva hvb hMassa hMassb
    hP hN hTime hInv hA hAP hSource haCap hbCap hShift.le DA.graph DA.bounded_re DA.phase
    Sb hDb.continuous hUb hPb hRightb hLeftb
  let zA₀ := Sa (-ra)
  let zB₀ := Sb (-rb)
  have hAvoidZA : (DA.graph.path zA₀.im).re ≠ zA₀.re := (hSideA.2.1 (-ra) le_rfl).ne'
  have hAvoidZB : (DA.graph.path zB₀.im).re ≠ zB₀.re := (hSideB.2.1 (-rb) le_rfl).ne'
  have hzAP : finiteDysonPhase t a x zA₀ = finiteDysonPhase t a x sA + (ε : ℂ) := by
    dsimp only [zA₀]; rw [hPa (-ra), neg_sq, hScaleA]
  have hzBP : finiteDysonPhase t b x zB₀ = finiteDysonPhase t b x sB + (ε : ℂ) := by
    dsimp only [zB₀]; rw [hPb (-rb), neg_sq, hScaleB]
  let SaRev : ℝ → ℂ := fun r => Sa (-r)
  let SbRev : ℝ → ℂ := fun r => Sb (-r)
  have hDiffSaRev : Differentiable ℝ SaRev := hDa.comp differentiable_neg
  have hDiffSbRev : Differentiable ℝ SbRev := hDb.comp differentiable_neg
  have hDerivSaRev : Continuous (deriv SaRev) := by
    have hEq : deriv SaRev = fun r => -deriv Sa (-r) := funext fun r => by
      simpa only [SaRev, Function.comp_def, neg_smul, one_smul] using
        ((hDa (-r)).hasDerivAt.scomp r (hasDerivAt_neg r)).deriv
    rw [hEq]; exact (hDCa.comp continuous_neg).neg
  have hDerivSbRev : Continuous (deriv SbRev) := by
    have hEq : deriv SbRev = fun r => -deriv Sb (-r) := funext fun r => by
      simpa only [SbRev, Function.comp_def, neg_smul, one_smul] using
        ((hDb (-r)).hasDerivAt.scomp r (hasDerivAt_neg r)).deriv
    rw [hEq]; exact (hDCb.comp continuous_neg).neg
  have hZaRev : SaRev 0 = sA := by simpa only [SaRev, neg_zero] using hZa
  have hZbRev : SbRev 0 = sB := by simpa only [SbRev, neg_zero] using hZb
  have hUaRev (r : ℝ) : 0 < (SaRev r).im := hUa (-r)
  have hUbRev (r : ℝ) : 0 < (SbRev r).im := hUb (-r)
  have hPaRev (r : ℝ) : finiteDysonPhase t a x (SaRev r) = finiteDysonPhase t a x sA + ((κA * r ^ 2 / 2 : ℝ) : ℂ) := by
    simpa only [SaRev, neg_sq] using hPa (-r)
  have hPbRev (r : ℝ) : finiteDysonPhase t b x (SbRev r) = finiteDysonPhase t b x sB + ((κB * r ^ 2 / 2 : ℝ) : ℂ) := by
    simpa only [SbRev, neg_sq] using hPb (-r)
  let ZA := dysonRadialPhaseBranch SaRev hDiffSaRev.continuous κA
  let ZB := dysonRadialPhaseBranch SbRev hDiffSbRev.continuous κB
  have hZA := dysonRadialPhaseBranch_properties x hva SaRev hDiffSaRev.continuous hUaRev hPaRev
  have hZB := dysonRadialPhaseBranch_properties x hvb SbRev hDiffSbRev.continuous hUbRev hPbRev
  have hZAE : Tendsto ZA (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0)) (𝓝 sA) := by
    simpa only [hZaRev] using dysonRadialPhaseBranch_endpoint SaRev hDiffSaRev.continuous κA
  have hCutUndamp (f : Bool) := DA.undamped_principal_cutoff_slice_bound (hv₂ := hvb) (hMass₂ := hMassb)
    k k hBanda hBandb hP hN hTime hInv hA hAP hSource haCap hbCap hShift.le
    ZA hZA.1 hZA.2 hZAE zB₀ (hUb (-rb)) hAvoidZB hzBP f
  have hCutDamp (e : Bool) := DA.damped_principal_cutoff_slice_bound (hv₂ := hvb) (hMass₂ := hMassb)
    hv hMass k hHalf hP hN hTime hInv hA hAP hSource haCap hbCap hab ha hb hShift
    ZB hZB.1 hZB.2 zA₀ (hUa (-ra)) hAvoidZA hzAP e
  have hCapUndamp (f : Bool) := DA.vertical_cap_undamped_fixed_cutoff_principal_tendsto_zero (hv₂ := hva)
    (hMass₂ := hMassa) hSource Sa hDa.continuous hUa hPa hLefta zB₀ hAvoidZB f
  have hCapDamp (e : Bool) := DA.vertical_cap_damped_fixed_cutoff_principal_tendsto_zero (hv₂ := hvb)
    (hMass₂ := hMassb) hStrict hSource Sb hDb.continuous hUb hPb hLeftb zA₀ hAvoidZA e
  have hCapU (f : Bool) : ∀ᶠ T : ℝ in atTop,
      ‖∫ q in (-T - 1)..(-T),
        (if f then (affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).conjugate
          else affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).velocity q *
        dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀
          ((if f then (affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).conjugate
            else affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).path q)‖ ≤ 1 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (hCapUndamp f) (1 / 4) (by norm_num)] with T hT
    rw [dist_zero_right] at hT
    have hEq : (∫ q in (-T - 1)..(-T),
        (if f then (affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).conjugate
          else affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).velocity q *
        dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀
          ((if f then (affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).conjugate
            else affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).path q)) =
        ∫ q in (-T - 1)..(-T),
          dysonConjugateIf f (((Sa (-T)).im : ℂ) * I) *
            dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀
              (dysonConjugateIf f (verticalLinePoint (Sa (-T)).re (affineIntervalParameter 0 (Sa (-T)).im (-T - 1) (-T) q))) := by
      apply intervalIntegral.integral_congr
      intro q _hq
      have hSub : -T - (-T - 1) = (1 : ℝ) := by ring
      have hV : (affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).velocity q =
          ((Sa (-T)).im : ℂ) * I := by
        change ((((Sa (-T)).im - 0) / (-T - (-T - 1)) : ℝ) : ℂ) * deriv (verticalLinePoint (Sa (-T)).re) _ = _
        rw [deriv_verticalLinePoint, sub_zero, hSub, div_one]
      cases f <;> simp only [Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
        affineVerticalDysonContourArc_path, dysonConjugateIf, hV]
    rw [hEq]; exact hT.le
  have hCapD (e : Bool) : ∀ᶠ T : ℝ in atTop,
      ‖∫ q in (-T - 1)..(-T),
        (if e then (affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).conjugate
          else affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).velocity q *
        dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀
          ((if e then (affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).conjugate
            else affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).path q)‖ ≤ 1 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (hCapDamp e) (1 / 4) (by norm_num)] with T hT
    rw [dist_zero_right] at hT
    have hEq : (∫ q in (-T - 1)..(-T),
        (if e then (affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).conjugate
          else affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).velocity q *
        dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀
          ((if e then (affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).conjugate
            else affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).path q)) =
        ∫ q in (-T - 1)..(-T),
          dysonConjugateIf e (((Sb (-T)).im : ℂ) * I) *
            dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀
              (dysonConjugateIf e (verticalLinePoint (Sb (-T)).re (affineIntervalParameter 0 (Sb (-T)).im (-T - 1) (-T) q))) := by
      apply intervalIntegral.integral_congr
      intro q _hq
      have hSub : -T - (-T - 1) = (1 : ℝ) := by ring
      have hV : (affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).velocity q =
          ((Sb (-T)).im : ℂ) * I := by
        change ((((Sb (-T)).im - 0) / (-T - (-T - 1)) : ℝ) : ℂ) * deriv (verticalLinePoint (Sb (-T)).re) _ = _
        rw [deriv_verticalLinePoint, sub_zero, hSub, div_one]
      cases e <;> simp only [Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
        affineVerticalDysonContourArc_path, dysonConjugateIf, hV]
    rw [hEq]; exact hT.le
  filter_upwards [hCapU false, hCapU true, hCapD false, hCapD true] with T hUF hUT hDF hDT
  intro C₁ C₂ hRatI hExpI
  have hRatFun (v : ℂ) : nativePrincipalRationalGraphArm x t a DA.graph C₂.leftArc v =
      dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀ v := by
    unfold nativePrincipalRationalGraphArm dysonUndampedPrincipalCutoffTransform
    dsimp only
    rw [C₂.left_start, C₂.left_end]
    congr 1; apply integral_congr_ae; exact ae_of_all _ fun y => by
      dsimp only; rw [rationalArmLogCut_of_real, sub_zero]
  have hExpFun (v : ℂ) : nativePrincipalExponentialGraphArm x t a b DA.graph C₁.leftArc v =
      dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀ v := by
    unfold nativePrincipalExponentialGraphArm dysonDampedPrincipalCutoffTransform
    dsimp only
    rw [C₁.left_start, C₁.left_end]
    congr 1; apply integral_congr_ae; exact ae_of_all _ fun y => by
      dsimp only; rw [exponentialArmLogCut_of_real, sub_zero]
  have hRatBranch (f : Bool) :
      ‖(if f then C₁.leftArc.conjugate else C₁.leftArc).integral
          (nativePrincipalRationalGraphArm x t a DA.graph C₂.leftArc)‖ ≤
        (4 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 + 1 / 4 := by
    let W := if f then C₁.leftArc.conjugate else C₁.leftArc
    let capA := affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)
    let Wcap := if f then capA.conjugate else capA
    let radA := c1DysonContourArc Sa hDa hDCa (-T) (-ra)
    let Wrad := if f then radA.conjugate else radA
    have hOrd1 : -T - 1 ≤ -T := by linarith
    have hOrd2 : -T ≤ -ra := neg_le_neg C₁.order
    have hI := hRatI f
    have hI1 : IntervalIntegrable (fun r => W.velocity r *
        nativePrincipalRationalGraphArm x t a DA.graph C₂.leftArc (W.path r)) volume (-T - 1) (-T) :=
      hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hOrd1 hOrd2))
    have hI2 : IntervalIntegrable (fun r => W.velocity r *
        nativePrincipalRationalGraphArm x t a DA.graph C₂.leftArc (W.path r)) volume (-T) (-ra) :=
      hI.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hOrd1 hOrd2) right_mem_uIcc)
    have hSplit : W.integral (nativePrincipalRationalGraphArm x t a DA.graph C₂.leftArc) =
        Wcap.integral (dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀) +
        Wrad.integral (dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀) := by
      unfold DysonContourArc.integral
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      have hPcap : EqOn Wcap.path W.path (Icc (-T - 1) (-T)) := by
        intro q hq; cases f
        · exact (C₁.left_cap q hq).symm
        · exact congrArg conj (C₁.left_cap q hq).symm
      have hPrad : EqOn Wrad.path W.path (Icc (-T) (-ra)) := by
        intro q hq; cases f
        · exact (C₁.left_radial q hq).symm
        · exact congrArg conj (C₁.left_radial q hq).symm
      have hAEcap := W.ae_path_velocity_eq_of_piece Wcap le_rfl hOrd1 hOrd2 hPcap
      have hAErad := W.ae_path_velocity_eq_of_piece Wrad hOrd1 hOrd2 le_rfl hPrad
      have h1 : (∫ q in (-T - 1)..(-T), W.velocity q *
          nativePrincipalRationalGraphArm x t a DA.graph C₂.leftArc (W.path q)) =
          ∫ q in (-T - 1)..(-T), Wcap.velocity q *
            dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀ (Wcap.path q) := by
        rw [intervalIntegral.integral_of_le hOrd1, intervalIntegral.integral_of_le hOrd1]
        apply integral_congr_ae
        filter_upwards [hAEcap] with q hq
        rw [hq.1, hq.2, hRatFun]
      have h2 : (∫ q in (-T)..(-ra), W.velocity q *
          nativePrincipalRationalGraphArm x t a DA.graph C₂.leftArc (W.path q)) =
          ∫ q in (-T)..(-ra), Wrad.velocity q *
            dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀ (Wrad.path q) := by
        rw [intervalIntegral.integral_of_le hOrd2, intervalIntegral.integral_of_le hOrd2]
        apply integral_congr_ae
        filter_upwards [hAErad] with q hq
        rw [hq.1, hq.2, hRatFun]
      rw [h1, h2]
    have hCapB : ‖Wcap.integral (dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀)‖ ≤ 1 / 4 := by
      cases f
      · exact hUF
      · exact hUT
    have hRadB : ‖Wrad.integral (dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀)‖ ≤
        (4 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
      rw [c1DysonContourArc_signed_integral_neg_param Sa hDa hDCa hDiffSaRev hDerivSaRev
        (by ring) (by ring) f, norm_neg]
      rw [dyson_annular_radial_integral_eq_phase_arc x ht hva hMassa SaRev hDiffSaRev hDerivSaRev
        hUaRev hPaRev hra C₁.order f]
      have hOrdP : κA * ra ^ 2 / 2 ≤ κA * T ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hra.le (hra.trans_le C₁.order).le).mpr C₁.order) hκA.le) (by norm_num)
      have hSub : Ioc (κA * ra ^ 2 / 2) (κA * T ^ 2 / 2) ⊆ Ioi ε := by
        rw [hScaleA]; exact fun _ hr => hr.1
      unfold DysonContourArc.integral
      rw [intervalIntegral.integral_of_le hOrdP]
      have hEqH : ∀ r ∈ Ioc (κA * ra ^ 2 / 2) (κA * T ^ 2 / 2),
          (if f then (dysonRadialAnnularPhaseArc x ht hva hMassa SaRev hDiffSaRev hUaRev hPaRev hra C₁.order).conjugate
            else dysonRadialAnnularPhaseArc x ht hva hMassa SaRev hDiffSaRev hUaRev hPaRev hra C₁.order).velocity r *
          dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀
            ((if f then (dysonRadialAnnularPhaseArc x ht hva hMassa SaRev hDiffSaRev hUaRev hPaRev hra C₁.order).conjugate
              else dysonRadialAnnularPhaseArc x ht hva hMassa SaRev hDiffSaRev hUaRev hPaRev hra C₁.order).path r) =
          dysonConjugateIf f ((deriv (finiteDysonPhase t a x) (positiveCurveExtension ZA sA r))⁻¹) *
            dysonUndampedPrincipalCutoffTransform x t a DA.graph zB₀
              (dysonConjugateIf f (positiveCurveExtension ZA sA r)) := by
        intro r _
        cases f <;> simp only [Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
          dysonRadialAnnularPhaseArc_path, dysonRadialAnnularPhaseArc_velocity, dysonConjugateIf, a, ZA, κA, sA]
      rw [setIntegral_congr_fun measurableSet_Ioc hEqH]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_set (hCutUndamp f).1.norm (ae_of_all _ fun _ => norm_nonneg _)
          (ae_of_all _ fun _ hmem => hSub hmem)).trans (hCutUndamp f).2)
    rw [hSplit]
    exact (norm_add_le _ _).trans (by linarith only [hCapB, hRadB])
  have hExpBranch (e : Bool) :
      ‖(if e then C₂.leftArc.conjugate else C₂.leftArc).integral
          (nativePrincipalExponentialGraphArm x t a b DA.graph C₁.leftArc)‖ ≤
        (8 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 + 1 / 4 := by
    let W := if e then C₂.leftArc.conjugate else C₂.leftArc
    let capB := affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)
    let Wcap := if e then capB.conjugate else capB
    let radB := c1DysonContourArc Sb hDb hDCb (-T) (-rb)
    let Wrad := if e then radB.conjugate else radB
    have hOrd1 : -T - 1 ≤ -T := by linarith
    have hOrd2 : -T ≤ -rb := neg_le_neg C₂.order
    have hI := hExpI e
    have hI1 : IntervalIntegrable (fun q => W.velocity q *
        nativePrincipalExponentialGraphArm x t a b DA.graph C₁.leftArc (W.path q)) volume (-T - 1) (-T) :=
      hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hOrd1 hOrd2))
    have hI2 : IntervalIntegrable (fun q => W.velocity q *
        nativePrincipalExponentialGraphArm x t a b DA.graph C₁.leftArc (W.path q)) volume (-T) (-rb) :=
      hI.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hOrd1 hOrd2) right_mem_uIcc)
    have hSplit : W.integral (nativePrincipalExponentialGraphArm x t a b DA.graph C₁.leftArc) =
        Wcap.integral (dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀) +
        Wrad.integral (dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀) := by
      unfold DysonContourArc.integral
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      have hPcap : EqOn Wcap.path W.path (Icc (-T - 1) (-T)) := by
        intro q hq; cases e
        · exact (C₂.left_cap q hq).symm
        · exact congrArg conj (C₂.left_cap q hq).symm
      have hPrad : EqOn Wrad.path W.path (Icc (-T) (-rb)) := by
        intro q hq; cases e
        · exact (C₂.left_radial q hq).symm
        · exact congrArg conj (C₂.left_radial q hq).symm
      have hAEcap := W.ae_path_velocity_eq_of_piece Wcap le_rfl hOrd1 hOrd2 hPcap
      have hAErad := W.ae_path_velocity_eq_of_piece Wrad hOrd1 hOrd2 le_rfl hPrad
      have h1 : (∫ q in (-T - 1)..(-T), W.velocity q *
          nativePrincipalExponentialGraphArm x t a b DA.graph C₁.leftArc (W.path q)) =
          ∫ q in (-T - 1)..(-T), Wcap.velocity q *
            dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀ (Wcap.path q) := by
        rw [intervalIntegral.integral_of_le hOrd1, intervalIntegral.integral_of_le hOrd1]
        apply integral_congr_ae
        filter_upwards [hAEcap] with q hq
        rw [hq.1, hq.2, hExpFun]
      have h2 : (∫ q in (-T)..(-rb), W.velocity q *
          nativePrincipalExponentialGraphArm x t a b DA.graph C₁.leftArc (W.path q)) =
          ∫ q in (-T)..(-rb), Wrad.velocity q *
            dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀ (Wrad.path q) := by
        rw [intervalIntegral.integral_of_le hOrd2, intervalIntegral.integral_of_le hOrd2]
        apply integral_congr_ae
        filter_upwards [hAErad] with q hq
        rw [hq.1, hq.2, hExpFun]
      rw [h1, h2]
    have hCapB : ‖Wcap.integral (dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀)‖ ≤ 1 / 4 := by
      cases e
      · exact hDF
      · exact hDT
    have hRadB : ‖Wrad.integral (dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀)‖ ≤
        (8 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
      rw [c1DysonContourArc_signed_integral_neg_param Sb hDb hDCb hDiffSbRev hDerivSbRev
        (by ring) (by ring) e, norm_neg]
      rw [dyson_annular_radial_integral_eq_phase_arc x ht hvb hMassb SbRev hDiffSbRev hDerivSbRev
        hUbRev hPbRev hrb C₂.order e]
      have hOrdP : κB * rb ^ 2 / 2 ≤ κB * T ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hrb.le (hrb.trans_le C₂.order).le).mpr C₂.order) hκB.le) (by norm_num)
      have hSub : Ioc (κB * rb ^ 2 / 2) (κB * T ^ 2 / 2) ⊆ Ioi ε := by
        rw [hScaleB]; exact fun _ hr => hr.1
      unfold DysonContourArc.integral
      rw [intervalIntegral.integral_of_le hOrdP]
      have hEqH : ∀ r ∈ Ioc (κB * rb ^ 2 / 2) (κB * T ^ 2 / 2),
          (if e then (dysonRadialAnnularPhaseArc x ht hvb hMassb SbRev hDiffSbRev hUbRev hPbRev hrb C₂.order).conjugate
            else dysonRadialAnnularPhaseArc x ht hvb hMassb SbRev hDiffSbRev hUbRev hPbRev hrb C₂.order).velocity r *
          dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀
            ((if e then (dysonRadialAnnularPhaseArc x ht hvb hMassb SbRev hDiffSbRev hUbRev hPbRev hrb C₂.order).conjugate
              else dysonRadialAnnularPhaseArc x ht hvb hMassb SbRev hDiffSbRev hUbRev hPbRev hrb C₂.order).path r) =
          dysonConjugateIf e ((deriv (finiteDysonPhase t b x) (positiveCurveExtension ZB sB r))⁻¹) *
            dysonDampedPrincipalCutoffTransform x t a b DA.graph zA₀
              (dysonConjugateIf e (positiveCurveExtension ZB sB r)) := by
        intro r _
        cases e <;> simp only [Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
          dysonRadialAnnularPhaseArc_path, dysonRadialAnnularPhaseArc_velocity, dysonConjugateIf, b, ZB, κB, sB]
      rw [setIntegral_congr_fun measurableSet_Ioc hEqH]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_set (hCutDamp e).1.norm (ae_of_all _ fun _ => norm_nonneg _)
          (ae_of_all _ fun _ hmem => hSub hmem)).trans (hCutDamp e).2)
    rw [hSplit]
    exact (norm_add_le _ _).trans (by linarith only [hCapB, hRadB])
  have hR0 := hRatBranch false; have hR1 := hRatBranch true
  have hE0 := hExpBranch false; have hE1 := hExpBranch true
  simp only [Bool.false_eq_true, if_false, if_true] at hR0 hR1 hE0 hE1
  unfold nativeOriginalColoredPrincipalPair
  exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))).trans
    (by nlinarith only [hR0, hR1, hE0, hE1, hLog5])

/-- Uniform bound for the mirrored original-colored principal pair on the capped RIGHT arms
`C₁.rightArc.negConj × C₂.rightArc.negConj`. -/
theorem eventually_dyson_capped_right_negConj_principal_pair_bound {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u v ua va ub vb A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2))
    (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va = t⁻¹) (hMassb : dysonHeightMass x ub vb = t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (ha : |dysonGraphEdge t x ua va - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hb : |dysonGraphEdge t x ub vb - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hShift : |dysonGraphEdge t x ua va - dysonGraphEdge t x ub vb| = (10000 * P ^ 10)⁻¹)
    (hA : 0 ≤ A) (hAP : A ≤ P)
    (haCap : |dysonGraphEdge t x ua va| ≤ P) (hbCap : |dysonGraphEdge t x ub vb| ≤ P)
    (hSource : ∀ i, |x i| ≤ A)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (Sa Sb : ℝ → ℂ)
    (hDa : Differentiable ℝ Sa) (hDCa : Continuous (deriv Sa))
    (hDb : Differentiable ℝ Sb) (hDCb : Continuous (deriv Sb))
    (hZa : Sa 0 = stieltjesSpectralPoint ua va) (hZb : Sb 0 = stieltjesSpectralPoint ub vb)
    (hUa : ∀ r, 0 < (Sa r).im) (hUb : ∀ r, 0 < (Sb r).im)
    (hPa : ∀ r, finiteDysonPhase t (dysonGraphEdge t x ua va) x (Sa r) =
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va) +
        ((‖dysonSaddleHessian x ua va‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hPb : ∀ r, finiteDysonPhase t (dysonGraphEdge t x ub vb) x (Sb r) =
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb) +
        ((‖dysonSaddleHessian x ub vb‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hLefta : Tendsto (fun r => (Sa r).re) atBot atBot)
    (hRighta : Tendsto (fun r => (Sa r).re) atTop atTop)
    (hLeftb : Tendsto (fun r => (Sb r).re) atBot atBot)
    (hRightb : Tendsto (fun r => (Sb r).re) atTop atTop) :
    let ra := dysonResidueRadialCutoff x ua va P
    let rb := dysonResidueRadialCutoff x ub vb P
    let a := dysonGraphEdge t x ua va
    let b := dysonGraphEdge t x ub vb
    ∀ᶠ T : ℝ in atTop,
      ∀ (C₁ : DysonRealCappedFarArcPair Sa DB.graph DA.graph ra T)
        (C₂ : DysonRealCappedFarArcPair Sb DA.graph DB.graph rb T),
      (∀ f : Bool, IntervalIntegrable (fun r => (if f then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj).velocity r *
        nativePrincipalRationalGraphArm (fun i => -x i) t (-b) DB.graph.negConj C₁.rightArc.negConj
          ((if f then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj).path r)) volume rb (T + 1)) →
      (∀ e : Bool, IntervalIntegrable (fun q => (if e then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj).velocity q *
        nativePrincipalExponentialGraphArm (fun i => -x i) t (-b) (-a) DB.graph.negConj C₂.rightArc.negConj
          ((if e then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj).path q)) volume ra (T + 1)) →
      ‖nativeOriginalColoredPrincipalPair (fun i => -x i) t (-b) (-a) DB.graph.negConj
          C₁.rightArc.negConj C₂.rightArc.negConj‖ ≤
        (25 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
  intro ra rb a b
  let xm : Fin (m + 1) → ℝ := fun i => -x i
  let ε := (P ^ 2)⁻¹
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog5 : 1 ≤ (Real.log P) ^ 5 := one_le_pow₀ hLog
  have hMassM : dysonHeightMass xm (-u) v = t⁻¹ := by simpa only [xm, dysonHeightMass_neg_source] using hMass
  have hMassMa : dysonHeightMass xm (-ua) va = t⁻¹ := by simpa only [xm, dysonHeightMass_neg_source] using hMassa
  have hMassMb : dysonHeightMass xm (-ub) vb = t⁻¹ := by simpa only [xm, dysonHeightMass_neg_source] using hMassb
  have hEqB : dysonGraphEdge t xm (-ub) vb = -b := dysonGraphEdge_neg_source x t ub vb
  have hEqA : dysonGraphEdge t xm (-ua) va = -a := dysonGraphEdge_neg_source x t ua va
  let kM : ℕ := m + 1 - (k + 1)
  have hHalfM := dyson_saddle_half_phase_neg_source x ht hv hMass hSource k hHalf
  have hXM : ∀ i, |xm i| ≤ A := fun i => by simpa only [xm, abs_neg] using hSource i
  have haM : |dysonGraphEdge t xm (-ua) va| ≤ P := by simpa only [hEqA, abs_neg] using haCap
  have hbM : |dysonGraphEdge t xm (-ub) vb| ≤ P := by simpa only [hEqB, abs_neg] using hbCap
  have hOrderM : dysonGraphEdge t xm (-ua) va ≤ dysonGraphEdge t xm (-ub) vb := by
    rw [hEqA, hEqB]; linarith only [hab]
  have hWinMa : |dysonGraphEdge t xm (-ua) va - dysonGraphEdge t xm (-u) v| ≤ 1 / (24 * P ^ 4) := by
    simpa only [xm, dysonGraphEdge_neg_source, neg_sub_neg, abs_sub_comm] using ha
  have hWinMb : |dysonGraphEdge t xm (-ub) vb - dysonGraphEdge t xm (-u) v| ≤ 1 / (24 * P ^ 4) := by
    simpa only [xm, dysonGraphEdge_neg_source, neg_sub_neg, abs_sub_comm] using hb
  have hShiftM : |dysonGraphEdge t xm (-ub) vb - dysonGraphEdge t xm (-ua) va| = (10000 * P ^ 10)⁻¹ := by
    rw [hEqB, hEqA, neg_sub_neg]; exact hShift
  have hStrictM : dysonGraphEdge t xm (-ua) va < dysonGraphEdge t xm (-ub) vb := by
    apply lt_of_le_of_ne hOrderM
    intro he
    rw [he, sub_self, abs_zero] at hShiftM
    exact (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hP0 10))).ne' hShiftM.symm
  obtain ⟨hBandMa, hBandMb, -⟩ := dyson_halfPhase_window_saddle_bands_and_distance xm ht hv hMassM kM hHalfM
    hva hvb hMassMa hMassMb rfl rfl hP1 hN hInv hOrderM hWinMa hWinMb
  obtain ⟨hra, hScaleA⟩ := dysonResidueRadialCutoff_properties x ua hva hP0
  obtain ⟨hrb, hScaleB⟩ := dysonResidueRadialCutoff_properties x ub hvb hP0
  have hHessA : ‖dysonSaddleHessian xm (-ua) va‖ = ‖dysonSaddleHessian x ua va‖ := by
    simp only [xm, dysonSaddleHessian_neg_source, Complex.norm_conj]
  have hHessB : ‖dysonSaddleHessian xm (-ub) vb‖ = ‖dysonSaddleHessian x ub vb‖ := by
    simp only [xm, dysonSaddleHessian_neg_source, Complex.norm_conj]
  let κA := ‖dysonSaddleHessian xm (-ua) va‖
  let κB := ‖dysonSaddleHessian xm (-ub) vb‖
  have hκA : 0 < κA := (dysonSaddleHessian_re_pos xm (-ua) hva).trans_le (Complex.re_le_norm _)
  have hκB : 0 < κB := (dysonSaddleHessian_re_pos xm (-ub) hvb).trans_le (Complex.re_le_norm _)
  have hScaleAM : κA * ra ^ 2 / 2 = ε := by dsimp only [κA]; rw [hHessA]; exact hScaleA
  have hScaleBM : κB * rb ^ 2 / 2 = ε := by dsimp only [κB]; rw [hHessB]; exact hScaleB
  let SaNC : ℝ → ℂ := fun r => -conj (Sa r)
  let SbNC : ℝ → ℂ := fun r => -conj (Sb r)
  let SaNCRev : ℝ → ℂ := fun r => -conj (Sa (-r))
  let SbNCRev : ℝ → ℂ := fun r => -conj (Sb (-r))
  have hDiffSaNC : Differentiable ℝ SaNC := (Complex.conjCLE.differentiable.comp hDa).neg
  have hDiffSbNC : Differentiable ℝ SbNC := (Complex.conjCLE.differentiable.comp hDb).neg
  have hDiffSaNCRev : Differentiable ℝ SaNCRev := hDiffSaNC.comp differentiable_neg
  have hDiffSbNCRev : Differentiable ℝ SbNCRev := hDiffSbNC.comp differentiable_neg
  have hDerivSaNC : Continuous (deriv SaNC) := by
    have hEq : deriv SaNC = fun r => -conj (deriv Sa r) := funext fun r =>
      ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDa r).hasDerivAt).neg).deriv
    rw [hEq]; exact (Complex.continuous_conj.comp hDCa).neg
  have hDerivSbNC : Continuous (deriv SbNC) := by
    have hEq : deriv SbNC = fun r => -conj (deriv Sb r) := funext fun r =>
      ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDb r).hasDerivAt).neg).deriv
    rw [hEq]; exact (Complex.continuous_conj.comp hDCb).neg
  have hZeroSaNC : SaNC 0 = stieltjesSpectralPoint (-ua) va := by
    simp only [SaNC, hZa, stieltjesSpectralPoint, Complex.ofReal_neg, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hZeroSbNC : SbNC 0 = stieltjesSpectralPoint (-ub) vb := by
    simp only [SbNC, hZb, stieltjesSpectralPoint, Complex.ofReal_neg, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hUpperSaNC (r : ℝ) : 0 < (SaNC r).im := by
    simpa only [SaNC, Complex.neg_im, Complex.conj_im, neg_neg] using hUa r
  have hUpperSbNC (r : ℝ) : 0 < (SbNC r).im := by
    simpa only [SbNC, Complex.neg_im, Complex.conj_im, neg_neg] using hUb r
  have hUpperSaNCRev (r : ℝ) : 0 < (SaNCRev r).im := hUpperSaNC (-r)
  have hUpperSbNCRev (r : ℝ) : 0 < (SbNCRev r).im := hUpperSbNC (-r)
  have hPhaseSaNCRev := (dyson_neg_conjugate_radial_phase_and_ends x hva Sa hDa.continuous hUa hPa hRighta hLefta).2.2.1
  have hPhaseSbNCRev := (dyson_neg_conjugate_radial_phase_and_ends x hvb Sb hDb.continuous hUb hPb hRightb hLeftb).2.2.1
  have hPhaseSaNC (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t xm (-ua) va) xm (SaNC r) =
      finiteDysonPhase t (dysonGraphEdge t xm (-ua) va) xm (stieltjesSpectralPoint (-ua) va) +
        ((κA * r ^ 2 / 2 : ℝ) : ℂ) := by
    simpa only [SaNC, SaNCRev, neg_neg, neg_sq, κA] using hPhaseSaNCRev (-r)
  have hPhaseSbNC (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t xm (-ub) vb) xm (SbNC r) =
      finiteDysonPhase t (dysonGraphEdge t xm (-ub) vb) xm (stieltjesSpectralPoint (-ub) vb) +
        ((κB * r ^ 2 / 2 : ℝ) : ℂ) := by
    simpa only [SbNC, SbNCRev, neg_neg, neg_sq, κB] using hPhaseSbNCRev (-r)
  have hLeftSaNCRev : Tendsto (fun r => (SaNCRev r).re) atBot atBot :=
    (dyson_neg_conjugate_radial_phase_and_ends x hva Sa hDa.continuous hUa hPa hRighta hLefta).2.2.2.2
  have hLeftSbNCRev : Tendsto (fun r => (SbNCRev r).re) atBot atBot :=
    (dyson_neg_conjugate_radial_phase_and_ends x hvb Sb hDb.continuous hUb hPb hRightb hLeftb).2.2.2.2
  let sAM := stieltjesSpectralPoint (-ua) va
  let sBM := stieltjesSpectralPoint (-ub) vb
  let zA₀ := SaNC ra
  let zB₀ := SbNC rb
  have hSideB_DB := dyson_source_far_radial_strict_graph_sides x ht hvb hvb hMassb hMassb
    hP hN hTime hInv hA hAP hSource hbCap hbCap (by rw [sub_self, abs_zero]; positivity)
    DB.graph DB.bounded_re DB.phase Sb hDb.continuous hUb hPb hRightb hLeftb
  have hSideA_DB := dyson_source_far_radial_strict_graph_sides x ht hvb hva hMassb hMassa
    hP hN hTime hInv hA hAP hSource hbCap haCap (by simpa only [abs_sub_comm] using hShift.le)
    DB.graph DB.bounded_re DB.phase Sa hDa.continuous hUa hPa hRighta hLefta
  have hAvoidZA : (DB.negConj.graph.path zA₀.im).re ≠ zA₀.re := by
    rw [DB.negConj_graph]
    have h1 := (hSideA_DB.2.2 ra le_rfl).ne
    simp only [zA₀, SaNC, DB.graph.negConj_path, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, neg_neg]
    intro he; exact h1 (by linarith only [he])
  have hAvoidZB : (DB.negConj.graph.path zB₀.im).re ≠ zB₀.re := by
    rw [DB.negConj_graph]
    have h1 := (hSideB_DB.2.2 rb le_rfl).ne
    simp only [zB₀, SbNC, DB.graph.negConj_path, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, neg_neg]
    intro he; exact h1 (by linarith only [he])
  have hzAP : finiteDysonPhase t (dysonGraphEdge t xm (-ua) va) xm zA₀ =
      finiteDysonPhase t (dysonGraphEdge t xm (-ua) va) xm sAM + (ε : ℂ) := by
    dsimp only [zA₀]; rw [hPhaseSaNC ra, hScaleAM]
  have hzBP : finiteDysonPhase t (dysonGraphEdge t xm (-ub) vb) xm zB₀ =
      finiteDysonPhase t (dysonGraphEdge t xm (-ub) vb) xm sBM + (ε : ℂ) := by
    dsimp only [zB₀]; rw [hPhaseSbNC rb, hScaleBM]
  let ZA := dysonRadialPhaseBranch SaNC hDiffSaNC.continuous κA
  let ZB := dysonRadialPhaseBranch SbNC hDiffSbNC.continuous κB
  have hZA := dysonRadialPhaseBranch_properties xm hva SaNC hDiffSaNC.continuous hUpperSaNC hPhaseSaNC
  have hZB := dysonRadialPhaseBranch_properties xm hvb SbNC hDiffSbNC.continuous hUpperSbNC hPhaseSbNC
  have hZBE : Tendsto ZB (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0)) (𝓝 sBM) := by
    simpa only [hZeroSbNC] using dysonRadialPhaseBranch_endpoint SbNC hDiffSbNC.continuous κB
  have hCutUndamp (f : Bool) := DB.negConj.undamped_principal_cutoff_slice_bound (hv₂ := hva) (hMass₂ := hMassMa)
    kM kM hBandMb hBandMa hP hN hTime hInv hA hAP hXM hbM haM hShiftM.le
    ZB hZB.1 hZB.2 hZBE zA₀ (hUpperSaNC ra) hAvoidZA hzAP f
  have hCutDamp (e : Bool) := DB.negConj.damped_principal_cutoff_slice_bound (hv₂ := hva) (hMass₂ := hMassMa)
    hv hMassM kM hHalfM hP hN hTime hInv hA hAP hXM hbM haM hOrderM hWinMb hWinMa hShiftM
    ZA hZA.1 hZA.2 zB₀ (hUpperSbNC rb) hAvoidZB hzBP e
  have hCapUndamp (f : Bool) := DB.negConj.vertical_cap_undamped_fixed_cutoff_principal_tendsto_zero (hv₂ := hvb)
    (hMass₂ := hMassMb) hXM SbNCRev hDiffSbNCRev.continuous hUpperSbNCRev hPhaseSbNCRev hLeftSbNCRev zA₀ hAvoidZA f
  have hCapDamp (e : Bool) := DB.negConj.vertical_cap_damped_fixed_cutoff_principal_tendsto_zero (hv₂ := hva)
    (hMass₂ := hMassMa) hStrictM hXM SaNCRev hDiffSaNCRev.continuous hUpperSaNCRev hPhaseSaNCRev hLeftSaNCRev zB₀ hAvoidZB e
  have hCapRevEq (U H T : ℝ) (e : Bool) (g : ℂ → ℂ) :
      (if e then (affineVerticalDysonContourArc U H 0 T (T + 1) (by linarith)).conjugate
        else affineVerticalDysonContourArc U H 0 T (T + 1) (by linarith)).integral g =
      -(∫ q in (-T - 1)..(-T),
          dysonConjugateIf e ((H : ℂ) * I) *
            g (dysonConjugateIf e (verticalLinePoint U (affineIntervalParameter 0 H (-T - 1) (-T) q)))) := by
    rw [affineVerticalDysonContourArc_signed_integral_any U H 0 T (T + 1) (by linarith) e g]
    have hSymm : (if e then ((VerticalGraph.vertical U).arc H 0).conjugate
        else (VerticalGraph.vertical U).arc H 0).integral g =
        -((if e then ((VerticalGraph.vertical U).arc 0 H).conjugate
          else (VerticalGraph.vertical U).arc 0 H).integral g) := by
      unfold DysonContourArc.integral
      cases e <;> exact intervalIntegral.integral_symm 0 H
    rw [hSymm, ← affineVerticalDysonContourArc_signed_integral_any U 0 H (-T - 1) (-T) (by linarith) e g]
    congr 1; unfold DysonContourArc.integral; congr 1; funext q
    have hSub : -T - (-T - 1) = (1 : ℝ) := by ring
    have hV : (affineVerticalDysonContourArc U 0 H (-T - 1) (-T) (by linarith)).velocity q = (H : ℂ) * I := by
      change (((H - 0) / (-T - (-T - 1)) : ℝ) : ℂ) * deriv (verticalLinePoint U) _ = _
      rw [deriv_verticalLinePoint, sub_zero, hSub, div_one]
    cases e <;> simp only [Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
      affineVerticalDysonContourArc_path, dysonConjugateIf, hV]
  have hCapU (f : Bool) : ∀ᶠ T : ℝ in atTop,
      ‖(if f then (affineVerticalDysonContourArc (SbNCRev (-T)).re (SbNCRev (-T)).im 0 T (T + 1) (by linarith)).conjugate
        else affineVerticalDysonContourArc (SbNCRev (-T)).re (SbNCRev (-T)).im 0 T (T + 1) (by linarith)).integral
        (dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀)‖ ≤ 1 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (hCapUndamp f) (1 / 4) (by norm_num)] with T hT
    rw [dist_zero_right] at hT
    rw [hCapRevEq, norm_neg, ← hEqB, ← DB.negConj_graph]
    exact hT.le
  have hCapD (e : Bool) : ∀ᶠ T : ℝ in atTop,
      ‖(if e then (affineVerticalDysonContourArc (SaNCRev (-T)).re (SaNCRev (-T)).im 0 T (T + 1) (by linarith)).conjugate
        else affineVerticalDysonContourArc (SaNCRev (-T)).re (SaNCRev (-T)).im 0 T (T + 1) (by linarith)).integral
        (dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀)‖ ≤ 1 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (hCapDamp e) (1 / 4) (by norm_num)] with T hT
    rw [dist_zero_right] at hT
    rw [hCapRevEq, norm_neg, ← hEqB, ← hEqA, ← DB.negConj_graph]
    exact hT.le
  filter_upwards [hCapU false, hCapU true, hCapD false, hCapD true] with T hUF hUT hDF hDT
  intro C₁ C₂ hRatI hExpI
  have hRatFun (v : ℂ) : nativePrincipalRationalGraphArm xm t (-b) DB.graph.negConj C₁.rightArc.negConj v =
      -dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀ v := by
    unfold nativePrincipalRationalGraphArm dysonUndampedPrincipalCutoffTransform
    dsimp only
    rw [C₁.rightArc.negConj_path, C₁.rightArc.negConj_path, C₁.right_start, C₁.right_end]
    have hReal : -conj ((Sa T).re : ℂ) = ((-(Sa T).re : ℝ) : ℂ) := by
      simp only [Complex.conj_ofReal, Complex.ofReal_neg]
    rw [hReal, ← mul_neg, ← integral_neg]
    congr 1; apply integral_congr_ae; exact ae_of_all _ fun y => by
      dsimp only [zA₀, SaNC]; rw [rationalArmLogCut_of_real]; ring
  have hExpFun (v : ℂ) : nativePrincipalExponentialGraphArm xm t (-b) (-a) DB.graph.negConj C₂.rightArc.negConj v =
      -dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀ v := by
    unfold nativePrincipalExponentialGraphArm dysonDampedPrincipalCutoffTransform
    dsimp only
    rw [C₂.rightArc.negConj_path, C₂.rightArc.negConj_path, C₂.right_start, C₂.right_end]
    have hReal : -conj ((Sb T).re : ℂ) = ((-(Sb T).re : ℝ) : ℂ) := by
      simp only [Complex.conj_ofReal, Complex.ofReal_neg]
    rw [hReal, ← mul_neg, ← integral_neg]
    congr 1; apply integral_congr_ae; exact ae_of_all _ fun y => by
      dsimp only [zB₀, SbNC]; rw [exponentialArmLogCut_of_real]; ring
  have hRatBranch (f : Bool) :
      ‖(if f then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj).integral
          (nativePrincipalRationalGraphArm xm t (-b) DB.graph.negConj C₁.rightArc.negConj)‖ ≤
        (4 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 + 1 / 4 := by
    let W := if f then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj
    let radB := c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T
    let Wrad := if f then radB.conjugate else radB
    let capB := affineVerticalDysonContourArc (SbNCRev (-T)).re (SbNCRev (-T)).im 0 T (T + 1) (by linarith)
    let Wcap := if f then capB.conjugate else capB
    have hOrd1 : rb ≤ T := C₂.order
    have hOrd2 : T ≤ T + 1 := by linarith
    have hI := hRatI f
    have hI1 : IntervalIntegrable (fun r => W.velocity r *
        nativePrincipalRationalGraphArm xm t (-b) DB.graph.negConj C₁.rightArc.negConj (W.path r)) volume rb T :=
      hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hOrd1 hOrd2))
    have hI2 : IntervalIntegrable (fun r => W.velocity r *
        nativePrincipalRationalGraphArm xm t (-b) DB.graph.negConj C₁.rightArc.negConj (W.path r)) volume T (T + 1) :=
      hI.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hOrd1 hOrd2) right_mem_uIcc)
    have hPcapB (q : ℝ) (hq : q ∈ Icc T (T + 1)) : capB.path q = C₂.rightArc.negConj.path q := by
      rw [C₂.rightArc.negConj_path, C₂.right_cap q hq]
      change verticalLinePoint (SbNCRev (-T)).re (affineIntervalParameter (SbNCRev (-T)).im 0 T (T + 1) q) =
        -conj (verticalLinePoint (Sb T).re (affineIntervalParameter (Sb T).im 0 T (T + 1) q))
      have hRe : (SbNCRev (-T)).re = -(Sb T).re := by
        simp only [SbNCRev, neg_neg, Complex.neg_re, Complex.conj_re]
      have hIm : (SbNCRev (-T)).im = (Sb T).im := by
        simp only [SbNCRev, neg_neg, Complex.neg_im, Complex.conj_im, neg_neg]
      rw [hRe, hIm]
      simp only [verticalLinePoint, Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hSplit : W.integral (nativePrincipalRationalGraphArm xm t (-b) DB.graph.negConj C₁.rightArc.negConj) =
        -(Wrad.integral (dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀) +
          Wcap.integral (dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀)) := by
      unfold DysonContourArc.integral
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      have hPrad : EqOn Wrad.path W.path (Icc rb T) := by
        intro q hq; cases f
        · change SbNC q = C₂.rightArc.negConj.path q
          rw [C₂.rightArc.negConj_path, C₂.right_radial q hq]
        · change conj (SbNC q) = conj (C₂.rightArc.negConj.path q)
          rw [C₂.rightArc.negConj_path, C₂.right_radial q hq]
      have hPcap : EqOn Wcap.path W.path (Icc T (T + 1)) := by
        intro q hq; cases f
        · exact hPcapB q hq
        · exact congrArg conj (hPcapB q hq)
      have hAErad := W.ae_path_velocity_eq_of_piece Wrad le_rfl hOrd1 hOrd2 hPrad
      have hAEcap := W.ae_path_velocity_eq_of_piece Wcap hOrd1 hOrd2 le_rfl hPcap
      have h1 : (∫ r in rb..T, W.velocity r *
          nativePrincipalRationalGraphArm xm t (-b) DB.graph.negConj C₁.rightArc.negConj (W.path r)) =
          -(∫ r in rb..T, Wrad.velocity r *
            dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀ (Wrad.path r)) := by
        rw [intervalIntegral.integral_of_le hOrd1, intervalIntegral.integral_of_le hOrd1, ← integral_neg]
        apply integral_congr_ae
        filter_upwards [hAErad] with r hr
        rw [hr.1, hr.2, hRatFun]; ring
      have h2 : (∫ r in T..(T + 1), W.velocity r *
          nativePrincipalRationalGraphArm xm t (-b) DB.graph.negConj C₁.rightArc.negConj (W.path r)) =
          -(∫ r in T..(T + 1), Wcap.velocity r *
            dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀ (Wcap.path r)) := by
        rw [intervalIntegral.integral_of_le hOrd2, intervalIntegral.integral_of_le hOrd2, ← integral_neg]
        apply integral_congr_ae
        filter_upwards [hAEcap] with r hr
        rw [hr.1, hr.2, hRatFun]; ring
      rw [h1, h2]; ring
    have hCapB : ‖Wcap.integral (dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀)‖ ≤ 1 / 4 := by
      cases f
      · exact hUF
      · exact hUT
    have hRadB : ‖Wrad.integral (dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀)‖ ≤
        (4 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
      rw [dyson_annular_radial_integral_eq_phase_arc xm ht hvb hMassMb SbNC hDiffSbNC hDerivSbNC
        hUpperSbNC hPhaseSbNC hrb C₂.order f]
      have hOrdP : κB * rb ^ 2 / 2 ≤ κB * T ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hrb.le (hrb.trans_le C₂.order).le).mpr C₂.order) hκB.le) (by norm_num)
      have hSub : Ioc (κB * rb ^ 2 / 2) (κB * T ^ 2 / 2) ⊆ Ioi ε := by
        rw [hScaleBM]; exact fun _ hr => hr.1
      unfold DysonContourArc.integral
      rw [intervalIntegral.integral_of_le hOrdP]
      have hEqH : ∀ r ∈ Ioc (κB * rb ^ 2 / 2) (κB * T ^ 2 / 2),
          (if f then (dysonRadialAnnularPhaseArc xm ht hvb hMassMb SbNC hDiffSbNC hUpperSbNC hPhaseSbNC hrb C₂.order).conjugate
            else dysonRadialAnnularPhaseArc xm ht hvb hMassMb SbNC hDiffSbNC hUpperSbNC hPhaseSbNC hrb C₂.order).velocity r *
          dysonUndampedPrincipalCutoffTransform xm t (-b) DB.graph.negConj zA₀
            ((if f then (dysonRadialAnnularPhaseArc xm ht hvb hMassMb SbNC hDiffSbNC hUpperSbNC hPhaseSbNC hrb C₂.order).conjugate
              else dysonRadialAnnularPhaseArc xm ht hvb hMassMb SbNC hDiffSbNC hUpperSbNC hPhaseSbNC hrb C₂.order).path r) =
          dysonConjugateIf f ((deriv (finiteDysonPhase t (dysonGraphEdge t xm (-ub) vb) xm) (positiveCurveExtension ZB sBM r))⁻¹) *
            dysonUndampedPrincipalCutoffTransform xm t (dysonGraphEdge t xm (-ub) vb) DB.negConj.graph zA₀
              (dysonConjugateIf f (positiveCurveExtension ZB sBM r)) := by
        intro r _
        rw [hEqB, DB.negConj_graph]
        cases f <;> simp only [Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
          dysonRadialAnnularPhaseArc_path, dysonRadialAnnularPhaseArc_velocity, dysonConjugateIf, ZB, κB, sBM, hEqB]
      rw [setIntegral_congr_fun measurableSet_Ioc hEqH]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_set (hCutUndamp f).1.norm (ae_of_all _ fun _ => norm_nonneg _)
          (ae_of_all _ fun _ hmem => hSub hmem)).trans (hCutUndamp f).2)
    rw [hSplit, norm_neg]
    exact (norm_add_le _ _).trans (by linarith only [hCapB, hRadB])
  have hExpBranch (e : Bool) :
      ‖(if e then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj).integral
          (nativePrincipalExponentialGraphArm xm t (-b) (-a) DB.graph.negConj C₂.rightArc.negConj)‖ ≤
        (8 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 + 1 / 4 := by
    let W := if e then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj
    let radA := c1DysonContourArc SaNC hDiffSaNC hDerivSaNC ra T
    let Wrad := if e then radA.conjugate else radA
    let capA := affineVerticalDysonContourArc (SaNCRev (-T)).re (SaNCRev (-T)).im 0 T (T + 1) (by linarith)
    let Wcap := if e then capA.conjugate else capA
    have hOrd1 : ra ≤ T := C₁.order
    have hOrd2 : T ≤ T + 1 := by linarith
    have hI := hExpI e
    have hI1 : IntervalIntegrable (fun q => W.velocity q *
        nativePrincipalExponentialGraphArm xm t (-b) (-a) DB.graph.negConj C₂.rightArc.negConj (W.path q)) volume ra T :=
      hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hOrd1 hOrd2))
    have hI2 : IntervalIntegrable (fun q => W.velocity q *
        nativePrincipalExponentialGraphArm xm t (-b) (-a) DB.graph.negConj C₂.rightArc.negConj (W.path q)) volume T (T + 1) :=
      hI.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hOrd1 hOrd2) right_mem_uIcc)
    have hPcapA (q : ℝ) (hq : q ∈ Icc T (T + 1)) : capA.path q = C₁.rightArc.negConj.path q := by
      rw [C₁.rightArc.negConj_path, C₁.right_cap q hq]
      change verticalLinePoint (SaNCRev (-T)).re (affineIntervalParameter (SaNCRev (-T)).im 0 T (T + 1) q) =
        -conj (verticalLinePoint (Sa T).re (affineIntervalParameter (Sa T).im 0 T (T + 1) q))
      have hRe : (SaNCRev (-T)).re = -(Sa T).re := by
        simp only [SaNCRev, neg_neg, Complex.neg_re, Complex.conj_re]
      have hIm : (SaNCRev (-T)).im = (Sa T).im := by
        simp only [SaNCRev, neg_neg, Complex.neg_im, Complex.conj_im, neg_neg]
      rw [hRe, hIm]
      simp only [verticalLinePoint, Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hSplit : W.integral (nativePrincipalExponentialGraphArm xm t (-b) (-a) DB.graph.negConj C₂.rightArc.negConj) =
        -(Wrad.integral (dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀) +
          Wcap.integral (dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀)) := by
      unfold DysonContourArc.integral
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      have hPrad : EqOn Wrad.path W.path (Icc ra T) := by
        intro q hq; cases e
        · change SaNC q = C₁.rightArc.negConj.path q
          rw [C₁.rightArc.negConj_path, C₁.right_radial q hq]
        · change conj (SaNC q) = conj (C₁.rightArc.negConj.path q)
          rw [C₁.rightArc.negConj_path, C₁.right_radial q hq]
      have hPcap : EqOn Wcap.path W.path (Icc T (T + 1)) := by
        intro q hq; cases e
        · exact hPcapA q hq
        · exact congrArg conj (hPcapA q hq)
      have hAErad := W.ae_path_velocity_eq_of_piece Wrad le_rfl hOrd1 hOrd2 hPrad
      have hAEcap := W.ae_path_velocity_eq_of_piece Wcap hOrd1 hOrd2 le_rfl hPcap
      have h1 : (∫ q in ra..T, W.velocity q *
          nativePrincipalExponentialGraphArm xm t (-b) (-a) DB.graph.negConj C₂.rightArc.negConj (W.path q)) =
          -(∫ q in ra..T, Wrad.velocity q *
            dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀ (Wrad.path q)) := by
        rw [intervalIntegral.integral_of_le hOrd1, intervalIntegral.integral_of_le hOrd1, ← integral_neg]
        apply integral_congr_ae
        filter_upwards [hAErad] with q hq
        rw [hq.1, hq.2, hExpFun]; ring
      have h2 : (∫ q in T..(T + 1), W.velocity q *
          nativePrincipalExponentialGraphArm xm t (-b) (-a) DB.graph.negConj C₂.rightArc.negConj (W.path q)) =
          -(∫ q in T..(T + 1), Wcap.velocity q *
            dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀ (Wcap.path q)) := by
        rw [intervalIntegral.integral_of_le hOrd2, intervalIntegral.integral_of_le hOrd2, ← integral_neg]
        apply integral_congr_ae
        filter_upwards [hAEcap] with q hq
        rw [hq.1, hq.2, hExpFun]; ring
      rw [h1, h2]; ring
    have hCapB : ‖Wcap.integral (dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀)‖ ≤ 1 / 4 := by
      cases e
      · exact hDF
      · exact hDT
    have hRadB : ‖Wrad.integral (dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀)‖ ≤
        (8 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
      rw [dyson_annular_radial_integral_eq_phase_arc xm ht hva hMassMa SaNC hDiffSaNC hDerivSaNC
        hUpperSaNC hPhaseSaNC hra C₁.order e]
      have hOrdP : κA * ra ^ 2 / 2 ≤ κA * T ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hra.le (hra.trans_le C₁.order).le).mpr C₁.order) hκA.le) (by norm_num)
      have hSub : Ioc (κA * ra ^ 2 / 2) (κA * T ^ 2 / 2) ⊆ Ioi ε := by
        rw [hScaleAM]; exact fun _ hr => hr.1
      unfold DysonContourArc.integral
      rw [intervalIntegral.integral_of_le hOrdP]
      have hEqH : ∀ r ∈ Ioc (κA * ra ^ 2 / 2) (κA * T ^ 2 / 2),
          (if e then (dysonRadialAnnularPhaseArc xm ht hva hMassMa SaNC hDiffSaNC hUpperSaNC hPhaseSaNC hra C₁.order).conjugate
            else dysonRadialAnnularPhaseArc xm ht hva hMassMa SaNC hDiffSaNC hUpperSaNC hPhaseSaNC hra C₁.order).velocity r *
          dysonDampedPrincipalCutoffTransform xm t (-b) (-a) DB.graph.negConj zB₀
            ((if e then (dysonRadialAnnularPhaseArc xm ht hva hMassMa SaNC hDiffSaNC hUpperSaNC hPhaseSaNC hra C₁.order).conjugate
              else dysonRadialAnnularPhaseArc xm ht hva hMassMa SaNC hDiffSaNC hUpperSaNC hPhaseSaNC hra C₁.order).path r) =
          dysonConjugateIf e ((deriv (finiteDysonPhase t (dysonGraphEdge t xm (-ua) va) xm) (positiveCurveExtension ZA sAM r))⁻¹) *
            dysonDampedPrincipalCutoffTransform xm t (dysonGraphEdge t xm (-ub) vb) (dysonGraphEdge t xm (-ua) va)
              DB.negConj.graph zB₀ (dysonConjugateIf e (positiveCurveExtension ZA sAM r)) := by
        intro r _
        rw [hEqA, hEqB, DB.negConj_graph]
        cases e <;> simp only [Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
          dysonRadialAnnularPhaseArc_path, dysonRadialAnnularPhaseArc_velocity, dysonConjugateIf, ZA, κA, sAM, hEqA]
      rw [setIntegral_congr_fun measurableSet_Ioc hEqH]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_set (hCutDamp e).1.norm (ae_of_all _ fun _ => norm_nonneg _)
          (ae_of_all _ fun _ hmem => hSub hmem)).trans (hCutDamp e).2)
    rw [hSplit, norm_neg]
    exact (norm_add_le _ _).trans (by linarith only [hCapB, hRadB])
  have hR0 := hRatBranch false; have hR1 := hRatBranch true
  have hE0 := hExpBranch false; have hE1 := hExpBranch true
  simp only [Bool.false_eq_true, if_false, if_true] at hR0 hR1 hE0 hE1
  unfold nativeOriginalColoredPrincipalPair
  exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))).trans
    (by nlinarith only [hR0, hR1, hE0, hE1, hLog5])

/-- The difference between the capped diagonal far corners `(0,0)_cap, (2,2)_cap` and the genuine
radial diagonal far corners `(0,0)_rad, (2,2)_rad` is bounded by a uniform `M T → 0`. -/
theorem eventually_dyson_capped_diagonal_corners_sub_radial_tendsto_zero {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u v ua va ub vb A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2))
    (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va = t⁻¹) (hMassb : dysonHeightMass x ub vb = t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (ha : |dysonGraphEdge t x ua va - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hb : |dysonGraphEdge t x ub vb - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hShift : |dysonGraphEdge t x ua va - dysonGraphEdge t x ub vb| = (10000 * P ^ 10)⁻¹)
    (hA : 0 ≤ A) (hAP : A ≤ P)
    (haCap : |dysonGraphEdge t x ua va| ≤ P) (hbCap : |dysonGraphEdge t x ub vb| ≤ P)
    (hSource : ∀ i, |x i| ≤ A)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (Sa Sb : ℝ → ℂ)
    (hDa : Differentiable ℝ Sa) (hDCa : Continuous (deriv Sa))
    (hDb : Differentiable ℝ Sb) (hDCb : Continuous (deriv Sb))
    (hZa : Sa 0 = stieltjesSpectralPoint ua va) (hZb : Sb 0 = stieltjesSpectralPoint ub vb)
    (hUa : ∀ r, 0 < (Sa r).im) (hUb : ∀ r, 0 < (Sb r).im)
    (hPa : ∀ r, finiteDysonPhase t (dysonGraphEdge t x ua va) x (Sa r) =
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va) +
        ((‖dysonSaddleHessian x ua va‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hPb : ∀ r, finiteDysonPhase t (dysonGraphEdge t x ub vb) x (Sb r) =
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb) +
        ((‖dysonSaddleHessian x ub vb‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hLefta : Tendsto (fun r => (Sa r).re) atBot atBot)
    (hRighta : Tendsto (fun r => (Sa r).re) atTop atTop)
    (hLeftb : Tendsto (fun r => (Sb r).re) atBot atBot)
    (hRightb : Tendsto (fun r => (Sb r).re) atTop atTop)
    (cL cR : ℝ → ℝ)
    (hLines : ∀ᶠ T in atTop, ∀ r ∈ Icc (-T) T,
      cL T < (Sb r).re ∧ (Sb r).re < cR T ∧ cL T < (Sa r).re ∧ (Sa r).re < cR T) :
    let ra := dysonResidueRadialCutoff x ua va P
    let rb := dysonResidueRadialCutoff x ub vb P
    let a := dysonGraphEdge t x ua va
    let b := dysonGraphEdge t x ub vb
    ∃ M : ℝ → ℝ, Tendsto M atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop,
        ∀ (C₁ : DysonRealCappedFarArcPair Sa DB.graph DA.graph ra T)
          (C₂ : DysonRealCappedFarArcPair Sb DA.graph DB.graph rb T),
        let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
        (∀ e f : Bool, Integrable (dysonNativeProductKernel
          (if e then C₂.leftArc.conjugate else C₂.leftArc)
          (if f then C₁.leftArc.conjugate else C₁.leftArc) F)
          ((volume.restrict (Ioc (-T - 1) (-rb))).prod (volume.restrict (Ioc (-T - 1) (-ra))))) →
        (∀ e f : Bool, Integrable (dysonNativeProductKernel
          (if e then C₂.rightArc.conjugate else C₂.rightArc)
          (if f then C₁.rightArc.conjugate else C₁.rightArc) F)
          ((volume.restrict (Ioc rb (T + 1))).prod (volume.restrict (Ioc ra (T + 1))))) →
        ‖nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F -
          nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDb hDCb (-T) (-rb))
            (c1DysonContourArc Sa hDa hDCa (-T) (-ra)) F‖ ≤ M T ∧
        ‖nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc F -
          nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDb hDCb rb T)
            (c1DysonContourArc Sa hDa hDCa ra T) F‖ ≤ M T := by
  intro ra rb a b
  have hP0 : 0 < P := by linarith only [hP]
  have hra := (dysonResidueRadialCutoff_properties x ua hva hP0).1
  have hrb := (dysonResidueRadialCutoff_properties x ub hvb hP0).1
  have hCutsCap (left : Bool) : ∀ᶠ T in atTop,
      cL T < (Sb (if left then -T else T)).re ∧ (Sb (if left then -T else T)).re < cR T ∧
      cL T < (Sa (if left then -T else T)).re ∧ (Sa (if left then -T else T)).re < cR T := by
    filter_upwards [hLines, eventually_ge_atTop (0 : ℝ)] with T hT hT0
    have hMem : (if left then -T else T) ∈ Icc (-T) T := by
      cases left <;> simp only [Bool.false_eq_true, if_false, if_true, mem_Icc] <;> constructor <;> linarith only [hT0]
    exact hT _ hMem
  have hLinesFirst (left : Bool) : ∀ᶠ T in atTop,
      cL T < (Sb (if left then -T else T)).re ∧ (Sb (if left then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-T) T, cL T < (Sa r).re ∧ (Sa r).re < cR T := by
    filter_upwards [hLines, hCutsCap left] with T hT hC
    exact ⟨hC.1, hC.2.1, fun r hr => ⟨(hT r hr).2.2.1, (hT r hr).2.2.2⟩⟩
  have hLinesSecond (left : Bool) : ∀ᶠ T in atTop,
      cL T < (Sa (if left then -T else T)).re ∧ (Sa (if left then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-T) T, cL T < (Sb r).re ∧ (Sb r).re < cR T := by
    filter_upwards [hLines, hCutsCap left] with T hT hC
    exact ⟨hC.2.2.1, hC.2.2.2, fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩⟩
  have hCap (left e f : Bool) := dyson_actual_cap_corners_tendsto_zero x ht hab hvb hva hMassb hMassa
    hA hSource DA.graph DB.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound
    DB.bounded_re DB.velocity_measurable DB.velocity_bound
    Sb Sa hDb hDCb hZb hUb hPb hDa hDCa hZa hUa hPa cR cL left left e f (hCutsCap left)
  have hFirst (left e f : Bool) := dyson_source_first_cap_full_window_native_mass_tendsto_zero x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource DA DB
    Sb hDb.continuous hUb hPb hLeftb hRightb Sa hDa hDCa hZa hUa hPa hLefta hRighta cR cL left e f (hLinesFirst left)
  have hSecond (left f e : Bool) := dyson_source_second_cap_full_window_native_mass_tendsto_zero x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP hSource haCap hbCap DA DB
    Sa hDa.continuous hUa hPa hLefta hRighta Sb hDb hDCb hZb hUb hPb hLeftb hRightb cR cL left f e (hLinesSecond left)
  let capMass : Bool → Bool → Bool → ℝ → ℝ := fun left e f T =>
    let Z₁ := Sb (if left then -T else T)
    let Z₂ := Sa (if left then -T else T)
    let U := if e then ((VerticalGraph.vertical Z₁.re).arc 0 Z₁.im).conjugate
      else (VerticalGraph.vertical Z₁.re).arc 0 Z₁.im
    let V := if f then ((VerticalGraph.vertical Z₂.re).arc 0 Z₂.im).conjugate
      else (VerticalGraph.vertical Z₂.re).arc 0 Z₂.im
    let K := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
    ∫ p, ‖((Icc 0 Z₁.im) ×ˢ (Icc 0 Z₂.im)).indicator
      (fun q : ℝ × ℝ => U.velocity q.1 * V.velocity q.2 * K (U.path q.1) (V.path q.2)) p‖ ∂volume.prod volume
  let firstMass : Bool → Bool → Bool → ℝ → ℝ := fun left e f T =>
    let Z := Sb (if left then -T else T)
    ∫ p, ‖dysonCombinedFirstVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T) Z.re Sa e f p‖
      ∂(volume.restrict (Icc 0 Z.im)).prod (volume.restrict (Icc (-T) T))
  let secondMass : Bool → Bool → Bool → ℝ → ℝ := fun left f e T =>
    let Z := Sa (if left then -T else T)
    ∫ p, ‖dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T) Z.re Sb f e p‖
      ∂(volume.restrict (Icc 0 Z.im)).prod (volume.restrict (Icc (-T) T))
  let M : ℝ → ℝ := fun T =>
    ∑ l : Bool, ∑ e : Bool, ∑ f : Bool, (capMass l e f T + firstMass l e f T + secondMass l f e T)
  have hMZero : Tendsto M atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _l : Bool, ∑ _e : Bool, ∑ _f : Bool, ((0 : ℝ) + 0 + 0) := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun e _ => tendsto_finsetSum _ fun f _ =>
      ((hCap l e f).2.1.add (hFirst l e f).2.1).add (hSecond l f e).2.1
  have hAllEv : ∀ᶠ T : ℝ in atTop,
      (∀ l e f : Bool,
        Integrable (((Icc 0 (Sb (if l then -T else T)).im) ×ˢ (Icc 0 (Sa (if l then -T else T)).im)).indicator
          (fun q : ℝ × ℝ =>
            (if e then ((VerticalGraph.vertical (Sb (if l then -T else T)).re).arc 0 (Sb (if l then -T else T)).im).conjugate
              else (VerticalGraph.vertical (Sb (if l then -T else T)).re).arc 0 (Sb (if l then -T else T)).im).velocity q.1 *
            (if f then ((VerticalGraph.vertical (Sa (if l then -T else T)).re).arc 0 (Sa (if l then -T else T)).im).conjugate
              else (VerticalGraph.vertical (Sa (if l then -T else T)).re).arc 0 (Sa (if l then -T else T)).im).velocity q.2 *
            dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
              ((if e then ((VerticalGraph.vertical (Sb (if l then -T else T)).re).arc 0 (Sb (if l then -T else T)).im).conjugate
                else (VerticalGraph.vertical (Sb (if l then -T else T)).re).arc 0 (Sb (if l then -T else T)).im).path q.1)
              ((if f then ((VerticalGraph.vertical (Sa (if l then -T else T)).re).arc 0 (Sa (if l then -T else T)).im).conjugate
                else (VerticalGraph.vertical (Sa (if l then -T else T)).re).arc 0 (Sa (if l then -T else T)).im).path q.2)))
          (volume.prod volume) ∧
        Integrable (dysonCombinedFirstVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T)
          (Sb (if l then -T else T)).re Sa e f)
          ((volume.restrict (Icc 0 (Sb (if l then -T else T)).im)).prod (volume.restrict (Icc (-T) T))) ∧
        Integrable (dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T)
          (Sa (if l then -T else T)).re Sb f e)
          ((volume.restrict (Icc 0 (Sa (if l then -T else T)).im)).prod (volume.restrict (Icc (-T) T)))) := by
    exact Filter.eventually_all.mpr fun l => Filter.eventually_all.mpr fun e => Filter.eventually_all.mpr fun f =>
      ((hCap l e f).1.and (hFirst l e f).1).and (hSecond l f e).1 |>.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  refine ⟨M, hMZero, ?_⟩
  filter_upwards [hAllEv] with T hIntAll
  intro C₁ C₂ F hLeftI hRightI
  -- Helper: bound each of the 3 boundary pieces for `(left, e, f)`
  have hPieces (left e f : Bool) :
      let Z₁ := Sb (if left then -T else T)
      let Z₂ := Sa (if left then -T else T)
      let Vcap₁ := if e then ((VerticalGraph.vertical Z₁.re).arc 0 Z₁.im).conjugate
        else (VerticalGraph.vertical Z₁.re).arc 0 Z₁.im
      let Vcap₂ := if f then ((VerticalGraph.vertical Z₂.re).arc 0 Z₂.im).conjugate
        else (VerticalGraph.vertical Z₂.re).arc 0 Z₂.im
      let l₁ := if left then -T else rb
      let u₁ := if left then -rb else T
      let l₂ := if left then -T else ra
      let u₂ := if left then -ra else T
      let Urad := if e then (c1DysonContourArc Sb hDb hDCb l₁ u₁).conjugate else c1DysonContourArc Sb hDb hDCb l₁ u₁
      let Vrad := if f then (c1DysonContourArc Sa hDa hDCa l₂ u₂).conjugate else c1DysonContourArc Sa hDa hDCa l₂ u₂
      ‖Vcap₁.integral (fun z => Vcap₂.integral (F z))‖ ≤ capMass left e f T ∧
      ‖Vcap₁.integral (fun z => Vrad.integral (F z))‖ ≤ firstMass left e f T ∧
      ‖Urad.integral (fun z => Vcap₂.integral (F z))‖ ≤ secondMass left f e T := by
    intro Z₁ Z₂ Vcap₁ Vcap₂ l₁ u₁ l₂ u₂ Urad Vrad
    have hOrd₁ : l₁ ≤ u₁ := by cases left; exact C₂.order; exact neg_le_neg C₂.order
    have hOrd₂ : l₂ ≤ u₂ := by cases left; exact C₁.order; exact neg_le_neg C₁.order
    have hSub₁ : Ioc l₁ u₁ ⊆ Icc (-T) T := by
      cases left <;> simp only [l₁, u₁, Bool.false_eq_true, if_false, if_true]
      · exact fun q hq => ⟨by linarith only [hrb, C₂.order, hq.1], hq.2⟩
      · exact fun q hq => ⟨hq.1.le, by linarith only [hrb, C₂.order, hq.2]⟩
    have hSub₂ : Ioc l₂ u₂ ⊆ Icc (-T) T := by
      cases left <;> simp only [l₂, u₂, Bool.false_eq_true, if_false, if_true]
      · exact fun q hq => ⟨by linarith only [hra, C₁.order, hq.1], hq.2⟩
      · exact fun q hq => ⟨hq.1.le, by linarith only [hra, C₁.order, hq.2]⟩
    have hI := hIntAll left e f
    refine ⟨?_, ?_, ?_⟩
    · -- cap × cap
      let G := ((Icc 0 Z₁.im) ×ˢ (Icc 0 Z₂.im)).indicator
        (fun q : ℝ × ℝ => Vcap₁.velocity q.1 * Vcap₂.velocity q.2 * F (Vcap₁.path q.1) (Vcap₂.path q.2))
      have hGI : Integrable G (volume.prod volume) := hI.1
      have hProdI : Integrable (dysonNativeProductKernel Vcap₁ Vcap₂ F)
          ((volume.restrict (Ioc 0 Z₁.im)).prod (volume.restrict (Ioc 0 Z₂.im))) := by
        rw [Measure.prod_restrict]
        refine (hGI.integrableOn (s := Ioc 0 Z₁.im ×ˢ Ioc 0 Z₂.im)).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        have hMem : p ∈ Icc 0 Z₁.im ×ˢ Icc 0 Z₂.im := ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
        dsimp only [G, dysonNativeProductKernel]
        rw [Set.indicator_of_mem hMem]
      rw [Vcap₁.double_integral_eq_product Vcap₂ (hUb _).le (hUa _).le F hProdI]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [Measure.prod_restrict]
      have hEqInt : (∫ p in Ioc 0 Z₁.im ×ˢ Ioc 0 Z₂.im, ‖dysonNativeProductKernel Vcap₁ Vcap₂ F p‖ ∂volume.prod volume) =
          ∫ p in Ioc 0 Z₁.im ×ˢ Ioc 0 Z₂.im, ‖G p‖ ∂volume.prod volume := by
        apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
        intro p hp
        have hMem : p ∈ Icc 0 Z₁.im ×ˢ Icc 0 Z₂.im := ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
        dsimp only [G, dysonNativeProductKernel]
        rw [Set.indicator_of_mem hMem]
      rw [hEqInt]
      exact setIntegral_le_integral hGI.norm (ae_of_all _ fun _ => norm_nonneg _)
    · -- cap × radial
      have hKerEq : dysonNativeProductKernel Vcap₁ Vrad F =
          dysonCombinedFirstVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T) Z₁.re Sa e f := by
        funext p
        cases e <;> cases f <;>
          simp only [dysonNativeProductKernel, dysonCombinedFirstVerticalCapKernel,
            Vcap₁, Vrad, Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
            VerticalGraph.arc, VerticalGraph.vertical, verticalLinePoint, c1DysonContourArc,
            dysonConjugateIf, F]
      have hMeasLe : (volume.restrict (Ioc 0 Z₁.im)).prod (volume.restrict (Ioc l₂ u₂)) ≤
          (volume.restrict (Icc 0 Z₁.im)).prod (volume.restrict (Icc (-T) T)) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self hSub₂) le_rfl
      have hProdI : Integrable (dysonNativeProductKernel Vcap₁ Vrad F)
          ((volume.restrict (Ioc 0 Z₁.im)).prod (volume.restrict (Ioc l₂ u₂))) := by
        rw [hKerEq]; exact hI.2.1.mono_measure hMeasLe
      rw [Vcap₁.double_integral_eq_product Vrad (hUb _).le hOrd₂ F hProdI]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [hKerEq]
      exact integral_mono_measure hMeasLe (ae_of_all _ fun _ => norm_nonneg _) hI.2.1.norm
    · -- radial × cap
      have hKerEq : dysonNativeProductKernel Urad Vcap₂ F =
          fun p => dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T) Z₂.re Sb f e p.swap := by
        funext p
        cases e <;> cases f <;>
          simp only [dysonNativeProductKernel, dysonCombinedSecondVerticalCapKernel,
            Urad, Vcap₂, Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
            VerticalGraph.arc, VerticalGraph.vertical, verticalLinePoint, c1DysonContourArc,
            dysonConjugateIf, Prod.swap, F] <;> ring
      have hMeasLe : (volume.restrict (Ioc 0 Z₂.im)).prod (volume.restrict (Ioc l₁ u₁)) ≤
          (volume.restrict (Icc 0 Z₂.im)).prod (volume.restrict (Icc (-T) T)) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self hSub₁) le_rfl
      have hProdI : Integrable (dysonNativeProductKernel Urad Vcap₂ F)
          ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc 0 Z₂.im))) := by
        rw [hKerEq]
        exact (hI.2.2.mono_measure hMeasLe).swap
      rw [Urad.double_integral_eq_product Vcap₂ hOrd₁ (hUa _).le F hProdI]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [hKerEq]
      have hSwapInt : (∫ p, ‖dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T)
            Z₂.re Sb f e p.swap‖ ∂(volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc 0 Z₂.im))) =
          ∫ p, ‖dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T)
            Z₂.re Sb f e p‖ ∂(volume.restrict (Ioc 0 Z₂.im)).prod (volume.restrict (Ioc l₁ u₁)) :=
        integral_prod_swap (f := fun p => ‖dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t a b (cR T) (cL T)
            Z₂.re Sb f e p‖)
      rw [hSwapInt]
      exact integral_mono_measure hMeasLe (ae_of_all _ fun _ => norm_nonneg _) hI.2.2.norm
  have hNonneg (l e f : Bool) : 0 ≤ capMass l e f T + firstMass l e f T + secondMass l f e T :=
    add_nonneg (add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
      (integral_nonneg fun _ => norm_nonneg _)
  constructor
  · -- LEFT corner `(0,0)`
    have hDiffPair (e f : Bool) :
        ‖(if e then C₂.leftArc.conjugate else C₂.leftArc).integral
            (fun z => (if f then C₁.leftArc.conjugate else C₁.leftArc).integral (F z)) -
          (if e then (c1DysonContourArc Sb hDb hDCb (-T) (-rb)).conjugate else c1DysonContourArc Sb hDb hDCb (-T) (-rb)).integral
            (fun z => (if f then (c1DysonContourArc Sa hDa hDCa (-T) (-ra)).conjugate
              else c1DysonContourArc Sa hDa hDCa (-T) (-ra)).integral (F z))‖ ≤
          capMass true e f T + firstMass true e f T + secondMass true f e T := by
      let U := if e then C₂.leftArc.conjugate else C₂.leftArc
      let V := if f then C₁.leftArc.conjugate else C₁.leftArc
      let U₁ := if e then (affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)).conjugate
        else affineVerticalDysonContourArc (Sb (-T)).re 0 (Sb (-T)).im (-T - 1) (-T) (by linarith)
      let U₂ := if e then (c1DysonContourArc Sb hDb hDCb (-T) (-rb)).conjugate else c1DysonContourArc Sb hDb hDCb (-T) (-rb)
      let V₁ := if f then (affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)).conjugate
        else affineVerticalDysonContourArc (Sa (-T)).re 0 (Sa (-T)).im (-T - 1) (-T) (by linarith)
      let V₂ := if f then (c1DysonContourArc Sa hDa hDCa (-T) (-ra)).conjugate else c1DysonContourArc Sa hDa hDCa (-T) (-ra)
      have hSplit := double_integral_eq_four_subarcs U V (by linarith) (neg_le_neg C₂.order)
        (by linarith) (neg_le_neg C₁.order) U₁ U₂ V₁ V₂
        (fun q hq => by cases e; exact (C₂.left_cap q hq).symm; exact congrArg conj (C₂.left_cap q hq).symm)
        (fun q hq => by cases e; exact (C₂.left_radial q hq).symm; exact congrArg conj (C₂.left_radial q hq).symm)
        (fun r hr => by cases f; exact (C₁.left_cap r hr).symm; exact congrArg conj (C₁.left_cap r hr).symm)
        (fun r hr => by cases f; exact (C₁.left_radial r hr).symm; exact congrArg conj (C₁.left_radial r hr).symm)
        F (hLeftI e f)
      have hSubEq : U.integral (fun z => V.integral (F z)) - U₂.integral (fun z => V₂.integral (F z)) =
          U₁.integral (fun z => V₁.integral (F z)) +
          U₁.integral (fun z => V₂.integral (F z)) +
          U₂.integral (fun z => V₁.integral (F z)) := by rw [hSplit]; ring
      rw [hSubEq]
      let Avert := if f then ((VerticalGraph.vertical (Sa (-T)).re).arc 0 (Sa (-T)).im).conjugate
        else (VerticalGraph.vertical (Sa (-T)).re).arc 0 (Sa (-T)).im
      let Bvert := if e then ((VerticalGraph.vertical (Sb (-T)).re).arc 0 (Sb (-T)).im).conjugate
        else (VerticalGraph.vertical (Sb (-T)).re).arc 0 (Sb (-T)).im
      have hInner : (fun z => V₁.integral (F z)) = fun z => Avert.integral (F z) :=
        funext fun z => affineVerticalDysonContourArc_signed_integral_any _ _ _ _ _ _ f (F z)
      have hOuter : U₁.integral (fun z => V₁.integral (F z)) =
          Bvert.integral (fun z => V₁.integral (F z)) :=
        affineVerticalDysonContourArc_signed_integral_any _ _ _ _ _ _ e _
      have hT1 := hOuter.trans (congrArg Bvert.integral hInner)
      have hT2 : U₁.integral (fun z => V₂.integral (F z)) =
          Bvert.integral (fun z => V₂.integral (F z)) :=
        affineVerticalDysonContourArc_signed_integral_any _ _ _ _ _ _ e _
      have hT3 := congrArg U₂.integral hInner
      rw [hT1, hT2, hT3]
      have hP := hPieces true e f
      exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
        (add_le_add (add_le_add hP.1 hP.2.1) hP.2.2)
    have h00 := hDiffPair false false; have h01 := hDiffPair false true
    have h10 := hDiffPair true false; have h11 := hDiffPair true true
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    unfold nativeFourReflectedDoubleIntegral
    have hAlg : ∀ a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℂ,
        (a₀₀ - a₀₁ - a₁₀ + a₁₁) - (b₀₀ - b₀₁ - b₁₀ + b₁₁) =
        (a₀₀ - b₀₀) - (a₀₁ - b₀₁) - (a₁₀ - b₁₀) + (a₁₁ - b₁₁) := fun _ _ _ _ _ _ _ _ => by ring
    rw [hAlg]
    refine ((norm_add_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)).trans ?_
    dsimp only [M]
    simp only [Fintype.sum_bool]
    linarith only [h00, h01, h10, h11,
      hNonneg false false false, hNonneg false false true, hNonneg false true false, hNonneg false true true]
  · -- RIGHT corner `(2,2)`
    have hSymmArc (U H : ℝ) (e : Bool) (g : ℂ → ℂ) :
        (if e then (affineVerticalDysonContourArc U H 0 T (T + 1) (by linarith)).conjugate
          else affineVerticalDysonContourArc U H 0 T (T + 1) (by linarith)).integral g =
        -((if e then ((VerticalGraph.vertical U).arc 0 H).conjugate
          else (VerticalGraph.vertical U).arc 0 H).integral g) := by
      rw [affineVerticalDysonContourArc_signed_integral_any]
      unfold DysonContourArc.integral
      cases e <;> exact intervalIntegral.integral_symm 0 H
    have hDiffPair (e f : Bool) :
        ‖(if e then C₂.rightArc.conjugate else C₂.rightArc).integral
            (fun z => (if f then C₁.rightArc.conjugate else C₁.rightArc).integral (F z)) -
          (if e then (c1DysonContourArc Sb hDb hDCb rb T).conjugate else c1DysonContourArc Sb hDb hDCb rb T).integral
            (fun z => (if f then (c1DysonContourArc Sa hDa hDCa ra T).conjugate
              else c1DysonContourArc Sa hDa hDCa ra T).integral (F z))‖ ≤
          capMass false e f T + firstMass false e f T + secondMass false f e T := by
      let U := if e then C₂.rightArc.conjugate else C₂.rightArc
      let V := if f then C₁.rightArc.conjugate else C₁.rightArc
      let U₁ := if e then (c1DysonContourArc Sb hDb hDCb rb T).conjugate else c1DysonContourArc Sb hDb hDCb rb T
      let U₂ := if e then (affineVerticalDysonContourArc (Sb T).re (Sb T).im 0 T (T + 1) (by linarith)).conjugate
        else affineVerticalDysonContourArc (Sb T).re (Sb T).im 0 T (T + 1) (by linarith)
      let V₁ := if f then (c1DysonContourArc Sa hDa hDCa ra T).conjugate else c1DysonContourArc Sa hDa hDCa ra T
      let V₂ := if f then (affineVerticalDysonContourArc (Sa T).re (Sa T).im 0 T (T + 1) (by linarith)).conjugate
        else affineVerticalDysonContourArc (Sa T).re (Sa T).im 0 T (T + 1) (by linarith)
      have hSplit := double_integral_eq_four_subarcs U V C₂.order (by linarith) C₁.order (by linarith)
        U₁ U₂ V₁ V₂
        (fun q hq => by cases e; exact (C₂.right_radial q hq).symm; exact congrArg conj (C₂.right_radial q hq).symm)
        (fun q hq => by cases e; exact (C₂.right_cap q hq).symm; exact congrArg conj (C₂.right_cap q hq).symm)
        (fun r hr => by cases f; exact (C₁.right_radial r hr).symm; exact congrArg conj (C₁.right_radial r hr).symm)
        (fun r hr => by cases f; exact (C₁.right_cap r hr).symm; exact congrArg conj (C₁.right_cap r hr).symm)
        F (hRightI e f)
      have hSubEq : U.integral (fun z => V.integral (F z)) - U₁.integral (fun z => V₁.integral (F z)) =
          U₂.integral (fun z => V₂.integral (F z)) +
          U₂.integral (fun z => V₁.integral (F z)) +
          U₁.integral (fun z => V₂.integral (F z)) := by rw [hSplit]; ring
      rw [hSubEq]
      have hIntNeg {l u : ℝ} (W : DysonContourArc l u) (g : ℂ → ℂ) :
          W.integral (fun z => -g z) = -W.integral g := by
        unfold DysonContourArc.integral
        simp_rw [mul_neg, intervalIntegral.integral_neg]
      have hT1 : U₂.integral (fun z => V₂.integral (F z)) =
          (if e then ((VerticalGraph.vertical (Sb T).re).arc 0 (Sb T).im).conjugate
            else (VerticalGraph.vertical (Sb T).re).arc 0 (Sb T).im).integral
            (fun z => (if f then ((VerticalGraph.vertical (Sa T).re).arc 0 (Sa T).im).conjugate
              else (VerticalGraph.vertical (Sa T).re).arc 0 (Sa T).im).integral (F z)) := by
        rw [hSymmArc]
        have hIn : (fun z => V₂.integral (F z)) =
            fun z => -((if f then ((VerticalGraph.vertical (Sa T).re).arc 0 (Sa T).im).conjugate
              else (VerticalGraph.vertical (Sa T).re).arc 0 (Sa T).im).integral (F z)) :=
          funext fun z => hSymmArc (Sa T).re (Sa T).im f (F z)
        rw [hIn, hIntNeg, neg_neg]
      have hT2 : U₂.integral (fun z => V₁.integral (F z)) =
          -((if e then ((VerticalGraph.vertical (Sb T).re).arc 0 (Sb T).im).conjugate
            else (VerticalGraph.vertical (Sb T).re).arc 0 (Sb T).im).integral
            (fun z => V₁.integral (F z))) :=
        hSymmArc (Sb T).re (Sb T).im e _
      have hT3 : U₁.integral (fun z => V₂.integral (F z)) =
          -(U₁.integral (fun z => (if f then ((VerticalGraph.vertical (Sa T).re).arc 0 (Sa T).im).conjugate
            else (VerticalGraph.vertical (Sa T).re).arc 0 (Sa T).im).integral (F z))) := by
        have hIn : (fun z => V₂.integral (F z)) =
            fun z => -((if f then ((VerticalGraph.vertical (Sa T).re).arc 0 (Sa T).im).conjugate
              else (VerticalGraph.vertical (Sa T).re).arc 0 (Sa T).im).integral (F z)) :=
          funext fun z => hSymmArc (Sa T).re (Sa T).im f (F z)
        rw [hIn, hIntNeg]
      rw [hT1, hT2, hT3]
      have hP := hPieces false e f
      refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
      rw [norm_neg, norm_neg]
      exact add_le_add (add_le_add hP.1 hP.2.1) hP.2.2
    have h00 := hDiffPair false false; have h01 := hDiffPair false true
    have h10 := hDiffPair true false; have h11 := hDiffPair true true
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    unfold nativeFourReflectedDoubleIntegral
    have hAlg : ∀ a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℂ,
        (a₀₀ - a₀₁ - a₁₀ + a₁₁) - (b₀₀ - b₀₁ - b₁₀ + b₁₁) =
        (a₀₀ - b₀₀) - (a₀₁ - b₀₁) - (a₁₀ - b₁₀) + (a₁₁ - b₁₁) := fun _ _ _ _ _ _ _ _ => by ring
    rw [hAlg]
    refine ((norm_add_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)).trans ?_
    dsimp only [M]
    simp only [Fintype.sum_bool]
    linarith only [h00, h01, h10, h11,
      hNonneg true false false, hNonneg true false true, hNonneg true true false, hNonneg true true true]

/-- Uniform bound for the sum of ALL FOUR far corners `(0,0)_rad + (2,2)_rad + (0,2)_rad + (2,0)_rad`
whenever the left and right vertical cap lines are distinct. -/
theorem eventually_dyson_four_far_corners_bound_of_distinct_caps {m : ℕ}
    (x : Fin (m + 1) → ℝ) (hx : StrictMono x) {t u v ua va ub vb A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2))
    (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va = t⁻¹) (hMassb : dysonHeightMass x ub vb = t⁻¹)
    (hP : 8000000 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (ha : |dysonGraphEdge t x ua va - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hb : |dysonGraphEdge t x ub vb - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hShift : |dysonGraphEdge t x ua va - dysonGraphEdge t x ub vb| = (10000 * P ^ 10)⁻¹)
    (hA : 0 ≤ A) (hAP : A ≤ P)
    (haCap : |dysonGraphEdge t x ua va| ≤ P) (hbCap : |dysonGraphEdge t x ub vb| ≤ P)
    (hSource : ∀ i, |x i| ≤ A)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (Sa Sb : ℝ → ℂ)
    (hDa : Differentiable ℝ Sa) (hDCa : Continuous (deriv Sa))
    (hDb : Differentiable ℝ Sb) (hDCb : Continuous (deriv Sb))
    (hZa : Sa 0 = stieltjesSpectralPoint ua va) (hZb : Sb 0 = stieltjesSpectralPoint ub vb)
    (hUa : ∀ r, 0 < (Sa r).im) (hUb : ∀ r, 0 < (Sb r).im)
    (hPa : ∀ r, finiteDysonPhase t (dysonGraphEdge t x ua va) x (Sa r) =
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va) +
        ((‖dysonSaddleHessian x ua va‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hPb : ∀ r, finiteDysonPhase t (dysonGraphEdge t x ub vb) x (Sb r) =
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb) +
        ((‖dysonSaddleHessian x ub vb‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hLefta : Tendsto (fun r => (Sa r).re) atBot atBot)
    (hRighta : Tendsto (fun r => (Sa r).re) atTop atTop)
    (hLeftb : Tendsto (fun r => (Sb r).re) atBot atBot)
    (hRightb : Tendsto (fun r => (Sb r).re) atTop atTop)
    (hOwnA : ∀ r, (DA.graph.path (Sa r).im).re < (Sa r).re ↔ 0 < r)
    (hOwnB : ∀ r, (DB.graph.path (Sb r).im).re < (Sb r).re ↔ 0 < r)
    (cL cR : ℝ → ℝ)
    (hLines : ∀ᶠ T in atTop, ∀ r ∈ Icc (-T) T,
      cL T < (Sb r).re ∧ (Sb r).re < cR T ∧ cL T < (Sa r).re ∧ (Sa r).re < cR T) :
    let ra := dysonResidueRadialCutoff x ua va P
    let rb := dysonResidueRadialCutoff x ub vb P
    let a := dysonGraphEdge t x ua va
    let b := dysonGraphEdge t x ub vb
    ∀ᶠ T : ℝ in atTop,
      (Sa (-T)).re ≠ (Sb (-T)).re → (Sa T).re ≠ (Sb T).re →
      let B₁ := dysonRadialThreeBlocks Sb hDb hDCb rb T
      let B₂ := dysonRadialThreeBlocks Sa hDa hDCa ra T
      let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
      ‖dysonCovarianceOuterPrefactor t *
        (nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F +
         nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F +
         nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 2) F +
         nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 0) F)‖ ≤
        (2 * 10 ^ 37 : ℝ) * (Real.log P) ^ 6 := by
  intro ra rb a b
  let xm : Fin (m + 1) → ℝ := fun i => -x i
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog5 : 1 ≤ (Real.log P) ^ 5 := one_le_pow₀ hLog
  have hLog56 : (Real.log P) ^ 5 ≤ (Real.log P) ^ 6 := by
    have h := mul_le_mul_of_nonneg_left hLog (pow_nonneg (zero_le_one.trans hLog) 5)
    simpa only [mul_one, ← pow_succ] using h
  have hra := (dysonResidueRadialCutoff_properties x ua hva hP0).1
  have hrb := (dysonResidueRadialCutoff_properties x ub hvb hP0).1
  have hStrict : b < a := by
    apply lt_of_le_of_ne hab
    intro he
    rw [show dysonGraphEdge t x ua va = dysonGraphEdge t x ub vb from he.symm, sub_self, abs_zero] at hShift
    exact (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hP0 10))).ne' hShift.symm
  have hStrictM : -a < -b := by linarith only [hStrict]
  obtain ⟨hBandb, hBanda, hCentersRaw⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP1 hN hInv hab hb ha
  have hCenters : ‖stieltjesSpectralPoint ub vb - stieltjesSpectralPoint ua va‖ ≤ 8 * P * |a - b| := by
    simpa only [abs_sub_comm] using hCentersRaw
  have hPref2Pi : ‖dysonCovarianceOuterPrefactor t * (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2)‖ ≤ 1 := by
    have hEq : dysonCovarianceOuterPrefactor t * (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2) =
        -(2 * Real.pi * I : ℂ) * (dysonCovarianceOuterPrefactor t * (t : ℂ) ^ 2) := by ring
    rw [hEq, dysonCovarianceOuterPrefactor_mul_time_sq ht]
    simp only [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    have hPi1 : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
    have hPi3 : 1 ≤ Real.pi ^ 3 := one_le_pow₀ hPi1
    have hEqR : 2 * Real.pi * (16 * Real.pi ^ 4)⁻¹ = (8 * Real.pi ^ 3)⁻¹ := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hEqR]
    exact (inv_le_one₀ (by positivity)).mpr (by linarith only [hPi3])
  have hArcsA := eventually_exists_dyson_source_simultaneous_real_capped_far_arcs x ht hvb hva hMassb hMassa
    hP' hN hTime hInv hA hAP hSource hbCap haCap (by simpa only [abs_sub_comm] using hShift.le)
    DB.graph DB.bounded_re DB.phase DA.graph DA.bounded_re DA.phase Sa hDa hDCa hUa hPa hRighta hLefta
  have hArcsB := eventually_exists_dyson_source_simultaneous_real_capped_far_arcs x ht hva hvb hMassa hMassb
    hP' hN hTime hInv hA hAP hSource haCap hbCap hShift.le
    DA.graph DA.bounded_re DA.phase DB.graph DB.bounded_re DB.phase Sb hDb hDCb hUb hPb hRightb hLeftb
  have hLeftEP := eventually_dyson_capped_left_branch_endpoint_data x ht hva hvb hMassa hMassb
    k k hBanda hBandb hP' hN hTime hInv hA hAP hSource haCap hbCap hShift DA DB
    Sa Sb hDa hDCa hZa hUa hPa hDb hDCb hZb hUb hPb
  have hRightEP := eventually_dyson_capped_right_branch_endpoint_data x ht hva hvb hMassa hMassb
    k k hBanda hBandb hP' hN hTime hInv hA hAP hSource haCap hbCap hShift DA DB
    Sa Sb hDa hDCa hZa hUa hPa hDb hDCb hZb hUb hPb
  have hBranchB := eventually_dyson_capped_covariance_branch_correction_bound x hx ht hva hvb hMassa hMassb
    DA DB k hBanda hBandb hP hInv hShift hCenters Sa Sb hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb
    hOwnA hOwnB hN hTime hA hAP hSource haCap hbCap hLefta hLeftb hRighta hRightb
  have hPrinL := eventually_dyson_capped_left_principal_pair_bound x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP' hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
    DA DB Sa Sb hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb
  have hPrinR := eventually_dyson_capped_right_negConj_principal_pair_bound x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP' hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
    DA DB Sa Sb hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb
  have hOffDiag := eventually_dyson_off_diagonal_far_corners_bound x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP' hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
    DA DB Sa Sb hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb cL cR hLines
  obtain ⟨M, hMZero, hCapDiff⟩ := eventually_dyson_capped_diagonal_corners_sub_radial_tendsto_zero
    x ht hv hMass k hHalf hva hvb hMassa hMassb hP' hN hTime hInv hab ha hb hShift
    hA hAP haCap hbCap hSource DA DB Sa Sb hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb
    hLefta hRighta hLeftb hRightb cL cR hLines
  have hMSmall : ∀ᶠ T : ℝ in atTop, ‖dysonCovarianceOuterPrefactor t‖ * M T ≤ 1 := by
    have hLim : Tendsto (fun T => ‖dysonCovarianceOuterPrefactor t‖ * M T) atTop (𝓝 0) := by
      simpa only [mul_zero] using hMZero.const_mul ‖dysonCovarianceOuterPrefactor t‖
    filter_upwards [Metric.tendsto_nhds.mp hLim 1 zero_lt_one] with T hT
    rw [Real.dist_eq, sub_zero] at hT
    exact (le_abs_self _).trans hT.le
  let Rbig : ℝ := max (3 * P) A + 1
  have hLa := (hLefta.comp tendsto_neg_atTop_atBot).eventually_lt_atBot (-Rbig)
  have hLb := (hLeftb.comp tendsto_neg_atTop_atBot).eventually_lt_atBot (-Rbig)
  have hRa := hRighta.eventually_gt_atTop Rbig
  have hRb := hRightb.eventually_gt_atTop Rbig
  filter_upwards [hLines, hArcsA, hArcsB, hLeftEP, hRightEP, hBranchB, hPrinL, hPrinR, hOffDiag,
    hCapDiff, hMSmall, hLa, hLb, hRa, hRb, eventually_ge_atTop (max ra rb)] with
      T hLineT hAA hAB hLEP hREP hBrB hPL hPR hOff hCD hMS hAL hBL hAR hBR hTmax
  intro hDistL hDistR B₁ B₂ F
  change (Sa (-T)).re < -Rbig at hAL; change (Sb (-T)).re < -Rbig at hBL
  have hTa : ra ≤ T := (le_max_left ra rb).trans hTmax
  have hTb : rb ≤ T := (le_max_right ra rb).trans hTmax
  have hT0 : 0 ≤ T := hra.le.trans hTa
  -- Assemble `C₁` and `C₂`
  obtain ⟨hOrdA, LA, RA, hLAstart, hLAend, hRAstart, hRAend, hLAdata, hRAdata, hLAcap, hLArad, hRArad, hRAcap⟩ := hAA
  obtain ⟨hOrdB, LB, RB, hLBstart, hLBend, hRBstart, hRBend, hLBdata, hRBdata, hLBcap, hLBrad, hRBrad, hRBcap⟩ := hAB
  let C₁ : DysonRealCappedFarArcPair Sa DB.graph DA.graph ra T :=
    ⟨hOrdA, LA, RA, hLAstart, hLAend, hRAstart, hRAend, hLAdata, hRAdata, hLAcap, hLArad, hRArad, hRAcap⟩
  let C₂ : DysonRealCappedFarArcPair Sb DA.graph DB.graph rb T :=
    ⟨hOrdB, LB, RB, hLBstart, hLBend, hRBstart, hRBend, hLBdata, hRBdata, hLBcap, hLBrad, hRBrad, hRBcap⟩
  -- Build `DysonCommonCappedResidueWindow` directly from `hLineT`!
  have hNode₁ := C₁.avoid_real_source x hUa hSource
    (show A < |(Sa (-T)).re| by
      have h1 : A + 1 ≤ Rbig := by dsimp only [Rbig]; linarith only [le_max_right (3 * P) A]
      linarith only [hAL, h1, neg_le_abs (Sa (-T)).re])
    (show A < |(Sa T).re| by
      have h1 : A + 1 ≤ Rbig := by dsimp only [Rbig]; linarith only [le_max_right (3 * P) A]
      linarith only [hAR, h1, le_abs_self (Sa T).re])
  have hNode₂ := C₂.avoid_real_source x hUb hSource
    (show A < |(Sb (-T)).re| by
      have h1 : A + 1 ≤ Rbig := by dsimp only [Rbig]; linarith only [le_max_right (3 * P) A]
      linarith only [hBL, h1, neg_le_abs (Sb (-T)).re])
    (show A < |(Sb T).re| by
      have h1 : A + 1 ≤ Rbig := by dsimp only [Rbig]; linarith only [le_max_right (3 * P) A]
      linarith only [hBR, h1, le_abs_self (Sb T).re])
  have hW : DysonCommonCappedResidueWindow x Sa Sb DA.graph DB.graph ra rb T P (cL T) (cR T) C₁ C₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := (hLineT (-T) ⟨le_rfl, by linarith only [hT0]⟩).2.2.1
      have h2 : 3 * P + 1 ≤ Rbig := by dsimp only [Rbig]; linarith only [le_max_left (3 * P) A]
      linarith only [h1, hAL, h2]
    · have h1 := (hLineT T ⟨by linarith only [hT0], le_rfl⟩).2.2.2
      have h2 : 3 * P + 1 ≤ Rbig := by dsimp only [Rbig]; linarith only [le_max_left (3 * P) A]
      linarith only [h1, hAR, h2]
    · intro q hq
      have hqT : q ∈ Icc (-T) T := ⟨by linarith only [hq.1, hTa], by linarith only [hq.2, hTa]⟩
      exact ⟨(hLineT q hqT).2.2.1, (hLineT q hqT).2.2.2⟩
    · intro q hq
      have hqT : q ∈ Icc (-T) T := ⟨by linarith only [hq.1, hTb], by linarith only [hq.2, hTb]⟩
      exact ⟨(hLineT q hqT).1, (hLineT q hqT).2.1⟩
    · intro left q hq
      cases left <;> simp only [Bool.false_eq_true, if_false, if_true] at hq
      · by_cases hqT : q ≤ T
        · change cL T < (C₁.rightArc.path q).re ∧ (C₁.rightArc.path q).re < cR T
          rw [C₁.right_radial q ⟨hq.1, hqT⟩]
          have hqM : q ∈ Icc (-T) T := ⟨by linarith only [hq.1, hra, hT0], hqT⟩
          exact ⟨(hLineT q hqM).2.2.1, (hLineT q hqM).2.2.2⟩
        · change cL T < (C₁.rightArc.path q).re ∧ (C₁.rightArc.path q).re < cR T
          rw [C₁.right_cap q ⟨le_of_not_ge hqT, hq.2⟩]
          simp only [verticalLinePoint, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          have hTMem : T ∈ Icc (-T) T := ⟨by linarith only [hT0], le_rfl⟩
          exact ⟨(hLineT T hTMem).2.2.1, (hLineT T hTMem).2.2.2⟩
      · by_cases hqT : q ≤ -T
        · change cL T < (C₁.leftArc.path q).re ∧ (C₁.leftArc.path q).re < cR T
          rw [C₁.left_cap q ⟨hq.1, hqT⟩]
          simp only [verticalLinePoint, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          have hTMem : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith only [hT0]⟩
          exact ⟨(hLineT (-T) hTMem).2.2.1, (hLineT (-T) hTMem).2.2.2⟩
        · change cL T < (C₁.leftArc.path q).re ∧ (C₁.leftArc.path q).re < cR T
          rw [C₁.left_radial q ⟨le_of_not_ge hqT, hq.2⟩]
          have hqM : q ∈ Icc (-T) T := ⟨le_of_not_ge hqT, by linarith only [hq.2, hra, hT0]⟩
          exact ⟨(hLineT q hqM).2.2.1, (hLineT q hqM).2.2.2⟩
    · intro left q hq
      cases left <;> simp only [Bool.false_eq_true, if_false, if_true] at hq
      · by_cases hqT : q ≤ T
        · change cL T < (C₂.rightArc.path q).re ∧ (C₂.rightArc.path q).re < cR T
          rw [C₂.right_radial q ⟨hq.1, hqT⟩]
          have hqM : q ∈ Icc (-T) T := ⟨by linarith only [hq.1, hrb, hT0], hqT⟩
          exact ⟨(hLineT q hqM).1, (hLineT q hqM).2.1⟩
        · change cL T < (C₂.rightArc.path q).re ∧ (C₂.rightArc.path q).re < cR T
          rw [C₂.right_cap q ⟨le_of_not_ge hqT, hq.2⟩]
          simp only [verticalLinePoint, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          have hTMem : T ∈ Icc (-T) T := ⟨by linarith only [hT0], le_rfl⟩
          exact ⟨(hLineT T hTMem).1, (hLineT T hTMem).2.1⟩
      · by_cases hqT : q ≤ -T
        · change cL T < (C₂.leftArc.path q).re ∧ (C₂.leftArc.path q).re < cR T
          rw [C₂.left_cap q ⟨hq.1, hqT⟩]
          simp only [verticalLinePoint, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          have hTMem : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith only [hT0]⟩
          exact ⟨(hLineT (-T) hTMem).1, (hLineT (-T) hTMem).2.1⟩
        · change cL T < (C₂.leftArc.path q).re ∧ (C₂.leftArc.path q).re < cR T
          rw [C₂.left_radial q ⟨le_of_not_ge hqT, hq.2⟩]
          have hqM : q ∈ Icc (-T) T := ⟨le_of_not_ge hqT, by linarith only [hq.2, hrb, hT0]⟩
          exact ⟨(hLineT q hqM).1, (hLineT q hqM).2.1⟩
    · intro left q hq; cases left; exact hNode₁.2 q hq; exact hNode₁.1 q hq
    · intro left q hq; cases left; exact hNode₂.2 q hq; exact hNode₂.1 q hq
  -- Velocity bounds for `C₁` and `C₂`
  have hVel₁ := C₁.exists_ae_velocity_bounds hDa hDCa
  have hVel₂ := C₂.exists_ae_velocity_bounds hDb hDCb
  -- Cauchy & avoidance for LEFT (`C₂.leftArc × C₁.leftArc`)
  have hCauchyL (e f : Bool) := dyson_distinct_capped_radial_ascent_cauchy_integrable_and_ae_avoids
    x ht hvb hva hMassb hMassa hStrict.ne Sb Sa hDb.continuous hDa.continuous hUb hUa hPb hPa
    hLeftb hRightb hLefta hRighta hrb hra DA.graph DB.graph C₂ C₁ true hDistL.symm e f
  -- Principal + branch decomposition on LEFT capped corner `(0,0)_cap`
  have hLeftRes := dyson_capped_left_graph_residue_eq_principal_add_branch x ht hStrict
    (by linarith only [C₂.order]) (by linarith only [C₁.order]) DA.graph DB.graph
    DA.bounded_re DA.velocity_measurable DA.velocity_bound DA.reflection DB.reflection
    C₂.leftArc C₁.leftArc hVel₂.1 hVel₁.1 (hW.nodes₂ true) (hW.nodes₁ true)
    (fun q hq => (hW.far₂ true q hq).1) (fun r hr => (hW.far₁ true r hr).1)
    (fun q hq => (C₂.left_data q hq).2.1) (fun q hq => (C₂.left_data q hq).2.2)
    (fun r hr => (C₁.left_data r hr).2.2) (fun r hr => (C₁.left_data r hr).2.1)
    (fun e f => (hCauchyL e f).1) (fun e f => (hCauchyL e f).2.1)
    (fun e f => (hCauchyL e f).2.2.1) (fun e f => (hCauchyL e f).2.2.2)
    (fun e f => ⟨((hLEP (cL T) (cR T) C₁ C₂ hW hDistL).2 f e).2,
      ((hLEP (cL T) (cR T) C₁ C₂ hW hDistL).2 f e).1⟩)
  -- On `C₂.leftArc × C₁.leftArc`, `F = dysonCovarianceGraphResidueCrossOuterKernel`
  have hNodeConj (w : ℂ) (e : Bool) (h : ∀ i, w ≠ (x i : ℂ)) (i : Fin (m + 1)) :
      dysonConjugateIf e w ≠ (x i : ℂ) := by
    cases e; · exact h i
    · intro he; apply h i
      simpa only [dysonConjugateIf, if_true, Complex.conj_conj, Complex.conj_ofReal] using congrArg conj he
  have hLeftFEq (e f : Bool) : ∀ p ∈ Icc (-T - 1) (-rb) ×ˢ Icc (-T - 1) (-ra),
      F ((if e then C₂.leftArc.conjugate else C₂.leftArc).path p.1)
        ((if f then C₁.leftArc.conjugate else C₁.leftArc).path p.2) =
      dysonCovarianceGraphResidueCrossOuterKernel x DA.graph DB.graph t a b (cL T)
        ((if e then C₂.leftArc.conjugate else C₂.leftArc).path p.1)
        ((if f then C₁.leftArc.conjugate else C₁.leftArc).path p.2) := by
    intro p hp
    have hP1 : (if e then C₂.leftArc.conjugate else C₂.leftArc).path p.1 = dysonConjugateIf e (C₂.leftArc.path p.1) := by cases e <;> rfl
    have hP2 : (if f then C₁.leftArc.conjugate else C₁.leftArc).path p.2 = dysonConjugateIf f (C₁.leftArc.path p.2) := by cases f <;> rfl
    rw [hP1, hP2]
    dsimp only [F, dysonCovarianceCombinedCrossOuterKernel]
    rw [dysonCovarianceResidueGraphCrossOuterKernel_eq_cut_rational_exponential x DA.graph DB.graph ht a b (cR T)
      (dysonConjugateIf e (C₂.leftArc.path p.1)) (dysonConjugateIf f (C₁.leftArc.path p.2))
      (hNodeConj _ e (show ∀ i, C₂.leftArc.path p.1 ≠ (x i : ℂ) from hW.nodes₂ true p.1 hp.1))
      (hNodeConj _ f (show ∀ i, C₁.leftArc.path p.2 ≠ (x i : ℂ) from hW.nodes₁ true p.2 hp.2))
      (by simpa only [re_dysonConjugateIf] using show (C₂.leftArc.path p.1).re < cR T from (hW.far₂ true p.1 hp.1).2)
      (by simpa only [re_dysonConjugateIf] using show (C₁.leftArc.path p.2).re < cR T from (hW.far₁ true p.2 hp.2).2)]
    have hCut1 : verticalGraphCutValue DA.graph (dysonConjugateIf e (C₂.leftArc.path p.1)) = 0 := by
      apply if_neg; apply not_lt_of_ge
      cases e; · exact (C₂.left_data p.1 hp.1).2.1.le
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DA.reflection, Complex.conj_re] using (C₂.left_data p.1 hp.1).2.1.le
    have hCut2 : verticalGraphCutValue DA.graph (dysonConjugateIf f (C₁.leftArc.path p.2)) = 0 := by
      apply if_neg; apply not_lt_of_ge
      cases f; · exact (C₁.left_data p.2 hp.2).2.2.le
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DA.reflection, Complex.conj_re] using (C₁.left_data p.2 hp.2).2.2.le
    rw [hCut1, hCut2]; ring
  have hLeftCombI (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then C₂.leftArc.conjugate else C₂.leftArc) (if f then C₁.leftArc.conjugate else C₁.leftArc) F)
      ((volume.restrict (Ioc (-T - 1) (-rb))).prod (volume.restrict (Ioc (-T - 1) (-ra)))) := by
    refine (hLeftRes.1 e f).congr ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [dysonNativeProductKernel]
    rw [hLeftFEq e f p ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩]
  have hLeftCombEq : nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F =
      nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc
        (dysonCovarianceGraphResidueCrossOuterKernel x DA.graph DB.graph t a b (cL T)) := by
    have hEach (e f : Bool) :
        (if e then C₂.leftArc.conjugate else C₂.leftArc).integral
          (fun z => (if f then C₁.leftArc.conjugate else C₁.leftArc).integral (F z)) =
        (if e then C₂.leftArc.conjugate else C₂.leftArc).integral
          (fun z => (if f then C₁.leftArc.conjugate else C₁.leftArc).integral
            (dysonCovarianceGraphResidueCrossOuterKernel x DA.graph DB.graph t a b (cL T) z)) := by
      rw [(if e then C₂.leftArc.conjugate else C₂.leftArc).double_integral_eq_product _
          (by linarith only [C₂.order]) (by linarith only [C₁.order]) F (hLeftCombI e f),
        (if e then C₂.leftArc.conjugate else C₂.leftArc).double_integral_eq_product _
          (by linarith only [C₂.order]) (by linarith only [C₁.order]) _ (hLeftRes.1 e f),
        Measure.prod_restrict]
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      intro p hp; dsimp only [dysonNativeProductKernel]
      rw [hLeftFEq e f p ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩]
    have h00 := hEach false false; have h01 := hEach false true
    have h10 := hEach true false; have h11 := hEach true true
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    unfold nativeFourReflectedDoubleIntegral; rw [h00, h01, h10, h11]
  -- Mirrored principal + branch decomposition on RIGHT capped corner `(2,2)_cap`
  have hCauchyR (e f : Bool) := dyson_distinct_capped_radial_ascent_cauchy_integrable_and_ae_avoids
    x ht hva hvb hMassa hMassb hStrict.ne' Sa Sb hDa.continuous hDb.continuous hUa hUb hPa hPb
    hLefta hRighta hLeftb hRightb hra hrb DB.graph DA.graph C₁ C₂ false hDistR e f
  have hNegConjSign (e : Bool) (z : ℂ) : dysonConjugateIf e (-conj z) = -dysonConjugateIf (!e) z := by
    cases e <;> simp only [dysonConjugateIf, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true, map_neg, Complex.conj_conj]
  have hReflectNeg (G : VerticalGraph) (hR : ∀ y, G.path (-y) = conj (G.path y)) (y : ℝ) :
      G.negConj.path (-y) = conj (G.negConj.path y) := by
    simp only [G.negConj_path, hR y, map_neg, Complex.conj_conj]
  have hVel₁NC : ∃ K : ℝ, ∀ᵐ q : ℝ ∂volume.restrict (Icc ra (T + 1)), ‖C₁.rightArc.negConj.velocity q‖ ≤ K := by
    obtain ⟨K, hK⟩ := hVel₁.2
    exact ⟨K, hK.mono fun q hq => by simpa only [C₁.rightArc.negConj_velocity, norm_neg, Complex.norm_conj] using hq⟩
  have hVel₂NC : ∃ K : ℝ, ∀ᵐ r : ℝ ∂volume.restrict (Icc rb (T + 1)), ‖C₂.rightArc.negConj.velocity r‖ ≤ K := by
    obtain ⟨K, hK⟩ := hVel₂.2
    exact ⟨K, hK.mono fun r hr => by simpa only [C₂.rightArc.negConj_velocity, norm_neg, Complex.norm_conj] using hr⟩
  have hNodes₁NC : ∀ q ∈ Icc ra (T + 1), ∀ i, C₁.rightArc.negConj.path q ≠ (xm i : ℂ) := by
    intro q hq i he
    apply hW.nodes₁ false q hq i
    have h1 := congrArg (fun z : ℂ => -conj z) he
    simpa only [C₁.rightArc.negConj_path, xm, Complex.ofReal_neg, map_neg, Complex.conj_conj,
      Complex.conj_ofReal, neg_neg] using! h1
  have hNodes₂NC : ∀ r ∈ Icc rb (T + 1), ∀ i, C₂.rightArc.negConj.path r ≠ (xm i : ℂ) := by
    intro r hr i he
    apply hW.nodes₂ false r hr i
    have h1 := congrArg (fun z : ℂ => -conj z) he
    simpa only [C₂.rightArc.negConj_path, xm, Complex.ofReal_neg, map_neg, Complex.conj_conj,
      Complex.conj_ofReal, neg_neg] using! h1
  have hLogR (e f : Bool) :
      let X := if e then C₁.rightArc.negConj.conjugate else C₁.rightArc.negConj
      let Y := if f then C₂.rightArc.negConj.conjugate else C₂.rightArc.negConj
      let H := dysonGraphCountIntegrand xm t (-b) DB.graph.negConj
      IntervalIntegrable (fun r => Y.velocity r * (H (Y.path r) *
        (Complex.log (Y.path r - X.path (T + 1)) - Complex.log (Y.path r - X.path ra)))) volume rb (T + 1) ∧
      IntervalIntegrable (fun q => X.velocity q * (H (X.path q) *
        (Complex.log (X.path q - Y.path (T + 1)) - Complex.log (X.path q - Y.path rb)))) volume ra (T + 1) := by
    intro X Y H
    have hEP := (hREP (cL T) (cR T) C₁ C₂ hW hDistR).2 f e
    have hHNEq (z : ℂ) (hz : (DB.graph.path z.im).re ≠ z.re) :
        H (-conj z) = dysonNegConjugateFunction (dysonGraphCountIntegrand x t b DB.graph) (-conj z) := by
      dsimp only [H]
      rw [dysonGraphCountIntegrand_neg_conj_source x ht b DB.graph DB.bounded_re
        DB.velocity_measurable DB.velocity_bound hz, dysonNegConjugateFunction_neg_conj]
    constructor
    · refine hEP.2.congr ?_
      intro r hr
      rw [uIoc_of_le (by linarith only [C₂.order])] at hr
      have hrC : r ∈ Icc rb (T + 1) := ⟨hr.1.le, hr.2⟩
      have hAv : (DB.graph.path (dysonConjugateIf f (C₂.rightArc.path r)).im).re ≠
          (dysonConjugateIf f (C₂.rightArc.path r)).re := by
        cases f
        · exact (C₂.right_data r hrC).2.2.ne
        · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DB.reflection, Complex.conj_re]
            using (C₂.right_data r hrC).2.2.ne
      have hYP : Y.path r = -conj (dysonConjugateIf f (C₂.rightArc.path r)) := by
        cases f <;> simp only [Y, Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
          DysonContourArc.negConj_path, dysonConjugateIf, map_neg, Complex.conj_conj]
      dsimp only
      rw [hYP, hHNEq _ hAv]
    · refine hEP.1.congr ?_
      intro q hq
      rw [uIoc_of_le (by linarith only [C₁.order])] at hq
      have hqC : q ∈ Icc ra (T + 1) := ⟨hq.1.le, hq.2⟩
      have hAv : (DB.graph.path (dysonConjugateIf e (C₁.rightArc.path q)).im).re ≠
          (dysonConjugateIf e (C₁.rightArc.path q)).re := by
        cases e
        · exact (C₁.right_data q hqC).2.1.ne
        · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DB.reflection, Complex.conj_re]
            using (C₁.right_data q hqC).2.1.ne
      have hXP : X.path q = -conj (dysonConjugateIf e (C₁.rightArc.path q)) := by
        cases e <;> simp only [X, Bool.false_eq_true, if_false, if_true, DysonContourArc.conjugate,
          DysonContourArc.negConj_path, dysonConjugateIf, map_neg, Complex.conj_conj]
      dsimp only
      rw [hXP, hHNEq _ hAv]
  have hRightMirRes := dyson_capped_left_graph_residue_eq_principal_add_branch xm (cL := -(cR T)) ht hStrictM
    (by linarith only [C₁.order]) (by linarith only [C₂.order]) DB.graph.negConj DA.graph.negConj
    (DB.graph.negConj_real_bound DB.bounded_re)
    (DB.graph.negConj_velocity_aestronglyMeasurable DB.velocity_measurable)
    (DB.graph.negConj_velocity_bound DB.velocity_bound)
    (hReflectNeg DB.graph DB.reflection) (hReflectNeg DA.graph DA.reflection)
    C₁.rightArc.negConj C₂.rightArc.negConj hVel₁NC hVel₂NC hNodes₁NC hNodes₂NC
    (fun q hq => by
      have h := show (C₁.rightArc.path q).re < cR T from (hW.far₁ false q hq).2
      simp only [C₁.rightArc.negConj_path, Complex.neg_re, Complex.conj_re]
      linarith only [h])
    (fun r hr => by
      have h := show (C₂.rightArc.path r).re < cR T from (hW.far₂ false r hr).2
      simp only [C₂.rightArc.negConj_path, Complex.neg_re, Complex.conj_re]
      linarith only [h])
    (fun q hq => by
      simp only [C₁.rightArc.negConj_path, DB.graph.negConj_path, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, neg_neg]
      linarith only [(C₁.right_data q hq).2.1])
    (fun q hq => by
      simp only [C₁.rightArc.negConj_path, DA.graph.negConj_path, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, neg_neg]
      linarith only [(C₁.right_data q hq).2.2])
    (fun r hr => by
      simp only [C₂.rightArc.negConj_path, DB.graph.negConj_path, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, neg_neg]
      linarith only [(C₂.right_data r hr).2.2])
    (fun r hr => by
      simp only [C₂.rightArc.negConj_path, DA.graph.negConj_path, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, neg_neg]
      linarith only [(C₂.right_data r hr).2.1])
    (fun e f => by
      refine (hCauchyR (!e) (!f)).1.neg.congr (ae_of_all _ fun p => ?_)
      dsimp only [Pi.neg_apply, DysonRealCappedFarArcPair.selectArc]
      rw [C₁.rightArc.negConj_path, C₂.rightArc.negConj_path, hNegConjSign, hNegConjSign,
        show -dysonConjugateIf (!e) (C₁.rightArc.path p.1) - -dysonConjugateIf (!f) (C₂.rightArc.path p.2) =
          -(dysonConjugateIf (!e) (C₁.rightArc.path p.1) - dysonConjugateIf (!f) (C₂.rightArc.path p.2)) by ring,
        inv_neg])
    (fun e f => (hCauchyR (!e) (!f)).2.1.mono fun r hr q hq he => by
      rw [C₁.rightArc.negConj_path, C₂.rightArc.negConj_path, hNegConjSign, hNegConjSign, neg_inj] at he
      exact hr q hq he)
    (fun e f => (hCauchyR (!e) (!f)).2.2.1.mono fun q hq r hr he => by
      rw [C₁.rightArc.negConj_path, C₂.rightArc.negConj_path, hNegConjSign, hNegConjSign, neg_inj] at he
      exact hq r hr he)
    (fun e f => (hCauchyR (!e) (!f)).2.2.2.mono fun p hp he => by
      rw [C₁.rightArc.negConj_path, C₂.rightArc.negConj_path, hNegConjSign, hNegConjSign, neg_inj] at he
      exact hp he)
    hLogR
  -- Transport mirrored RIGHT integral to `C₂.rightArc × C₁.rightArc`
  have hRightTrans := dysonCovarianceResidueGraphCross_four_reflected_native_of_mirrored_integrable
    C₂.rightArc C₁.rightArc (by linarith only [C₂.order]) (by linarith only [C₁.order])
    x DA.graph DB.graph t a b (cR T) DA.reflection
    (fun q hq => (C₂.right_data q hq).2.1.ne) (fun r hr => (C₁.right_data r hr).2.2.ne)
    (fun q hq => (hW.far₂ false q hq).2.ne') (fun r hr => (hW.far₁ false r hr).2.ne')
    hRightMirRes.1
  -- On `C₂.rightArc × C₁.rightArc`, `F = dysonCovarianceResidueGraphCrossOuterKernel`
  have hRightFEq (e f : Bool) : ∀ p ∈ Icc rb (T + 1) ×ˢ Icc ra (T + 1),
      F ((if e then C₂.rightArc.conjugate else C₂.rightArc).path p.1)
        ((if f then C₁.rightArc.conjugate else C₁.rightArc).path p.2) =
      dysonCovarianceResidueGraphCrossOuterKernel x DA.graph DB.graph t a b (cR T)
        ((if e then C₂.rightArc.conjugate else C₂.rightArc).path p.1)
        ((if f then C₁.rightArc.conjugate else C₁.rightArc).path p.2) := by
    intro p hp
    have hP1 : (if e then C₂.rightArc.conjugate else C₂.rightArc).path p.1 = dysonConjugateIf e (C₂.rightArc.path p.1) := by cases e <;> rfl
    have hP2 : (if f then C₁.rightArc.conjugate else C₁.rightArc).path p.2 = dysonConjugateIf f (C₁.rightArc.path p.2) := by cases f <;> rfl
    rw [hP1, hP2]
    dsimp only [F, dysonCovarianceCombinedCrossOuterKernel]
    rw [dysonCovarianceGraphResidueCrossOuterKernel_eq_cut_rational_exponential x DA.graph DB.graph ht a b (cL T)
      (dysonConjugateIf e (C₂.rightArc.path p.1)) (dysonConjugateIf f (C₁.rightArc.path p.2))
      (hNodeConj _ e (show ∀ i, C₂.rightArc.path p.1 ≠ (x i : ℂ) from hW.nodes₂ false p.1 hp.1))
      (hNodeConj _ f (show ∀ i, C₁.rightArc.path p.2 ≠ (x i : ℂ) from hW.nodes₁ false p.2 hp.2))
      (by simpa only [re_dysonConjugateIf] using show cL T < (C₂.rightArc.path p.1).re from (hW.far₂ false p.1 hp.1).1)
      (by simpa only [re_dysonConjugateIf] using show cL T < (C₁.rightArc.path p.2).re from (hW.far₁ false p.2 hp.2).1)]
    have hCut1 : (DB.graph.path (dysonConjugateIf e (C₂.rightArc.path p.1)).im).re <
        (dysonConjugateIf e (C₂.rightArc.path p.1)).re := by
      cases e; · exact (C₂.right_data p.1 hp.1).2.2
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DB.reflection, Complex.conj_re] using (C₂.right_data p.1 hp.1).2.2
    have hCut2 : (DB.graph.path (dysonConjugateIf f (C₁.rightArc.path p.2)).im).re <
        (dysonConjugateIf f (C₁.rightArc.path p.2)).re := by
      cases f; · exact (C₁.right_data p.2 hp.2).2.1
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DB.reflection, Complex.conj_re] using (C₁.right_data p.2 hp.2).2.1
    rw [if_pos hCut1, if_pos hCut2]; ring
  have hRightCombI (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then C₂.rightArc.conjugate else C₂.rightArc) (if f then C₁.rightArc.conjugate else C₁.rightArc) F)
      ((volume.restrict (Ioc rb (T + 1))).prod (volume.restrict (Ioc ra (T + 1)))) := by
    refine (hRightTrans.1 e f).congr ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [dysonNativeProductKernel]
    rw [hRightFEq e f p ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩]
  have hRightCombEq : nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc F =
      nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc
        (dysonCovarianceResidueGraphCrossOuterKernel x DA.graph DB.graph t a b (cR T)) := by
    have hEach (e f : Bool) :
        (if e then C₂.rightArc.conjugate else C₂.rightArc).integral
          (fun z => (if f then C₁.rightArc.conjugate else C₁.rightArc).integral (F z)) =
        (if e then C₂.rightArc.conjugate else C₂.rightArc).integral
          (fun z => (if f then C₁.rightArc.conjugate else C₁.rightArc).integral
            (dysonCovarianceResidueGraphCrossOuterKernel x DA.graph DB.graph t a b (cR T) z)) := by
      rw [(if e then C₂.rightArc.conjugate else C₂.rightArc).double_integral_eq_product _
          (by linarith only [C₂.order]) (by linarith only [C₁.order]) F (hRightCombI e f),
        (if e then C₂.rightArc.conjugate else C₂.rightArc).double_integral_eq_product _
          (by linarith only [C₂.order]) (by linarith only [C₁.order]) _ (hRightTrans.1 e f),
        Measure.prod_restrict]
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      intro p hp; dsimp only [dysonNativeProductKernel]
      rw [hRightFEq e f p ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩]
    have h00 := hEach false false; have h01 := hEach false true
    have h10 := hEach true false; have h11 := hEach true true
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    unfold nativeFourReflectedDoubleIntegral; rw [h00, h01, h10, h11]
  -- Combine `(0,0)_cap + (2,2)_cap` into principal terms + `dysonCappedCovarianceBranchCorrection`!
  have hCapDiagEq : nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F +
      nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc F =
      -(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
        nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc +
      conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
        nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj) +
      dysonCappedCovarianceBranchCorrection x t a b DA.graph DB.graph C₁ C₂ := by
    rw [hLeftCombEq, hRightCombEq, hLeftRes.2.2.2, hRightTrans.2, hRightMirRes.2.2.2,
      ← dyson_capped_covariance_branchCorrection_eq_original_colors x ht a b DA.graph DB.graph C₁ C₂ hW
        DA.bounded_re DA.velocity_measurable DA.velocity_bound DA.reflection
        DB.bounded_re DB.velocity_measurable DB.velocity_bound DB.reflection]
    simp only [mul_add, map_add]; ring
  -- Bound each piece!
  have hPLB : ‖dysonCovarianceOuterPrefactor t *
      (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
        nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc)‖ ≤
      (25 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
    rw [← mul_assoc, norm_mul]
    exact (mul_le_mul hPref2Pi (hPL C₁ C₂ hLeftRes.2.1 hLeftRes.2.2.1) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hPRB : ‖dysonCovarianceOuterPrefactor t *
      conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
        nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj)‖ ≤
      (25 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
    rw [norm_mul, Complex.norm_conj, norm_mul, ← mul_assoc, ← norm_mul]
    exact (mul_le_mul hPref2Pi (hPR C₁ C₂ hRightMirRes.2.1 hRightMirRes.2.2.1) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hBrBound : ‖dysonCovarianceOuterPrefactor t *
      dysonCappedCovarianceBranchCorrection x t a b DA.graph DB.graph C₁ C₂‖ ≤
      (10 ^ 37 : ℝ) * (Real.log P) ^ 6 := hBrB C₁ C₂ (cL T) (cR T) hW hDistL hDistR
  have hCDPair := hCD C₁ C₂ hLeftCombI hRightCombI
  have hDiffL : ‖dysonCovarianceOuterPrefactor t *
      (nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F -
        nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hCDPair.1 (norm_nonneg _)).trans hMS
  have hDiffR : ‖dysonCovarianceOuterPrefactor t *
      (nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc F -
        nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hCDPair.2 (norm_nonneg _)).trans hMS
  have hOff02 : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 2) F‖ ≤
      (18 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := hOff.1
  have hOff20 : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 0) F‖ ≤
      (34 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := hOff.2
  have hTotalEq : dysonCovarianceOuterPrefactor t *
      (nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F +
       nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F +
       nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 2) F +
       nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 0) F) =
      dysonCovarianceOuterPrefactor t *
        (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc) +
      dysonCovarianceOuterPrefactor t *
        conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj) +
      dysonCovarianceOuterPrefactor t *
        dysonCappedCovarianceBranchCorrection x t a b DA.graph DB.graph C₁ C₂ -
      dysonCovarianceOuterPrefactor t *
        (nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F -
          nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F) -
      dysonCovarianceOuterPrefactor t *
        (nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc F -
          nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F) +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 2) F +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 0) F := by
    linear_combination (dysonCovarianceOuterPrefactor t) * hCapDiagEq
  rw [hTotalEq]
  have hTri1 := norm_add_le
    (dysonCovarianceOuterPrefactor t *
        (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc) +
      dysonCovarianceOuterPrefactor t *
        conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj) +
      dysonCovarianceOuterPrefactor t *
        dysonCappedCovarianceBranchCorrection x t a b DA.graph DB.graph C₁ C₂ -
      dysonCovarianceOuterPrefactor t *
        (nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F -
          nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F) -
      dysonCovarianceOuterPrefactor t *
        (nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc F -
          nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F) +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 2) F)
    (dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 0) F)
  have hTri2 := norm_add_le
    (dysonCovarianceOuterPrefactor t *
        (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc) +
      dysonCovarianceOuterPrefactor t *
        conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj) +
      dysonCovarianceOuterPrefactor t *
        dysonCappedCovarianceBranchCorrection x t a b DA.graph DB.graph C₁ C₂ -
      dysonCovarianceOuterPrefactor t *
        (nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F -
          nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F) -
      dysonCovarianceOuterPrefactor t *
        (nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc F -
          nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F))
    (dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 2) F)
  have hTri3 := norm_sub_le
    (dysonCovarianceOuterPrefactor t *
        (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc) +
      dysonCovarianceOuterPrefactor t *
        conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj) +
      dysonCovarianceOuterPrefactor t *
        dysonCappedCovarianceBranchCorrection x t a b DA.graph DB.graph C₁ C₂ -
      dysonCovarianceOuterPrefactor t *
        (nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F -
          nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F))
    (dysonCovarianceOuterPrefactor t *
      (nativeFourReflectedDoubleIntegral C₂.rightArc C₁.rightArc F -
        nativeFourReflectedDoubleIntegral (B₁ 2) (B₂ 2) F))
  have hTri4 := norm_sub_le
    (dysonCovarianceOuterPrefactor t *
        (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc) +
      dysonCovarianceOuterPrefactor t *
        conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj) +
      dysonCovarianceOuterPrefactor t *
        dysonCappedCovarianceBranchCorrection x t a b DA.graph DB.graph C₁ C₂)
    (dysonCovarianceOuterPrefactor t *
      (nativeFourReflectedDoubleIntegral C₂.leftArc C₁.leftArc F -
        nativeFourReflectedDoubleIntegral (B₁ 0) (B₂ 0) F))
  have hTri5 := norm_add_le
    (dysonCovarianceOuterPrefactor t *
        (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc) +
      dysonCovarianceOuterPrefactor t *
        conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
          nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj))
    (dysonCovarianceOuterPrefactor t *
      dysonCappedCovarianceBranchCorrection x t a b DA.graph DB.graph C₁ C₂)
  have hTri6 := norm_add_le
    (dysonCovarianceOuterPrefactor t *
      (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
        nativeOriginalColoredPrincipalPair x t a b DA.graph C₂.leftArc C₁.leftArc))
    (dysonCovarianceOuterPrefactor t *
      conj (-(2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2 *
        nativeOriginalColoredPrincipalPair xm t (-b) (-a) DB.graph.negConj C₁.rightArc.negConj C₂.rightArc.negConj))
  nlinarith only [hTri1, hTri2, hTri3, hTri4, hTri5, hTri6, hPLB, hPRB, hBrBound, hDiffL, hDiffR,
    hOff02, hOff20, hLog5, hLog56]

end
end AggarwalHuang
