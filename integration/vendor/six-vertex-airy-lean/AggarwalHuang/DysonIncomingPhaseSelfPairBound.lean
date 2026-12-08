import AggarwalHuang.DysonIncomingPhaseTruncatedPoleBound
import AggarwalHuang.DysonConstructedGraphCountFarPoint
import AggarwalHuang.NativeReflectedTruncatedOuterIntegral
import AggarwalHuang.HalfQuarticQuadraticLogMoment
import AggarwalHuang.HalfQuarticShiftedLogFullFar
import AggarwalHuang.HalfQuarticClippedEndpointMoments
import AggarwalHuang.DysonSourceMovingEndpointLogIntegral
import AggarwalHuang.DysonLeftGraphCountHolomorphic
import AggarwalHuang.DysonExteriorCountSelfConnectorReduction

/-! # Source logarithmic bound for the incoming radial same-color self-pair -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6000000

private theorem abs_log_min_one_sub_le_abs_log_abs {x ε : ℝ} (h : ε < x) :
    |Real.log (min 1 (x - ε))| ≤ |Real.log (|x - ε|)| := by
  have hPos : 0 < x - ε := sub_pos.mpr h
  rw [abs_of_pos hPos]
  rcases le_total (x - ε) 1 with h1 | h1
  · rw [min_eq_right h1]
  · rw [min_eq_left h1, Real.log_one, abs_zero]
    exact abs_nonneg _

private theorem nativeReflectedDividedDifferencePair_ascent_congr {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (Z : C(Ioi (0:ℝ), ℂ))
    (hU : ∀ q, 0 < (Z q).im)
    (hP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) + (q.val : ℂ))
    {a₁ a₂ b : ℝ} (ha₁ : 0 < a₁) (h₁ : a₁ ≤ b) (ha₂ : 0 < a₂) (h₂ : a₂ ≤ b)
    (heq : a₁ = a₂) (H : ℂ → ℂ) :
    nativeReflectedDividedDifferencePair (dysonGlobalAscentArc x ht hv hMass Z hU hP ha₁ h₁)
      (dysonGlobalAscentArc x ht hv hMass Z hU hP ha₁ h₁) H =
    nativeReflectedDividedDifferencePair (dysonGlobalAscentArc x ht hv hMass Z hU hP ha₂ h₂)
      (dysonGlobalAscentArc x ht hv hMass Z hU hP ha₂ h₂) H := by
  subst heq
  rfl

theorem DysonDescentGraphPhaseData.eventually_incoming_radial_self_pair_bound {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u v A P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im -
      Real.pi * ((k : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hZero : S 0 = stieltjesSpectralPoint u v) (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * p^2 / 2 : ℝ) : ℂ))
    (hOwn : ∀ p, (D.graph.path (S p).im).re < (S p).re ↔ 0 < p)
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot) :
    let r := dysonResidueRadialCutoff x u v P
    let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph
    ∀ᶠ T : ℝ in atTop,
      ∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
        ‖nativeReflectedDividedDifferencePair
          (c1DysonContourArc S hS hSD (-T) (-r))
          (c1DysonContourArc S hS hSD (-T) (-r)) H‖ ≤ (10^36 : ℝ) * (Real.log P)^6 := by
  intro r H
  let E := dysonGraphEdge t x u v
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t E x
  let κ := ‖dysonSaddleHessian x u v‖
  let ε := (P^2)⁻¹
  let W := halfExponentialQuarticPoleWeight
  let K₀ := (4 * 10^16 : ℝ) * (Real.log P)^3
  let R : ℝ → ℂ := fun p => S (-p)
  have hR : Differentiable ℝ R := differentiable_negParameter S hS
  let Z := dysonRadialPhaseBranch R hR.continuous κ
  have hRU : ∀ p, 0 < (R p).im := fun p => hUpper (-p)
  have hRP : ∀ p, Φ (R p) = Φ s + ((κ * p^2 / 2 : ℝ) : ℂ) :=
    fun p => by simpa only [R, Φ, E, s, κ, neg_sq] using hPhase (-p)
  have hZ := dysonRadialPhaseBranch_properties x hv R hR.continuous hRU hRP
  have hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) := by
    simpa only [R, neg_zero, hZero] using dysonRadialPhaseBranch_endpoint R hR.continuous κ
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  obtain ⟨hr, hrPhase⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change κ * r^2 / 2 = ε at hrPhase
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hLP : 1 ≤ Real.log P :=
    (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLP0 : 0 ≤ Real.log P := zero_le_one.trans hLP
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hSelfShift : |E - E| ≤ (10000 * P^10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  have hQuad := halfQuartic_quadratic_log_moment_integrable_integral_le hP
  have hShiftLog := halfQuartic_shiftedLog_phase_far_integrable_integral_le hP
    (c := ε) (by dsimp only [ε]; linarith only [hε])
    (by dsimp only [ε]; linarith only [hε]) hε1
  have hUpperClip := halfQuartic_clipped_upper_log_eventually_integrable_integral_le hε
  have hWMeas : Measurable (fun q : ℝ => (W q : ℂ)) := by
    dsimp only [W, halfExponentialQuarticPoleWeight]
    fun_prop
  have hWBound : ∀ᵐ q ∂volume.restrict (Ioi ε), ‖(W q : ℂ)‖ ≤ 1 * W q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le)]
  have hMove := dyson_source_moving_endpoint_log_integral_tendsto_zero_of_bound x ht hv hv hMass hMass
    rfl rfl k k hBand hBand hP hN hT hInv hA hAP hX hE hE hSelfShift hε hε1
    Z Z hZ.1 hZ.1 hZ.2 hZ.2 s (fun _ q => (W q : ℂ)) 1 zero_le_one
    (fun _ => hWMeas.aestronglyMeasurable) (fun _ => hWBound) false
  have hQTop : Tendsto (fun T : ℝ => κ * T^2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hκ).atTop_div_const (by norm_num)
  have hSubTop : Tendsto (fun T : ℝ =>
      (⟨max 1 (κ * T^2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩ : Ioi (0 : ℝ))) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [hQTop.eventually_ge_atTop b.val] with T hT'
    exact le_max_right 1 _ |>.trans' hT'
  have hMoveI : ∀ᶠ T : ℝ in atTop, IntegrableOn
      (fun q => (W q : ℂ) * (Complex.log (positiveCurveExtension Z s q - S (-T)) -
        Complex.log (positiveCurveExtension Z s q - conj (S (-T))))) (Ioi ε) volume := by
    filter_upwards [hSubTop.eventually hMove.1, hQTop.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with T hI hQ1 hT0
    have hEqQ : (⟨max 1 (κ * T^2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩ : Ioi (0 : ℝ)) =
        ⟨κ * T^2 / 2, mem_Ioi.mpr (by positivity)⟩ := Subtype.ext (max_eq_right hQ1)
    have hZAt : Z ⟨max 1 (κ * T^2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩ = S (-T) := by
      rw [hEqQ]
      exact dysonRadialPhaseBranch_at_quadratic R hR.continuous hκ hT0
    simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, hZAt] using hI
  have hMoveB : ∀ᶠ T : ℝ in atTop,
      (∫ q in Ioi ε, W q * ‖Complex.log (positiveCurveExtension Z s q - S (-T)) -
        Complex.log (positiveCurveExtension Z s q - conj (S (-T)))‖) ≤ 1 := by
    filter_upwards [(hMove.2.1.comp hSubTop).eventually_lt_const (by norm_num : (0:ℝ) < 1),
      hQTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with T hB hQ1 hT0
    have hEqQ : (⟨max 1 (κ * T^2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩ : Ioi (0 : ℝ)) =
        ⟨κ * T^2 / 2, mem_Ioi.mpr (by positivity)⟩ := Subtype.ext (max_eq_right hQ1)
    have hZAt : Z ⟨max 1 (κ * T^2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩ = S (-T) := by
      rw [hEqQ]
      exact dysonRadialPhaseBranch_at_quadratic R hR.continuous hκ hT0
    have hEqInt : (∫ q in Ioi ε, ‖(W q : ℂ) *
        (Complex.log (positiveCurveExtension Z s q - S (-T)) -
          Complex.log (positiveCurveExtension Z s q - conj (S (-T))))‖) =
        ∫ q in Ioi ε, W q * ‖Complex.log (positiveCurveExtension Z s q - S (-T)) -
          Complex.log (positiveCurveExtension Z s q - conj (S (-T)))‖ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q hq
      dsimp only
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le)]
    rw [← hEqInt]
    have hB' : (∫ q in Ioi ε, ‖(W q : ℂ) *
        (Complex.log (positiveCurveExtension Z s q - Z ⟨max 1 (κ * T^2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩) -
          Complex.log (positiveCurveExtension Z s q - conj (Z ⟨max 1 (κ * T^2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩)))‖) < 1 := by
      simpa only [Function.comp_apply, dysonConjugateIf, Bool.false_eq_true, if_false] using hB
    rw [hZAt] at hB'
    exact hB'.le
  have hLT := hLeft.comp tendsto_neg_atTop_atBot
  filter_upwards [hQTop.eventually hUpperClip, hMoveI, hMoveB,
    hLT.eventually (eventually_lt_atBot (u - 4 * r)),
    hLT.eventually (eventually_le_atBot (-(A + Real.sqrt (((m + 1 : ℕ) : ℝ) * t) + 1))),
    eventually_gt_atTop r] with T hClip hMI hMB hRemote hFar hTr
  intro G C
  let Q := κ * T^2 / 2
  have hεQ : ε ≤ Q := by
    rw [← hrPhase]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le (hr.trans hTr).le).mpr hTr.le) hκ.le) (by norm_num)
  have hFar' : A + Real.sqrt (((m + 1 : ℕ) : ℝ) * t) + 1 ≤ |(S (-T)).re| := by
    change (S (-T)).re ≤ -(A + Real.sqrt (((m + 1 : ℕ) : ℝ) * t) + 1) at hFar
    linarith only [hFar, neg_le_abs ((S (-T)).re)]
  let U := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hε hεQ
  have hPhaseSelf : nativeReflectedDividedDifferencePair
      (c1DysonContourArc S hS hSD (-T) (-r)) (c1DysonContourArc S hS hSD (-T) (-r)) H =
      nativeReflectedDividedDifferencePair U U H :=
    (dyson_negative_radial_self_pair_eq_phase x ht hv hMass S hS hSD hUpper hPhase hr hTr.le
      (by rw [hrPhase]; exact hε) (by rw [hrPhase]; exact hεQ) H).trans
      (nativeReflectedDividedDifferencePair_ascent_congr x ht hv hMass Z hZ.1 hZ.2
        (by rw [hrPhase]; exact hε) (by rw [hrPhase]; exact hεQ) hε hεQ hrPhase H)
  rw [hPhaseSelf]
  let c₀ := D.realBound + 1
  let Sopen : Set ℂ := {z : ℂ | z.im ≠ 0 ∧ z.re < (D.graph.path z.im).re ∧ z.re < c₀}
  have hSopen : IsOpen Sopen :=
    (isOpen_ne.preimage Complex.continuous_im).inter
      ((isOpen_lt Complex.continuous_re
        (Complex.continuous_re.comp (D.graph.continuous_path.comp Complex.continuous_im))).inter
        (isOpen_lt Complex.continuous_re continuous_const))
  have hHDiff : DifferentiableOn ℂ H Sopen := by
    have hExt := (differentiableOn_dysonExteriorCount_nonreal_left x ht E c₀).mono
      (show Sopen ⊆ {z : ℂ | z.im ≠ 0 ∧ z.re < c₀} from fun _ hz => ⟨hz.1, hz.2.2⟩)
    exact hExt.congr fun z hz =>
      dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E c₀ D.graph
        D.bounded_re D.velocity_measurable D.velocity_bound hz.2.1 hz.2.2
  have hUIn (q : ℝ) (hq : q ∈ Icc ε Q) : U.path q ∈ Sopen := by
    have hq0 : 0 < q := hε.trans_le hq.1
    let p := Real.sqrt (2 * q / κ)
    have hp : p ∈ Icc r T := by
      have hLow : r^2 ≤ 2 * q / κ := by
        rw [le_div_iff₀ hκ]
        have h1 : κ * r^2 / 2 ≤ q := hrPhase.trans_le hq.1
        linarith only [h1]
      have hHigh : 2 * q / κ ≤ T^2 := by
        rw [div_le_iff₀ hκ]
        have h2 : q ≤ κ * T^2 / 2 := hq.2
        linarith only [h2]
      exact ⟨(Real.sqrt_sq hr.le).symm.trans_le (Real.sqrt_le_sqrt hLow),
        (Real.sqrt_le_sqrt hHigh).trans_eq (Real.sqrt_sq (hr.trans hTr).le)⟩
    have hPath : U.path q = S (-p) := by
      change positiveCurveExtension Z s q = S (-p)
      rw [positiveCurveExtension_of_pos Z s hq0]
      rfl
    have hNegMem : -p ∈ Icc (-T) (-r) := ⟨neg_le_neg hp.2, neg_le_neg hp.1⟩
    have hSide := (C.left_data (-p) ⟨by linarith only [hNegMem.1], hNegMem.2⟩).2.2
    rw [C.left_radial (-p) hNegMem] at hSide
    have hBnd : (S (-p)).re < c₀ := by
      have hG := (abs_le.mp (D.bounded_re (S (-p)).im)).2
      dsimp only [c₀]
      linarith only [hSide, hG]
    rw [hPath]
    exact ⟨(hUpper (-p)).ne', hSide, hBnd⟩
  have hUSub : U.path '' Icc ε Q ⊆ Sopen := by
    rintro z ⟨q, hq, rfl⟩
    exact hUIn q hq
  have hUCSub : U.conjugate.path '' Icc ε Q ⊆ Sopen := by
    rintro z ⟨q, hq, rfl⟩
    have hqM := hUIn q hq
    refine ⟨?_, ?_, ?_⟩
    · change -(U.path q).im ≠ 0
      exact neg_ne_zero.mpr hqM.1
    · change (conj (U.path q)).re < (D.graph.path (conj (U.path q)).im).re
      simpa only [Complex.conj_re, Complex.conj_im, D.reflection] using hqM.2.1
    · change (conj (U.path q)).re < c₀
      simpa only [Complex.conj_re] using hqM.2.2
  have hAvoid : ∀ e f : Bool, ∀ p ∈ Icc ε Q, ∀ q ∈ Icc ε Q, p ≠ q →
      (if e then U.conjugate else U).path p ≠ (if f then U.conjugate else U).path q := by
    intro e f p hp q hq hne he
    have hp0 : 0 < p := hε.trans_le hp.1
    have hq0 : 0 < q := hε.trans_le hq.1
    have hUp : 0 < (U.path p).im := by
      change 0 < (positiveCurveExtension Z s p).im
      rw [positiveCurveExtension_of_pos Z s hp0]
      exact hZ.1 ⟨p, hp0⟩
    have hUq : 0 < (U.path q).im := by
      change 0 < (positiveCurveExtension Z s q).im
      rw [positiveCurveExtension_of_pos Z s hq0]
      exact hZ.1 ⟨q, hq0⟩
    cases e <;> cases f
    · have hΦ := congrArg Φ he
      change Φ (positiveCurveExtension Z s p) = Φ (positiveCurveExtension Z s q) at hΦ
      rw [positiveCurveExtension_of_pos Z s hp0, positiveCurveExtension_of_pos Z s hq0] at hΦ
      dsimp only [Φ, E, Z] at hΦ
      rw [hZ.2 ⟨p, hp0⟩, hZ.2 ⟨q, hq0⟩] at hΦ
      exact hne (Complex.ofReal_injective (add_left_cancel hΦ))
    · have hi := congrArg Complex.im he
      change (U.path p).im = -(U.path q).im at hi
      linarith only [hi, hUp, hUq]
    · have hi := congrArg Complex.im he
      change -(U.path p).im = (U.path q).im at hi
      linarith only [hi, hUp, hUq]
    · have he' : U.path p = U.path q := by
        have hc := congrArg conj he
        change conj (conj (U.path p)) = conj (conj (U.path q)) at hc
        simpa only [Complex.conj_conj] using hc
      have hΦ := congrArg Φ he'
      change Φ (positiveCurveExtension Z s p) = Φ (positiveCurveExtension Z s q) at hΦ
      rw [positiveCurveExtension_of_pos Z s hp0, positiveCurveExtension_of_pos Z s hq0] at hΦ
      dsimp only [Φ, E, Z] at hΦ
      rw [hZ.2 ⟨p, hp0⟩, hZ.2 ⟨q, hq0⟩] at hΦ
      exact hne (Complex.ofReal_injective (add_left_cancel hΦ))
  let F₁ : ℝ → ℝ := fun q => (10^10 : ℝ) * (W q * (Real.log P + q)^2)
  let F₂ : ℝ → ℝ := fun q => W q * |Real.log (|q - ε|)|
  let F₃ : ℝ → ℝ := fun q => W q * |Real.log (min 1 (Q - q))|
  let F₄ : ℝ → ℝ := fun q => W q * ‖Complex.log (positiveCurveExtension Z s q - S (-T)) -
    Complex.log (positiveCurveExtension Z s q - conj (S (-T)))‖
  let M : ℝ → ℝ := fun q => K₀ * (F₁ q + F₂ q + F₃ q + F₄ q)
  have hSubIoi : Ioo ε Q ⊆ Ioi ε := fun _ hq => hq.1
  have hSubTiny : Ioo ε Q ⊆ Ioi ((P^2)⁻¹ / 10000) := fun q hq =>
    (show (P^2)⁻¹ / 10000 < ε by dsimp only [ε]; linarith only [hε]).trans hq.1
  have hI₁ : IntegrableOn F₁ (Ioo ε Q) volume :=
    IntegrableOn.mono_set (hQuad.1.const_mul (10^10 : ℝ)) hSubIoi
  have hI₂ : IntegrableOn F₂ (Ioo ε Q) volume := hShiftLog.1.mono_set hSubTiny
  have hI₃ : IntegrableOn F₃ (Ioo ε Q) volume := hClip.1
  have hI₄ : IntegrableOn F₄ (Ioo ε Q) volume := by
    have hNorm : IntegrableOn (fun q => ‖(W q : ℂ) * (Complex.log (positiveCurveExtension Z s q - S (-T)) -
        Complex.log (positiveCurveExtension Z s q - conj (S (-T))))‖) (Ioo ε Q) volume :=
      IntegrableOn.mono_set hMI.norm hSubIoi
    apply hNorm.congr_fun _ measurableSet_Ioo
    intro q hq
    dsimp only [F₄]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq.1).le)]
  have hMOo : IntegrableOn M (Ioo ε Q) volume := (((hI₁.add hI₂).add hI₃).add hI₄).const_mul K₀
  have hMOc : IntegrableOn M (Ioc ε Q) volume := hMOo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hDom : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), ∀ e : Bool,
      let V := if e then U.conjugate else U
      ∀ᵐ q ∂volume.restrict (Ioc ε Q),
        ‖V.velocity q * H (V.path q)‖ * ‖U.truncatedReflectedPole q η (U.path q)‖ ≤ M q := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / 16 by positivity)] with η hη e V
    have hAEIoo : ∀ᵐ q ∂volume.restrict (Ioc ε Q), q ∈ Ioo ε Q := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hAEIoo] with q hq
    have hVelEq : V.velocity q * H (V.path q) =
        dysonGraphCountPhaseKernel x t E E D.graph Z s e q := by
      cases e
      · change ((1 : ℝ) : ℂ) * (deriv (finiteDysonPhase t E x) (positiveCurveExtension Z s q))⁻¹ *
            H (positiveCurveExtension Z s q) =
          dysonGraphCountPhaseKernel x t E E D.graph Z s false q
        simp only [dysonGraphCountPhaseKernel, dysonConjugateIf, Bool.false_eq_true, if_false,
          Complex.ofReal_one, one_mul, H, E, s]
      · change conj (((1 : ℝ) : ℂ) * (deriv (finiteDysonPhase t E x) (positiveCurveExtension Z s q))⁻¹) *
            H (conj (positiveCurveExtension Z s q)) =
          dysonGraphCountPhaseKernel x t E E D.graph Z s true q
        simp only [dysonGraphCountPhaseKernel, dysonConjugateIf, if_true,
          Complex.ofReal_one, one_mul, H, E, s]
    have hCountB : ‖V.velocity q * H (V.path q)‖ ≤ K₀ * W q := by
      rw [hVelEq]
      exact dyson_descentGraphPhaseData_count_far_norm_le_of_source x ht hv hv hMass hMass k k
        hBand hBand hP hN hT hInv hA hAP hX hE hE hSelfShift D Z hZ.1 hZ.2 hZE q hq.1 E (Or.inl rfl) e
    have hPoleB := D.incoming_phase_truncated_reflected_pole_bound k hBand hP hN hT hInv hA hAP hX hE
      S hS hSD hZero hUpper hPhase hOwn C hFar' hRemote hη.1 hη.2 hε hεQ hq.1 hq.2
    have hLowLog := abs_log_min_one_sub_le_abs_log_abs hq.1
    have hPole' : ‖U.truncatedReflectedPole q η (U.path q)‖ ≤
        (10^10 : ℝ) * (Real.log P + q)^2 + |Real.log (|q - ε|)| + |Real.log (min 1 (Q - q))| +
          ‖Complex.log (positiveCurveExtension Z s q - S (-T)) -
            Complex.log (positiveCurveExtension Z s q - conj (S (-T)))‖ := by
      have hP' : ‖U.truncatedReflectedPole q η (U.path q)‖ ≤
          (10^10 : ℝ) * (Real.log P + q)^2 + |Real.log (min 1 (q - ε))| + |Real.log (min 1 (Q - q))| +
            ‖Complex.log (positiveCurveExtension Z s q - S (-T)) -
              Complex.log (positiveCurveExtension Z s q - conj (S (-T)))‖ := hPoleB
      linarith only [hP', hLowLog]
    have hProd := mul_le_mul hCountB hPole' (norm_nonneg _)
      (mul_nonneg hK₀ (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq.1).le))
    refine hProd.trans_eq ?_
    dsimp only [M, F₁, F₂, F₃, F₄]
    ring
  have hMain := norm_nativeReflectedDividedDifferenceSelf_le_of_truncated_outer_majorant
    hεQ U hSopen hHDiff hUSub hUCSub hAvoid M hMOc hDom
  have hB₁ : (∫ q in Ioo ε Q, F₁ q) ≤ (10^18 : ℝ) * (Real.log P)^3 := by
    have hNonneg : ∀ᵐ q ∂volume.restrict (Ioi ε), 0 ≤ F₁ q :=
      (ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
        mul_nonneg (by norm_num) (mul_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le) (sq_nonneg _))
    have hMono := setIntegral_mono_set (hQuad.1.const_mul (10^10 : ℝ)) hNonneg (ae_of_all _ fun _ hmem => hSubIoi hmem)
    have hMul : (10^10 : ℝ) * (∫ q in Ioi ε, W q * (Real.log P + q)^2) ≤
        (10^10 : ℝ) * ((10^8 : ℝ) * (Real.log P)^3) :=
      mul_le_mul_of_nonneg_left hQuad.2 (by norm_num)
    have hRHS : (∫ q in Ioi ε, F₁ q) = (10^10 : ℝ) * (∫ q in Ioi ε, W q * (Real.log P + q)^2) := by
      dsimp only [F₁]
      exact integral_const_mul _ _
    exact hMono.trans (hRHS.trans_le (hMul.trans_eq (by ring)))
  have hB₂ : (∫ q in Ioo ε Q, F₂ q) ≤ (10^11 : ℝ) * (Real.log P)^2 := by
    have hNonneg : ∀ᵐ q ∂volume.restrict (Ioi ((P^2)⁻¹ / 10000)), 0 ≤ F₂ q :=
      (ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
        mul_nonneg (halfExponentialQuarticPoleWeight_nonneg ((show 0 < (P^2)⁻¹ / 10000 by positivity).trans hq).le) (abs_nonneg _)
    exact (setIntegral_mono_set hShiftLog.1 hNonneg (ae_of_all _ fun _ hmem => hSubTiny hmem)).trans
      (by simpa only [show (100000000000 : ℝ) = (10^11 : ℝ) by norm_num] using hShiftLog.2)
  have hB₃ : (∫ q in Ioo ε Q, F₃ q) ≤ 1 := hClip.2
  have hB₄ : (∫ q in Ioo ε Q, F₄ q) ≤ 1 := by
    have hF₄Ioi : IntegrableOn F₄ (Ioi ε) volume := by
      refine IntegrableOn.congr_fun hMI.norm ?_ measurableSet_Ioi
      intro q hq
      dsimp only [F₄]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le)]
    have hNonneg : ∀ᵐ q ∂volume.restrict (Ioi ε), 0 ≤ F₄ q :=
      (ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
        mul_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le) (norm_nonneg _)
    exact (setIntegral_mono_set hF₄Ioi hNonneg (ae_of_all _ fun _ hmem => hSubIoi hmem)).trans hMB
  have hIntM : (∫ q in Ioc ε Q, M q) =
      K₀ * ((∫ q in Ioo ε Q, F₁ q) + (∫ q in Ioo ε Q, F₂ q) +
        (∫ q in Ioo ε Q, F₃ q) + (∫ q in Ioo ε Q, F₄ q)) := by
    rw [integral_Ioc_eq_integral_Ioo]
    dsimp only [M]
    rw [integral_const_mul,
      integral_add (f := fun q => F₁ q + F₂ q + F₃ q) (g := F₄) ((hI₁.add hI₂).add hI₃) hI₄,
      integral_add (f := fun q => F₁ q + F₂ q) (g := F₃) (hI₁.add hI₂) hI₃,
      integral_add hI₁ hI₂]
  have hLP2 : (Real.log P)^2 ≤ (Real.log P)^3 := by
    have h := mul_le_mul_of_nonneg_left hLP (sq_nonneg (Real.log P))
    nlinarith only [h]
  have hLP3 : (1 : ℝ) ≤ (Real.log P)^3 := one_le_pow₀ hLP
  have hSumB : (∫ q in Ioo ε Q, F₁ q) + (∫ q in Ioo ε Q, F₂ q) +
      (∫ q in Ioo ε Q, F₃ q) + (∫ q in Ioo ε Q, F₄ q) ≤ (2 * 10^18 : ℝ) * (Real.log P)^3 := by
    nlinarith only [hB₁, hB₂, hB₃, hB₄, hLP2, hLP3]
  rw [hIntM] at hMain
  have hFinal : 4 * (K₀ * ((∫ q in Ioo ε Q, F₁ q) + (∫ q in Ioo ε Q, F₂ q) +
      (∫ q in Ioo ε Q, F₃ q) + (∫ q in Ioo ε Q, F₄ q))) ≤
      4 * (K₀ * ((2 * 10^18 : ℝ) * (Real.log P)^3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSumB hK₀) (by norm_num)
  refine hMain.trans (hFinal.trans ?_)
  dsimp only [K₀]
  have hLP6 : 0 ≤ (Real.log P)^6 := pow_nonneg hLP0 6
  nlinarith only [hLP6]

end
end AggarwalHuang
