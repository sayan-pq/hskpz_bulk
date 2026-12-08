import AggarwalHuang.DysonFiniteUndampedPrincipalBound
import AggarwalHuang.DysonWindowDampedSignedFullPhase
import AggarwalHuang.DysonExponentialCutTwoColorSplit
import AggarwalHuang.DysonBareGaussianPairWholeDescent

/-! # Finite native damped principal arm and full principal pair bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000

theorem norm_exponentialLogRemainder_sub_le_of_re_lower {K : ℝ} (hK : 0 ≤ K)
    {z w : ℂ} (hz : -K ≤ z.re) (hw : -K ≤ w.re) :
    ‖exponentialLogRemainder z - exponentialLogRemainder w‖ ≤ Real.exp K * ‖z - w‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (hasDerivAt_exponentialLogRemainder a).hasDerivWithinAt)
    (fun _ ha => norm_exponentialLogRemainderSlope_le_of_re_lower hK ha)
    (convex_halfSpace_re_ge (-K)) hw hz

theorem complex_log_pos_mul_sub_eq {δ : ℝ} (hδ : 0 < δ) {w₁ w₂ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) :
    Complex.log ((δ : ℂ) * w₁) - Complex.log ((δ : ℂ) * w₂) = Complex.log w₁ - Complex.log w₂ := by
  have hEach (w : ℂ) (hw : w ≠ 0) : Complex.log ((δ : ℂ) * w) = (Real.log δ : ℂ) + Complex.log w := by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.add_re, Complex.ofReal_re, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hδ]
      exact Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hw)
    · simp only [Complex.log_im, Complex.add_im, Complex.ofReal_im, zero_add]
      exact Complex.arg_real_mul w hδ
  rw [hEach w₁ h₁, hEach w₂ h₂]
  ring

theorem norm_conj_sub_self (z : ℂ) : ‖conj z - z‖ = 2 * |z.im| := by
  have hEq : conj z - z = ((-2 * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      ring
  rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul]
  norm_num

theorem norm_reflected_exponentialLogPrimitive_diff_bounded_on_verticalGraph
    (G : VerticalGraph) {B δ : ℝ} (hB : ∀ y, |(G.path y).re| ≤ B)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y)) (hδ : 0 < δ)
    {z₀ : ℂ} (hAvoid : (G.path z₀.im).re ≠ z₀.re) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ,
      ‖exponentialLogPrimitive ((δ : ℂ) * (G.path y - z₀)) -
        exponentialLogPrimitive ((δ : ℂ) * (G.path y - conj z₀))‖ ≤ M := by
  obtain ⟨ML, hML0, hML⟩ := norm_reflected_log_diff_bounded_on_verticalGraph G hB hReflect hAvoid
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let K : ℝ := δ * (B + |z₀.re|)
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨ML + Real.exp K * (2 * δ * |z₀.im|), by positivity, fun y => ?_⟩
  have hNe : G.path y ≠ z₀ ∧ G.path y ≠ conj z₀ := by
    constructor
    · intro h
      have him : y = z₀.im := by have := congrArg Complex.im h; rwa [G.im_path] at this
      subst him; exact hAvoid (congrArg Complex.re h)
    · intro h
      have him : y = -z₀.im := by have := congrArg Complex.im h; rwa [G.im_path, Complex.conj_im] at this
      subst him
      have hre := congrArg Complex.re h
      rw [hReflect, Complex.conj_re, Complex.conj_re] at hre
      exact hAvoid hre
  have hSplit : exponentialLogPrimitive ((δ : ℂ) * (G.path y - z₀)) -
      exponentialLogPrimitive ((δ : ℂ) * (G.path y - conj z₀)) =
      (Complex.log (G.path y - z₀) - Complex.log (G.path y - conj z₀)) +
      (exponentialLogRemainder ((δ : ℂ) * (G.path y - z₀)) -
        exponentialLogRemainder ((δ : ℂ) * (G.path y - conj z₀))) := by
    unfold exponentialLogPrimitive
    rw [show Complex.log ((δ : ℂ) * (G.path y - z₀)) + exponentialLogRemainder ((δ : ℂ) * (G.path y - z₀)) -
        (Complex.log ((δ : ℂ) * (G.path y - conj z₀)) + exponentialLogRemainder ((δ : ℂ) * (G.path y - conj z₀))) =
        (Complex.log ((δ : ℂ) * (G.path y - z₀)) - Complex.log ((δ : ℂ) * (G.path y - conj z₀))) +
        (exponentialLogRemainder ((δ : ℂ) * (G.path y - z₀)) -
          exponentialLogRemainder ((δ : ℂ) * (G.path y - conj z₀))) by ring,
      complex_log_pos_mul_sub_eq hδ (sub_ne_zero.mpr hNe.1) (sub_ne_zero.mpr hNe.2)]
  have hRe1 : -K ≤ ((δ : ℂ) * (G.path y - z₀)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    have h1 := (abs_le.mp (hB y)).1
    have h2 := le_abs_self z₀.re
    dsimp only [K]; nlinarith only [hδ, h1, h2]
  have hRe2 : -K ≤ ((δ : ℂ) * (G.path y - conj z₀)).re := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.conj_re] using hRe1
  have hRem := norm_exponentialLogRemainder_sub_le_of_re_lower hK0 hRe1 hRe2
  have hDiff : ‖(δ : ℂ) * (G.path y - z₀) - (δ : ℂ) * (G.path y - conj z₀)‖ = 2 * δ * |z₀.im| := by
    rw [show (δ : ℂ) * (G.path y - z₀) - (δ : ℂ) * (G.path y - conj z₀) = (δ : ℂ) * (conj z₀ - z₀) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_conj_sub_self]
    ring
  rw [hDiff] at hRem
  rw [hSplit]
  exact (norm_add_le _ _).trans (add_le_add (hML y) hRem)

def dysonDampedPrincipalCutoffTransform {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (G : VerticalGraph) (z₀ v : ℂ) : ℂ :=
  let δ := (a - b) / t
  Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) *
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹ *
      ∫ y, -G.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y) /
        (G.path y - v) ^ 2 * exponentialArmLogCut δ (G.path y) v z₀

theorem DysonDescentGraphPhaseData.integrable_damped_exponentialArmLogCut_on_graph {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ b : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hOrder : b < dysonGraphEdge t x u₁ v₁) (z₀ v : ℂ)
    (hvNodes : ∀ i, v ≠ (x i : ℂ))
    (hAvoidV : (D.graph.path v.im).re ≠ v.re)
    (hAvoidZ₀ : (D.graph.path z₀.im).re ≠ z₀.re) :
    let a := dysonGraphEdge t x u₁ v₁
    let δ := (a - b) / t
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    Integrable (fun y => D.graph.velocity y * (-(Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      exponentialArmLogCut δ (D.graph.path y) v z₀))) volume := by
  intro a δ Fa
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hFbv : Fb v ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b v hvNodes
  have hExpNe : Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  let α : ℂ := Fb v * Complex.exp ((δ * (a + b) / 2 : ℝ) : ℂ)
  have hBareA : Integrable (fun y => D.graph.velocity y * (Fa (D.graph.path y) / (D.graph.path y - v) ^ 2)) :=
    D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht a v hAvoidV 2
  have hBareB : Integrable (fun y => D.graph.velocity y * (Fb (D.graph.path y) / (D.graph.path y - v) ^ 2)) :=
    D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht b v hAvoidV 2
  obtain ⟨MW, _, hMW⟩ := norm_reflected_exponentialLogPrimitive_diff_bounded_on_verticalGraph
    D.graph D.bounded_re D.reflection hδ hAvoidZ₀
  have hSplit (y : ℝ) (hy : y ≠ 0) :
      D.graph.velocity y * (-(Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
        exponentialArmLogCut δ (D.graph.path y) v z₀)) =
      -(α / Fb v) * (D.graph.velocity y * (Fb (D.graph.path y) / (D.graph.path y - v) ^ 2) *
        (exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - z₀)) -
          exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - conj z₀)))) +
      (α / Fa v * (exponentialLogPrimitive ((δ : ℂ) * (v - z₀)) -
        exponentialLogPrimitive ((δ : ℂ) * (v - conj z₀)))) *
        (D.graph.velocity y * (Fa (D.graph.path y) / (D.graph.path y - v) ^ 2)) := by
    have hwNodes : ∀ i, D.graph.path y ≠ (x i : ℂ) := by
      intro i he
      have hi := congrArg Complex.im he
      rw [D.graph.im_path, Complex.ofReal_im] at hi
      exact hy hi
    have hTwo := dyson_normalized_exponential_cut_eq_two_original_colors x ht a b hwNodes hvNodes z₀
    have hTwo' : (Fa (D.graph.path y) / Fb v) * Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) *
        exponentialArmLogCut δ (D.graph.path y) v z₀ =
        (Fb (D.graph.path y) / Fb v) *
          (exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - z₀)) -
            exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - conj z₀))) -
        (Fa (D.graph.path y) / Fa v) *
          (exponentialLogPrimitive ((δ : ℂ) * (v - z₀)) -
            exponentialLogPrimitive ((δ : ℂ) * (v - conj z₀))) := hTwo
    have hMul : Fa (D.graph.path y) * exponentialArmLogCut δ (D.graph.path y) v z₀ =
        α * ((Fb (D.graph.path y) / Fb v) *
          (exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - z₀)) -
            exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - conj z₀))) -
          (Fa (D.graph.path y) / Fa v) *
            (exponentialLogPrimitive ((δ : ℂ) * (v - z₀)) -
              exponentialLogPrimitive ((δ : ℂ) * (v - conj z₀)))) := by
      rw [← hTwo']
      dsimp only [α]
      have hC : Complex.exp ((δ * (a + b) / 2 : ℝ) : ℂ) * Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      field_simp [hFbv]
      linear_combination Fa (D.graph.path y) * exponentialArmLogCut δ (D.graph.path y) v z₀ * hC.symm
    calc
      D.graph.velocity y * (-(Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
          exponentialArmLogCut δ (D.graph.path y) v z₀)) =
        -(D.graph.velocity y / (D.graph.path y - v) ^ 2) *
          (Fa (D.graph.path y) * exponentialArmLogCut δ (D.graph.path y) v z₀) := by ring
      _ = _ := by rw [hMul]; ring
  have hELPM : Measurable exponentialLogPrimitive :=
    Complex.measurable_log.add
      (Differentiable.continuous (fun z => (hasDerivAt_exponentialLogRemainder z).differentiableAt)).measurable
  have h1M : AEStronglyMeasurable (fun y => D.graph.velocity y * (Fb (D.graph.path y) / (D.graph.path y - v) ^ 2) *
      (exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - z₀)) -
        exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - conj z₀)))) volume := by
    have hG : Measurable (fun y => exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - z₀)) -
        exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - conj z₀))) :=
      (hELPM.comp (measurable_const.mul (D.graph.continuous_path.measurable.sub measurable_const))).sub
        (hELPM.comp (measurable_const.mul (D.graph.continuous_path.measurable.sub measurable_const)))
    exact hBareB.aestronglyMeasurable.mul hG.aestronglyMeasurable
  have h1I : Integrable (fun y => D.graph.velocity y * (Fb (D.graph.path y) / (D.graph.path y - v) ^ 2) *
      (exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - z₀)) -
        exponentialLogPrimitive ((δ : ℂ) * (D.graph.path y - conj z₀)))) volume := by
    apply (hBareB.norm.const_mul MW).mono' h1M
    exact ae_of_all _ fun y => by
      have h := mul_le_mul_of_nonneg_left (hMW y)
        (norm_nonneg (D.graph.velocity y * (Fb (D.graph.path y) / (D.graph.path y - v) ^ 2)))
      simpa only [norm_mul, mul_comm] using h
  have hSum := (h1I.const_mul (-(α / Fb v))).add
    (hBareA.const_mul (α / Fa v * (exponentialLogPrimitive ((δ : ℂ) * (v - z₀)) -
      exponentialLogPrimitive ((δ : ℂ) * (v - conj z₀)))))
  apply hSum.congr
  have hNe0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hNe0] with y hy
  exact (hSplit y hy).symm

theorem DysonDescentGraphPhaseData.damped_principal_cutoff_slice_identity {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ b : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hOrder : b < dysonGraphEdge t x u₁ v₁)
    (Z : C(Ioi (0 : ℝ), ℂ)) (s₂ z₀ : ℂ) (f : Bool) (r : ℝ)
    (hAvoidZ₀ : (D.graph.path z₀.im).re ≠ z₀.re)
    (hr : 0 < r) (hZUpper : ∀ q, 0 < (Z q).im)
    (hAvoidV : (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).im).re ≠
      (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).re) :
    let a := dysonGraphEdge t x u₁ v₁
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let v₀ := positiveCurveExtension Z s₂ r
    let K := fun low e => dysonDampedSignedGraphResiduePhaseKernel x t a b (D.sheet low) Z s₁ s₂ z₀ e f
    dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v₀)⁻¹) *
        dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ (dysonConjugateIf f v₀) =
      -(∫ q in Ioi (0 : ℝ), K false false (q, r)) + (∫ q in Ioi (0 : ℝ), K true false (q, r)) +
        (∫ q in Ioi (0 : ℝ), K false true (q, r)) - (∫ q in Ioi (0 : ℝ), K true true (q, r)) := by
  intro a s₁ v₀ K
  let δ := (a - b) / t
  let sv := dysonConjugateIf f v₀
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let Fw := fun w : ℂ => -(Fa w / (w - sv) ^ 2 * exponentialArmLogCut δ w sv z₀)
  let C := dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v₀)⁻¹) *
    (Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb sv)⁻¹)
  have hvU : 0 < v₀.im := by
    dsimp only [v₀]; rw [positiveCurveExtension_of_pos Z s₂ hr]; exact hZUpper ⟨r, hr⟩
  have hRawI : Integrable (fun y => D.graph.velocity y * Fw (D.graph.path y)) :=
    D.integrable_damped_exponentialArmLogCut_on_graph hOrder z₀ sv
      (fun i => dysonConjugateIf_ne_real_of_upper hvU f (x i)) hAvoidV hAvoidZ₀
  have hTransfer := D.weighted_descent_phase_transfer Fw hRawI
  have hPoint (low e : Bool) (q : ℝ) (hq : q ∈ Ioi (0 : ℝ)) :
      C * dysonWeightedDescentPhaseIntegrand D Fw low e q = -K low e (q, r) := by
    have hwU : 0 < (positiveCurveExtension (D.sheet low) s₁ q).im := by
      rw [positiveCurveExtension_of_pos (D.sheet low) s₁ hq]
      exact D.sheet_upper low ⟨q, hq⟩
    have hRatio := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a b
      (fun i => dysonConjugateIf_ne_real_of_upper hwU e (x i))
      (fun i => dysonConjugateIf_ne_real_of_upper hvU f (x i))
    have hExp : Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e (positiveCurveExtension (D.sheet low) s₁ q)) -
        finiteDysonPhase t b x sv - ((δ * (a + b) / 2 : ℝ) : ℂ)) =
        Fa (dysonConjugateIf e (positiveCurveExtension (D.sheet low) s₁ q)) / Fb sv *
          Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) := by
      rw [show finiteDysonPhase t a x (dysonConjugateIf e (positiveCurveExtension (D.sheet low) s₁ q)) -
          finiteDysonPhase t b x sv - ((δ * (a + b) / 2 : ℝ) : ℂ) =
          (finiteDysonPhase t a x (dysonConjugateIf e (positiveCurveExtension (D.sheet low) s₁ q)) -
            finiteDysonPhase t b x sv) + (-((δ * (a + b) / 2 : ℝ) : ℂ)) by ring,
        Complex.exp_add, hRatio]
      rw [show Fa (dysonConjugateIf e (positiveCurveExtension (D.sheet low) s₁ q)) / Fb sv =
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
            (dysonConjugateIf e (positiveCurveExtension (D.sheet low) s₁ q)) *
          (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b sv)⁻¹ from div_eq_mul_inv _ _]
    dsimp only [C, dysonWeightedDescentPhaseIntegrand, Fw, K,
      dysonDampedSignedGraphResiduePhaseKernel, dysonDampedSignedGraphResiduePointKernel, Fa, Fb, sv, v₀, a, s₁, δ]
    rw [hExp]
    ring
  have hSlice (low e : Bool) :
      C * (∫ q in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D Fw low e q) =
        -(∫ q in Ioi (0 : ℝ), K low e (q, r)) := by
    rw [← integral_const_mul, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun q hq => hPoint low e q hq
  have hLHS : dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v₀)⁻¹) *
      dysonDampedPrincipalCutoffTransform x t a b D.graph z₀ sv =
      C * ∫ y, D.graph.velocity y * Fw (D.graph.path y) := by
    dsimp only [dysonDampedPrincipalCutoffTransform, C, Fw, Fa, Fb, δ]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hLHS, hTransfer.2, mul_add, mul_sub, mul_sub, hSlice, hSlice, hSlice, hSlice]
  ring

theorem DysonDescentGraphPhaseData.damped_principal_cutoff_slice_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u v u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2))
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂ - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (Z : C(Ioi (0 : ℝ), ℂ)) (hZUpper : ∀ r, 0 < (Z r).im)
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (r.val : ℂ))
    (z₀ : ℂ) (hz₀ : 0 < z₀.im) (hAvoidZ₀ : (D.graph.path z₀.im).re ≠ z₀.re)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀ =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) + (((P ^ 2)⁻¹ : ℝ) : ℂ))
    (f : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let H := fun r => dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s₂ r))⁻¹) *
      dysonDampedPrincipalCutoffTransform x t a b D.graph z₀
        (dysonConjugateIf f (positiveCurveExtension Z s₂ r))
    IntegrableOn H (Ioi ((P ^ 2)⁻¹)) volume ∧
      (∫ r in Ioi ((P ^ 2)⁻¹), ‖H r‖) ≤ (8 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
  intro a b s₂ H
  let ε := (P ^ 2)⁻¹
  let s₁ := stieltjesSpectralPoint u₁ v₁
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hStrict : b < a := by
    apply lt_of_le_of_ne hOrder
    intro he
    rw [show dysonGraphEdge t x u₁ v₁ = dysonGraphEdge t x u₂ v₂ from he.symm, sub_self, abs_zero] at hShift
    have hPos : 0 < (10000 * P ^ 10)⁻¹ := by positivity
    linarith only [hShift, hPos]
  have hFull (low e : Bool) := dyson_halfPhase_window_damped_signed_graph_residue_full_phase_integrable_log_five
    x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hP hN hT hInv hA hAP hX ha hb hOrder
    hWindow₁ hWindow₂ hShift (D.sheet low) Z (D.sheet_upper low) hZUpper (D.sheet_phase low) hZPhase
    hz₀ hEndpoint e f
  let K := fun low e => dysonDampedSignedGraphResiduePhaseKernel x t a b (D.sheet low) Z s₁ s₂ z₀ e f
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
  have hAvoid (r : ℝ) (hr : r ∈ Ioi ε) :
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).re := by
    have hr0 : 0 < r := hε.trans hr
    have hCrit : finiteDysonPhase t b x (Z ⟨r, hr0⟩) = dysonCriticalPhase x ht b + (r : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      exact hZPhase ⟨r, hr0⟩
    have hAv := dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP1
      hN hT hInv hA hAP hX ha hb hShift.le D.graph hReal hImag hr.le (hZUpper ⟨r, hr0⟩) hCrit
    rw [positiveCurveExtension_of_pos Z s₂ hr0]
    cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true,
      Complex.conj_im, Complex.conj_re, D.reflection] using hAv
  have hAE : (fun r => -(∫ q in Ioi (0 : ℝ), K false false (q, r)) +
      (∫ q in Ioi (0 : ℝ), K true false (q, r)) +
      (∫ q in Ioi (0 : ℝ), K false true (q, r)) -
      (∫ q in Ioi (0 : ℝ), K true true (q, r))) =ᵐ[(volume : Measure ℝ).restrict (Ioi ε)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (D.damped_principal_cutoff_slice_identity hStrict Z s₂ z₀ f r hAvoidZ₀ (hε.trans hr)
      hZUpper (hAvoid r hr)).symm
  refine ⟨hFour.1.congr hAE, ?_⟩
  exact (integral_congr_ae (hAE.mono fun _ h => congrArg norm h)).symm.trans_le
    (hFour.2.trans_eq (by ring))

theorem DysonDescentGraphPhaseData.damped_principal_remote_slice_tendsto_zero {m : ℕ}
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
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P ^ 10)⁻¹)
    (Z₁ Z₂ : C(Ioi (0 : ℝ), ℂ))
    (hZ₁U : ∀ q, 0 < (Z₁ q).im) (hZ₂U : ∀ r, 0 < (Z₂ r).im)
    (hZ₁P : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₁ q) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) + (q.val : ℂ))
    (hZ₂P : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (r.val : ℂ))
    (hZ₂E : Tendsto Z₂ (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZ₁Left : Tendsto (fun q : Ioi (0 : ℝ) => (Z₁ q).re) atTop atBot)
    (f : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let H := fun (q : Ioi (0 : ℝ)) (r : ℝ) =>
      dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₂ s₂ r))⁻¹) *
        dysonDampedPrincipalCutoffTransform x t a b D.graph (Z₁ q)
          (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r))
    (∀ᶠ q in atTop, IntegrableOn (H q) (Ioi ((P ^ 2)⁻¹)) volume) ∧
      Tendsto (fun q => ∫ r in Ioi ((P ^ 2)⁻¹), ‖H q r‖) atTop (𝓝 0) := by
  intro a b s₂ H
  let ε := (P ^ 2)⁻¹
  let δ := (a - b) / t
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hB0 : 0 ≤ D.realBound := (abs_nonneg _).trans (D.bounded_re 0)
  have hHeight : Tendsto (fun q : Ioi (0 : ℝ) => (Z₁ q).im) atTop (𝓝 0) :=
    tendsto_shifted_dyson_ascent_height_zero x ht a _ Z₁ hZ₁U hZ₁P
  have hReal (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).re ≤ (dysonCriticalPhase x ht a).re := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).2
  have hImag (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).im = (dysonCriticalPhase x ht a).im := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).1
  have hAvoidV (r : ℝ) (hr : r ∈ Ioi ε) :
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r)).re := by
    have hr0 : 0 < r := hε.trans hr
    have hCrit : finiteDysonPhase t b x (Z₂ ⟨r, hr0⟩) = dysonCriticalPhase x ht b + (r : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      exact hZ₂P ⟨r, hr0⟩
    have hAv := dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP1
      hN hT hInv hA hAP hX ha hb hShift D.graph hReal hImag hr.le (hZ₂U ⟨r, hr0⟩) hCrit
    rw [positiveCurveExtension_of_pos Z₂ s₂ hr0]
    cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true,
      Complex.conj_im, Complex.conj_re, D.reflection] using hAv
  -- Bare Gaussian pair integrability for color b (controls inner ELP and negative-Re outer remainder)
  have hBareB (low e : Bool) := dyson_colored_gaussian_pair_whole_descent_far_ascent_integrable_of_source
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    (D.sheet low) Z₂ (D.sheet_upper low) hZ₂U (D.sheet_phase low) hZ₂P (D.sheet_endpoint low) hZ₂E
    b (Or.inr rfl) e f
  let Kb := fun low e => dysonColoredGaussianPairPhaseKernel x t a b b (D.sheet low) Z₂ s₁ s₂ e f
  let Mb : ℝ → ℝ := fun r =>
    ∑ i : Bool × Bool, ∫ p in Ioi (0 : ℝ), ‖Kb i.1 i.2 (p, r)‖
  have hMbI : IntegrableOn Mb (Ioi ε) volume := by
    have hEach (i : Bool × Bool) : IntegrableOn (fun r => ∫ p in Ioi (0 : ℝ), ‖Kb i.1 i.2 (p, r)‖) (Ioi ε) volume := by
      let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
      let ν := (volume : Measure ℝ).restrict (Ioi ε)
      have hProd : Integrable (fun p => ‖Kb i.1 i.2 p‖) (μ.prod ν) := by
        simpa only [μ, ν, Measure.prod_restrict] using (hBareB i.1 i.2).1.norm
      exact hProd.integral_prod_right
    exact integrable_finsetSum _ fun i _ => hEach i
  have hBareCountA := dyson_descentGraphPhaseData_count_far_integrable_of_source
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    D Z₂ hZ₂U hZ₂P hZ₂E a (Or.inl rfl) f
  have hOuterLog := dyson_descentGraph_moving_endpoint_log_integral_tendsto_zero
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    D Z₁ Z₂ hZ₁U hZ₂U hZ₁P hZ₂P hZ₂E a (Or.inl rfl) f
  -- Majorant for `‖H q r‖`:
  -- For `Z₁ q` with `(Z₁ q).re ≤ min 0 (-D.realBound - δ⁻¹)`, we get:
  -- ‖H q r‖ ≤ 2 * δ * |(Z₁ q).im| * (Mb r + ‖H_a(r)‖ + exp(δ * D.realBound) * Mb r) + ‖H_a(r) * (log(sv - Z₁ q) - log(sv - conj(Z₁ q)))‖
  let B₀ : ℝ := max D.realBound (200 * P ^ 5)
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans ((D.bounded_re 0).trans (le_max_left _ _))
  have hSheetRe (low : Bool) (p : Ioi (0 : ℝ)) : |(D.sheet low p).re| ≤ B₀ :=
    (D.sheet_real_source_bound k₁ hBand₁ (by linarith only [hP]) hN hT hInv hA hAP hX ha low p).trans
      (le_max_right _ _)
  let G_stat : ℝ → ℝ := fun r =>
    (1 + Real.exp (δ * B₀)) * Mb r +
      ‖dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖
  have hGstatI : IntegrableOn G_stat (Ioi ε) volume :=
    (hMbI.const_mul (1 + Real.exp (δ * B₀))).add hBareCountA.1.norm
  let L_out : Ioi (0 : ℝ) → ℝ → ℂ := fun q r =>
    dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r *
      (Complex.log (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r) - Z₁ q) -
        Complex.log (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r) - conj (Z₁ q)))
  have hSliceI (i : Bool × Bool) :
      ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi ε),
        IntegrableOn (fun p => ‖Kb i.1 i.2 (p, r)‖) (Ioi (0 : ℝ)) volume := by
    let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
    let ν := (volume : Measure ℝ).restrict (Ioi ε)
    have hProd : Integrable (fun p => ‖Kb i.1 i.2 p‖) (μ.prod ν) := by
      simpa only [μ, ν, Measure.prod_restrict] using (hBareB i.1 i.2).1.norm
    exact hProd.prod_left_ae
  have hAllSliceI : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi ε),
      ∀ low e : Bool, IntegrableOn (fun p => ‖Kb low e (p, r)‖) (Ioi (0 : ℝ)) volume := by
    filter_upwards [hSliceI (false, false), hSliceI (true, false), hSliceI (false, true), hSliceI (true, true)]
      with r h00 h10 h01 h11 low e
    cases low <;> cases e
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hEachDom : ∀ᶠ q : Ioi (0 : ℝ) in atTop,
      IntegrableOn (H q) (Ioi ε) volume ∧
      (∫ r in Ioi ε, ‖H q r‖) ≤
        2 * δ * |(Z₁ q).im| * (∫ r in Ioi ε, G_stat r) + ∫ r in Ioi ε, ‖L_out q r‖ := by
    have hReFar : ∀ᶠ q : Ioi (0 : ℝ) in atTop, (Z₁ q).re ≤ min (-1) (-B₀ - δ⁻¹ - 1) :=
      hZ₁Left.eventually (eventually_le_atBot _)
    filter_upwards [hReFar, hOuterLog.1] with q hReQ hLogI
    have hZ₁Neg : (Z₁ q).re ≤ -1 := hReQ.trans (min_le_left _ _)
    have hZ₁LeftB : (Z₁ q).re ≤ -B₀ - δ⁻¹ - 1 := hReQ.trans (min_le_right _ _)
    have hAvoidQ : (D.graph.path (Z₁ q).im).re ≠ (Z₁ q).re := by
      have h1 := (abs_le.mp ((D.bounded_re (Z₁ q).im).trans (le_max_left D.realBound (200 * P ^ 5)))).1
      have hδInv : 0 < δ⁻¹ := inv_pos.mpr hδ
      linarith only [h1, hZ₁LeftB, hδInv]
    have hPointDom : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi ε),
        ‖H q r‖ ≤ 2 * δ * |(Z₁ q).im| * G_stat r + ‖L_out q r‖ := by
      have hNeQ : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi ε),
          positiveCurveExtension Z₂ s₂ r ≠ Z₁ q := by
        have hSingle : {r : ℝ | r ∈ Ioi ε ∧ positiveCurveExtension Z₂ s₂ r = Z₁ q}.Subsingleton := by
          intro r₁ hr₁ r₂ hr₂
          have h1 : Z₂ ⟨r₁, hε.trans hr₁.1⟩ = Z₁ q := by
            rw [← positiveCurveExtension_of_pos Z₂ s₂ (hε.trans hr₁.1)]; exact hr₁.2
          have h2 : Z₂ ⟨r₂, hε.trans hr₂.1⟩ = Z₁ q := by
            rw [← positiveCurveExtension_of_pos Z₂ s₂ (hε.trans hr₂.1)]; exact hr₂.2
          have hp := congrArg (fun z => (finiteDysonPhase t b x z).re) (h1.trans h2.symm)
          dsimp only [b] at hp
          rw [hZ₂P ⟨r₁, hε.trans hr₁.1⟩, hZ₂P ⟨r₂, hε.trans hr₂.1⟩] at hp
          simp only [Complex.add_re, Complex.ofReal_re] at hp
          linarith only [hp]
        have hNull : ((volume : Measure ℝ).restrict (Ioi ε)) {r : ℝ | positiveCurveExtension Z₂ s₂ r = Z₁ q} = 0 := by
          rw [Measure.restrict_apply' measurableSet_Ioi]
          have hSub : {r : ℝ | positiveCurveExtension Z₂ s₂ r = Z₁ q} ∩ Ioi ε ⊆
              {r : ℝ | r ∈ Ioi ε ∧ positiveCurveExtension Z₂ s₂ r = Z₁ q} := fun _ hr => ⟨hr.2, hr.1⟩
          exact le_antisymm ((measure_mono hSub).trans (hSingle.countable.measure_zero volume).le) bot_le
        exact ae_iff.mpr (by simpa only [not_not] using hNull)
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hNeQ, hAllSliceI] with r hr hNeQr hSl
      have hr0 : 0 < r := hε.trans hr
      let v₀ := positiveCurveExtension Z₂ s₂ r
      let sv := dysonConjugateIf f v₀
      have hvU : 0 < v₀.im := by dsimp only [v₀]; rw [positiveCurveExtension_of_pos Z₂ s₂ hr0]; exact hZ₂U ⟨r, hr0⟩
      have hvNodes : ∀ i, sv ≠ (x i : ℂ) := fun i => dysonConjugateIf_ne_real_of_upper hvU f (x i)
      have hAvV : (D.graph.path sv.im).re ≠ sv.re := hAvoidV r hr
      let velV := dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v₀)⁻¹)
      let EW : ℂ → ℂ := fun w => exponentialLogPrimitive ((δ : ℂ) * (w - Z₁ q)) -
        exponentialLogPrimitive ((δ : ℂ) * (w - conj (Z₁ q)))
      let EV : ℂ := exponentialLogPrimitive ((δ : ℂ) * (sv - Z₁ q)) -
        exponentialLogPrimitive ((δ : ℂ) * (sv - conj (Z₁ q)))
      have hEWBound (w : ℂ) (hw : |w.re| ≤ B₀) : ‖EW w‖ ≤ 2 * δ * |(Z₁ q).im| := by
        have hRe1 : 1 ≤ ((δ : ℂ) * (w - Z₁ q)).re := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
          have h1 := (abs_le.mp hw).1
          have hmul := mul_le_mul_of_nonneg_left (show δ⁻¹ ≤ w.re - (Z₁ q).re by linarith only [h1, hZ₁LeftB]) hδ.le
          rwa [mul_inv_cancel₀ hδ.ne'] at hmul
        have hRe2 : 1 ≤ ((δ : ℂ) * (w - conj (Z₁ q))).re := by
          simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.sub_re, Complex.conj_re] using hRe1
        have h := norm_exponentialLogPrimitive_sub_le_of_re_ge_one hRe1 hRe2
        have hD : ‖(δ : ℂ) * (w - Z₁ q) - (δ : ℂ) * (w - conj (Z₁ q))‖ = 2 * δ * |(Z₁ q).im| := by
          rw [show (δ : ℂ) * (w - Z₁ q) - (δ : ℂ) * (w - conj (Z₁ q)) = (δ : ℂ) * (conj (Z₁ q) - Z₁ q) by ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_conj_sub_self]
          ring
        rwa [hD] at h
      let F1 : ℂ → ℂ := fun w => -(Fb w / (w - sv) ^ 2 * EW w)
      have hBareB_y : Integrable (fun y => D.graph.velocity y * (Fb (D.graph.path y) / (D.graph.path y - sv) ^ 2)) :=
        D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
          (dysonStartingPolynomial x) ht b sv hAvV 2
      have hBareA_y : Integrable (fun y => D.graph.velocity y * (Fa (D.graph.path y) / (D.graph.path y - sv) ^ 2)) :=
        D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
          (dysonStartingPolynomial x) ht a sv hAvV 2
      have hELPM : Measurable exponentialLogPrimitive :=
        Complex.measurable_log.add
          (Differentiable.continuous (fun z => (hasDerivAt_exponentialLogRemainder z).differentiableAt)).measurable
      have hF1I : Integrable (fun y => D.graph.velocity y * F1 (D.graph.path y)) := by
        have hF1M : AEStronglyMeasurable (fun y => D.graph.velocity y * F1 (D.graph.path y)) volume := by
          have hEWM : Measurable EW :=
            (hELPM.comp (measurable_const.mul (measurable_id.sub measurable_const))).sub
              (hELPM.comp (measurable_const.mul (measurable_id.sub measurable_const)))
          exact (hBareB_y.aestronglyMeasurable.mul (hEWM.comp D.graph.continuous_path.measurable).aestronglyMeasurable).neg.congr
            (ae_of_all _ fun y => by dsimp only [F1, Pi.neg_apply, Pi.mul_apply, Function.comp_apply]; ring)
        apply (hBareB_y.norm.const_mul (2 * δ * |(Z₁ q).im|)).mono' hF1M
        exact ae_of_all _ fun y => by
          have h := mul_le_mul_of_nonneg_left (hEWBound (D.graph.path y) ((D.bounded_re y).trans (le_max_left _ _)))
            (norm_nonneg (D.graph.velocity y * (Fb (D.graph.path y) / (D.graph.path y - sv) ^ 2)))
          simpa only [F1, mul_neg, norm_neg, norm_mul, mul_comm, mul_left_comm, mul_assoc] using h
      let T1 : ℂ := velV * (Fb sv)⁻¹ * ∫ y, D.graph.velocity y * F1 (D.graph.path y)
      let T2 : ℂ := EV * dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r
      have hEqSplit : H q r = T1 + T2 := by
        have hF2I : Integrable (fun y => (Fa sv)⁻¹ * EV * (D.graph.velocity y * (Fa (D.graph.path y) / (D.graph.path y - sv) ^ 2))) :=
          hBareA_y.const_mul _
        have hIntA : (Fa sv)⁻¹ * ∫ y, D.graph.velocity y * (Fa (D.graph.path y) / (D.graph.path y - sv) ^ 2) =
            dysonGraphCountIntegrand x t a D.graph sv := by
          unfold dysonGraphCountIntegrand
          rw [integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole D.graph D.bounded_re
            D.velocity_measurable D.velocity_bound (dysonStartingPolynomial x) ht a sv hAvV]
        have hAEy : ∀ᵐ y : ℝ ∂volume,
            Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb sv)⁻¹ *
              (-D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - sv) ^ 2 *
                exponentialArmLogCut δ (D.graph.path y) sv (Z₁ q)) =
            (Fb sv)⁻¹ * (D.graph.velocity y * F1 (D.graph.path y)) +
              (Fa sv)⁻¹ * EV * (D.graph.velocity y * (Fa (D.graph.path y) / (D.graph.path y - sv) ^ 2)) := by
          filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ 0} = 0)] with y hy
          have hwNodes : ∀ i, D.graph.path y ≠ (x i : ℂ) := by
            intro i he
            have hi := congrArg Complex.im he
            rw [D.graph.im_path, Complex.ofReal_im] at hi
            exact hy hi
          have hTwo := dyson_normalized_exponential_cut_eq_two_original_colors x ht a b hwNodes hvNodes (Z₁ q)
          change (Fa (D.graph.path y) / Fb sv * Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ))) *
              exponentialArmLogCut δ (D.graph.path y) sv (Z₁ q) =
              (Fb (D.graph.path y) / Fb sv) * EW (D.graph.path y) -
              (Fa (D.graph.path y) / Fa sv) * EV at hTwo
          calc
            _ = -(D.graph.velocity y / (D.graph.path y - sv) ^ 2) *
                ((Fa (D.graph.path y) / Fb sv * Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ))) *
                  exponentialArmLogCut δ (D.graph.path y) sv (Z₁ q)) := by ring
            _ = _ := by rw [hTwo]; dsimp only [F1]; ring
        have hIntSplit : Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb sv)⁻¹ *
            ∫ y, -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - sv) ^ 2 *
              exponentialArmLogCut δ (D.graph.path y) sv (Z₁ q) =
            (Fb sv)⁻¹ * (∫ y, D.graph.velocity y * F1 (D.graph.path y)) +
              EV * dysonGraphCountIntegrand x t a D.graph sv := by
          rw [← integral_const_mul, integral_congr_ae hAEy,
            integral_add (hF1I.const_mul _) hF2I, integral_const_mul, integral_const_mul,
            mul_comm (Fa sv)⁻¹ EV, mul_assoc EV, hIntA]
        change velV * (Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb sv)⁻¹ *
            ∫ y, -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - sv) ^ 2 *
              exponentialArmLogCut δ (D.graph.path y) sv (Z₁ q)) =
            velV * (Fb sv)⁻¹ * (∫ y, D.graph.velocity y * F1 (D.graph.path y)) +
              EV * (velV * dysonGraphCountIntegrand x t a D.graph sv)
        rw [hIntSplit]
        ring
      -- Bound `‖T1‖` via 4-sheet transfer on `F1`
      have hT1B : ‖T1‖ ≤ 2 * δ * |(Z₁ q).im| * Mb r := by
        have hTr := D.weighted_descent_phase_transfer F1 hF1I
        have hSheetB (low e : Bool) :
            ‖velV * (Fb sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D F1 low e p‖ ≤
              2 * δ * |(Z₁ q).im| * ∫ p in Ioi (0 : ℝ), ‖Kb low e (p, r)‖ := by
          rw [← integral_const_mul]
          apply (norm_integral_le_integral_norm _).trans
          rw [← integral_const_mul]
          apply integral_mono_ae ((hTr.1 low e).const_mul _).norm ((hSl low e).const_mul _)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
          let w₀ := positiveCurveExtension (D.sheet low) s₁ p
          let sw := dysonConjugateIf e w₀
          have hSwRe : |sw.re| ≤ B₀ := by
            have h1 : w₀ = D.sheet low ⟨p, hp⟩ := positiveCurveExtension_of_pos (D.sheet low) s₁ hp
            rw [show sw = dysonConjugateIf e w₀ from rfl, h1]
            cases e <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re]
              using hSheetRe low ⟨p, hp⟩
          have hPt : ‖velV * (Fb sv)⁻¹ * dysonWeightedDescentPhaseIntegrand D F1 low e p‖ =
              ‖EW sw‖ * ‖Kb low e (p, r)‖ := by
            dsimp only [dysonWeightedDescentPhaseIntegrand, F1, Kb, dysonColoredGaussianPairPhaseKernel,
              velV, sv, v₀, sw, w₀, Fb, a, b, s₁, s₂]
            cases e <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true,
              map_neg, mul_neg, neg_mul, norm_neg, norm_mul, norm_div, norm_inv] <;> ring
          rw [hPt]
          exact mul_le_mul_of_nonneg_right (hEWBound sw hSwRe) (norm_nonneg _)
        have hExp : T1 = (velV * (Fb sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D F1 false false p) -
            (velV * (Fb sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D F1 true false p) -
            (velV * (Fb sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D F1 false true p) +
            (velV * (Fb sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D F1 true true p) := by
          dsimp only [T1]; rw [hTr.2]; ring
        rw [hExp]
        have hSumEq : 2 * δ * |(Z₁ q).im| * Mb r =
            2 * δ * |(Z₁ q).im| * (∫ p in Ioi (0 : ℝ), ‖Kb false false (p, r)‖) +
            2 * δ * |(Z₁ q).im| * (∫ p in Ioi (0 : ℝ), ‖Kb true false (p, r)‖) +
            2 * δ * |(Z₁ q).im| * (∫ p in Ioi (0 : ℝ), ‖Kb false true (p, r)‖) +
            2 * δ * |(Z₁ q).im| * (∫ p in Ioi (0 : ℝ), ‖Kb true true (p, r)‖) := by
          dsimp only [Mb]
          simp only [Fintype.sum_prod_type, Fintype.sum_bool]
          ring
        rw [hSumEq]
        refine ((norm_add_le _ _).trans (add_le_add_left
          ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)).trans ?_
        linarith only [hSheetB false false, hSheetB true false, hSheetB false true, hSheetB true true]
      -- Bound `‖T2‖`: split `EV = (log(sv - Z₁ q) - log(sv - conj(Z₁ q))) + ΔRem`
      have hsvNe : sv ≠ Z₁ q ∧ sv ≠ conj (Z₁ q) := by
        constructor
        · intro he
          cases f
          · exact hNeQr he
          · have him := congrArg Complex.im he
            change -v₀.im = (Z₁ q).im at him
            linarith only [him, hvU, hZ₁U q]
        · intro he
          cases f
          · have him := congrArg Complex.im he
            change v₀.im = -(Z₁ q).im at him
            linarith only [him, hvU, hZ₁U q]
          · apply hNeQr
            have hc := congrArg conj he
            simpa only [sv, dysonConjugateIf, if_true, Complex.conj_conj] using hc
      let ΔRem : ℂ := exponentialLogRemainder ((δ : ℂ) * (sv - Z₁ q)) -
        exponentialLogRemainder ((δ : ℂ) * (sv - conj (Z₁ q)))
      have hEVSplit : EV = (Complex.log (sv - Z₁ q) - Complex.log (sv - conj (Z₁ q))) + ΔRem := by
        dsimp only [EV, ΔRem, exponentialLogPrimitive]
        rw [show Complex.log ((δ : ℂ) * (sv - Z₁ q)) + exponentialLogRemainder ((δ : ℂ) * (sv - Z₁ q)) -
            (Complex.log ((δ : ℂ) * (sv - conj (Z₁ q))) + exponentialLogRemainder ((δ : ℂ) * (sv - conj (Z₁ q)))) =
            (Complex.log ((δ : ℂ) * (sv - Z₁ q)) - Complex.log ((δ : ℂ) * (sv - conj (Z₁ q)))) +
            (exponentialLogRemainder ((δ : ℂ) * (sv - Z₁ q)) -
              exponentialLogRemainder ((δ : ℂ) * (sv - conj (Z₁ q)))) by ring,
          complex_log_pos_mul_sub_eq hδ (sub_ne_zero.mpr hsvNe.1) (sub_ne_zero.mpr hsvNe.2)]
      have hT2Split : T2 = L_out q r + ΔRem * dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r := by
        dsimp only [T2, L_out, sv, v₀]; rw [hEVSplit]; ring
      have hRemB : ‖ΔRem‖ ≤ 2 * δ * |(Z₁ q).im| * Real.exp (δ * max 0 (-sv.re)) := by
        let K := δ * max 0 (-sv.re)
        have hK0 : 0 ≤ K := by dsimp only [K]; positivity
        have hRe1 : -K ≤ ((δ : ℂ) * (sv - Z₁ q)).re := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
          have h1 : -max 0 (-sv.re) ≤ sv.re := by linarith only [le_max_right (0 : ℝ) (-sv.re)]
          dsimp only [K]; nlinarith only [hδ, h1, hZ₁Neg]
        have hRe2 : -K ≤ ((δ : ℂ) * (sv - conj (Z₁ q))).re := by
          simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.sub_re, Complex.conj_re] using hRe1
        have h := norm_exponentialLogRemainder_sub_le_of_re_lower hK0 hRe1 hRe2
        have hD : ‖(δ : ℂ) * (sv - Z₁ q) - (δ : ℂ) * (sv - conj (Z₁ q))‖ = 2 * δ * |(Z₁ q).im| := by
          rw [show (δ : ℂ) * (sv - Z₁ q) - (δ : ℂ) * (sv - conj (Z₁ q)) = (δ : ℂ) * (conj (Z₁ q) - Z₁ q) by ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_conj_sub_self]
          ring
        rw [hD] at h
        exact h.trans_eq (by ring)
      -- Bound `Real.exp (δ * max 0 (-sv.re)) * ‖dysonGraphCountPhaseKernel x t b a ... r‖`
      have hCountRem : Real.exp (δ * max 0 (-sv.re)) * ‖dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖ ≤
          Real.exp (δ * B₀) * Mb r + ‖dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖ := by
        by_cases hPos : 0 ≤ sv.re
        · rw [max_eq_left (by linarith only [hPos] : -sv.re ≤ 0), mul_zero, Real.exp_zero, one_mul]
          have hMb0 : 0 ≤ Mb r := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
          linarith only [mul_nonneg (Real.exp_nonneg (δ * B₀)) hMb0]
        · rw [max_eq_right (by linarith only [hPos] : 0 ≤ -sv.re)]
          -- Exact cancellation of `exp(-δ * sv.re)` with `(Fa sv)⁻¹`!
          have hColor := dyson_exponential_branch_coefficient_color_conversion x ht a b hvNodes
          change Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb sv)⁻¹ * Complex.exp ((δ : ℂ) * sv) = (Fa sv)⁻¹ at hColor
          have hNormInv : Real.exp (δ * (-sv.re)) * ‖(Fa sv)⁻¹‖ = Real.exp (-(δ * (a + b) / 2)) * ‖(Fb sv)⁻¹‖ := by
            rw [← hColor, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
            simp only [Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [← mul_assoc, mul_comm (Real.exp (δ * -sv.re)), mul_assoc, ← Real.exp_add]
            have hZero : δ * -sv.re + δ * sv.re = 0 := by ring
            rw [hZero, Real.exp_zero, mul_one]
          let FaFun : ℂ → ℂ := fun w => Fa w / (w - sv) ^ 2
          have hTrA := D.weighted_descent_phase_transfer FaFun hBareA_y
          have hCountEq : dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r =
              velV * (Fa sv)⁻¹ * ∫ y, D.graph.velocity y * FaFun (D.graph.path y) := by
            dsimp only [dysonGraphCountPhaseKernel, dysonGraphCountIntegrand, velV, sv, v₀, FaFun, Fa]
            rw [← integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole D.graph D.bounded_re
              D.velocity_measurable D.velocity_bound (dysonStartingPolynomial x) ht a sv hAvV, mul_assoc]
          have hSheetA (low e : Bool) :
              Real.exp (δ * (-sv.re)) *
                ‖velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun low e p‖ ≤
                Real.exp (δ * B₀) * ∫ p in Ioi (0 : ℝ), ‖Kb low e (p, r)‖ := by
            rw [norm_mul, norm_mul, ← mul_assoc, mul_comm (Real.exp (δ * (-sv.re))), mul_assoc ‖velV‖,
              mul_comm ‖(Fa sv)⁻¹‖ (Real.exp (δ * (-sv.re))), hNormInv]
            calc
              ‖velV‖ * (Real.exp (-(δ * (a + b) / 2)) * ‖(Fb sv)⁻¹‖) *
                  ‖∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun low e p‖
                = Real.exp (-(δ * (a + b) / 2)) *
                    ‖velV * (Fb sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun low e p‖ := by
                  rw [norm_mul, norm_mul]; ring
              _ ≤ Real.exp (-(δ * (a + b) / 2)) *
                    ∫ p in Ioi (0 : ℝ), ‖velV * (Fb sv)⁻¹ * dysonWeightedDescentPhaseIntegrand D FaFun low e p‖ := by
                  rw [← integral_const_mul]
                  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_nonneg _)
              _ = ∫ p in Ioi (0 : ℝ),
                    Real.exp (-(δ * (a + b) / 2)) * ‖velV * (Fb sv)⁻¹ * dysonWeightedDescentPhaseIntegrand D FaFun low e p‖ :=
                  (integral_const_mul _ _).symm
              _ ≤ ∫ p in Ioi (0 : ℝ), Real.exp (δ * B₀) * ‖Kb low e (p, r)‖ := by
                  apply integral_mono_ae (((hTrA.1 low e).const_mul _).norm.const_mul _) ((hSl low e).const_mul _)
                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
                  let w₀ := positiveCurveExtension (D.sheet low) s₁ p
                  let sw := dysonConjugateIf e w₀
                  have hwU : 0 < w₀.im := by
                    dsimp only [w₀]; rw [positiveCurveExtension_of_pos (D.sheet low) s₁ hp]; exact D.sheet_upper low ⟨p, hp⟩
                  have hwNodes : ∀ i, sw ≠ (x i : ℂ) := fun i => dysonConjugateIf_ne_real_of_upper hwU e (x i)
                  have hSwRe : |sw.re| ≤ B₀ := by
                    have h1 : w₀ = D.sheet low ⟨p, hp⟩ := positiveCurveExtension_of_pos (D.sheet low) s₁ hp
                    rw [show sw = dysonConjugateIf e w₀ from rfl, h1]
                    cases e <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re]
                      using hSheetRe low ⟨p, hp⟩
                  have hColW := dyson_exponential_branch_coefficient_color_conversion x ht a b hwNodes
                  change Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) * (Fb sw)⁻¹ * Complex.exp ((δ : ℂ) * sw) = (Fa sw)⁻¹ at hColW
                  have hFaNe : Fa sw ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a sw hwNodes
                  have hFbNe : Fb sw ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b sw hwNodes
                  have hFaEq : Fa sw = Fb sw * Complex.exp ((δ * (a + b) / 2 : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) * sw)) := by
                    have h1 := congrArg Inv.inv hColW
                    rw [inv_inv, mul_inv_rev, mul_inv_rev, inv_inv, ← Complex.exp_neg, ← Complex.exp_neg, neg_neg] at h1
                    rw [← h1]; ring
                  have hNormW : Real.exp (-(δ * (a + b) / 2)) * ‖Fa sw‖ ≤ Real.exp (δ * B₀) * ‖Fb sw‖ := by
                    rw [hFaEq, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
                    simp only [Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
                    have hCancel : Real.exp (-(δ * (a + b) / 2)) *
                        (‖Fb sw‖ * Real.exp (δ * (a + b) / 2) * Real.exp (-(δ * sw.re))) =
                        Real.exp (-(δ * sw.re)) * ‖Fb sw‖ := by
                      have hE : Real.exp (-(δ * (a + b) / 2)) * Real.exp (δ * (a + b) / 2) = 1 := by
                        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                      linear_combination ‖Fb sw‖ * Real.exp (-(δ * sw.re)) * hE
                    rw [hCancel]
                    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                    exact Real.exp_le_exp.mpr (by nlinarith only [hδ, (abs_le.mp hSwRe).1])
                  have hPtA : ‖velV * (Fb sv)⁻¹ * dysonWeightedDescentPhaseIntegrand D FaFun low e p‖ =
                      ‖Fa sw‖ * (‖velV‖ * ‖(Fb sv)⁻¹‖ *
                        ‖dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w₀)⁻¹)‖ / ‖sw - sv‖ ^ 2) := by
                    dsimp only [dysonWeightedDescentPhaseIntegrand, FaFun, sw, w₀, velV, sv, v₀, a]
                    simp only [norm_mul, norm_div, norm_pow]; ring
                  have hPtB : ‖Kb low e (p, r)‖ =
                      ‖Fb sw‖ * (‖velV‖ * ‖(Fb sv)⁻¹‖ *
                        ‖dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w₀)⁻¹)‖ / ‖sw - sv‖ ^ 2) := by
                    dsimp only [Kb, dysonColoredGaussianPairPhaseKernel, sw, w₀, velV, sv, v₀, Fb, a, b, s₁, s₂]
                    cases e <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true,
                      map_neg, norm_neg, norm_mul, norm_div, norm_pow, norm_inv] <;> ring
                  rw [hPtA, hPtB, ← mul_assoc, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_right hNormW (by positivity)
              _ = Real.exp (δ * B₀) * ∫ p in Ioi (0 : ℝ), ‖Kb low e (p, r)‖ := integral_const_mul _ _
          have hExpA : dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r =
              (velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun false false p) -
              (velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun true false p) -
              (velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun false true p) +
              (velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun true true p) := by
            rw [hCountEq, hTrA.2]; ring
          have hTriA : ‖dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖ ≤
              ‖velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun false false p‖ +
              ‖velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun true false p‖ +
              ‖velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun false true p‖ +
              ‖velV * (Fa sv)⁻¹ * ∫ p in Ioi (0 : ℝ), dysonWeightedDescentPhaseIntegrand D FaFun true true p‖ := by
            rw [hExpA]
            exact (norm_add_le _ _).trans (add_le_add_left
              ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
          have hMulA := mul_le_mul_of_nonneg_left hTriA (Real.exp_nonneg (δ * (-sv.re)))
          have hSumB : Real.exp (δ * B₀) * Mb r =
              Real.exp (δ * B₀) * (∫ p in Ioi (0 : ℝ), ‖Kb false false (p, r)‖) +
              Real.exp (δ * B₀) * (∫ p in Ioi (0 : ℝ), ‖Kb true false (p, r)‖) +
              Real.exp (δ * B₀) * (∫ p in Ioi (0 : ℝ), ‖Kb false true (p, r)‖) +
              Real.exp (δ * B₀) * (∫ p in Ioi (0 : ℝ), ‖Kb true true (p, r)‖) := by
            dsimp only [Mb]; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring
          have hN0 : 0 ≤ ‖dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖ := norm_nonneg _
          linarith only [hMulA, hSumB, hSheetA false false, hSheetA true false,
            hSheetA false true, hSheetA true true, hN0]
      -- Combine T1 and T2!
      have hRemFull : ‖ΔRem * dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖ ≤
          2 * δ * |(Z₁ q).im| * (Real.exp (δ * B₀) * Mb r + ‖dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖) := by
        rw [norm_mul]
        calc
          _ ≤ (2 * δ * |(Z₁ q).im| * Real.exp (δ * max 0 (-sv.re))) *
                ‖dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖ :=
            mul_le_mul_of_nonneg_right hRemB (norm_nonneg _)
          _ = 2 * δ * |(Z₁ q).im| *
                (Real.exp (δ * max 0 (-sv.re)) * ‖dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hCountRem (by positivity)
      rw [hEqSplit, hT2Split]
      have hTriAll : ‖T1 + (L_out q r + ΔRem * dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r)‖ ≤
          ‖T1‖ + ‖L_out q r‖ + ‖ΔRem * dysonGraphCountPhaseKernel x t b a D.graph Z₂ s₂ f r‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _) |>.trans_eq (by ring)
      dsimp only [G_stat]
      linarith only [hTriAll, hT1B, hRemFull]
    -- Show AEStronglyMeasurable of `H q` on `Ioi ε` via its 4-sheet slice formula!
    have hKMeas (low e : Bool) : Measurable (dysonDampedSignedGraphResiduePhaseKernel x t a b
        (D.sheet low) Z₂ s₁ s₂ (Z₁ q) e f) :=
      measurable_dysonDampedSignedGraphResiduePhaseKernel x t a b (D.sheet low) Z₂ s₁ s₂ (Z₁ q) e f
    have hSliceM (low e : Bool) : StronglyMeasurable
        (fun r => ∫ p in Ioi (0 : ℝ), dysonDampedSignedGraphResiduePhaseKernel x t a b
          (D.sheet low) Z₂ s₁ s₂ (Z₁ q) e f (p, r)) :=
      (hKMeas low e).stronglyMeasurable.integral_prod_left' (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    have hHM : AEStronglyMeasurable (H q) ((volume : Measure ℝ).restrict (Ioi ε)) := by
      have hEqAE : (fun r =>
          -(∫ p in Ioi (0 : ℝ), dysonDampedSignedGraphResiduePhaseKernel x t a b (D.sheet false) Z₂ s₁ s₂ (Z₁ q) false f (p, r)) +
          (∫ p in Ioi (0 : ℝ), dysonDampedSignedGraphResiduePhaseKernel x t a b (D.sheet true) Z₂ s₁ s₂ (Z₁ q) false f (p, r)) +
          (∫ p in Ioi (0 : ℝ), dysonDampedSignedGraphResiduePhaseKernel x t a b (D.sheet false) Z₂ s₁ s₂ (Z₁ q) true f (p, r)) -
          (∫ p in Ioi (0 : ℝ), dysonDampedSignedGraphResiduePhaseKernel x t a b (D.sheet true) Z₂ s₁ s₂ (Z₁ q) true f (p, r))) =ᵐ[
          (volume : Measure ℝ).restrict (Ioi ε)] H q := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact (D.damped_principal_cutoff_slice_identity hOrder Z₂ s₂ (Z₁ q) f r hAvoidQ (hε.trans hr)
          hZ₂U (hAvoidV r hr)).symm
      exact (((((hSliceM false false).neg.add (hSliceM true false)).add (hSliceM false true)).sub
        (hSliceM true true)).aestronglyMeasurable).congr hEqAE
    have hDomI : IntegrableOn (fun r => 2 * δ * |(Z₁ q).im| * G_stat r + ‖L_out q r‖) (Ioi ε) volume :=
      (hGstatI.const_mul _).add hLogI.norm
    have hHI : IntegrableOn (H q) (Ioi ε) volume := hDomI.mono' hHM hPointDom
    refine ⟨hHI, ?_⟩
    have hIntLe := integral_mono_ae hHI.norm hDomI hPointDom
    rw [integral_add (hGstatI.const_mul _) hLogI.norm, integral_const_mul] at hIntLe
    exact hIntLe
  have hRHSZero : Tendsto (fun q : Ioi (0 : ℝ) =>
      2 * δ * |(Z₁ q).im| * (∫ r in Ioi ε, G_stat r) + ∫ r in Ioi ε, ‖L_out q r‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : Ioi (0 : ℝ) => 2 * δ * |(Z₁ q).im| * (∫ r in Ioi ε, G_stat r)) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero, zero_mul] using ((hHeight.abs.const_mul (2 * δ)).mul_const _)
    simpa only [add_zero] using h1.add hOuterLog.2.1
  exact ⟨hEachDom.mono fun _ h => h.1,
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
      (hEachDom.mono fun _ h => h.2) hRHSZero⟩

theorem nativePrincipalExponentialGraphArm_eq_remote_sub_cutoff {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ b : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hOrder : b < dysonGraphEdge t x u₁ v₁)
    {l u : ℝ} (B : DysonContourArc l u) (v : ℂ)
    (hvNodes : ∀ i, v ≠ (x i : ℂ))
    (hAvoidV : (D.graph.path v.im).re ≠ v.re)
    (hAvoidL : (D.graph.path (B.path l).im).re ≠ (B.path l).re)
    (hAvoidU : (D.graph.path (B.path u).im).re ≠ (B.path u).re) :
    let a := dysonGraphEdge t x u₁ v₁
    nativePrincipalExponentialGraphArm x t a b D.graph B v =
      dysonDampedPrincipalCutoffTransform x t a b D.graph (B.path u) v -
        dysonDampedPrincipalCutoffTransform x t a b D.graph (B.path l) v := by
  intro a
  let δ := (a - b) / t
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  have hIU := D.integrable_damped_exponentialArmLogCut_on_graph hOrder (B.path u) v hvNodes hAvoidV hAvoidU
  have hIL := D.integrable_damped_exponentialArmLogCut_on_graph hOrder (B.path l) v hvNodes hAvoidV hAvoidL
  have hIU' : Integrable (fun y => -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      exponentialArmLogCut δ (D.graph.path y) v (B.path u)) volume :=
    hIU.congr (ae_of_all _ fun y => by ring)
  have hIL' : Integrable (fun y => -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      exponentialArmLogCut δ (D.graph.path y) v (B.path l)) volume :=
    hIL.congr (ae_of_all _ fun y => by ring)
  dsimp only [nativePrincipalExponentialGraphArm, dysonDampedPrincipalCutoffTransform, δ, Fa]
  rw [← mul_sub, ← integral_sub hIU' hIL']
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

theorem DysonDescentGraphPhaseData.eventually_native_principal_exponential_arm_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u v u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2))
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂ - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hZero₁ : S₁ 0 = stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0 = stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r, 0 < (S₁ r).im) (hUpper₂ : ∀ r, 0 < (S₂ r).im)
    (hPhase₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hPhase₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hS₁Left : Tendsto (fun r => (S₁ r).re) atTop atBot) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,
      ∀ (hTa : ra ≤ T) (hTb : rb ≤ T),
      let H₁ := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁
        (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP])).1 hTa
      let H₂ := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂
        (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP])).1 hTb
      ‖H₂.integral (nativePrincipalExponentialGraphArm x t a b D.graph H₁) -
        H₂.conjugate.integral (nativePrincipalExponentialGraphArm x t a b D.graph H₁)‖ ≤
        (17 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
  intro ra rb a b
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
  have hStrict : b < a := by
    apply lt_of_le_of_ne hOrder
    intro he
    rw [show dysonGraphEdge t x u₁ v₁ = dysonGraphEdge t x u₂ v₂ from he.symm, sub_self, abs_zero] at hShift
    have hPos : 0 < (10000 * P ^ 10)⁻¹ := by positivity
    linarith only [hShift, hPos]
  obtain ⟨hBand₂, hBand₁, -⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP1 hN hInv hOrder hWindow₂ hWindow₁
  let Z₁ := dysonRadialPhaseBranch S₁ hDiff₁.continuous κ₁
  let Z₂ := dysonRadialPhaseBranch S₂ hDiff₂.continuous κ₂
  have hZ₁ := dysonRadialPhaseBranch_properties x hv₁ S₁ hDiff₁.continuous hUpper₁ hPhase₁
  have hZ₂ := dysonRadialPhaseBranch_properties x hv₂ S₂ hDiff₂.continuous hUpper₂ hPhase₂
  have hZ₂E : Tendsto Z₂ (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0)) (𝓝 s₂) := by
    simpa only [hZero₂] using dysonRadialPhaseBranch_endpoint S₂ hDiff₂.continuous κ₂
  have hZ₁Left : Tendsto (fun q : Ioi (0 : ℝ) => (Z₁ q).re) atTop atBot := by
    have hSqrt : Tendsto (fun q : Ioi (0 : ℝ) => Real.sqrt (2 * q.val / κ₁)) atTop atTop := by
      refine tendsto_atTop.mpr fun M => Filter.eventually_atTop.mpr ?_
      let M₀ := max M 0
      let q₀ : Ioi (0 : ℝ) := ⟨max 1 (κ₁ * M₀ ^ 2 / 2),
        mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩
      refine ⟨q₀, fun q hq => ?_⟩
      have hqVal : κ₁ * M₀ ^ 2 / 2 ≤ q.val := (le_max_right 1 _).trans hq
      have hSq : M₀ ^ 2 ≤ 2 * q.val / κ₁ := by
        rw [le_div_iff₀ hκ₁]; linarith only [hqVal]
      exact (le_max_left M 0).trans (by
        rw [← Real.sqrt_sq (le_max_right M 0)]
        exact Real.sqrt_le_sqrt hSq)
    exact hS₁Left.comp hSqrt
  have hReal (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).re ≤ (dysonCriticalPhase x ht a).re := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).2
  have hImag (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).im = (dysonCriticalPhase x ht a).im := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).1
  have hSelfShift : |a - a| ≤ (10000 * P ^ 10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  have hAvoidZ₁ (q : ℝ) (hq : ε ≤ q) :
      (D.graph.path (positiveCurveExtension Z₁ s₁ q).im).re ≠
        (positiveCurveExtension Z₁ s₁ q).re := by
    have hq0 : 0 < q := hε.trans_le hq
    rw [positiveCurveExtension_of_pos Z₁ s₁ hq0]
    have hCrit : finiteDysonPhase t a x (Z₁ ⟨q, hq0⟩) = dysonCriticalPhase x ht a + (q : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      exact hZ₁.2 ⟨q, hq0⟩
    exact dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₁ hMass₁ hMass₁ rfl rfl hP1
      hN hT hInv hA hAP hX ha ha hSelfShift D.graph hReal hImag hq (hZ₁.1 ⟨q, hq0⟩) hCrit
  have hAvoidZ₂ (f : Bool) (r : ℝ) (hr : ε < r) :
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r)).re := by
    have hr0 : 0 < r := hε.trans hr
    rw [positiveCurveExtension_of_pos Z₂ s₂ hr0]
    have hCrit : finiteDysonPhase t b x (Z₂ ⟨r, hr0⟩) = dysonCriticalPhase x ht b + (r : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      exact hZ₂.2 ⟨r, hr0⟩
    have hAv := dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP1
      hN hT hInv hA hAP hX ha hb hShift.le D.graph hReal hImag hr.le (hZ₂.1 ⟨r, hr0⟩) hCrit
    cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true,
      Complex.conj_im, Complex.conj_re, D.reflection] using hAv
  let z₀ := positiveCurveExtension Z₁ s₁ ε
  have hz₀U : 0 < z₀.im := by
    dsimp only [z₀]; rw [positiveCurveExtension_of_pos Z₁ s₁ hε]; exact hZ₁.1 ⟨ε, hε⟩
  have hz₀P : finiteDysonPhase t a x z₀ = finiteDysonPhase t a x s₁ + (ε : ℂ) := by
    dsimp only [z₀]; rw [positiveCurveExtension_of_pos Z₁ s₁ hε]; exact hZ₁.2 ⟨ε, hε⟩
  have hCut (f : Bool) := D.damped_principal_cutoff_slice_bound (hv₂ := hv₂) (hMass₂ := hMass₂)
    hv hMass k hHalf hP hN hT hInv hA hAP hX
    ha hb hOrder hWindow₁ hWindow₂ hShift Z₂ hZ₂.1 hZ₂.2 z₀ hz₀U (hAvoidZ₁ ε le_rfl) hz₀P f
  have hRem (f : Bool) := D.damped_principal_remote_slice_tendsto_zero (hv₂ := hv₂) (hMass₂ := hMass₂)
    k k hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hStrict hShift.le Z₁ Z₂ hZ₁.1 hZ₂.1 hZ₁.2 hZ₂.2 hZ₂E hZ₁Left f
  have hQTop : Tendsto (fun T : ℝ => κ₁ * T ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hκ₁).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  let qMap : ℝ → Ioi (0 : ℝ) := fun T => ⟨max 1 (κ₁ * T ^ 2 / 2), mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))⟩
  have hQSub : Tendsto qMap atTop atTop := by
    rw [tendsto_atTop]
    intro c
    filter_upwards [hQTop.eventually_ge_atTop c.val] with T hT
    exact hT.trans (le_max_right _ _)
  have hRemSmall (f : Bool) : ∀ᶠ T : ℝ in atTop,
      IntegrableOn (fun r => dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₂ s₂ r))⁻¹) *
        dysonDampedPrincipalCutoffTransform x t a b D.graph (Z₁ (qMap T))
          (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r))) (Ioi ε) volume ∧
      (∫ r in Ioi ε, ‖dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₂ s₂ r))⁻¹) *
        dysonDampedPrincipalCutoffTransform x t a b D.graph (Z₁ (qMap T))
          (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r))‖) ≤ 1 / 2 := by
    have hLim := (hRem f).2.comp hQSub
    filter_upwards [hQSub.eventually (hRem f).1,
      (Metric.tendsto_nhds.mp hLim) (1 / 2) (by norm_num)] with T hI hM
    refine ⟨hI, ?_⟩
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hM
    exact hM.le
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog5 : 1 ≤ (Real.log P) ^ 5 := one_le_pow₀ hLog
  filter_upwards [hQTop.eventually_ge_atTop 1, hRemSmall false, hRemSmall true] with T hQ1 hRF hRT
  intro hTa hTb H₁ H₂
  have hEqQ : (qMap T).val = κ₁ * T ^ 2 / 2 := max_eq_right hQ1
  have hOrdA : κ₁ * ra ^ 2 / 2 ≤ κ₁ * T ^ 2 / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hra.le (hra.trans_le hTa).le).mpr hTa) hκ₁.le) (by norm_num)
  have hOrdB : κ₂ * rb ^ 2 / 2 ≤ κ₂ * T ^ 2 / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hrb.le (hrb.trans_le hTb).le).mpr hTb) hκ₂.le) (by norm_num)
  have hU_eq : H₁.path (κ₁ * T ^ 2 / 2) = Z₁ (qMap T) := by
    change positiveCurveExtension Z₁ s₁ (κ₁ * T ^ 2 / 2) = Z₁ (qMap T)
    rw [← hEqQ]
    exact positiveCurveExtension_of_pos Z₁ s₁ (qMap T).prop
  have hL_eq : H₁.path (κ₁ * ra ^ 2 / 2) = z₀ := by
    simp only [H₁, dysonRadialAnnularPhaseArc_path, z₀, Z₁, κ₁, s₁, hScaleA]
  have hAvoidU : (D.graph.path (H₁.path (κ₁ * T ^ 2 / 2)).im).re ≠ (H₁.path (κ₁ * T ^ 2 / 2)).re := by
    simpa only [H₁, dysonRadialAnnularPhaseArc_path, Z₁, κ₁, s₁] using hAvoidZ₁ (κ₁ * T ^ 2 / 2) (hScaleA ▸ hOrdA)
  have hAvoidL : (D.graph.path (H₁.path (κ₁ * ra ^ 2 / 2)).im).re ≠ (H₁.path (κ₁ * ra ^ 2 / 2)).re := by
    rw [hL_eq]; exact hAvoidZ₁ ε le_rfl
  have hSub : Ioc (κ₂ * rb ^ 2 / 2) (κ₂ * T ^ 2 / 2) ⊆ Ioi ε := by
    rw [hScaleB]; exact fun _ hr => hr.1
  have hBranch (f : Bool) :
      ‖(if f then H₂.conjugate else H₂).integral (nativePrincipalExponentialGraphArm x t a b D.graph H₁)‖ ≤
        (8 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 + 1 / 2 := by
    let F_rem := fun r => dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₂ s₂ r))⁻¹) *
      dysonDampedPrincipalCutoffTransform x t a b D.graph (Z₁ (qMap T))
        (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r))
    let F_cut := fun r => dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₂ s₂ r))⁻¹) *
      dysonDampedPrincipalCutoffTransform x t a b D.graph z₀
        (dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r))
    have hR : IntegrableOn F_rem (Ioi ε) volume ∧ (∫ r in Ioi ε, ‖F_rem r‖) ≤ 1 / 2 := by
      cases f
      · exact hRF
      · exact hRT
    have hC := hCut f
    have hEqInt : (if f then H₂.conjugate else H₂).integral (nativePrincipalExponentialGraphArm x t a b D.graph H₁) =
        ∫ r in Ioc (κ₂ * rb ^ 2 / 2) (κ₂ * T ^ 2 / 2), (F_rem r - F_cut r) := by
      unfold DysonContourArc.integral
      rw [intervalIntegral.integral_of_le hOrdB]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrε : ε < r := hSub hr
      have hVeq : (if f then H₂.conjugate else H₂).path r = dysonConjugateIf f (positiveCurveExtension Z₂ s₂ r) := by
        cases f <;> rfl
      have hVelEq : (if f then H₂.conjugate else H₂).velocity r =
          dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₂ s₂ r))⁻¹) := by
        cases f <;> simp only [H₂, DysonContourArc.conjugate, dysonRadialAnnularPhaseArc_velocity,
          dysonConjugateIf, Bool.false_eq_true, if_false, if_true, b, Z₂, κ₂, s₂]
      have hvU : 0 < (positiveCurveExtension Z₂ s₂ r).im := by
        rw [positiveCurveExtension_of_pos Z₂ s₂ (hε.trans hrε)]; exact hZ₂.1 ⟨r, hε.trans hrε⟩
      dsimp only
      rw [hVeq, hVelEq, nativePrincipalExponentialGraphArm_eq_remote_sub_cutoff D hStrict H₁ _
        (fun i => dysonConjugateIf_ne_real_of_upper hvU f (x i)) (hAvoidZ₂ f r hrε) hAvoidL hAvoidU,
        hU_eq, hL_eq]
      dsimp only [F_rem, F_cut]
      ring
    rw [hEqInt]
    have hAllI : IntegrableOn (fun r => F_rem r - F_cut r) (Ioc (κ₂ * rb ^ 2 / 2) (κ₂ * T ^ 2 / 2)) volume :=
      IntegrableOn.mono_set (hR.1.sub hC.1) hSub
    have hTri : ‖∫ r in Ioc (κ₂ * rb ^ 2 / 2) (κ₂ * T ^ 2 / 2), (F_rem r - F_cut r)‖ ≤
        ∫ r in Ioc (κ₂ * rb ^ 2 / 2) (κ₂ * T ^ 2 / 2), (‖F_rem r‖ + ‖F_cut r‖) := by
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_ae hAllI.norm (IntegrableOn.mono_set (hR.1.norm.add hC.1.norm) hSub)
      exact ae_of_all _ fun r => norm_sub_le _ _
    have hMono : (∫ r in Ioc (κ₂ * rb ^ 2 / 2) (κ₂ * T ^ 2 / 2), (‖F_rem r‖ + ‖F_cut r‖)) ≤
        ∫ r in Ioi ε, (‖F_rem r‖ + ‖F_cut r‖) :=
      setIntegral_mono_set (hR.1.norm.add hC.1.norm) (ae_of_all _ fun r => by positivity) (ae_of_all _ fun _ hmem => hSub hmem)
    rw [integral_add (f := fun r => ‖F_rem r‖) (g := fun r => ‖F_cut r‖) hR.1.norm hC.1.norm] at hMono
    have hCB := hC.2
    linarith only [hTri, hMono, hR.2, hCB]
  have hB0 := hBranch false
  have hB1 := hBranch true
  simp only [Bool.false_eq_true, if_false, if_true] at hB0 hB1
  exact (norm_sub_le _ _).trans (by nlinarith only [hB0, hB1, hLog5])

theorem DysonDescentGraphPhaseData.eventually_native_original_colored_principal_pair_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u v u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2))
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂ - dysonGraphEdge t x u v| ≤ 1 / (24 * P ^ 4))
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hZero₁ : S₁ 0 = stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0 = stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r, 0 < (S₁ r).im) (hUpper₂ : ∀ r, 0 < (S₂ r).im)
    (hPhase₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hPhase₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hS₁Left : Tendsto (fun r => (S₁ r).re) atTop atBot) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,
      ∀ (hTa : ra ≤ T) (hTb : rb ≤ T),
      let H₁ := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁
        (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP])).1 hTa
      let H₂ := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂
        (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP])).1 hTb
      ‖nativeOriginalColoredPrincipalPair x t a b D.graph H₂ H₁‖ ≤
        (26 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
  intro ra rb a b
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨hBand₂, hBand₁, -⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP1 hN hInv hOrder hWindow₂ hWindow₁
  have hRat := D.eventually_native_principal_rational_arm_bound (hv₂ := hv₂) (hMass₂ := hMass₂)
    k k hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le S₁ S₂ hDiff₁ hDiff₂ hZero₁ hZero₂
    hUpper₁ hUpper₂ hPhase₁ hPhase₂
  have hExp := D.eventually_native_principal_exponential_arm_bound (hv₂ := hv₂) (hMass₂ := hMass₂)
    hv hMass k hHalf hP hN hT hInv hA hAP hX ha hb hOrder hWindow₁ hWindow₂ hShift
    S₁ S₂ hDiff₁ hDiff₂ hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hS₁Left
  filter_upwards [hRat, hExp] with T hR hE
  intro hTa hTb H₁ H₂
  unfold nativeOriginalColoredPrincipalPair
  exact (norm_add_le _ _).trans (by linarith only [hR hTa hTb, hE hTa hTb])

end
end AggarwalHuang
