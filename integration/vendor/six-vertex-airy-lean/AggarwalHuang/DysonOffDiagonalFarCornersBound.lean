import AggarwalHuang.DysonFiniteDampedPrincipalBound
import AggarwalHuang.DysonFiniteRightCrossReflection
import AggarwalHuang.DysonGraphSideLogDefectZero
import AggarwalHuang.DysonCombinedCrossMeasurable
import AggarwalHuang.DysonOneSidedFarCrossAlgebra
import AggarwalHuang.DysonSourceRealCappedFarArcs
import AggarwalHuang.DysonCovarianceScalarNormalization
import AggarwalHuang.DysonNegConjugatePhaseCurve
import AggarwalHuang.DysonDescentGraphSourceReflection
import AggarwalHuang.DysonVarianceTwoPoleDeformation

/-! # Uniform bounds for the two off-diagonal far-×-far radial corners `(0,2)` and `(2,0)` -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000

theorem dyson_saddle_half_phase_neg_source {m : ℕ} (x : Fin (m + 1) → ℝ)
    {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (hSource : ∀ i, |x i| ≤ A) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi * ((k : ℝ) + 1 / 2)) :
    (finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i)
      (stieltjesSpectralPoint (-u) v)).im =
      Real.pi * ((((m + 1) - (k + 1) : ℕ) : ℝ) + 1 / 2) := by
  have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
  have hPoint : stieltjesSpectralPoint (-u) v = -conj (stieltjesSpectralPoint u v) := by
    simp only [stieltjesSpectralPoint, Complex.ofReal_neg, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hRange := im_finiteDysonPhase_at_saddle_mem_count_interval x ht hv hSource hMass
  have hkLeR : (k : ℝ) + 1 / 2 ≤ (m + 1 : ℕ) := by
    have h2 : Real.pi * ((k : ℝ) + 1 / 2) ≤ ((m + 1 : ℕ) : ℝ) * Real.pi := by
      rw [← hHalf]; exact hRange.2
    nlinarith only [h2, Real.pi_pos]
  have hkLe : k + 1 ≤ m + 1 := by
    by_contra hGt
    have h1 : m + 1 ≤ k := by omega
    have h1R : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    linarith only [hkLeR, h1R]
  rw [dysonGraphEdge_neg_source, hPoint, finiteDysonPhase_neg_conj_source x t _ hs]
  simp only [Complex.add_im, Complex.conj_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero, mul_one, hHalf]
  rw [Nat.cast_sub hkLe]
  push_cast
  ring

theorem dysonRationalGraphCrossKernel_neg_conj_source {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a : ℝ) (z v : ℂ) :
    dysonRationalGraphCrossKernel (fun i => -x i) t (-a) G.negConj (-conj z) (-conj v) =
      conj (dysonRationalGraphCrossKernel x t a G z v) := by
  unfold dysonRationalGraphCrossKernel
  rw [gaussianInverseHeatIntegrand_neg_conj_source, gaussianTwoPoleGraphIntegral_neg_conj_source]
  let s : ℂ := (-1 : ℂ) ^ n
  have hs : s ≠ 0 := pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)
  have hSub : -conj z - -conj v = -conj (z - v) := by simp only [map_sub]; ring
  rw [hSub]
  simp only [map_mul, map_inv₀, mul_inv_rev, div_eq_mul_inv, inv_neg]
  change (conj (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v))⁻¹ * s⁻¹ *
      (-s * conj (gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v)) *
      -(conj (z - v))⁻¹ = _
  calc
    _ = (s⁻¹ * s) * ((conj (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v))⁻¹ *
        conj (gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v) *
        (conj (z - v))⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs, one_mul]

theorem dysonExponentialGraphCrossKernel_neg_conj_source {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) (z v : ℂ) :
    dysonExponentialGraphCrossKernel (fun i => -x i) t (-a) (-b) G.negConj (-conj z) (-conj v) =
      conj (dysonExponentialGraphCrossKernel x t a b G z v) := by
  unfold dysonExponentialGraphCrossKernel
  dsimp only
  rw [gaussianInverseHeatIntegrand_neg_conj_source, gaussianTwoPoleGraphIntegral_neg_conj_source]
  let s : ℂ := (-1 : ℂ) ^ n
  have hs : s ≠ 0 := pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)
  have hSub : -conj z - -conj v = -conj (z - v) := by simp only [map_sub]; ring
  have hExp1 : -(((-a - -b) / t * (-a + -b) / 2 : ℝ) : ℂ) = -(((a - b) / t * (a + b) / 2 : ℝ) : ℂ) := by
    congr 1; exact congrArg Complex.ofReal (by ring)
  have hExp2 : Complex.exp ((((-a - -b) / t : ℝ) : ℂ) * -conj z) =
      conj (Complex.exp ((((a - b) / t : ℝ) : ℂ) * z)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal]
    rw [show ((-a - -b) / t : ℝ) = -((a - b) / t) by ring, Complex.ofReal_neg]
    ring
  rw [hSub, hExp1, hExp2]
  simp only [map_mul, map_inv₀, mul_inv_rev, div_eq_mul_inv, inv_neg,
    ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
  change Complex.exp (-(((a - b) / t * (a + b) / 2 : ℝ) : ℂ)) *
      ((conj (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v))⁻¹ * s⁻¹) *
      Complex.exp ((((a - b) / t : ℝ) : ℂ) * conj z) *
      (-s * conj (gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v)) *
      -(conj (z - v))⁻¹ = _
  calc
    _ = (s⁻¹ * s) * (Complex.exp (-(((a - b) / t * (a + b) / 2 : ℝ) : ℂ)) *
        (conj (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v))⁻¹ *
        Complex.exp ((((a - b) / t : ℝ) : ℂ) * conj z) *
        conj (gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v) *
        (conj (z - v))⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs, one_mul]; simp only [div_eq_mul_inv]

/-- 1D change of variables transferring an annular radial contour integral to its phase arc. -/
theorem dyson_annular_radial_integral_eq_phase_arc {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u v l R : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S))
    (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hl : 0 < l) (hlR : l ≤ R) (f : Bool) (G : ℂ → ℂ) :
    let U := c1DysonContourArc S hDiff hVel l R
    let H := dysonRadialAnnularPhaseArc x ht hv hMass S hDiff hUpper hPhase hl hlR
    (if f then U.conjugate else U).integral G = (if f then H.conjugate else H).integral G := by
  intro U H
  let κ := ‖dysonSaddleHessian x u v‖
  let Z := dysonRadialPhaseBranch S hDiff.continuous κ
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hOrd : κ * l ^ 2 / 2 ≤ κ * R ^ 2 / 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl.le (hl.trans_le hlR).le).mpr hlR) hκ.le) (by norm_num)
  have hU_eq : (if f then U.conjugate else U).integral G =
      ∫ r in Ioo l R, dysonConjugateIf f (deriv S r) * G (dysonConjugateIf f (S r)) := by
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le hlR, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r _
    cases f <;> rfl
  have hH_eq : (if f then H.conjugate else H).integral G =
      ∫ q in Ioo (κ * l ^ 2 / 2) (κ * R ^ 2 / 2),
        dysonConjugateIf f ((deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
          (positiveCurveExtension Z (stieltjesSpectralPoint u v) q))⁻¹) *
        G (dysonConjugateIf f (positiveCurveExtension Z (stieltjesSpectralPoint u v) q)) := by
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le hOrd, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro q _
    cases f <;> simp only [H, dysonRadialAnnularPhaseArc_path, dysonRadialAnnularPhaseArc_velocity,
      DysonContourArc.conjugate, dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Z, κ]
  rw [hU_eq, hH_eq, ← image_dysonRadialPhaseParameter_positive_interval hκ hl hlR]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun r _ => (hasDerivAt_dysonRadialPhaseParameter κ r).hasDerivWithinAt)
    ((injOn_dysonRadialPhaseParameter_signed (R := R) hκ true).mono
      (fun r (hr : r ∈ Ioo l R) => show r ∈ Ioo 0 R from ⟨hl.trans hr.1, hr.2⟩))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hr0 : 0 < r := hl.trans hr.1
  have hq0 : 0 < dysonRadialPhaseParameter κ r := dysonRadialPhaseParameter_pos hκ hr0.ne'
  have hAt : positiveCurveExtension Z (stieltjesSpectralPoint u v) (dysonRadialPhaseParameter κ r) = S r := by
    rw [positiveCurveExtension_of_pos Z _ hq0]
    exact dysonRadialPhaseBranch_at_quadratic S hDiff.continuous hκ hr0
  have hD := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv hMass S hDiff hUpper hPhase hr0
  dsimp only
  rw [hAt, hD, dysonConjugateIf_real_mul, abs_of_pos (mul_pos hκ hr0), Complex.real_smul]
  ring

/-- Uniform distance from a compact contour on one strict side of a vertical graph to that graph. -/
theorem exists_pos_dist_verticalGraph_of_strict_side
    (G : VerticalGraph) {l u B M : ℝ} (hlu : l ≤ u) (U : DysonContourArc l u)
    (_hB : ∀ y, |(G.path y).re| ≤ B) (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hSide : ∀ q ∈ Icc l u, (U.path q).re < (G.path (U.path q).im).re ∨
      (G.path (U.path q).im).re < (U.path q).re) :
    ∃ d : ℝ, 0 < d ∧ ∀ q ∈ Icc l u, ∀ y : ℝ, d ≤ ‖G.path y - U.path q‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hLipLe {a b : ℝ} (hab : a ≤ b) : ‖G.path b - G.path a‖ ≤ M * (b - a) := by
    have hEq := (G.arc a b).integral_eq_sub_of_primitive hab (f := fun _ => (1 : ℂ)) (F := id)
      (fun z _ => hasDerivAt_id z) continuousOn_const
    simp only [DysonContourArc.integral, VerticalGraph.arc, mul_one, id_eq] at hEq
    rw [← hEq]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M) (fun y _ => hM y)
  have hLip (y₁ y₂ : ℝ) : |(G.path y₁).re - (G.path y₂).re| ≤ M * |y₁ - y₂| := by
    have hRe : |(G.path y₁).re - (G.path y₂).re| ≤ ‖G.path y₁ - G.path y₂‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (G.path y₁ - G.path y₂)
    rcases le_total y₁ y₂ with h | h
    · rw [abs_sub_comm y₁ y₂, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hRe.trans (by rw [norm_sub_rev]; exact hLipLe h)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hRe.trans (hLipLe h)
  have hContGap : ContinuousOn (fun q => |(G.path (U.path q).im).re - (U.path q).re|) (Icc l u) :=
    (((Complex.continuous_re.comp G.continuous_path).comp Complex.continuous_im).comp_continuousOn
      U.continuousOn_path |>.sub (Complex.continuous_re.comp_continuousOn U.continuousOn_path)).abs
  obtain ⟨q₀, hq₀, hMin⟩ := isCompact_Icc.exists_isMinOn ⟨l, ⟨le_rfl, hlu⟩⟩ hContGap
  let δ := |(G.path (U.path q₀).im).re - (U.path q₀).re|
  have hδ : 0 < δ := by
    rcases hSide q₀ hq₀ with h | h
    · exact abs_pos.mpr (sub_pos.mpr h).ne'
    · exact abs_pos.mpr (sub_neg.mpr h).ne
  refine ⟨δ / (M + 2), by positivity, fun q hq y => ?_⟩
  have hGap : δ ≤ |(G.path (U.path q).im).re - (U.path q).re| := hMin hq
  have hTri : |(G.path (U.path q).im).re - (U.path q).re| ≤
      |(G.path (U.path q).im).re - (G.path y).re| + |(G.path y).re - (U.path q).re| := by
    have := abs_add_le ((G.path (U.path q).im).re - (G.path y).re) ((G.path y).re - (U.path q).re)
    rwa [sub_add_sub_cancel] at this
  have hRe : |(G.path y).re - (U.path q).re| ≤ ‖G.path y - U.path q‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (G.path y - U.path q)
  have hIm : |(U.path q).im - y| ≤ ‖G.path y - U.path q‖ := by
    have h := Complex.abs_im_le_norm (G.path y - U.path q)
    rw [Complex.sub_im, G.im_path, abs_sub_comm] at h
    exact h
  have hL := (hLip (U.path q).im y).trans (mul_le_mul_of_nonneg_left hIm hM0)
  have hSum : δ ≤ (M + 1) * ‖G.path y - U.path q‖ := by linarith only [hGap, hTri, hRe, hL]
  rw [div_le_iff₀ (by positivity : 0 < M + 2)]
  nlinarith only [hSum, norm_nonneg (G.path y - U.path q)]

/-- Integrability of `dysonRationalGraphCrossKernel` and `dysonExponentialGraphCrossKernel`
on compact C¹ contours strictly separated from the graph and from each other. -/
theorem integrable_dysonGraphCrossKernels_of_opposite_sides {n : ℕ}
    (x : Fin n → ℝ) {t a b l₁ u₁ l₂ u₂ B M : ℝ} (ht : 0 < t)
    (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂)
    (G : VerticalGraph) (hB : ∀ y, |(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y))
    (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hVelU : ContinuousOn U.velocity (Icc l₁ u₁)) (hVelV : ContinuousOn V.velocity (Icc l₂ u₂))
    (hUpperU : ∀ q ∈ Icc l₁ u₁, 0 < (U.path q).im) (hUpperV : ∀ r ∈ Icc l₂ u₂, 0 < (V.path r).im)
    (hLeftU : ∀ q ∈ Icc l₁ u₁, (U.path q).re < (G.path (U.path q).im).re)
    (hRightV : ∀ r ∈ Icc l₂ u₂, (G.path (V.path r).im).re < (V.path r).re) :
    (∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V)
      (dysonRationalGraphCrossKernel x t a G))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) ∧
    (∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V)
      (dysonExponentialGraphCrossKernel x t a b G))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) := by
  obtain ⟨dU, hdU, hGU⟩ := exists_pos_dist_verticalGraph_of_strict_side G h₁ U hB hM
    (fun q hq => Or.inl (hLeftU q hq))
  obtain ⟨dV, hdV, hGV⟩ := exists_pos_dist_verticalGraph_of_strict_side G h₂ V hB hM
    (fun r hr => Or.inr (hRightV r hr))
  have hFst : MapsTo Prod.fst (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (Icc l₁ u₁) := fun _ hp => hp.1
  have hSnd : MapsTo Prod.snd (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (Icc l₂ u₂) := fun _ hp => hp.2
  have hDiffCont : ContinuousOn (fun p : ℝ × ℝ => ‖U.path p.1 - V.path p.2‖) (Icc l₁ u₁ ×ˢ Icc l₂ u₂) :=
    ((U.continuousOn_path.comp continuousOn_fst hFst).sub
      (V.continuousOn_path.comp continuousOn_snd hSnd)).norm
  obtain ⟨p₀, hp₀, hMinUV⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(l₁, l₂), ⟨⟨le_rfl, h₁⟩, ⟨le_rfl, h₂⟩⟩⟩ hDiffCont
  let dUV := ‖U.path p₀.1 - V.path p₀.2‖
  have hdUV : 0 < dUV := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun he => ?_)
    have hL := hLeftU p₀.1 hp₀.1
    have hR := hRightV p₀.2 hp₀.2
    rw [he] at hL
    linarith only [hL, hR]
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn hVelU
  obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn hVelV
  have hMU0 : 0 ≤ MU := (norm_nonneg _).trans (hMU l₁ ⟨le_rfl, h₁⟩)
  have hMV0 : 0 ≤ MV := (norm_nonneg _).trans (hMV l₂ ⟨le_rfl, h₂⟩)
  have hNodeV (r : ℝ) (hr : r ∈ Icc l₂ u₂) (i : Fin n) : V.path r ≠ (x i : ℂ) := fun he =>
    (hUpperV r hr).ne' (by rw [he, Complex.ofReal_im])
  have hInvCont (E : ℝ) : ContinuousOn
      (fun r => (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (V.path r))⁻¹) (Icc l₂ u₂) :=
    ((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.comp_continuousOn V.continuousOn_path).inv₀
      fun r hr => gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E (V.path r) (hNodeV r hr)
  obtain ⟨MFa, hMFa⟩ := isCompact_Icc.exists_bound_of_continuousOn (hInvCont a)
  obtain ⟨MFb, hMFb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hInvCont b)
  have hMFa0 : 0 ≤ MFa := (norm_nonneg _).trans (hMFa l₂ ⟨le_rfl, h₂⟩)
  have hMFb0 : 0 ≤ MFb := (norm_nonneg _).trans (hMFb l₂ ⟨le_rfl, h₂⟩)
  let δ := (a - b) / t
  have hExpCont : ContinuousOn (fun q => Complex.exp ((δ : ℂ) * U.path q)) (Icc l₁ u₁) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul U.continuousOn_path)
  obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn hExpCont
  have hME0 : 0 ≤ ME := (norm_nonneg _).trans (hME l₁ ⟨le_rfl, h₁⟩)
  have hGraphBase : Integrable (fun y => G.velocity y *
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y)) volume := by
    have h := G.integrable_gaussian_div_pole hB hVel hM (dysonStartingPolynomial x) ht a
      ((B + 1 : ℝ) : ℂ) (by
        have h1 := (abs_le.mp (hB (((B + 1 : ℝ) : ℂ)).im)).2
        simp only [Complex.ofReal_re]
        linarith only [h1]) 0
    simpa only [pow_zero, div_one] using h
  let CG := ∫ y, ‖G.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y)‖
  have hCG0 : 0 ≤ CG := integral_nonneg fun _ => norm_nonneg _
  have hGDistConj (e : Bool) {z : ℂ} {d : ℝ} (h : ∀ y, d ≤ ‖G.path y - z‖) (y : ℝ) :
      d ≤ ‖G.path y - dysonConjugateIf e z‖ := by
    cases e
    · exact h y
    · have h1 := h (-y)
      have hEq : G.path y - conj z = conj (G.path (-y) - z) := by
        rw [map_sub, ← hReflect (-y), neg_neg]
      simpa only [dysonConjugateIf, if_true, hEq, Complex.norm_conj] using h1
  have hDistConj (e f : Bool) (q : ℝ) (hq : q ∈ Icc l₁ u₁) (r : ℝ) (hr : r ∈ Icc l₂ u₂) :
      dUV ≤ ‖dysonConjugateIf e (U.path q) - dysonConjugateIf f (V.path r)‖ := by
    have h0 : dUV ≤ ‖U.path q - V.path r‖ :=
      hMinUV (a := (q, r)) (show (q, r) ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂ from ⟨hq, hr⟩)
    exact h0.trans (norm_sub_le_norm_conjugateIf_sub (hUpperU q hq).le (hUpperV r hr).le e f)
  have hTwoPoleBound (e f : Bool) (q : ℝ) (hq : q ∈ Icc l₁ u₁) (r : ℝ) (hr : r ∈ Icc l₂ u₂) :
      ‖gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a
        (dysonConjugateIf e (U.path q)) (dysonConjugateIf f (V.path r))‖ ≤ CG / (dU * dV) := by
    unfold gaussianTwoPoleGraphIntegral
    apply (norm_integral_le_integral_norm _).trans
    have hDom (y : ℝ) :
        ‖G.velocity y * (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y) /
          ((G.path y - dysonConjugateIf e (U.path q)) * (G.path y - dysonConjugateIf f (V.path r))))‖ ≤
        ‖G.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y)‖ / (dU * dV) := by
      rw [← mul_div_assoc, norm_div, norm_mul (G.path y - _) (G.path y - _)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hdU hdV)
        (mul_le_mul (hGDistConj e (hGU q hq) y) (hGDistConj f (hGV r hr) y) hdV.le (norm_nonneg _))
    have hAvU : (G.path (dysonConjugateIf e (U.path q)).im).re ≠ (dysonConjugateIf e (U.path q)).re := by
      cases e
      · exact (hLeftU q hq).ne'
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, hReflect, Complex.conj_re] using (hLeftU q hq).ne'
    have hAvV : (G.path (dysonConjugateIf f (V.path r)).im).re ≠ (dysonConjugateIf f (V.path r)).re := by
      cases f
      · exact (hRightV r hr).ne
      · simpa only [dysonConjugateIf, if_true, Complex.conj_im, hReflect, Complex.conj_re] using (hRightV r hr).ne
    have hNeUV : dysonConjugateIf e (U.path q) ≠ dysonConjugateIf f (V.path r) :=
      sub_ne_zero.mp (norm_pos_iff.mp (hdUV.trans_le (hDistConj e f q hq r hr)))
    have hInt := (G.integrable_gaussian_twoPole hB hVel hM (dysonStartingPolynomial x) ht a _ _ hAvU hAvV hNeUV).norm
    exact (integral_mono hInt (hGraphBase.norm.div_const _) hDom).trans_eq (integral_div _ _)
  have hNormInvConj (E : ℝ) (f : Bool) (z : ℂ) :
      ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f z))⁻¹‖ =
        ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹‖ := by
    cases f
    · rfl
    · simp only [dysonConjugateIf, if_true, gaussianInverseHeatIntegrand_dyson_conj, norm_inv, Complex.norm_conj]
  have hNormExpConj (e : Bool) (z : ℂ) :
      ‖Complex.exp ((δ : ℂ) * dysonConjugateIf e z)‖ = ‖Complex.exp ((δ : ℂ) * z)‖ := by
    cases e
    · rfl
    · simp only [dysonConjugateIf, if_true, Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
  have hMeasPair (e f : Bool) :
      AEMeasurable (fun p : ℝ × ℝ =>
        ((if e then U.conjugate else U).path p.1, (if f then V.conjugate else V).path p.2))
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) := by
    rw [Measure.prod_restrict]
    have hC₁ : ContinuousOn (fun p : ℝ × ℝ => (if e then U.conjugate else U).path p.1)
        (Icc l₁ u₁ ×ˢ Icc l₂ u₂) :=
      ((if e then U.conjugate else U).continuousOn_path).comp continuousOn_fst fun _ hp => hp.1
    have hC₂ : ContinuousOn (fun p : ℝ × ℝ => (if f then V.conjugate else V).path p.2)
        (Icc l₁ u₁ ×ˢ Icc l₂ u₂) :=
      ((if f then V.conjugate else V).continuousOn_path).comp continuousOn_snd fun _ hp => hp.2
    exact (hC₁.prodMk hC₂).aemeasurable (measurableSet_Icc.prod measurableSet_Icc) |>.mono_measure
      (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl)
  have hMeasVel (e f : Bool) :
      AEMeasurable (fun p : ℝ × ℝ =>
        (if e then U.conjugate else U).velocity p.1 * (if f then V.conjugate else V).velocity p.2)
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) := by
    rw [Measure.prod_restrict]
    have hC₁ : ContinuousOn (fun p : ℝ × ℝ => (if e then U.conjugate else U).velocity p.1)
        (Icc l₁ u₁ ×ˢ Icc l₂ u₂) := by
      have hV : ContinuousOn (if e then U.conjugate else U).velocity (Icc l₁ u₁) := by
        cases e
        · exact hVelU
        · exact Complex.continuous_conj.comp_continuousOn hVelU
      exact hV.comp continuousOn_fst fun _ hp => hp.1
    have hC₂ : ContinuousOn (fun p : ℝ × ℝ => (if f then V.conjugate else V).velocity p.2)
        (Icc l₁ u₁ ×ˢ Icc l₂ u₂) := by
      have hV : ContinuousOn (if f then V.conjugate else V).velocity (Icc l₂ u₂) := by
        cases f
        · exact hVelV
        · exact Complex.continuous_conj.comp_continuousOn hVelV
      exact hV.comp continuousOn_snd fun _ hp => hp.2
    exact (hC₁.mul hC₂).aemeasurable (measurableSet_Icc.prod measurableSet_Icc) |>.mono_measure
      (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl)
  have hFin : IsFiniteMeasure ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc l₁ u₁)) := ⟨by simp [Real.volume_Ioc]⟩
    haveI : IsFiniteMeasure (volume.restrict (Ioc l₂ u₂)) := ⟨by simp [Real.volume_Ioc]⟩
    infer_instance
  have hMeasRat : Measurable (fun z : ℂ × ℂ => dysonRationalGraphCrossKernel x t a G z.1 z.2) := by
    unfold dysonRationalGraphCrossKernel
    have h1 : Measurable (fun z : ℂ × ℂ =>
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z.2)⁻¹) :=
      ((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable.comp measurable_snd).inv
    have h2 := measurable_gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a
    exact (h1.mul h2).div (measurable_fst.sub measurable_snd)
  have hMeasExp : Measurable (fun z : ℂ × ℂ => dysonExponentialGraphCrossKernel x t a b G z.1 z.2) := by
    unfold dysonExponentialGraphCrossKernel
    have h1 : Measurable (fun z : ℂ × ℂ =>
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z.2)⁻¹) :=
      ((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable.comp measurable_snd).inv
    have h2 : Measurable (fun z : ℂ × ℂ => Complex.exp ((((a - b) / t : ℝ) : ℂ) * z.1)) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)
    have h3 := measurable_gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a
    exact (((measurable_const.mul h1).mul h2).mul h3).div (measurable_fst.sub measurable_snd)
  constructor
  · intro e f
    let CR : ℝ := MU * MV * (MFa * (CG / (dU * dV)) / dUV)
    refine (integrable_const CR).mono' ((hMeasVel e f).mul (hMeasRat.comp_aemeasurable (hMeasPair e f))).aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hq : p.1 ∈ Icc l₁ u₁ := ⟨hp.1.1.le, hp.1.2⟩
    have hr : p.2 ∈ Icc l₂ u₂ := ⟨hp.2.1.le, hp.2.2⟩
    have hP1 : (if e then U.conjugate else U).path p.1 = dysonConjugateIf e (U.path p.1) := by cases e <;> rfl
    have hP2 : (if f then V.conjugate else V).path p.2 = dysonConjugateIf f (V.path p.2) := by cases f <;> rfl
    have hV1 : ‖(if e then U.conjugate else U).velocity p.1‖ ≤ MU := by
      cases e
      · exact hMU p.1 hq
      · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hMU p.1 hq
    have hV2 : ‖(if f then V.conjugate else V).velocity p.2‖ ≤ MV := by
      cases f
      · exact hMV p.2 hr
      · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hMV p.2 hr
    dsimp only [dysonNativeProductKernel, dysonRationalGraphCrossKernel]
    rw [hP1, hP2, norm_mul, norm_mul, norm_div, norm_mul, hNormInvConj]
    have hInvB : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (V.path p.2))⁻¹‖ ≤ MFa :=
      hMFa p.2 hr
    have hTP := hTwoPoleBound e f p.1 hq p.2 hr
    have hD := hDistConj e f p.1 hq p.2 hr
    have hKer : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (V.path p.2))⁻¹‖ *
        ‖gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a
          (dysonConjugateIf e (U.path p.1)) (dysonConjugateIf f (V.path p.2))‖ /
        ‖dysonConjugateIf e (U.path p.1) - dysonConjugateIf f (V.path p.2)‖ ≤
        MFa * (CG / (dU * dV)) / dUV := by
      refine div_le_div₀ (mul_nonneg hMFa0 (div_nonneg hCG0 (mul_pos hdU hdV).le))
        (mul_le_mul hInvB hTP (norm_nonneg _) hMFa0) hdUV hD
    exact mul_le_mul (mul_le_mul hV1 hV2 (norm_nonneg _) hMU0) hKer (by positivity) (mul_nonneg hMU0 hMV0)
  · intro e f
    let cE := ‖Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ))‖
    let CE : ℝ := MU * MV * (cE * MFb * ME * (CG / (dU * dV)) / dUV)
    refine (integrable_const CE).mono' ((hMeasVel e f).mul (hMeasExp.comp_aemeasurable (hMeasPair e f))).aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hq : p.1 ∈ Icc l₁ u₁ := ⟨hp.1.1.le, hp.1.2⟩
    have hr : p.2 ∈ Icc l₂ u₂ := ⟨hp.2.1.le, hp.2.2⟩
    have hP1 : (if e then U.conjugate else U).path p.1 = dysonConjugateIf e (U.path p.1) := by cases e <;> rfl
    have hP2 : (if f then V.conjugate else V).path p.2 = dysonConjugateIf f (V.path p.2) := by cases f <;> rfl
    have hV1 : ‖(if e then U.conjugate else U).velocity p.1‖ ≤ MU := by
      cases e
      · exact hMU p.1 hq
      · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hMU p.1 hq
    have hV2 : ‖(if f then V.conjugate else V).velocity p.2‖ ≤ MV := by
      cases f
      · exact hMV p.2 hr
      · simpa only [if_true, DysonContourArc.conjugate, Complex.norm_conj] using hMV p.2 hr
    dsimp only [dysonNativeProductKernel, dysonExponentialGraphCrossKernel]
    rw [hP1, hP2, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, hNormInvConj, hNormExpConj]
    have hInvB : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (V.path p.2))⁻¹‖ ≤ MFb :=
      hMFb p.2 hr
    have hExpB : ‖Complex.exp ((δ : ℂ) * U.path p.1)‖ ≤ ME := hME p.1 hq
    have hTP := hTwoPoleBound e f p.1 hq p.2 hr
    have hD := hDistConj e f p.1 hq p.2 hr
    have hNum : cE * ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (V.path p.2))⁻¹‖ *
        ‖Complex.exp ((δ : ℂ) * U.path p.1)‖ *
        ‖gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a
          (dysonConjugateIf e (U.path p.1)) (dysonConjugateIf f (V.path p.2))‖ ≤
        cE * MFb * ME * (CG / (dU * dV)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hInvB (norm_nonneg _)) hExpB (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) hMFb0)) hTP (norm_nonneg _)
        (mul_nonneg (mul_nonneg (norm_nonneg _) hMFb0) hME0)
    have hKer : cE * ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (V.path p.2))⁻¹‖ *
        ‖Complex.exp ((δ : ℂ) * U.path p.1)‖ *
        ‖gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a
          (dysonConjugateIf e (U.path p.1)) (dysonConjugateIf f (V.path p.2))‖ /
        ‖dysonConjugateIf e (U.path p.1) - dysonConjugateIf f (V.path p.2)‖ ≤
        cE * MFb * ME * (CG / (dU * dV)) / dUV :=
      div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hMFb0) hME0)
        (div_nonneg hCG0 (mul_pos hdU hdV).le)) hNum hdUV hD
    exact mul_le_mul (mul_le_mul hV1 hV2 (norm_nonneg _) hMU0) hKer (by positivity) (mul_nonneg hMU0 hMV0)

/-- Exact identity for the rational cross kernel on a left arm `U` vs a right arm `V`:
the branch correction vanishes identically and only the principal rational arm survives. -/
theorem dyson_opposite_sides_rational_double_integral_eq_principal {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ r₁ r₂ T B M : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hT₁ : r₁ ≤ T) (hT₂ : r₂ ≤ T)
    (G : VerticalGraph) (hB : ∀ y, |(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y))
    (S₁ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hVel₁ : Continuous (deriv S₁))
    (hUpper₁ : ∀ r, 0 < (S₁ r).im)
    (hPhase₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (S₂ : ℝ → ℂ) (hDiff₂ : Differentiable ℝ S₂) (hVel₂ : Continuous (deriv S₂))
    (hUpper₂ : ∀ r, 0 < (S₂ r).im)
    (hPhase₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hLeft₂ : ∀ q ∈ Icc (-T) (-r₂), (S₂ q).re < (G.path (S₂ q).im).re)
    (hRight₁ : ∀ r ∈ Icc r₁ T, (G.path (S₁ r).im).re < (S₁ r).re) :
    let a := dysonGraphEdge t x u₁ v₁
    let U := c1DysonContourArc S₂ hDiff₂ hVel₂ (-T) (-r₂)
    let V := c1DysonContourArc S₁ hDiff₁ hVel₁ r₁ T
    let S₂Rev : ℝ → ℂ := fun r => S₂ (-r)
    let hDiff₂Rev : Differentiable ℝ S₂Rev := hDiff₂.comp differentiable_neg
    let hUpper₂Rev : ∀ r, 0 < (S₂Rev r).im := fun r => hUpper₂ (-r)
    let hPhase₂Rev : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂Rev r) =
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
          ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ) := fun r => by
      simpa only [S₂Rev, neg_sq] using hPhase₂ (-r)
    let H₁ := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁ hr₁ hT₁
    let H₂ := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂Rev hDiff₂Rev hUpper₂Rev hPhase₂Rev hr₂ hT₂
    nativeFourReflectedDoubleIntegral U V (dysonRationalGraphCrossKernel x t a G) =
      -(H₁.integral (nativePrincipalRationalGraphArm x t a G H₂) -
        H₁.conjugate.integral (nativePrincipalRationalGraphArm x t a G H₂)) := by
  intro a U V S₂Rev hDiff₂Rev hUpper₂Rev hPhase₂Rev H₁ H₂
  have hUOrd : -T ≤ -r₂ := neg_le_neg hT₂
  have hRInt := (integrable_dysonGraphCrossKernels_of_opposite_sides x (a := a) (b := a) ht hUOrd hT₁
    G hB hVel hM hReflect U V hVel₂.continuousOn hVel₁.continuousOn
    (fun q _ => hUpper₂ q) (fun r _ => hUpper₁ r) hLeft₂ hRight₁).1
  have hTr (e f : Bool) := (if e then U.conjugate else U).transpose_product_integrable_and_double_integral_eq
    (if f then V.conjugate else V) hUOrd hT₁ (dysonRationalGraphCrossKernel x t a G) (hRInt e f)
  have hFourEq : nativeFourReflectedDoubleIntegral U V (dysonRationalGraphCrossKernel x t a G) =
      V.integral (nativeReflectedInnerSlice U (dysonRationalGraphCrossKernel x t a G)) -
        V.conjugate.integral (nativeReflectedInnerSlice U (dysonRationalGraphCrossKernel x t a G)) := by
    have h00 := (hTr false false).2
    have h01 := (hTr false true).2
    have h10 := (hTr true false).2
    have h11 := (hTr true true).2
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    unfold nativeFourReflectedDoubleIntegral
    rw [h00, h01, h10, h11,
      U.integral_reflectedInnerSlice_eq_sub V hUOrd hT₁ _ (hRInt false false) (hRInt true false),
      U.integral_reflectedInnerSlice_eq_sub V.conjugate hUOrd hT₁ _ (hRInt false true) (hRInt true true)]
    ring
  -- On every point of `V` and `V.conjugate`, the inner slice equals `-nativePrincipalRationalGraphArm ... H₂`
  have hSliceEq (f : Bool) (r : ℝ) (hr : r ∈ Icc r₁ T) :
      nativeReflectedInnerSlice U (dysonRationalGraphCrossKernel x t a G)
        ((if f then V.conjugate else V).path r) =
      -nativePrincipalRationalGraphArm x t a G H₂ ((if f then V.conjugate else V).path r) := by
    let v := (if f then V.conjugate else V).path r
    have hRightV : (G.path v.im).re < v.re := by
      cases f
      · exact hRight₁ r hr
      · change (G.path (conj (S₁ r)).im).re < (conj (S₁ r)).re
        simpa only [Complex.conj_im, hReflect, Complex.conj_re] using hRight₁ r hr
    have hAvoidU : v ∉ U.path '' Icc (-T) (-r₂) := by
      rintro ⟨q, hq, he⟩
      have hL := hLeft₂ q hq
      change (U.path q).re < (G.path (U.path q).im).re at hL
      rw [he] at hL
      linarith only [hL, hRightV]
    have hAvoidUS : v ∉ U.conjugate.path '' Icc (-T) (-r₂) := by
      rintro ⟨q, hq, he⟩
      have hL : (U.conjugate.path q).re < (G.path (U.conjugate.path q).im).re := by
        change (conj (S₂ q)).re < (G.path (conj (S₂ q)).im).re
        simpa only [Complex.conj_im, hReflect, Complex.conj_re] using hLeft₂ q hq
      rw [he] at hL
      linarith only [hL, hRightV]
    have hStep := native_rational_graph_cross_slice_eq_principal_add_correction x ht a hUOrd G U
      hB hVel hM hReflect v hRightV.ne hLeft₂ hAvoidU hAvoidUS
    have hDefect0 : nativeReflectedSimplePoleLogDefect U v = 0 :=
      nativeReflectedSimplePoleLogDefect_eq_zero_of_strict_graph_side hUOrd U G hReflect hLeft₂ hRightV.le
    have hCorr0 : normalizedRationalGraphBranchCorrection x t a G U v = 0 := by
      rw [normalizedRationalGraphBranchCorrection_eq_count x ht a G hB hVel hM U hRightV.ne,
        hDefect0, mul_zero]
    rw [nativeReflectedInnerSlice, hStep, hCorr0, add_zero]
    -- Compare endpoints of `U` (from `-T` to `-r₂`) and `H₂` (from `κ₂*r₂^2/2` to `κ₂*T^2/2`)
    have hκ₂ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ :=
      (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
    have hH₂Start : H₂.path (‖dysonSaddleHessian x u₂ v₂‖ * r₂ ^ 2 / 2) = U.path (-r₂) := by
      rw [dysonRadialAnnularPhaseArc_path, positiveCurveExtension_of_pos _ _ (by positivity)]
      exact dysonRadialPhaseBranch_at_quadratic S₂Rev hDiff₂Rev.continuous hκ₂ hr₂
    have hTpos : 0 < T := hr₂.trans_le hT₂
    have hH₂End : H₂.path (‖dysonSaddleHessian x u₂ v₂‖ * T ^ 2 / 2) = U.path (-T) := by
      rw [dysonRadialAnnularPhaseArc_path, positiveCurveExtension_of_pos _ _ (by positivity)]
      exact dysonRadialPhaseBranch_at_quadratic S₂Rev hDiff₂Rev.continuous hκ₂ hTpos
    unfold nativePrincipalRationalGraphArm
    rw [hH₂Start, hH₂End]
    rw [show (∫ y, -G.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y) /
        (G.path y - v) ^ 2 * (rationalArmLogCut (G.path y) v (U.path (-r₂)) -
          rationalArmLogCut (G.path y) v (U.path (-T)))) =
        -(∫ y, -G.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y) /
          (G.path y - v) ^ 2 * (rationalArmLogCut (G.path y) v (U.path (-T)) -
            rationalArmLogCut (G.path y) v (U.path (-r₂)))) by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)]
    ring
  have hCong (f : Bool) :
      (if f then V.conjugate else V).integral
        (nativeReflectedInnerSlice U (dysonRationalGraphCrossKernel x t a G)) =
      -(if f then H₁.conjugate else H₁).integral (nativePrincipalRationalGraphArm x t a G H₂) := by
    have h1 : (if f then V.conjugate else V).integral
          (nativeReflectedInnerSlice U (dysonRationalGraphCrossKernel x t a G)) =
        (if f then V.conjugate else V).integral
          (fun v => -nativePrincipalRationalGraphArm x t a G H₂ v) := by
      unfold DysonContourArc.integral
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hT₁] at hr
      dsimp only
      rw [hSliceEq f r hr]
    rw [h1]
    have hNeg : (if f then V.conjugate else V).integral
          (fun v => -nativePrincipalRationalGraphArm x t a G H₂ v) =
        -(if f then V.conjugate else V).integral (nativePrincipalRationalGraphArm x t a G H₂) := by
      unfold DysonContourArc.integral
      simp_rw [mul_neg]
      exact intervalIntegral.integral_neg
    rw [hNeg, dyson_annular_radial_integral_eq_phase_arc x ht hv₁ hMass₁ S₁ hDiff₁ hVel₁ hUpper₁ hPhase₁ hr₁ hT₁ f]
  have h0 := hCong false
  have h1 := hCong true
  simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
  rw [hFourEq, h0, h1]
  ring

/-- Exact identity for the exponential cross kernel on a right arm `U` vs a left arm `V`:
the branch correction vanishes identically and only the principal exponential arm survives. -/
theorem dyson_opposite_sides_exponential_double_integral_eq_principal {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ r₁ r₂ T B M : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hT₁ : r₁ ≤ T) (hT₂ : r₂ ≤ T)
    (G : VerticalGraph) (hB : ∀ y, |(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y))
    (S₁ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hVel₁ : Continuous (deriv S₁))
    (hUpper₁ : ∀ r, 0 < (S₁ r).im)
    (hPhase₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (S₂ : ℝ → ℂ) (hDiff₂ : Differentiable ℝ S₂) (hVel₂ : Continuous (deriv S₂))
    (hUpper₂ : ∀ r, 0 < (S₂ r).im)
    (hPhase₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hLeft₁ : ∀ r ∈ Icc (-T) (-r₁), (S₁ r).re < (G.path (S₁ r).im).re)
    (hRight₂ : ∀ q ∈ Icc r₂ T, (G.path (S₂ q).im).re < (S₂ q).re) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let U := c1DysonContourArc S₂ hDiff₂ hVel₂ r₂ T
    let V := c1DysonContourArc S₁ hDiff₁ hVel₁ (-T) (-r₁)
    let S₁Rev : ℝ → ℂ := fun r => S₁ (-r)
    let hDiff₁Rev : Differentiable ℝ S₁Rev := hDiff₁.comp differentiable_neg
    let hUpper₁Rev : ∀ r, 0 < (S₁Rev r).im := fun r => hUpper₁ (-r)
    let hPhase₁Rev : ∀ r, finiteDysonPhase t a x (S₁Rev r) =
        finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁) +
          ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ) := fun r => by
      simpa only [S₁Rev, neg_sq] using hPhase₁ (-r)
    let H₁ := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁Rev hDiff₁Rev hUpper₁Rev hPhase₁Rev hr₁ hT₁
    let H₂ := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂ hr₂ hT₂
    nativeFourReflectedDoubleIntegral U V (fun z₁ z₂ => dysonExponentialGraphCrossKernel x t a b G z₂ z₁) =
      -(H₂.integral (nativePrincipalExponentialGraphArm x t a b G H₁) -
        H₂.conjugate.integral (nativePrincipalExponentialGraphArm x t a b G H₁)) := by
  intro a b U V S₁Rev hDiff₁Rev hUpper₁Rev hPhase₁Rev H₁ H₂
  have hVOrd : -T ≤ -r₁ := neg_le_neg hT₁
  have hEInt := (integrable_dysonGraphCrossKernels_of_opposite_sides x (a := a) (b := b) ht hVOrd hT₂
    G hB hVel hM hReflect V U hVel₁.continuousOn hVel₂.continuousOn
    (fun r _ => hUpper₁ r) (fun q _ => hUpper₂ q) hLeft₁ hRight₂).2
  have hFourEq : nativeFourReflectedDoubleIntegral U V
        (fun z₁ z₂ => dysonExponentialGraphCrossKernel x t a b G z₂ z₁) =
      U.integral (nativeReflectedInnerSlice V (dysonExponentialGraphCrossKernel x t a b G)) -
        U.conjugate.integral (nativeReflectedInnerSlice V (dysonExponentialGraphCrossKernel x t a b G)) := by
    unfold nativeFourReflectedDoubleIntegral
    rw [V.integral_reflectedInnerSlice_eq_sub U hVOrd hT₂ _ (hEInt false false) (hEInt true false),
      V.integral_reflectedInnerSlice_eq_sub U.conjugate hVOrd hT₂ _ (hEInt false true) (hEInt true true)]
    ring
  have hSliceEq (e : Bool) (q : ℝ) (hq : q ∈ Icc r₂ T) :
      nativeReflectedInnerSlice V (dysonExponentialGraphCrossKernel x t a b G)
        ((if e then U.conjugate else U).path q) =
      -nativePrincipalExponentialGraphArm x t a b G H₁ ((if e then U.conjugate else U).path q) := by
    let v := (if e then U.conjugate else U).path q
    have hRightU : (G.path v.im).re < v.re := by
      cases e
      · exact hRight₂ q hq
      · change (G.path (conj (S₂ q)).im).re < (conj (S₂ q)).re
        simpa only [Complex.conj_im, hReflect, Complex.conj_re] using hRight₂ q hq
    have hAvoidV : v ∉ V.path '' Icc (-T) (-r₁) := by
      rintro ⟨r, hr, he⟩
      have hL := hLeft₁ r hr
      change (V.path r).re < (G.path (V.path r).im).re at hL
      rw [he] at hL
      linarith only [hL, hRightU]
    have hAvoidVS : v ∉ V.conjugate.path '' Icc (-T) (-r₁) := by
      rintro ⟨r, hr, he⟩
      have hL : (V.conjugate.path r).re < (G.path (V.conjugate.path r).im).re := by
        change (conj (S₁ r)).re < (G.path (conj (S₁ r)).im).re
        simpa only [Complex.conj_im, hReflect, Complex.conj_re] using hLeft₁ r hr
      rw [he] at hL
      linarith only [hL, hRightU]
    have hNodes : ∀ i, v ≠ (x i : ℂ) := by
      intro i he
      have him := congrArg Complex.im he
      cases e
      · change (S₂ q).im = 0 at him; linarith only [him, hUpper₂ q]
      · change -(S₂ q).im = 0 at him; linarith only [him, hUpper₂ q]
    have hStep := native_exponential_graph_cross_slice_eq_principal_add_correction x ht a b hOrder hVOrd
      G V hB hVel hM hReflect v hRightU.ne hLeft₁ hAvoidV hAvoidVS
    have hDefect0 : nativeReflectedSimplePoleLogDefect V v = 0 :=
      nativeReflectedSimplePoleLogDefect_eq_zero_of_strict_graph_side hVOrd V G hReflect hLeft₁ hRightU.le
    have hCorr0 : normalizedExponentialGraphBranchCorrection x t a b G V v = 0 := by
      rw [normalizedExponentialGraphBranchCorrection_eq_count x ht a b G hB hVel hM V hRightU.ne hNodes,
        hDefect0, mul_zero]
    rw [nativeReflectedInnerSlice, hStep, hCorr0, add_zero]
    have hκ₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
      (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
    have hH₁Start : H₁.path (‖dysonSaddleHessian x u₁ v₁‖ * r₁ ^ 2 / 2) = V.path (-r₁) := by
      rw [dysonRadialAnnularPhaseArc_path, positiveCurveExtension_of_pos _ _ (by positivity)]
      exact dysonRadialPhaseBranch_at_quadratic S₁Rev hDiff₁Rev.continuous hκ₁ hr₁
    have hTpos : 0 < T := hr₁.trans_le hT₁
    have hH₁End : H₁.path (‖dysonSaddleHessian x u₁ v₁‖ * T ^ 2 / 2) = V.path (-T) := by
      rw [dysonRadialAnnularPhaseArc_path, positiveCurveExtension_of_pos _ _ (by positivity)]
      exact dysonRadialPhaseBranch_at_quadratic S₁Rev hDiff₁Rev.continuous hκ₁ hTpos
    unfold nativePrincipalExponentialGraphArm
    dsimp only [v]
    rw [hH₁Start, hH₁End]
    rw [show (∫ y, -G.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y) /
        (G.path y - (if e then U.conjugate else U).path q) ^ 2 *
          (exponentialArmLogCut ((a - b) / t) (G.path y) ((if e then U.conjugate else U).path q) (V.path (-r₁)) -
            exponentialArmLogCut ((a - b) / t) (G.path y) ((if e then U.conjugate else U).path q) (V.path (-T)))) =
        -(∫ y, -G.velocity y * gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y) /
          (G.path y - (if e then U.conjugate else U).path q) ^ 2 *
            (exponentialArmLogCut ((a - b) / t) (G.path y) ((if e then U.conjugate else U).path q) (V.path (-T)) -
              exponentialArmLogCut ((a - b) / t) (G.path y) ((if e then U.conjugate else U).path q) (V.path (-r₁)))) by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)]
    ring
  have hCong (e : Bool) :
      (if e then U.conjugate else U).integral
        (nativeReflectedInnerSlice V (dysonExponentialGraphCrossKernel x t a b G)) =
      -(if e then H₂.conjugate else H₂).integral (nativePrincipalExponentialGraphArm x t a b G H₁) := by
    have h1 : (if e then U.conjugate else U).integral
          (nativeReflectedInnerSlice V (dysonExponentialGraphCrossKernel x t a b G)) =
        (if e then U.conjugate else U).integral
          (fun v => -nativePrincipalExponentialGraphArm x t a b G H₁ v) := by
      unfold DysonContourArc.integral
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hT₂] at hq
      dsimp only
      rw [hSliceEq e q hq]
    rw [h1]
    have hNeg : (if e then U.conjugate else U).integral
          (fun v => -nativePrincipalExponentialGraphArm x t a b G H₁ v) =
        -(if e then U.conjugate else U).integral (nativePrincipalExponentialGraphArm x t a b G H₁) := by
      unfold DysonContourArc.integral
      simp_rw [mul_neg]
      exact intervalIntegral.integral_neg
    rw [hNeg, dyson_annular_radial_integral_eq_phase_arc x ht hv₂ hMass₂ S₂ hDiff₂ hVel₂ hUpper₂ hPhase₂ hr₂ hT₂ e]
  have h0 := hCong false
  have h1 := hCong true
  simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
  rw [hFourEq, h0, h1]
  ring

private theorem dysonContourArc_ext {a b : ℝ} {U V : DysonContourArc a b}
    (hp : U.path = V.path) (hv : U.velocity = V.velocity) : U = V := by
  cases U; cases V; simp only at hp hv; subst hp; subst hv; rfl

private theorem c1DysonContourArc_integral_neg_param
    (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (hDN : Differentiable ℝ (fun r => S (-r))) (hDCN : Continuous (deriv (fun r => S (-r))))
    {l u l' u' : ℝ} (hl' : l' = -u) (hu' : u' = -l) (f : Bool) (G : ℂ → ℂ) :
    (if f then (c1DysonContourArc S hD hDC l u).conjugate else c1DysonContourArc S hD hDC l u).integral G =
    -(if f then (c1DysonContourArc (fun r => S (-r)) hDN hDCN l' u').conjugate
      else c1DysonContourArc (fun r => S (-r)) hDN hDCN l' u').integral G := by
  subst hl'; subst hu'
  unfold DysonContourArc.integral
  have hSub := intervalIntegral.integral_comp_neg (a := l) (b := u) (f := fun r =>
    (if f then (c1DysonContourArc (fun r => S (-r)) hDN hDCN (-u) (-l)).conjugate
      else c1DysonContourArc (fun r => S (-r)) hDN hDCN (-u) (-l)).velocity r *
    G ((if f then (c1DysonContourArc (fun r => S (-r)) hDN hDCN (-u) (-l)).conjugate
      else c1DysonContourArc (fun r => S (-r)) hDN hDCN (-u) (-l)).path r))
  rw [← hSub, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro r _
  have hDr : deriv (fun s => S (-s)) (-r) = -deriv S r := by
    have h := (hD (-(-r))).hasDerivAt.scomp (-r) (hasDerivAt_neg (-r))
    simpa only [Function.comp_def, neg_neg, neg_smul, one_smul] using h.deriv
  cases f <;> simp only [c1DysonContourArc, DysonContourArc.conjugate, Bool.false_eq_true,
    if_false, if_true, neg_neg, hDr, map_neg, neg_mul, neg_neg]

private theorem dyson_principal_rational_pair_congr {m : ℕ} (x : Fin (m + 1) → ℝ)
    {t u₁ v₁ u₂ v₂ r₁ r₁' r₂ r₂' T : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    {S₁ S₁' S₂ S₂' : ℝ → ℂ} (hD₁ : Differentiable ℝ S₁) (hD₁' : Differentiable ℝ S₁')
    (hU₁ : ∀ r, 0 < (S₁ r).im) (hU₁' : ∀ r, 0 < (S₁' r).im)
    (hP₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hP₁' : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁' r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hD₂ : Differentiable ℝ S₂) (hD₂' : Differentiable ℝ S₂')
    (hU₂ : ∀ r, 0 < (S₂ r).im) (hU₂' : ∀ r, 0 < (S₂' r).im)
    (hP₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hP₂' : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂' r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hr₁ : 0 < r₁) (hr₁' : 0 < r₁') (hr₂ : 0 < r₂) (hr₂' : 0 < r₂')
    (hT₁ : r₁ ≤ T) (hT₁' : r₁' ≤ T) (hT₂ : r₂ ≤ T) (hT₂' : r₂' ≤ T)
    (hS₁ : S₁ = S₁') (hS₂ : S₂ = S₂') (hEq₁ : r₁ = r₁') (hEq₂ : r₂ = r₂')
    (a : ℝ) {G G' : VerticalGraph} (hG : G = G') :
    let H₁ := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hD₁ hU₁ hP₁ hr₁ hT₁
    let H₂ := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hD₂ hU₂ hP₂ hr₂ hT₂
    let H₁' := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁' hD₁' hU₁' hP₁' hr₁' hT₁'
    let H₂' := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂' hD₂' hU₂' hP₂' hr₂' hT₂'
    H₁.integral (nativePrincipalRationalGraphArm x t a G H₂) -
      H₁.conjugate.integral (nativePrincipalRationalGraphArm x t a G H₂) =
    H₁'.integral (nativePrincipalRationalGraphArm x t a G' H₂') -
      H₁'.conjugate.integral (nativePrincipalRationalGraphArm x t a G' H₂') := by
  subst hS₁; subst hS₂; subst hEq₁; subst hEq₂; subst hG; rfl

private theorem dyson_principal_exponential_pair_congr {m : ℕ} (x : Fin (m + 1) → ℝ)
    {t u₁ v₁ u₂ v₂ r₁ r₁' r₂ r₂' T : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    {S₁ S₁' S₂ S₂' : ℝ → ℂ} (hD₁ : Differentiable ℝ S₁) (hD₁' : Differentiable ℝ S₁')
    (hU₁ : ∀ r, 0 < (S₁ r).im) (hU₁' : ∀ r, 0 < (S₁' r).im)
    (hP₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hP₁' : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁' r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hD₂ : Differentiable ℝ S₂) (hD₂' : Differentiable ℝ S₂')
    (hU₂ : ∀ r, 0 < (S₂ r).im) (hU₂' : ∀ r, 0 < (S₂' r).im)
    (hP₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hP₂' : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂' r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * r ^ 2 / 2 : ℝ) : ℂ))
    (hr₁ : 0 < r₁) (hr₁' : 0 < r₁') (hr₂ : 0 < r₂) (hr₂' : 0 < r₂')
    (hT₁ : r₁ ≤ T) (hT₁' : r₁' ≤ T) (hT₂ : r₂ ≤ T) (hT₂' : r₂' ≤ T)
    (hS₁ : S₁ = S₁') (hS₂ : S₂ = S₂') (hEq₁ : r₁ = r₁') (hEq₂ : r₂ = r₂')
    (a b : ℝ) {G G' : VerticalGraph} (hG : G = G') :
    let H₁ := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hD₁ hU₁ hP₁ hr₁ hT₁
    let H₂ := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hD₂ hU₂ hP₂ hr₂ hT₂
    let H₁' := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁' hD₁' hU₁' hP₁' hr₁' hT₁'
    let H₂' := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂' hD₂' hU₂' hP₂' hr₂' hT₂'
    H₂.integral (nativePrincipalExponentialGraphArm x t a b G H₁) -
      H₂.conjugate.integral (nativePrincipalExponentialGraphArm x t a b G H₁) =
    H₂'.integral (nativePrincipalExponentialGraphArm x t a b G' H₁') -
      H₂'.conjugate.integral (nativePrincipalExponentialGraphArm x t a b G' H₁') := by
  subst hS₁; subst hS₂; subst hEq₁; subst hEq₂; subst hG; rfl

/-- Uniform bounds on BOTH off-diagonal far-×-far radial corners `(0,2)` and `(2,0)`. -/
theorem eventually_dyson_off_diagonal_far_corners_bound {m : ℕ}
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
    (Sa Sb : ℝ → ℂ) (hDa : Differentiable ℝ Sa) (hDCa : Continuous (deriv Sa))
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
    ∀ᶠ T : ℝ in atTop,
      let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
      ‖dysonCovarianceOuterPrefactor t *
          nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDb hDCb (-T) (-rb))
            (c1DysonContourArc Sa hDa hDCa ra T) F‖ ≤ (18 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 ∧
      ‖dysonCovarianceOuterPrefactor t *
          nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDb hDCb rb T)
            (c1DysonContourArc Sa hDa hDCa (-T) (-ra)) F‖ ≤ (34 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
  intro ra rb a b
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hra : 0 < ra := (dysonResidueRadialCutoff_properties x ua hva hP0).1
  have hrb : 0 < rb := (dysonResidueRadialCutoff_properties x ub hvb hP0).1
  have hStrict : b < a := by
    apply lt_of_le_of_ne hab
    intro he
    change b = a at he
    change |a - b| = (10000 * P ^ 10)⁻¹ at hShift
    rw [he, sub_self, abs_zero] at hShift
    have hPos : 0 < (10000 * P ^ 10)⁻¹ := by positivity
    linarith only [hShift, hPos]
  obtain ⟨hBandb, hBanda, -⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP1 hN hInv hab hb ha
  have hSelfShiftA : |a - a| ≤ (10000 * P ^ 10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  have hSelfShiftB : |b - b| ≤ (10000 * P ^ 10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  have hShiftSymm : |b - a| ≤ (10000 * P ^ 10)⁻¹ := by simpa only [abs_sub_comm] using hShift.le
  -- Strict graph sides for both `Sa` and `Sb` beyond `ra, rb`
  have hSideA_DA := dyson_source_far_radial_strict_graph_sides x ht hva hva hMassa hMassa
    hP hN hTime hInv hA hAP hSource haCap haCap hSelfShiftA DA.graph DA.bounded_re DA.phase
    Sa hDa.continuous hUa hPa hRighta hLefta
  have hSideA_DB := dyson_source_far_radial_strict_graph_sides x ht hvb hva hMassb hMassa
    hP hN hTime hInv hA hAP hSource hbCap haCap hShiftSymm DB.graph DB.bounded_re DB.phase
    Sa hDa.continuous hUa hPa hRighta hLefta
  have hSideB_DA := dyson_source_far_radial_strict_graph_sides x ht hva hvb hMassa hMassb
    hP hN hTime hInv hA hAP hSource haCap hbCap hShift.le DA.graph DA.bounded_re DA.phase
    Sb hDb.continuous hUb hPb hRightb hLeftb
  have hSideB_DB := dyson_source_far_radial_strict_graph_sides x ht hvb hvb hMassb hMassb
    hP hN hTime hInv hA hAP hSource hbCap hbCap hSelfShiftB DB.graph DB.bounded_re DB.phase
    Sb hDb.continuous hUb hPb hRightb hLeftb
  -- Mirrored source data (`xm = -x`, `-b > -a`)
  let xm := fun i => -x i
  let kM := (m + 1) - (k + 1)
  have hMassM : dysonHeightMass xm (-u) v = t⁻¹ := by simpa only [xm, dysonHeightMass_neg_source] using hMass
  have hMassMa : dysonHeightMass xm (-ua) va = t⁻¹ := by simpa only [xm, dysonHeightMass_neg_source] using hMassa
  have hMassMb : dysonHeightMass xm (-ub) vb = t⁻¹ := by simpa only [xm, dysonHeightMass_neg_source] using hMassb
  have hHalfM := dyson_saddle_half_phase_neg_source x ht hv hMass hSource k hHalf
  have hBandMa := dyson_saddle_quarter_band_neg_source x ht hva hMassa hSource k hBanda
  have hBandMb := dyson_saddle_quarter_band_neg_source x ht hvb hMassb hSource k hBandb
  have hXM : ∀ i, |xm i| ≤ A := fun i => by simpa only [xm, abs_neg] using hSource i
  have haM : |dysonGraphEdge t xm (-ua) va| ≤ P := by simpa only [xm, dysonGraphEdge_neg_source, abs_neg] using haCap
  have hbM : |dysonGraphEdge t xm (-ub) vb| ≤ P := by simpa only [xm, dysonGraphEdge_neg_source, abs_neg] using hbCap
  have hOrderM : dysonGraphEdge t xm (-ua) va ≤ dysonGraphEdge t xm (-ub) vb := by
    simp only [xm, dysonGraphEdge_neg_source]; linarith only [hab]
  have hWinMa : |dysonGraphEdge t xm (-ua) va - dysonGraphEdge t xm (-u) v| ≤ 1 / (24 * P ^ 4) := by
    simpa only [xm, dysonGraphEdge_neg_source, neg_sub_neg, abs_sub_comm] using ha
  have hWinMb : |dysonGraphEdge t xm (-ub) vb - dysonGraphEdge t xm (-u) v| ≤ 1 / (24 * P ^ 4) := by
    simpa only [xm, dysonGraphEdge_neg_source, neg_sub_neg, abs_sub_comm] using hb
  have hShiftM : |dysonGraphEdge t xm (-ub) vb - dysonGraphEdge t xm (-ua) va| = (10000 * P ^ 10)⁻¹ := by
    simpa only [xm, dysonGraphEdge_neg_source, neg_sub_neg] using hShift
  have hraM : dysonResidueRadialCutoff xm (-ua) va P = ra := by
    simp only [dysonResidueRadialCutoff, xm, dysonSaddleHessian_neg_source, Complex.norm_conj, ra]
  have hrbM : dysonResidueRadialCutoff xm (-ub) vb P = rb := by
    simp only [dysonResidueRadialCutoff, xm, dysonSaddleHessian_neg_source, Complex.norm_conj, rb]
  -- Define reversed / negConj radial curves for the 4 principal-arm invocations
  let SaRev : ℝ → ℂ := fun r => Sa (-r)
  let SbRev : ℝ → ℂ := fun r => Sb (-r)
  let SaNC : ℝ → ℂ := fun r => -conj (Sa r)
  let SbNC : ℝ → ℂ := fun r => -conj (Sb r)
  let SaNCRev : ℝ → ℂ := fun r => -conj (Sa (-r))
  let SbNCRev : ℝ → ℂ := fun r => -conj (Sb (-r))
  have hDiffSaRev : Differentiable ℝ SaRev := hDa.comp differentiable_neg
  have hDiffSbRev : Differentiable ℝ SbRev := hDb.comp differentiable_neg
  have hDiffSaNC : Differentiable ℝ SaNC := (Complex.conjCLE.differentiable.comp hDa).neg
  have hDiffSbNC : Differentiable ℝ SbNC := (Complex.conjCLE.differentiable.comp hDb).neg
  have hDiffSaNCRev : Differentiable ℝ SaNCRev := (Complex.conjCLE.differentiable.comp hDiffSaRev).neg
  have hDiffSbNCRev : Differentiable ℝ SbNCRev := (Complex.conjCLE.differentiable.comp hDiffSbRev).neg
  have hDerivSaNC : Continuous (deriv SaNC) := by
    have hEq : deriv SaNC = fun r => -conj (deriv Sa r) := funext fun r =>
      ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDa r).hasDerivAt).neg).deriv
    rw [hEq]; exact (Complex.continuous_conj.comp hDCa).neg
  have hDerivSbNC : Continuous (deriv SbNC) := by
    have hEq : deriv SbNC = fun r => -conj (deriv Sb r) := funext fun r =>
      ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDb r).hasDerivAt).neg).deriv
    rw [hEq]; exact (Complex.continuous_conj.comp hDCb).neg
  have hDerivSaNCRev : Continuous (deriv SaNCRev) := by
    have hEq : deriv SaNCRev = fun r => conj (deriv Sa (-r)) := funext fun r => by
      have h1 := (hDa (-r)).hasDerivAt.scomp r (hasDerivAt_neg r)
      have h2 := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r h1).neg
      simpa only [SaNCRev, Function.comp_def, Complex.conjCLE_apply, neg_smul, one_smul,
        map_neg, neg_neg] using! h2.deriv
    rw [hEq]; exact Complex.continuous_conj.comp (hDCa.comp continuous_neg)
  have hDerivSbNCRev : Continuous (deriv SbNCRev) := by
    have hEq : deriv SbNCRev = fun r => conj (deriv Sb (-r)) := funext fun r => by
      have h1 := (hDb (-r)).hasDerivAt.scomp r (hasDerivAt_neg r)
      have h2 := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r h1).neg
      simpa only [SbNCRev, Function.comp_def, Complex.conjCLE_apply, neg_smul, one_smul,
        map_neg, neg_neg] using! h2.deriv
    rw [hEq]; exact Complex.continuous_conj.comp (hDCb.comp continuous_neg)
  have hZeroSaNC : SaNC 0 = stieltjesSpectralPoint (-ua) va := by
    simp only [SaNC, hZa, stieltjesSpectralPoint, Complex.ofReal_neg, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hZeroSbNC : SbNC 0 = stieltjesSpectralPoint (-ub) vb := by
    simp only [SbNC, hZb, stieltjesSpectralPoint, Complex.ofReal_neg, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hZeroSaNCRev : SaNCRev 0 = stieltjesSpectralPoint (-ua) va := by
    simpa only [SaNCRev, neg_zero] using hZeroSaNC
  have hZeroSbNCRev : SbNCRev 0 = stieltjesSpectralPoint (-ub) vb := by
    simpa only [SbNCRev, neg_zero] using hZeroSbNC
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
        ((‖dysonSaddleHessian xm (-ua) va‖ * r ^ 2 / 2 : ℝ) : ℂ) := by
    simpa only [SaNC, neg_neg, neg_sq] using hPhaseSaNCRev (-r)
  have hPhaseSbNC (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t xm (-ub) vb) xm (SbNC r) =
      finiteDysonPhase t (dysonGraphEdge t xm (-ub) vb) xm (stieltjesSpectralPoint (-ub) vb) +
        ((‖dysonSaddleHessian xm (-ub) vb‖ * r ^ 2 / 2 : ℝ) : ℂ) := by
    simpa only [SbNC, neg_neg, neg_sq] using hPhaseSbNCRev (-r)
  -- Invoke the 4 eventual principal-arm bounds (2 undamped, 2 damped)!
  have hRatA := DA.eventually_native_principal_rational_arm_bound (hv₂ := hvb) (hMass₂ := hMassb)
    k k hBanda hBandb hP hN hTime hInv hA hAP hSource haCap hbCap hShift.le
    Sa SbRev hDa hDiffSbRev hZa (by simpa only [SbRev, neg_zero] using hZb)
    hUa (fun r => hUb (-r)) hPa (fun r => by simpa only [SbRev, neg_sq] using hPb (-r))
  have hRatB := DB.negConj.eventually_native_principal_rational_arm_bound (hv₂ := hva) (hMass₂ := hMassMa)
    kM kM hBandMb hBandMa hP hN hTime hInv hA hAP hXM hbM haM hShiftM.le
    SbNCRev SaNC hDiffSbNCRev hDiffSaNC hZeroSbNCRev hZeroSaNC
    hUpperSbNCRev hUpperSaNC hPhaseSbNCRev hPhaseSaNC
  have hExpA := DA.eventually_native_principal_exponential_arm_bound (hv₂ := hvb) (hMass₂ := hMassb)
    hv hMass k hHalf hP hN hTime hInv hA hAP hSource haCap hbCap hab ha hb hShift
    SaRev Sb hDiffSaRev hDb (by simpa only [SaRev, neg_zero] using hZa) hZb
    (fun r => hUa (-r)) hUb (fun r => by simpa only [SaRev, neg_sq] using hPa (-r)) hPb
    (hLefta.comp tendsto_neg_atTop_atBot)
  have hSbNCLeft : Tendsto (fun r => (SbNC r).re) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hRightb
    simpa only [SbNC, Function.comp_def, Complex.neg_re, Complex.conj_re] using h
  have hExpB := DB.negConj.eventually_native_principal_exponential_arm_bound (hv₂ := hva) (hMass₂ := hMassMa)
    hv hMassM kM hHalfM hP hN hTime hInv hA hAP hXM hbM haM hOrderM hWinMb hWinMa hShiftM
    SbNC SaNCRev hDiffSbNC hDiffSaNCRev hZeroSbNC hZeroSaNCRev
    hUpperSbNC hUpperSaNCRev hPhaseSbNC hPhaseSaNCRev hSbNCLeft
  -- Prefactor norm: ‖pref * ((2πi) * t^2)‖ ≤ 1
  have hPrefNorm : ‖dysonCovarianceOuterPrefactor t * ((2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2)‖ ≤ 1 := by
    have hEq : dysonCovarianceOuterPrefactor t * ((2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2) =
        -((16 : ℂ) * (Real.pi : ℂ) ^ 4)⁻¹ * (2 * Real.pi * I : ℂ) := by
      calc
        _ = (dysonCovarianceOuterPrefactor t * (t : ℂ) ^ 2) * (2 * Real.pi * I : ℂ) := by ring
        _ = _ := by rw [dysonCovarianceOuterPrefactor_mul_time_sq ht]
    rw [hEq, norm_mul, norm_neg, norm_inv, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hPi : 2 * Real.pi ≤ 16 * Real.pi ^ 4 := by
      have h1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
      have h3 : (1 : ℝ) ≤ Real.pi ^ 3 := one_le_pow₀ h1
      nlinarith only [h3, Real.pi_pos]
    rw [inv_mul_eq_div]
    exact div_le_one_of_le₀ hPi (by positivity)
  filter_upwards [hLines, hRatA, hRatB, hExpA, hExpB, eventually_ge_atTop (max ra rb)]
    with T hLineT hRA hRB hEA hEB hTmax
  have hTa : ra ≤ T := (le_max_left ra rb).trans hTmax
  have hTb : rb ≤ T := (le_max_right ra rb).trans hTmax
  have hT0 : 0 ≤ T := hra.le.trans hTa
  have hReflectNeg (G : VerticalGraph) (hR : ∀ y, G.path (-y) = conj (G.path y)) (y : ℝ) :
      G.negConj.path (-y) = conj (G.negConj.path y) := by
    simp only [G.negConj_path, hR, map_neg, Complex.conj_conj]
  -- Helper: split `(2πi t^2) * (K₁ - K₂)` on a rectangle
  have hNodeU (S : ℝ → ℂ) (hU : ∀ r, 0 < (S r).im) (e : Bool) (r : ℝ) (i : Fin (m + 1)) :
      dysonConjugateIf e (S r) ≠ (x i : ℂ) :=
    dysonConjugateIf_ne_real_of_upper (hU r) e (x i)
  have hSideConj (G : VerticalGraph) (hR : ∀ y, G.path (-y) = conj (G.path y)) (e : Bool) (z : ℂ) :
      (G.path (dysonConjugateIf e z).im).re = (G.path z.im).re := by
    cases e <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_im, hR, Complex.conj_re]
  constructor
  · -- Corner `(0, 2)_rad`: `Sb[-T, -rb] × Sa[ra, T]`
    let UL := c1DysonContourArc Sb hDb hDCb (-T) (-rb)
    let VR := c1DysonContourArc Sa hDa hDCa ra T
    let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
    let C0 : ℂ := (2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2
    have hULOrd : -T ≤ -rb := neg_le_neg hTb
    have hLeftUL_A : ∀ q ∈ Icc (-T) (-rb), (Sb q).re < (DA.graph.path (Sb q).im).re :=
      fun q hq => hSideB_DA.2.1 q hq.2
    have hLeftUL_B : ∀ q ∈ Icc (-T) (-rb), (Sb q).re < (DB.graph.path (Sb q).im).re :=
      fun q hq => hSideB_DB.2.1 q hq.2
    have hRightVR_A : ∀ r ∈ Icc ra T, (DA.graph.path (Sa r).im).re < (Sa r).re :=
      fun r hr => hSideA_DA.2.2 r hr.1
    have hRightVR_B : ∀ r ∈ Icc ra T, (DB.graph.path (Sa r).im).re < (Sa r).re :=
      fun r hr => hSideA_DB.2.2 r hr.1
    have hRaI := (integrable_dysonGraphCrossKernels_of_opposite_sides x (a := a) (b := a) ht hULOrd hTa
      DA.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound DA.reflection UL VR
      hDCb.continuousOn hDCa.continuousOn (fun _ _ => hUb _) (fun _ _ => hUa _)
      hLeftUL_A hRightVR_A).1
    -- For `Rb(z₂, z₁)`, transport via `negConj` to `VR.negConj × UL.negConj`
    have hVNeg : VR.negConj = c1DysonContourArc SaNC hDiffSaNC hDerivSaNC ra T := by
      apply dysonContourArc_ext
      · rfl
      · funext r
        exact (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDa r).hasDerivAt).neg).deriv).symm
    have hUNeg : UL.negConj = c1DysonContourArc SbNC hDiffSbNC hDerivSbNC (-T) (-rb) := by
      apply dysonContourArc_ext
      · rfl
      · funext q
        exact (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt q (hDb q).hasDerivAt).neg).deriv).symm
    have hLeftVNeg : ∀ r ∈ Icc ra T, (SaNC r).re < (DB.graph.negConj.path (SaNC r).im).re := by
      intro r hr
      simp only [SaNC, DB.graph.negConj_path, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
      linarith only [hRightVR_B r hr]
    have hRightUNeg : ∀ q ∈ Icc (-T) (-rb), (DB.graph.negConj.path (SbNC q).im).re < (SbNC q).re := by
      intro q hq
      simp only [SbNC, DB.graph.negConj_path, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
      linarith only [hLeftUL_B q hq]
    have hRbMirI := (integrable_dysonGraphCrossKernels_of_opposite_sides xm (a := -b) (b := -b) ht hTa hULOrd
      DB.graph.negConj (DB.graph.negConj_real_bound DB.bounded_re)
      (DB.graph.negConj_velocity_aestronglyMeasurable DB.velocity_measurable)
      (DB.graph.negConj_velocity_bound DB.velocity_bound) (hReflectNeg DB.graph DB.reflection)
      (c1DysonContourArc SaNC hDiffSaNC hDerivSaNC ra T)
      (c1DysonContourArc SbNC hDiffSbNC hDerivSbNC (-T) (-rb))
      hDerivSaNC.continuousOn hDerivSbNC.continuousOn
      (fun _ _ => hUpperSaNC _) (fun _ _ => hUpperSbNC _) hLeftVNeg hRightUNeg).1
    have hRbMirI' (e f : Bool) : Integrable (dysonNativeProductKernel
        (if e then VR.negConj.conjugate else VR.negConj)
        (if f then UL.negConj.conjugate else UL.negConj)
        (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj))
        ((volume.restrict (Ioc ra T)).prod (volume.restrict (Ioc (-T) (-rb)))) := by
      rw [hVNeg, hUNeg]; exact hRbMirI e f
    have hRbTrans := UL.four_reflected_negConj_swapped_product_transport_inverse VR hULOrd hTa
      (fun z₁ z₂ => dysonRationalGraphCrossKernel x t b DB.graph z₂ z₁)
      (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj)
      (fun e f q _ r _ => dysonRationalGraphCrossKernel_neg_conj_source x DB.graph t b _ _)
      hRbMirI'
    -- On `UL × VR`, `F(z₁, z₂) = C0 * (Rb(z₂, z₁) - Ra(z₁, z₂))`
    have hFeq (e f : Bool) (q : ℝ) (hq : q ∈ Icc (-T) (-rb)) (r : ℝ) (hr : r ∈ Icc ra T) :
        F ((if e then UL.conjugate else UL).path q) ((if f then VR.conjugate else VR).path r) =
          C0 * (dysonRationalGraphCrossKernel x t b DB.graph
              ((if f then VR.conjugate else VR).path r) ((if e then UL.conjugate else UL).path q) -
            dysonRationalGraphCrossKernel x t a DA.graph
              ((if e then UL.conjugate else UL).path q) ((if f then VR.conjugate else VR).path r)) := by
      have hP1 : (if e then UL.conjugate else UL).path q = dysonConjugateIf e (Sb q) := by cases e <;> rfl
      have hP2 : (if f then VR.conjugate else VR).path r = dysonConjugateIf f (Sa r) := by cases f <;> rfl
      have hqT : q ∈ Icc (-T) T := ⟨hq.1, hq.2.trans (show -rb ≤ T by linarith only [hrb, hT0])⟩
      have hrT : r ∈ Icc (-T) T := ⟨(show -T ≤ ra by linarith only [hra, hT0]).trans hr.1, hr.2⟩
      rw [hP1, hP2]
      have hCut := dysonCovarianceCombinedCrossOuterKernel_eq_cut_rational_exponential x DA.graph DB.graph ht a b
        (cR T) (cL T) (dysonConjugateIf e (Sb q)) (dysonConjugateIf f (Sa r))
        (hNodeU Sb hUb e q) (hNodeU Sa hUa f r)
        (by simpa only [re_dysonConjugateIf] using (hLineT q hqT).1)
        (by simpa only [re_dysonConjugateIf] using (hLineT r hrT).2.2.1)
        (by simpa only [re_dysonConjugateIf] using (hLineT q hqT).2.1)
        (by simpa only [re_dysonConjugateIf] using (hLineT r hrT).2.2.2)
      have h1 : verticalGraphCutValue DA.graph (dysonConjugateIf e (Sb q)) = 0 :=
        if_neg (not_lt_of_ge (by rw [hSideConj DA.graph DA.reflection, re_dysonConjugateIf]; exact (hLeftUL_A q hq).le))
      have h2 : verticalGraphCutValue DB.graph (dysonConjugateIf e (Sb q)) = 0 :=
        if_neg (not_lt_of_ge (by rw [hSideConj DB.graph DB.reflection, re_dysonConjugateIf]; exact (hLeftUL_B q hq).le))
      have h3 : verticalGraphCutValue DA.graph (dysonConjugateIf f (Sa r)) = 1 :=
        if_pos (by rw [hSideConj DA.graph DA.reflection, re_dysonConjugateIf]; exact hRightVR_A r hr)
      have h4 : verticalGraphCutValue DB.graph (dysonConjugateIf f (Sa r)) = 1 :=
        if_pos (by rw [hSideConj DB.graph DB.reflection, re_dysonConjugateIf]; exact hRightVR_B r hr)
      dsimp only [F]
      rw [hCut, h1, h2, h3, h4]
      dsimp only [C0]; ring
    have hSplitF : nativeFourReflectedDoubleIntegral UL VR F =
        C0 * (nativeFourReflectedDoubleIntegral UL VR (fun z₁ z₂ => dysonRationalGraphCrossKernel x t b DB.graph z₂ z₁) -
          nativeFourReflectedDoubleIntegral UL VR (dysonRationalGraphCrossKernel x t a DA.graph)) := by
      have hEach (e f : Bool) :
          (if e then UL.conjugate else UL).integral (fun z => (if f then VR.conjugate else VR).integral (F z)) =
            C0 * ((if e then UL.conjugate else UL).integral (fun z => (if f then VR.conjugate else VR).integral
              (fun w => dysonRationalGraphCrossKernel x t b DB.graph w z)) -
            (if e then UL.conjugate else UL).integral (fun z => (if f then VR.conjugate else VR).integral
              (fun w => dysonRationalGraphCrossKernel x t a DA.graph z w))) := by
        let U' := if e then UL.conjugate else UL
        let V' := if f then VR.conjugate else VR
        have hEqAE : dysonNativeProductKernel U' V' F =ᵐ[
            (volume.restrict (Ioc (-T) (-rb))).prod (volume.restrict (Ioc ra T))]
            (fun p => C0 * (dysonNativeProductKernel U' V' (fun z₁ z₂ => dysonRationalGraphCrossKernel x t b DB.graph z₂ z₁) p -
              dysonNativeProductKernel U' V' (dysonRationalGraphCrossKernel x t a DA.graph) p)) := by
          rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
          dsimp only [dysonNativeProductKernel]
          rw [hFeq e f p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 ⟨hp.2.1.le, hp.2.2⟩]; ring
        have hFI : Integrable (dysonNativeProductKernel U' V' F)
            ((volume.restrict (Ioc (-T) (-rb))).prod (volume.restrict (Ioc ra T))) :=
          (((hRbTrans.1 e f).sub (hRaI e f)).const_mul C0).congr hEqAE.symm
        rw [U'.double_integral_eq_product V' hULOrd hTa F hFI,
          U'.double_integral_eq_product V' hULOrd hTa _ (hRbTrans.1 e f),
          U'.double_integral_eq_product V' hULOrd hTa _ (hRaI e f),
          integral_congr_ae hEqAE, integral_const_mul, integral_sub (hRbTrans.1 e f) (hRaI e f)]
      have h00 := hEach false false; have h01 := hEach false true
      have h10 := hEach true false; have h11 := hEach true true
      simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
      unfold nativeFourReflectedDoubleIntegral
      rw [h00, h01, h10, h11]; ring
    -- Bound the `Ra` term via `hRA`
    have hRaEq := dyson_opposite_sides_rational_double_integral_eq_principal x ht hva hvb hMassa hMassb
      hra hrb hTa hTb DA.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound DA.reflection
      Sa hDa hDCa hUa hPa Sb hDb hDCb hUb hPb hLeftUL_A hRightVR_A
    have hRaB : ‖nativeFourReflectedDoubleIntegral UL VR (dysonRationalGraphCrossKernel x t a DA.graph)‖ ≤
        (9 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
      rw [hRaEq, norm_neg]
      exact hRA hTa hTb
    -- Bound the `Rb` term via `hRbTrans.2` + reversing both `VR.negConj` and `UL.negConj` → `hRB`
    have hRevMirror : nativeFourReflectedDoubleIntegral VR.negConj UL.negConj
          (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj) =
        nativeFourReflectedDoubleIntegral
          (c1DysonContourArc SaNCRev hDiffSaNCRev hDerivSaNCRev (-T) (-ra))
          (c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev rb T)
          (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj) := by
      rw [hVNeg, hUNeg]
      have hPair (e f : Bool) :
          (if e then (c1DysonContourArc SaNC hDiffSaNC hDerivSaNC ra T).conjugate
            else c1DysonContourArc SaNC hDiffSaNC hDerivSaNC ra T).integral
            (fun z => (if f then (c1DysonContourArc SbNC hDiffSbNC hDerivSbNC (-T) (-rb)).conjugate
              else c1DysonContourArc SbNC hDiffSbNC hDerivSbNC (-T) (-rb)).integral
              (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj z)) =
          (if e then (c1DysonContourArc SaNCRev hDiffSaNCRev hDerivSaNCRev (-T) (-ra)).conjugate
            else c1DysonContourArc SaNCRev hDiffSaNCRev hDerivSaNCRev (-T) (-ra)).integral
            (fun z => (if f then (c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev rb T).conjugate
              else c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev rb T).integral
              (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj z)) := by
        rw [c1DysonContourArc_integral_neg_param SaNC hDiffSaNC hDerivSaNC hDiffSaNCRev hDerivSaNCRev
          rfl rfl e]
        have hInner : (fun z => (if f then (c1DysonContourArc SbNC hDiffSbNC hDerivSbNC (-T) (-rb)).conjugate
            else c1DysonContourArc SbNC hDiffSbNC hDerivSbNC (-T) (-rb)).integral
            (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj z)) =
            fun z => -((if f then (c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev rb T).conjugate
            else c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev rb T).integral
            (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj z)) := by
          funext z
          exact c1DysonContourArc_integral_neg_param SbNC hDiffSbNC hDerivSbNC hDiffSbNCRev hDerivSbNCRev
            (by ring) (by ring) f (dysonRationalGraphCrossKernel xm t (-b) DB.graph.negConj z)
        rw [hInner]
        unfold DysonContourArc.integral
        simp_rw [mul_neg, intervalIntegral.integral_neg, neg_neg]
        rfl
      unfold nativeFourReflectedDoubleIntegral
      have h00 := hPair false false; have h01 := hPair false true
      have h10 := hPair true false; have h11 := hPair true true
      simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
      rw [h00, h01, h10, h11]
    have hRbEq := dyson_opposite_sides_rational_double_integral_eq_principal xm ht hvb hva hMassMb hMassMa
      hrb hra hTb hTa DB.graph.negConj (DB.graph.negConj_real_bound DB.bounded_re)
      (DB.graph.negConj_velocity_aestronglyMeasurable DB.velocity_measurable)
      (DB.graph.negConj_velocity_bound DB.velocity_bound) (hReflectNeg DB.graph DB.reflection)
      SbNCRev hDiffSbNCRev hDerivSbNCRev hUpperSbNCRev hPhaseSbNCRev
      SaNCRev hDiffSaNCRev hDerivSaNCRev hUpperSaNCRev hPhaseSaNCRev
      (fun r hr => hLeftVNeg (-r) ⟨by linarith only [hr.2], by linarith only [hr.1]⟩)
      (fun q hq => hRightUNeg (-q) ⟨by linarith only [hq.2], by linarith only [hq.1]⟩)
    have hRbB : ‖nativeFourReflectedDoubleIntegral UL VR
          (fun z₁ z₂ => dysonRationalGraphCrossKernel x t b DB.graph z₂ z₁)‖ ≤
        (9 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
      rw [hRbTrans.2, Complex.norm_conj, hRevMirror]
      have hEq1 : dysonGraphEdge t xm (-ub) vb = -b := dysonGraphEdge_neg_source x t ub vb
      rw [← hEq1, hRbEq, norm_neg]
      have hCong := dyson_principal_rational_pair_congr xm ht hvb hva hMassMb hMassMa
        (S₂ := fun r => SaNCRev (-r))
        hDiffSbNCRev hDiffSbNCRev hUpperSbNCRev hUpperSbNCRev hPhaseSbNCRev hPhaseSbNCRev
        (show Differentiable ℝ (fun r => SaNCRev (-r)) from hDiffSaNCRev.comp differentiable_neg) hDiffSaNC
        (fun r => hUpperSaNCRev (-r)) hUpperSaNC
        (fun r => by simpa only [neg_sq] using hPhaseSaNCRev (-r)) hPhaseSaNC
        hrb (by rwa [hrbM]) hra (by rwa [hraM]) hTb (by rwa [hrbM]) hTa (by rwa [hraM])
        rfl (funext fun r => by simp only [SaNCRev, SaNC, neg_neg]) hrbM.symm hraM.symm
        (dysonGraphEdge t xm (-ub) vb) DB.negConj_graph.symm
      rw [hCong]
      exact hRB (by rwa [hrbM]) (by rwa [hraM])
    rw [hSplitF, ← mul_assoc, norm_mul]
    calc
      ‖dysonCovarianceOuterPrefactor t * C0‖ *
          ‖nativeFourReflectedDoubleIntegral UL VR (fun z₁ z₂ => dysonRationalGraphCrossKernel x t b DB.graph z₂ z₁) -
            nativeFourReflectedDoubleIntegral UL VR (dysonRationalGraphCrossKernel x t a DA.graph)‖
        ≤ 1 * (‖nativeFourReflectedDoubleIntegral UL VR (fun z₁ z₂ => dysonRationalGraphCrossKernel x t b DB.graph z₂ z₁)‖ +
            ‖nativeFourReflectedDoubleIntegral UL VR (dysonRationalGraphCrossKernel x t a DA.graph)‖) :=
          mul_le_mul hPrefNorm (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (18 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by linarith only [hRaB, hRbB]
  · -- Corner `(2, 0)_rad`: `Sb[rb, T] × Sa[-T, -ra]`
    let UR := c1DysonContourArc Sb hDb hDCb rb T
    let VL := c1DysonContourArc Sa hDa hDCa (-T) (-ra)
    let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
    let C0 : ℂ := (2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2
    have hVLOrd : -T ≤ -ra := neg_le_neg hTa
    have hRightUR_A : ∀ q ∈ Icc rb T, (DA.graph.path (Sb q).im).re < (Sb q).re :=
      fun q hq => hSideB_DA.2.2 q hq.1
    have hRightUR_B : ∀ q ∈ Icc rb T, (DB.graph.path (Sb q).im).re < (Sb q).re :=
      fun q hq => hSideB_DB.2.2 q hq.1
    have hLeftVL_A : ∀ r ∈ Icc (-T) (-ra), (Sa r).re < (DA.graph.path (Sa r).im).re :=
      fun r hr => hSideA_DA.2.1 r hr.2
    have hLeftVL_B : ∀ r ∈ Icc (-T) (-ra), (Sa r).re < (DB.graph.path (Sa r).im).re :=
      fun r hr => hSideA_DB.2.1 r hr.2
    have hEaBaseI := (integrable_dysonGraphCrossKernels_of_opposite_sides x (a := a) (b := b) ht hVLOrd hTb
      DA.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound DA.reflection VL UR
      hDCa.continuousOn hDCb.continuousOn (fun _ _ => hUa _) (fun _ _ => hUb _)
      hLeftVL_A hRightUR_A).2
    have hEaI (e f : Bool) : Integrable (dysonNativeProductKernel
        (if e then UR.conjugate else UR) (if f then VL.conjugate else VL)
        (fun z₁ z₂ => dysonExponentialGraphCrossKernel x t a b DA.graph z₂ z₁))
        ((volume.restrict (Ioc rb T)).prod (volume.restrict (Ioc (-T) (-ra)))) :=
      ((if f then VL.conjugate else VL).transpose_product_integrable_and_double_integral_eq
        (if e then UR.conjugate else UR) hVLOrd hTb (dysonExponentialGraphCrossKernel x t a b DA.graph)
        (hEaBaseI f e)).1
    -- For `Eb(z₁, z₂)`, transport via `negConj` to `VL.negConj × UR.negConj`
    have hUNeg : UR.negConj = c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T := by
      apply dysonContourArc_ext
      · rfl
      · funext q
        exact (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt q (hDb q).hasDerivAt).neg).deriv).symm
    have hVNeg : VL.negConj = c1DysonContourArc SaNC hDiffSaNC hDerivSaNC (-T) (-ra) := by
      apply dysonContourArc_ext
      · rfl
      · funext r
        exact (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDa r).hasDerivAt).neg).deriv).symm
    have hLeftUNeg : ∀ q ∈ Icc rb T, (SbNC q).re < (DB.graph.negConj.path (SbNC q).im).re := by
      intro q hq
      simp only [SbNC, DB.graph.negConj_path, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
      linarith only [hRightUR_B q hq]
    have hRightVNeg : ∀ r ∈ Icc (-T) (-ra), (DB.graph.negConj.path (SaNC r).im).re < (SaNC r).re := by
      intro r hr
      simp only [SaNC, DB.graph.negConj_path, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
      linarith only [hLeftVL_B r hr]
    have hEbMirBase := (integrable_dysonGraphCrossKernels_of_opposite_sides xm (a := -b) (b := -a) ht hTb hVLOrd
      DB.graph.negConj (DB.graph.negConj_real_bound DB.bounded_re)
      (DB.graph.negConj_velocity_aestronglyMeasurable DB.velocity_measurable)
      (DB.graph.negConj_velocity_bound DB.velocity_bound) (hReflectNeg DB.graph DB.reflection)
      (c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T)
      (c1DysonContourArc SaNC hDiffSaNC hDerivSaNC (-T) (-ra))
      hDerivSbNC.continuousOn hDerivSaNC.continuousOn
      (fun _ _ => hUpperSbNC _) (fun _ _ => hUpperSaNC _) hLeftUNeg hRightVNeg).2
    have hEbMirI (e f : Bool) : Integrable (dysonNativeProductKernel
        (if e then VL.negConj.conjugate else VL.negConj)
        (if f then UR.negConj.conjugate else UR.negConj)
        (fun w₁ w₂ => dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj w₂ w₁))
        ((volume.restrict (Ioc (-T) (-ra))).prod (volume.restrict (Ioc rb T))) := by
      rw [hUNeg, hVNeg]
      exact ((if f then (c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T).conjugate
          else c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T).transpose_product_integrable_and_double_integral_eq
        (if e then (c1DysonContourArc SaNC hDiffSaNC hDerivSaNC (-T) (-ra)).conjugate
          else c1DysonContourArc SaNC hDiffSaNC hDerivSaNC (-T) (-ra)) hTb hVLOrd
        (dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj) (hEbMirBase f e)).1
    have hEbTrans := UR.four_reflected_negConj_swapped_product_transport_inverse VL hTb hVLOrd
      (dysonExponentialGraphCrossKernel x t b a DB.graph)
      (fun w₁ w₂ => dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj w₂ w₁)
      (fun e f q _ r _ => dysonExponentialGraphCrossKernel_neg_conj_source x DB.graph t b a _ _)
      hEbMirI
    have hFeq (e f : Bool) (q : ℝ) (hq : q ∈ Icc rb T) (r : ℝ) (hr : r ∈ Icc (-T) (-ra)) :
        F ((if e then UR.conjugate else UR).path q) ((if f then VL.conjugate else VL).path r) =
          C0 * (dysonExponentialGraphCrossKernel x t b a DB.graph
              ((if e then UR.conjugate else UR).path q) ((if f then VL.conjugate else VL).path r) -
            dysonExponentialGraphCrossKernel x t a b DA.graph
              ((if f then VL.conjugate else VL).path r) ((if e then UR.conjugate else UR).path q)) := by
      have hP1 : (if e then UR.conjugate else UR).path q = dysonConjugateIf e (Sb q) := by cases e <;> rfl
      have hP2 : (if f then VL.conjugate else VL).path r = dysonConjugateIf f (Sa r) := by cases f <;> rfl
      have hqT : q ∈ Icc (-T) T := ⟨(show -T ≤ rb by linarith only [hrb, hT0]).trans hq.1, hq.2⟩
      have hrT : r ∈ Icc (-T) T := ⟨hr.1, hr.2.trans (show -ra ≤ T by linarith only [hra, hT0])⟩
      rw [hP1, hP2]
      have hCut := dysonCovarianceCombinedCrossOuterKernel_eq_cut_rational_exponential x DA.graph DB.graph ht a b
        (cR T) (cL T) (dysonConjugateIf e (Sb q)) (dysonConjugateIf f (Sa r))
        (hNodeU Sb hUb e q) (hNodeU Sa hUa f r)
        (by simpa only [re_dysonConjugateIf] using (hLineT q hqT).1)
        (by simpa only [re_dysonConjugateIf] using (hLineT r hrT).2.2.1)
        (by simpa only [re_dysonConjugateIf] using (hLineT q hqT).2.1)
        (by simpa only [re_dysonConjugateIf] using (hLineT r hrT).2.2.2)
      have h1 : verticalGraphCutValue DA.graph (dysonConjugateIf e (Sb q)) = 1 :=
        if_pos (by rw [hSideConj DA.graph DA.reflection, re_dysonConjugateIf]; exact hRightUR_A q hq)
      have h2 : verticalGraphCutValue DB.graph (dysonConjugateIf e (Sb q)) = 1 :=
        if_pos (by rw [hSideConj DB.graph DB.reflection, re_dysonConjugateIf]; exact hRightUR_B q hq)
      have h3 : verticalGraphCutValue DA.graph (dysonConjugateIf f (Sa r)) = 0 :=
        if_neg (not_lt_of_ge (by rw [hSideConj DA.graph DA.reflection, re_dysonConjugateIf]; exact (hLeftVL_A r hr).le))
      have h4 : verticalGraphCutValue DB.graph (dysonConjugateIf f (Sa r)) = 0 :=
        if_neg (not_lt_of_ge (by rw [hSideConj DB.graph DB.reflection, re_dysonConjugateIf]; exact (hLeftVL_B r hr).le))
      dsimp only [F]
      rw [hCut, h1, h2, h3, h4]
      dsimp only [C0]; ring
    have hSplitF : nativeFourReflectedDoubleIntegral UR VL F =
        C0 * (nativeFourReflectedDoubleIntegral UR VL (dysonExponentialGraphCrossKernel x t b a DB.graph) -
          nativeFourReflectedDoubleIntegral UR VL (fun z₁ z₂ => dysonExponentialGraphCrossKernel x t a b DA.graph z₂ z₁)) := by
      have hEach (e f : Bool) :
          (if e then UR.conjugate else UR).integral (fun z => (if f then VL.conjugate else VL).integral (F z)) =
            C0 * ((if e then UR.conjugate else UR).integral (fun z => (if f then VL.conjugate else VL).integral
              (dysonExponentialGraphCrossKernel x t b a DB.graph z)) -
            (if e then UR.conjugate else UR).integral (fun z => (if f then VL.conjugate else VL).integral
              (fun w => dysonExponentialGraphCrossKernel x t a b DA.graph w z))) := by
        let U' := if e then UR.conjugate else UR
        let V' := if f then VL.conjugate else VL
        have hEqAE : dysonNativeProductKernel U' V' F =ᵐ[
            (volume.restrict (Ioc rb T)).prod (volume.restrict (Ioc (-T) (-ra)))]
            (fun p => C0 * (dysonNativeProductKernel U' V' (dysonExponentialGraphCrossKernel x t b a DB.graph) p -
              dysonNativeProductKernel U' V' (fun z₁ z₂ => dysonExponentialGraphCrossKernel x t a b DA.graph z₂ z₁) p)) := by
          rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
          dsimp only [dysonNativeProductKernel]
          rw [hFeq e f p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 ⟨hp.2.1.le, hp.2.2⟩]; ring
        have hFI : Integrable (dysonNativeProductKernel U' V' F)
            ((volume.restrict (Ioc rb T)).prod (volume.restrict (Ioc (-T) (-ra)))) :=
          (((hEbTrans.1 e f).sub (hEaI e f)).const_mul C0).congr hEqAE.symm
        rw [U'.double_integral_eq_product V' hTb hVLOrd F hFI,
          U'.double_integral_eq_product V' hTb hVLOrd _ (hEbTrans.1 e f),
          U'.double_integral_eq_product V' hTb hVLOrd _ (hEaI e f),
          integral_congr_ae hEqAE, integral_const_mul, integral_sub (hEbTrans.1 e f) (hEaI e f)]
      have h00 := hEach false false; have h01 := hEach false true
      have h10 := hEach true false; have h11 := hEach true true
      simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
      unfold nativeFourReflectedDoubleIntegral
      rw [h00, h01, h10, h11]; ring
    have hEaEq := dyson_opposite_sides_exponential_double_integral_eq_principal x ht hva hvb hMassa hMassb
      hStrict hra hrb hTa hTb DA.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound DA.reflection
      Sa hDa hDCa hUa hPa Sb hDb hDCb hUb hPb hLeftVL_A hRightUR_A
    have hEaB : ‖nativeFourReflectedDoubleIntegral UR VL
          (fun z₁ z₂ => dysonExponentialGraphCrossKernel x t a b DA.graph z₂ z₁)‖ ≤
        (17 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
      rw [hEaEq, norm_neg]
      exact hEA hTa hTb
    have hRevMirror : nativeFourReflectedDoubleIntegral VL.negConj UR.negConj
          (fun w₁ w₂ => dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj w₂ w₁) =
        nativeFourReflectedDoubleIntegral
          (c1DysonContourArc SaNCRev hDiffSaNCRev hDerivSaNCRev ra T)
          (c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev (-T) (-rb))
          (fun w₁ w₂ => dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj w₂ w₁) := by
      rw [hUNeg, hVNeg]
      have hPair (e f : Bool) :
          (if e then (c1DysonContourArc SaNC hDiffSaNC hDerivSaNC (-T) (-ra)).conjugate
            else c1DysonContourArc SaNC hDiffSaNC hDerivSaNC (-T) (-ra)).integral
            (fun z => (if f then (c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T).conjugate
              else c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T).integral
              (fun w => dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj w z)) =
          (if e then (c1DysonContourArc SaNCRev hDiffSaNCRev hDerivSaNCRev ra T).conjugate
            else c1DysonContourArc SaNCRev hDiffSaNCRev hDerivSaNCRev ra T).integral
            (fun z => (if f then (c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev (-T) (-rb)).conjugate
              else c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev (-T) (-rb)).integral
              (fun w => dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj w z)) := by
        rw [c1DysonContourArc_integral_neg_param SaNC hDiffSaNC hDerivSaNC hDiffSaNCRev hDerivSaNCRev
          (by ring) (by ring) e]
        have hInner : (fun z => (if f then (c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T).conjugate
            else c1DysonContourArc SbNC hDiffSbNC hDerivSbNC rb T).integral
            (fun w => dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj w z)) =
            fun z => -((if f then (c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev (-T) (-rb)).conjugate
            else c1DysonContourArc SbNCRev hDiffSbNCRev hDerivSbNCRev (-T) (-rb)).integral
            (fun w => dysonExponentialGraphCrossKernel xm t (-b) (-a) DB.graph.negConj w z)) := by
          funext z
          exact c1DysonContourArc_integral_neg_param SbNC hDiffSbNC hDerivSbNC hDiffSbNCRev hDerivSbNCRev
            rfl rfl f _
        rw [hInner]
        unfold DysonContourArc.integral
        simp_rw [mul_neg, intervalIntegral.integral_neg, neg_neg]
        rfl
      unfold nativeFourReflectedDoubleIntegral
      have h00 := hPair false false; have h01 := hPair false true
      have h10 := hPair true false; have h11 := hPair true true
      simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
      rw [h00, h01, h10, h11]
    have hStrictM : dysonGraphEdge t xm (-ua) va < dysonGraphEdge t xm (-ub) vb := by
      simp only [xm, dysonGraphEdge_neg_source]; linarith only [hStrict]
    have hEbEq := dyson_opposite_sides_exponential_double_integral_eq_principal xm ht hvb hva hMassMb hMassMa
      hStrictM hrb hra hTb hTa DB.graph.negConj (DB.graph.negConj_real_bound DB.bounded_re)
      (DB.graph.negConj_velocity_aestronglyMeasurable DB.velocity_measurable)
      (DB.graph.negConj_velocity_bound DB.velocity_bound) (hReflectNeg DB.graph DB.reflection)
      SbNCRev hDiffSbNCRev hDerivSbNCRev hUpperSbNCRev hPhaseSbNCRev
      SaNCRev hDiffSaNCRev hDerivSaNCRev hUpperSaNCRev hPhaseSaNCRev
      (fun q hq => hLeftUNeg (-q) ⟨by linarith only [hq.2], by linarith only [hq.1]⟩)
      (fun r hr => hRightVNeg (-r) ⟨by linarith only [hr.2], by linarith only [hr.1]⟩)
    have hEbB : ‖nativeFourReflectedDoubleIntegral UR VL
          (dysonExponentialGraphCrossKernel x t b a DB.graph)‖ ≤
        (17 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by
      rw [hEbTrans.2, Complex.norm_conj, hRevMirror]
      have hEqB : dysonGraphEdge t xm (-ub) vb = -b := dysonGraphEdge_neg_source x t ub vb
      have hEqA : dysonGraphEdge t xm (-ua) va = -a := dysonGraphEdge_neg_source x t ua va
      rw [← hEqB, ← hEqA, hEbEq, norm_neg]
      have hCong := dyson_principal_exponential_pair_congr xm ht hvb hva hMassMb hMassMa
        (S₁ := fun q => SbNCRev (-q))
        (show Differentiable ℝ (fun q => SbNCRev (-q)) from hDiffSbNCRev.comp differentiable_neg) hDiffSbNC
        (fun q => hUpperSbNCRev (-q)) hUpperSbNC
        (fun q => by simpa only [neg_sq] using hPhaseSbNCRev (-q)) hPhaseSbNC
        hDiffSaNCRev hDiffSaNCRev hUpperSaNCRev hUpperSaNCRev hPhaseSaNCRev hPhaseSaNCRev
        hrb (by rwa [hrbM]) hra (by rwa [hraM]) hTb (by rwa [hrbM]) hTa (by rwa [hraM])
        (funext fun q => by simp only [SbNCRev, SbNC, neg_neg]) rfl hrbM.symm hraM.symm
        (dysonGraphEdge t xm (-ub) vb) (dysonGraphEdge t xm (-ua) va) DB.negConj_graph.symm
      rw [hCong]
      exact hEB (by rwa [hrbM]) (by rwa [hraM])
    rw [hSplitF, ← mul_assoc, norm_mul]
    calc
      ‖dysonCovarianceOuterPrefactor t * C0‖ *
          ‖nativeFourReflectedDoubleIntegral UR VL (dysonExponentialGraphCrossKernel x t b a DB.graph) -
            nativeFourReflectedDoubleIntegral UR VL
              (fun z₁ z₂ => dysonExponentialGraphCrossKernel x t a b DA.graph z₂ z₁)‖
        ≤ 1 * (‖nativeFourReflectedDoubleIntegral UR VL (dysonExponentialGraphCrossKernel x t b a DB.graph)‖ +
            ‖nativeFourReflectedDoubleIntegral UR VL
              (fun z₁ z₂ => dysonExponentialGraphCrossKernel x t a b DA.graph z₂ z₁)‖) :=
          mul_le_mul hPrefNorm (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (34 * 10 ^ 31 : ℝ) * (Real.log P) ^ 5 := by linarith only [hEaB, hEbB]

end
end AggarwalHuang
