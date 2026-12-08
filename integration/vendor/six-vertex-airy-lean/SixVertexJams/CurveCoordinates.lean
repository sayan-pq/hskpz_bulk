import SixVertexJams.CurveGeometry

/-!
# Differentiation of the spectral arctic coordinates

The height is a ratio of covariances, and the abscissa is its associated
affine fit. The residual second moment gives both derivatives.
-/

namespace SixVertexJams.Spectral

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

/-- The growth hypothesis of (3.16). -/
def HasSpectralGrowth (P : Parameters) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∃ n : ℕ,
    ∀ h, |f h| ≤ C * (1 + spectralExponential P h) * (1 + |h| ^ n)

theorem HasSpectralGrowth.const_one (P : Parameters) :
    HasSpectralGrowth P (fun _ => 1) := by
  refine ⟨measurable_const, 1, 0, fun h => ?_⟩
  have hX : 0 < spectralExponential P h := Real.exp_pos _
  simp only [abs_one, one_mul, pow_zero]
  linarith

theorem HasSpectralGrowth.secantPayoff (P : Parameters) :
    HasSpectralGrowth P (secantPayoff P) := by
  refine ⟨(continuous_secantPayoff P).measurable, 1, 0, fun h => ?_⟩
  have hX : 0 < spectralExponential P h := Real.exp_pos _
  have hf := secantPayoff_pos_lt_one P h
  simp only [abs_of_pos hf.1, one_mul, pow_zero]
  linarith [hf.2]

theorem HasSpectralGrowth.exponential (P : Parameters) :
    HasSpectralGrowth P (spectralExponential P) := by
  refine ⟨(continuous_spectralExponential P).measurable, 1, 0, fun h => ?_⟩
  have hX : 0 < spectralExponential P h := Real.exp_pos _
  simp only [abs_of_pos hX, one_mul, pow_zero]
  linarith

private theorem mem_strip {P : Parameters} {u : ℝ} (hu : u ∈ Ioo 0 P.gammaMinus) :
    u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hu.1, hu.2⟩

private theorem hasSpectralGrowth_mul_pow {P : Parameters} {f : ℝ → ℝ}
    (hf : HasSpectralGrowth P f) (j : ℕ) :
    HasSpectralGrowth P (fun h => h ^ j * f h) := by
  obtain ⟨hM, C, n, hC⟩ := hf
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg (f 0)).trans (hC 0)
    have hX : 0 < spectralExponential P 0 := Real.exp_pos _
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h (by positivity)) (by positivity)
  refine ⟨by fun_prop, 2 * C, j + n, fun h => ?_⟩
  have hX : 0 < spectralExponential P h := Real.exp_pos _
  have hV : |h| ^ j * (1 + |h| ^ n) ≤ 2 * (1 + |h| ^ (j + n)) := by
    rw [mul_add, mul_one, ← pow_add]
    by_cases hOne : 1 ≤ |h|
    · have hPower : |h| ^ j ≤ |h| ^ (j + n) :=
        pow_le_pow_right₀ hOne (Nat.le_add_right _ _)
      linarith
    · have hPower : |h| ^ j ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (le_of_not_ge hOne)
      linarith [pow_nonneg (abs_nonneg h) (j + n)]
  rw [abs_mul, abs_pow]
  calc
    _ ≤ |h| ^ j * (C * (1 + spectralExponential P h) * (1 + |h| ^ n)) :=
      mul_le_mul_of_nonneg_left (hC h) (pow_nonneg (abs_nonneg _) _)
    _ = C * (1 + spectralExponential P h) * (|h| ^ j * (1 + |h| ^ n)) := by ring
    _ ≤ C * (1 + spectralExponential P h) * (2 * (1 + |h| ^ (j + n))) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by ring

theorem integrable_spectralMoment (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) {f : ℝ → ℝ} (hf : HasSpectralGrowth P f) (j : ℕ) :
    Integrable (fun h => h ^ j * f h) (spectralProbability P u) := by
  obtain ⟨hM, C, n, hC⟩ := hf
  apply (integrable_tilted_iff (integrable_exp_momentMeasure P (mem_strip hu)) _).mpr
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using
    integrable_testFunction_moment P hu hM hC j

/-- The power moment of a test function under the tilted spectral law. -/
def spectralMoment (P : Parameters) (f : ℝ → ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  spectralExpectation P (fun h => h ^ j * f h) u

theorem spectralMoment_const_one_zero (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) :
    spectralMoment P (fun _ => 1) 0 u = 1 := by
  letI : IsProbabilityMeasure (spectralProbability P u) :=
    isProbabilityMeasure_spectralProbability P (mem_strip hu)
  simp [spectralMoment, spectralExpectation]

/-- Equation (3.16) for the power moments, expanded into ordinary expectations. -/
theorem hasDerivAt_spectralMoment (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) {f : ℝ → ℝ} (hf : HasSpectralGrowth P f) (j : ℕ) :
    HasDerivAt (spectralMoment P f j)
      (spectralMoment P f (j + 1) u -
        spectralMoment P (fun _ => 1) 1 u * spectralMoment P f j u) u := by
  letI : IsProbabilityMeasure (spectralProbability P u) :=
    isProbabilityMeasure_spectralProbability P (mem_strip hu)
  obtain ⟨hM, C, n, hC⟩ := hasSpectralGrowth_mul_pow hf j
  have hD := hasDerivAt_spectralExpectation P hu hM hC
  have hId : Integrable id (spectralProbability P u) := by
    simpa only [id_eq, pow_one, mul_one] using!
      integrable_spectralMoment P hu (HasSpectralGrowth.const_one P) 1
  have hF := integrable_spectralMoment P hu hf j
  have hProd : Integrable (fun h => id h * (h ^ j * f h)) (spectralProbability P u) := by
    simpa only [pow_succ', id_eq, mul_assoc] using integrable_spectralMoment P hu hf (j + 1)
  rw [covariance_eq_product_integral hId hF hProd] at hD
  simpa only [spectralMoment, spectralExpectation, id_eq, pow_zero, pow_one, mul_one,
    pow_succ', mul_assoc]
    using! hD

/-- The covariances in the arctic coordinates, expressed as tilted moments. -/
def momentCovariance (P : Parameters) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  spectralMoment P f 1 u - spectralMoment P (fun _ => 1) 1 u * spectralMoment P f 0 u

theorem momentCovariance_eq_covariance (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) {f : ℝ → ℝ} (hf : HasSpectralGrowth P f) :
    momentCovariance P f u = covariance id f (spectralProbability P u) := by
  letI : IsProbabilityMeasure (spectralProbability P u) :=
    isProbabilityMeasure_spectralProbability P (mem_strip hu)
  have hId : Integrable id (spectralProbability P u) := by
    simpa only [pow_one, mul_one, id_eq] using!
      integrable_spectralMoment P hu (HasSpectralGrowth.const_one P) 1
  have hF : Integrable f (spectralProbability P u) := by
    simpa only [pow_zero, one_mul] using integrable_spectralMoment P hu hf 0
  have hProd : Integrable (fun h => id h * f h) (spectralProbability P u) := by
    simpa only [pow_one, id_eq] using integrable_spectralMoment P hu hf 1
  rw [covariance_eq_product_integral hId hF hProd]
  simp only [momentCovariance, spectralMoment, spectralExpectation, pow_zero, one_mul,
    pow_one, mul_one, id_eq]

theorem momentCovariance_exponential_neg (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) : momentCovariance P (spectralExponential P) u < 0 := by
  rw [momentCovariance_eq_covariance P hu (HasSpectralGrowth.exponential P)]
  obtain ⟨hEq, hPos⟩ := rowVariance_eq_covariance P hu
  have hCov : 0 < -covariance id (spectralExponential P) (spectralProbability P u) :=
    (div_pos_iff.mp (hEq ▸ hPos)).resolve_right (fun h => (P.kernel_pos (mem_strip hu)).not_gt h.2) |>.1
  exact neg_pos.mp hCov

/-- The height coordinate in the spectral parametrization. -/
def spectralCurveHeight (P : Parameters) (u : ℝ) : ℝ :=
  -momentCovariance P (secantPayoff P) u / momentCovariance P (spectralExponential P) u

/-- The horizontal coordinate in the spectral parametrization. -/
def spectralCurveAbscissa (P : Parameters) (u : ℝ) : ℝ :=
  spectralMoment P (secantPayoff P) 0 u +
    spectralCurveHeight P u * spectralMoment P (spectralExponential P) 0 u

theorem spectralCurve_residual_moment (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) (x y : ℝ) (j : ℕ) :
    (∫ h, h ^ j * arcticResidual P x y h ∂spectralProbability P u) =
      spectralMoment P (secantPayoff P) j u -
        x * spectralMoment P (fun _ => 1) j u + y * spectralMoment P (spectralExponential P) j u := by
  let μ := spectralProbability P u
  let F (h : ℝ) := h ^ j * secantPayoff P h
  let G (h : ℝ) := h ^ j * 1
  let V (h : ℝ) := h ^ j * spectralExponential P h
  have hF : Integrable F μ := integrable_spectralMoment P hu (HasSpectralGrowth.secantPayoff P) j
  have hG : Integrable G μ := integrable_spectralMoment P hu (HasSpectralGrowth.const_one P) j
  have hV : Integrable V μ := integrable_spectralMoment P hu (HasSpectralGrowth.exponential P) j
  calc
    _ = ∫ h, (F h - x * G h) + y * V h ∂μ :=
      integral_congr_ae (.of_forall fun h => by unfold F G V arcticResidual; ring)
    _ = (∫ h, F h - x * G h ∂μ) + (∫ h, y * V h ∂μ) :=
      integral_add (hF.sub (hG.const_mul x)) (hV.const_mul y)
    _ = _ := by
      rw [integral_sub hF (hG.const_mul x), integral_const_mul, integral_const_mul]
      rfl

theorem spectralCurve_residual_orthogonal (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) :
    (∫ h, arcticResidual P (spectralCurveAbscissa P u) (spectralCurveHeight P u) h
        ∂spectralProbability P u) = 0 ∧
    (∫ h, h * arcticResidual P (spectralCurveAbscissa P u) (spectralCurveHeight P u) h
        ∂spectralProbability P u) = 0 := by
  have hZero := spectralCurve_residual_moment P hu (spectralCurveAbscissa P u)
    (spectralCurveHeight P u) 0
  have hFirst := spectralCurve_residual_moment P hu (spectralCurveAbscissa P u)
    (spectralCurveHeight P u) 1
  simp only [pow_zero, pow_one, one_mul, spectralMoment_const_one_zero P hu, mul_one] at hZero hFirst
  have hCov : momentCovariance P (secantPayoff P) u +
      spectralCurveHeight P u * momentCovariance P (spectralExponential P) u = 0 := by
    rw [spectralCurveHeight, div_mul_cancel₀ _ (momentCovariance_exponential_neg P hu).ne, add_neg_cancel]
  refine ⟨hZero.trans ?_, hFirst.trans ?_⟩
  · unfold spectralCurveAbscissa
    ring
  · unfold spectralCurveAbscissa
    unfold momentCovariance at hCov
    linarith

private def momentCovarianceDeriv (P : Parameters) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  spectralMoment P f 2 u -
    spectralMoment P (fun _ => 1) 1 u * spectralMoment P f 1 u -
    (spectralMoment P (fun _ => 1) 2 u - spectralMoment P (fun _ => 1) 1 u ^ 2) *
      spectralMoment P f 0 u -
    spectralMoment P (fun _ => 1) 1 u * momentCovariance P f u

private theorem hasDerivAt_momentCovariance (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) {f : ℝ → ℝ} (hf : HasSpectralGrowth P f) :
    HasDerivAt (momentCovariance P f) (momentCovarianceDeriv P f u) u := by
  have h1 := hasDerivAt_spectralMoment P hu hf 1
  have h0 := hasDerivAt_spectralMoment P hu hf 0
  have hH := hasDerivAt_spectralMoment P hu (HasSpectralGrowth.const_one P) 1
  convert h1.sub (hH.mul h0) using 1
  · rfl
  · unfold momentCovarianceDeriv momentCovariance
    ring

private theorem momentCovariance_height_equation (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) :
    momentCovariance P (secantPayoff P) u +
      spectralCurveHeight P u * momentCovariance P (spectralExponential P) u = 0 := by
  rw [spectralCurveHeight, div_mul_cancel₀ _ (momentCovariance_exponential_neg P hu).ne,
    add_neg_cancel]

/-- The height and abscissa derivatives in spectral coordinates. -/
theorem spectralCurve_derivatives (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) :
    ∃ dy : ℝ, 0 < dy ∧
      HasDerivAt (spectralCurveHeight P) dy u ∧
      HasDerivAt (spectralCurveAbscissa P)
        (spectralMoment P (spectralExponential P) 0 u * dy) u := by
  let y := spectralCurveHeight P u
  let x := spectralCurveAbscissa P u
  let a := momentCovariance P (secantPayoff P) u
  let b := momentCovariance P (spectralExponential P) u
  let da := momentCovarianceDeriv P (secantPayoff P) u
  let db := momentCovarianceDeriv P (spectralExponential P) u
  have hb : b < 0 := momentCovariance_exponential_neg P hu
  have hCov : a + y * b = 0 := momentCovariance_height_equation P hu
  let second := ∫ h, h ^ 2 * arcticResidual P x y h ∂spectralProbability P u
  obtain ⟨hZero, hFirst⟩ := spectralCurve_residual_orthogonal P hu
  have hPos : 0 < second := arcticResidual_secondMoment_pos P hu x y hZero hFirst
  have hSecond : da + y * db = second := by
    rw [show second = _ from spectralCurve_residual_moment P hu x y 2]
    unfold da db momentCovarianceDeriv
    unfold a b at hCov
    unfold momentCovariance at hCov ⊢
    unfold x spectralCurveAbscissa
    change _ = spectralMoment P (secantPayoff P) 2 u -
      (spectralMoment P (secantPayoff P) 0 u + y * spectralMoment P (spectralExponential P) 0 u) *
        spectralMoment P (fun _ => 1) 2 u + y * spectralMoment P (spectralExponential P) 2 u
    linear_combination -2 * spectralMoment P (fun _ => 1) 1 u * hCov
  let dy := -second / b
  have hY : HasDerivAt (spectralCurveHeight P) dy u := by
    have hdA := hasDerivAt_momentCovariance P hu (HasSpectralGrowth.secantPayoff P)
    have hdB := hasDerivAt_momentCovariance P hu (HasSpectralGrowth.exponential P)
    convert hdA.neg.div hdB hb.ne using 1
    · rfl
    · change dy = ((-da) * b - (-a) * db) / b ^ 2
      unfold dy
      rw [← hSecond]
      field_simp [hb.ne]
      linear_combination -db * hCov
  refine ⟨dy, div_pos_of_neg_of_neg (neg_lt_zero.mpr hPos) hb, hY, ?_⟩
  have hF := hasDerivAt_spectralMoment P hu (HasSpectralGrowth.secantPayoff P) 0
  have hX := hasDerivAt_spectralMoment P hu (HasSpectralGrowth.exponential P) 0
  convert hF.add (hY.mul hX) using 1
  · rfl
  · change spectralMoment P (spectralExponential P) 0 u * dy =
      a + (dy * spectralMoment P (spectralExponential P) 0 u + y * b)
    linear_combination -hCov

theorem spectralCurveHeight_strictMonoOn (P : Parameters) :
    StrictMonoOn (spectralCurveHeight P) (Ioo 0 P.gammaMinus) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    obtain ⟨dy, _, hd, _⟩ := spectralCurve_derivatives P hx
    exact hd.continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro x hx
    obtain ⟨dy, hp, hd, _⟩ := spectralCurve_derivatives P hx
    rwa [hd.deriv]

end

end SixVertexJams.Spectral
