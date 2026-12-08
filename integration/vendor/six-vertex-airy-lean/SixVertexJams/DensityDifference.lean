import SixVertexJams.ReferenceJets

/-!
# The difference of the two spectral densities

The squared reference-density bound gives an analytic integral across the
first freezing pole. This is the continuation underlying Lemma 3.8.
-/

namespace SixVertexJams.Spectral.Reference

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

theorem referenceDensity_le_tiltedDensity (P : Parameters) (x : ℝ) :
    referenceDensity P x ≤ tiltedDensity P 0 x := by
  have hcosh : Real.exp (gamma P * |x|) ≤ 2 * Real.cosh (gamma P * x) := by
    rw [← Real.cosh_abs (gamma P * x), abs_mul, abs_of_pos (gamma_pos P), Real.cosh_eq]
    linarith [Real.exp_pos (-(gamma P * |x|))]
  rw [referenceDensity, tiltedDensity]
  simp only [zero_mul, Real.exp_zero, one_mul]
  calc
    _ ≤ Real.exp (alpha P * x) / Real.exp (gamma P * |x|) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hcosh
    _ = _ := by
      rw [← Real.exp_sub]
      rfl

private def doubledParameters (P : Parameters) : Parameters where
  regime := if P.regime = .antiferroelectric then .antiferroelectric else .critical
  gammaMinus := 2 * P.gammaMinus
  gammaPlus := 2 * P.gammaPlus
  gammaMinus_pos := mul_pos (by norm_num) P.gammaMinus_pos
  gammaPlus_pos := mul_pos (by norm_num) P.gammaPlus_pos
  disordered_range := by
    intro h
    split at h <;> contradiction

private theorem baseMeasure_doubledParameters (P : Parameters) :
    baseMeasure (doubledParameters P) = baseMeasure P := by
  by_cases h : P.regime = .antiferroelectric <;> simp [doubledParameters, baseMeasure, h]

private theorem doubledParameters_ne_disordered (P : Parameters) :
    (doubledParameters P).regime ≠ .disordered := by
  unfold doubledParameters
  split <;> simp

private theorem tiltedDensity_doubledParameters (P : Parameters) (x : ℝ) :
    tiltedDensity (doubledParameters P) 0 x = tiltedDensity P 0 x ^ 2 := by
  unfold tiltedDensity
  simp only [zero_mul, Real.exp_zero, one_mul, doubledParameters]
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem integrable_tiltedDensity_doubledParameters (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus)) :
    Integrable (fun x => tiltedDensity (doubledParameters P) 0 x * Real.exp (u * x))
      (baseMeasure P) := by
  let Q := doubledParameters P
  have h := (integrable_momentMeasure_iff Q _).mp (integrable_exp_momentMeasure Q hu)
  rw [density_eq_tiltedDensity Q (doubledParameters_ne_disordered P),
    baseMeasure_doubledParameters P] at h
  exact h

/-- The product of a tilt and the squared reference density is integrable
on a strip twice as wide as the one in (2.30). -/
theorem integrable_exp_mul_referenceDensity_sq (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus)) :
    Integrable (fun x => referenceDensity P x ^ 2 * Real.exp (u * x)) (baseMeasure P) := by
  apply (integrable_tiltedDensity_doubledParameters P hu).mono'
  · exact ((measurable_referenceDensity P).pow_const 2 |>.mul (by fun_prop)).aestronglyMeasurable
  · refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
      tiltedDensity_doubledParameters]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact pow_le_pow_left₀ (referenceDensity_pos P x).le (referenceDensity_le_tiltedDensity P x) _

/-- The signed density used on the right of (3.9). -/
def densityDifference (P : Parameters) (x : ℝ) : ℝ :=
  density P x - referenceDensity P x

theorem measurable_densityDifference (P : Parameters) : Measurable (densityDifference P) :=
  (measurable_density P).sub (measurable_referenceDensity P)

theorem integrable_densityDifference_tilt (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus)) :
    Integrable (fun x => densityDifference P x * Real.exp (u * x)) (baseMeasure P) := by
  apply ((integrable_exp_mul_referenceDensity_sq P hu).const_mul 2).mono'
  · exact ((measurable_densityDifference P).mul (by fun_prop)).aestronglyMeasurable
  · refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_density_sub_reference_le_sq P x) (Real.exp_pos _).le

private def differencePartDensity (P : Parameters) (sign : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max (sign * densityDifference P x) 0)

private def differencePartMeasure (P : Parameters) (sign : ℝ) : Measure ℝ :=
  (baseMeasure P).withDensity (differencePartDensity P sign)

private theorem measurable_differencePartDensity (P : Parameters) (sign : ℝ) :
    Measurable (differencePartDensity P sign) :=
  ((measurable_const.mul (measurable_densityDifference P)).max measurable_const).ennreal_ofReal

private theorem toReal_differencePartDensity (P : Parameters) (sign x : ℝ) :
    (differencePartDensity P sign x).toReal = max (sign * densityDifference P x) 0 :=
  ENNReal.toReal_ofReal (le_max_right _ _)

private theorem integrable_exp_differencePartMeasure (P : Parameters) {u sign : ℝ}
    (hs : |sign| ≤ 1) (hu : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus)) :
    Integrable (fun x => Real.exp (u * x)) (differencePartMeasure P sign) := by
  rw [differencePartMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_differencePartDensity P sign) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [toReal_differencePartDensity, smul_eq_mul]
  refine (integrable_densityDifference_tilt P hu).mono ?_ ?_
  · exact (((measurable_const.mul (measurable_densityDifference P)).max
      measurable_const).mul (by fun_prop)).aestronglyMeasurable
  · refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le),
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply max_le _ (abs_nonneg _)
    calc
      sign * densityDifference P x ≤ |sign * densityDifference P x| := le_abs_self _
      _ ≤ |densityDifference P x| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hs

/-- Laplace transform of the signed correction between the two weights. -/
def densityDifferenceLaplace (P : Parameters) (u : ℝ) : ℝ :=
  ∫ x, densityDifference P x * Real.exp (u * x) ∂baseMeasure P

private theorem densityDifferenceLaplace_eq_sub (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus)) :
    densityDifferenceLaplace P u =
      mgf id (differencePartMeasure P 1) u - mgf id (differencePartMeasure P (-1)) u := by
  have hInt (s : ℝ) (hs : |s| ≤ 1) :
      Integrable (fun x => max (s * densityDifference P x) 0 * Real.exp (u * x)) (baseMeasure P) := by
    have h := integrable_exp_differencePartMeasure P hs hu
    rw [differencePartMeasure, integrable_withDensity_iff_integrable_smul'
      (measurable_differencePartDensity P s) (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    simpa only [toReal_differencePartDensity, smul_eq_mul] using h
  unfold densityDifferenceLaplace mgf
  simp_rw [id_eq, differencePartMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_differencePartDensity P _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), toReal_differencePartDensity, smul_eq_mul]
  rw [← integral_sub (hInt 1 (by norm_num)) (hInt (-1) (by norm_num))]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [one_mul, neg_one_mul, ← sub_mul]
  by_cases h : 0 ≤ densityDifference P x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · have hn := le_of_not_ge h
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]

/-- The signed correction is real analytic even when the spectral kernel
and the reference kernel individually encounter the first freezing pole. -/
theorem analyticAt_densityDifferenceLaplace (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus)) :
    AnalyticAt ℝ (densityDifferenceLaplace P) u := by
  have hPart (s : ℝ) (hs : |s| ≤ 1) :
      AnalyticAt ℝ (mgf id (differencePartMeasure P s)) u := by
    apply analyticAt_mgf
    exact interior_maximal (t := Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus))
      (fun _ h => integrable_exp_differencePartMeasure P hs h) isOpen_Ioo hu
  apply ((hPart 1 (by norm_num)).sub (hPart (-1) (by norm_num))).congr
  exact (isOpen_Ioo.eventually_mem hu).mono fun _ h => (densityDifferenceLaplace_eq_sub P h).symm

theorem densityDifferenceLaplace_eq_mgf_sub (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    densityDifferenceLaplace P u =
      P.kernel u - mgf id (referenceMeasure P) u := by
  rw [← mgf_momentMeasure P hu, mgf, mgf, integral_momentMeasure, integral_referenceMeasure]
  simp only [id_eq]
  have hμ := (integrable_momentMeasure_iff P _).mp (integrable_exp_momentMeasure P hu)
  have hRef := (integrable_referenceMeasure_iff P _).mp (integrable_exp_referenceMeasure P hu)
  rw [← integral_sub hμ hRef]
  apply integral_congr_ae
  exact .of_forall fun x => by simp [densityDifference, smul_eq_mul, sub_mul]

theorem analyticAt_spectralSine (r : Regime) (x : ℝ) :
    AnalyticAt ℝ (sine r) x := by
  cases r with
  | critical => exact analyticAt_id
  | disordered => exact Real.analyticAt_sin
  | antiferroelectric =>
    change AnalyticAt ℝ Real.sinh x
    rw [show Real.sinh = (Real.exp - Real.exp ∘ (-id)) / (fun _ : ℝ => (2 : ℝ)) by
      funext y
      exact Real.sinh_eq y]
    have hDen : AnalyticAt ℝ (fun _ : ℝ => (2 : ℝ)) x := analyticAt_const
    exact (analyticAt_rexp.sub (analyticAt_rexp.comp analyticAt_id.neg)).div
      hDen (by norm_num)

/-- The difference of the two spectral kernels agrees with the analytic
signed-density integral even past the shared pole. The reference kernel
is specified by an analytic numerator and denominator that agree with its
Laplace transform on the original strip. -/
theorem densityDifferenceLaplace_eq_kernels (P : Parameters) {R D : ℝ → ℝ}
    (hR : ∀ u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus), AnalyticAt ℝ R u)
    (hD : ∀ u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus), AnalyticAt ℝ D u)
    (hMatch : ∀ u ∈ Ioo (-P.gammaPlus) P.gammaMinus,
      D u * mgf id (referenceMeasure P) u = R u)
    {u : ℝ} (hu : u ∈ Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus))
    (hCell : P.aAt u * P.bAt u ≠ 0) (hDenom : D u ≠ 0) :
    densityDifferenceLaplace P u = P.kernel u - R u / D u := by
  let A (x : ℝ) := P.aAt x * P.bAt x
  let wide := Ioo (-(2 * P.gammaPlus)) (2 * P.gammaMinus)
  have hA (x : ℝ) : AnalyticAt ℝ A x := by
    apply AnalyticAt.mul
    · exact (analyticAt_spectralSine _ _).comp (analyticAt_const.sub analyticAt_id)
    · exact (analyticAt_spectralSine _ _).comp (analyticAt_const.add analyticAt_id)
  have hLeft : AnalyticOnNhd ℝ (fun x => A x * D x * densityDifferenceLaplace P x) wide :=
    fun x hx => ((hA x).mul (hD x hx)).mul (analyticAt_densityDifferenceLaplace P hx)
  have hRight : AnalyticOnNhd ℝ (fun x => P.c * D x - A x * R x) wide :=
    fun x hx => (analyticAt_const.mul (hD x hx)).sub ((hA x).mul (hR x hx))
  have hWideZero : 0 ∈ wide := by
    exact ⟨neg_lt_zero.mpr (mul_pos (by norm_num) P.gammaPlus_pos),
      mul_pos (by norm_num) P.gammaMinus_pos⟩
  have hZero : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨neg_lt_zero.mpr P.gammaPlus_pos, P.gammaMinus_pos⟩
  have hNear : (fun x => A x * D x * densityDifferenceLaplace P x) =ᶠ[𝓝 0]
      fun x => P.c * D x - A x * R x := by
    filter_upwards [isOpen_Ioo.eventually_mem hZero] with x hx
    have hAne : A x ≠ 0 := mul_ne_zero (P.aAt_pos hx).ne' (P.bAt_pos hx).ne'
    have hK : A x * P.kernel x = P.c := by
      rw [mul_comm, Parameters.kernel]
      exact div_mul_cancel₀ _ hAne
    rw [densityDifferenceLaplace_eq_mgf_sub P hx, mul_sub,
      mul_right_comm (A x) (D x) (P.kernel x), hK, mul_assoc, hMatch x hx]
  have hAll := hLeft.eqOn_of_preconnected_of_eventuallyEq hRight
    (convex_Ioo _ _).isPreconnected hWideZero hNear hu
  have hK : A u * P.kernel u = P.c := by
    rw [mul_comm, Parameters.kernel]
    exact div_mul_cancel₀ _ hCell
  have hRef : D u * (R u / D u) = R u := by
    rw [mul_comm (D u), div_mul_cancel₀ _ hDenom]
  refine mul_left_cancel₀ (show A u * D u ≠ 0 from mul_ne_zero hCell hDenom) ?_
  calc
    _ = P.c * D u - A u * R u := hAll
    _ = A u * D u * (P.kernel u - R u / D u) := by
      rw [mul_sub, mul_right_comm (A u) (D u) (P.kernel u), hK, mul_assoc (A u), hRef]

end

end SixVertexJams.Spectral.Reference
