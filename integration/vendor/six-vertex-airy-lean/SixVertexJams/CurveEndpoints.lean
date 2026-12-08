import AHMeasureCompat
import SixVertexJams.CurveRanges

/-!
# The endpoints of the arctic curve

Bounded spectral moments are analytic through the origin. The exact
row-walk formulas and anti-diagonal reflection give the endpoint limits.
-/

namespace SixVertexJams.Spectral

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

private theorem analyticAt_iteratedDeriv {f : ℝ → ℝ} {u : ℝ}
    (hf : AnalyticAt ℝ f u) (n : ℕ) :
    AnalyticAt ℝ (iteratedDeriv n f) u := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem analyticAt_spectralMoment_of_bounded (P : Parameters)
    {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {u : ℝ} (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    AnalyticAt ℝ (spectralMoment P f n) u := by
  let μ := momentMeasure P
  let ν := μ.withDensity (fun x => ENNReal.ofReal (f x))
  have hν (v : ℝ) (hv : v ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
      Integrable (fun x => Real.exp (v * x)) ν := by
    unfold ν
    rw [integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
    refine (integrable_exp_momentMeasure P hv).mono' (hf.mul (by fun_prop)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h0 x) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (h1 x)
  have hInt (v : ℝ) (hv : v ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
      v ∈ interior (integrableExpSet id ν) :=
    interior_maximal (t := Ioo (-P.gammaPlus) P.gammaMinus) (fun x hx => hν x hx) isOpen_Ioo hv
  have he : (fun v => iteratedDeriv n (mgf id ν) v / P.kernel v) =ᶠ[𝓝 u]
      spectralMoment P f n := by
    filter_upwards [isOpen_Ioo.eventually_mem hu] with v hv
    rw [iteratedDeriv_mgf (hInt v hv) n, spectralMoment, integral_spectralProbability P hv]
    congr 1
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [ENNReal.toReal_ofReal (h0 x), id_eq, smul_eq_mul]
    ring
  exact ((analyticAt_iteratedDeriv (analyticAt_mgf (hInt u hu)) n).div
    (analyticAt_kernel_of_mem_strip P hu) (P.kernel_pos hu).ne').congr he

private theorem analyticAt_secantMoment (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    AnalyticAt ℝ (spectralMoment P (secantPayoff P) n) u :=
  analyticAt_spectralMoment_of_bounded P (continuous_secantPayoff P).measurable
    (fun x => (secantPayoff_pos_lt_one P x).1.le) (fun x => (secantPayoff_pos_lt_one P x).2.le) hu n

private theorem analyticAt_constOneMoment (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    AnalyticAt ℝ (spectralMoment P (fun _ => 1) n) u :=
  analyticAt_spectralMoment_of_bounded P measurable_const (fun _ => zero_le_one)
    (fun _ => le_rfl) hu n

private theorem zero_mem_strip (P : Parameters) : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨neg_lt_zero.mpr P.gammaPlus_pos, P.gammaMinus_pos⟩

/-- The limit of the second derivative of the free-energy candidate at the south boundary. -/
theorem tendsto_secantMeanDerivativeAtTilt_zero (P : Parameters) :
    Tendsto (secantMeanDerivativeAtTilt P) (𝓝[>] 0)
      (𝓝 (momentCovariance P (secantPayoff P) 0 / P.kernel 0)) := by
  have h := zero_mem_strip P
  have hf : AnalyticAt ℝ (momentCovariance P (secantPayoff P)) 0 :=
    (analyticAt_secantMoment P h 1).sub
      ((analyticAt_constOneMoment P h 1).mul (analyticAt_secantMoment P h 0))
  have hC := (hf.div (analyticAt_kernel_of_mem_strip P h) (P.kernel_pos h).ne').continuousAt
  exact hC.tendsto.comp
    ((BoundaryTransform.tendsto_spectralInverse_at_zero P).mono_right nhdsWithin_le_nhds)

private theorem tendsto_rowVariance_inv_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun u => (rowVariance q u)⁻¹) (𝓝 0) (𝓝 0) := by
  let f (u : ℝ) := (Real.exp u - 1) ^ 2 * (Real.exp u - 1 + q) ^ 2
  let g (u : ℝ) := q * Real.exp u * (Real.exp u ^ 2 + q - 1)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0 ≠ 0 := by
    simp only [g, Real.exp_zero, mul_one, one_pow]
    have : 1 + q - 1 = q := by ring
    rw [this]
    exact mul_ne_zero hq.ne' hq.ne'
  have hEq : (fun u => (rowVariance q u)⁻¹) = fun u => f u / g u := by
    funext u
    change (g u / f u)⁻¹ = f u / g u
    exact inv_div _ _
  rw [hEq]
  have hT := (hf.continuousAt (x := 0)).div hg.continuousAt hg0
  simpa only [Pi.div_apply, f, Real.exp_zero, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, zero_div] using! hT.tendsto

private theorem tendsto_rowSlope_div_rowVariance_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun u => rowSlope q u / rowVariance q u) (𝓝[>] 0) (𝓝 0) := by
  let f (u : ℝ) := (Real.exp u - 1) * (Real.exp u - 1 + q)
  let g (u : ℝ) := Real.exp u ^ 2 + q - 1
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0 ≠ 0 := by
    simp only [g, Real.exp_zero, one_pow]
    linarith
  have hEq : (fun u => f u / g u) =ᶠ[𝓝[>] 0] fun u => rowSlope q u / rowVariance q u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hPos : 0 < u := hu
    have hx := sub_pos.mpr (Real.one_lt_exp_iff.mpr hPos)
    have hd : Real.exp u ^ 2 + q - 1 ≠ 0 := by
      have he := Real.exp_pos u
      nlinarith [sq_nonneg (Real.exp u - 1)]
    unfold rowSlope rowVariance f g
    field_simp [hq.ne', Real.exp_ne_zero, hx.ne', (add_pos hx hq).ne', hd]
  have hT := ((hf.continuousAt (x := 0)).div hg.continuousAt hg0).tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  exact (by simpa only [Pi.div_apply, f, Real.exp_zero, sub_self, zero_mul, zero_div] using! hT :
    Tendsto (fun u => f u / g u) (𝓝[>] 0) (𝓝 0)).congr' hEq

theorem tendsto_curveHeightAtTilt_zero (P : Parameters) :
    Tendsto (curveHeightAtTilt P) (𝓝[>] 0) (𝓝 0) := by
  let q := ((P.weights.c / P.weights.b) ^ (2 : ℕ))
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hv := (tendsto_rowVariance_inv_zero hq).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have he := (tendsto_secantMeanDerivativeAtTilt_zero P).mul hv
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← div_eq_mul_inv]
  exact (curveHeightAtTilt_eq_arcticHeight P (show 0 < u from hu)).symm

/-- The lower endpoint abscissa in Proposition 3.12. -/
def lowerEndpointAbscissa (P : Parameters) : ℝ :=
  spectralMoment P (secantPayoff P) 0 0

theorem tendsto_curveAbscissaAtTilt_zero (P : Parameters) :
    Tendsto (curveAbscissaAtTilt P) (𝓝[>] 0) (𝓝 (lowerEndpointAbscissa P)) := by
  let q := ((P.weights.c / P.weights.b) ^ (2 : ℕ))
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hD := (tendsto_secantMeanDerivativeAtTilt_zero P).mul
    (tendsto_rowSlope_div_rowVariance_zero hq)
  rw [mul_zero] at hD
  have hM : Tendsto (secantMeanAtTilt P) (𝓝[>] 0) (𝓝 (lowerEndpointAbscissa P)) :=
    (analyticAt_secantMoment P (zero_mem_strip P) 0).continuousAt.tendsto.comp
      ((BoundaryTransform.tendsto_spectralInverse_at_zero P).mono_right nhdsWithin_le_nhds)
  have hT := hM.add hD
  rw [add_zero] at hT
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hPos : 0 < u := hu
  rw [curveAbscissaAtTilt_eq_arcticAbscissa P hPos, arcticAbscissa, tangentLine, arcticHeight]
  ring

theorem lowerEndpointAbscissa_pos_lt_one (P : Parameters) :
    0 < lowerEndpointAbscissa P ∧ lowerEndpointAbscissa P < 1 := by
  let μ := spectralProbability P 0
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_spectralProbability P (zero_mem_strip P)
  let f := secantPayoff P
  have hPos (x : ℝ) : 0 < f x := (secantPayoff_pos_lt_one P x).1
  have hLt (x : ℝ) : f x < 1 := (secantPayoff_pos_lt_one P x).2
  have hf : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_secantPayoff P).aestronglyMeasurable ?_
    exact .of_forall fun x => by rw [Real.norm_of_nonneg (hPos x).le]; exact (hLt x).le
  have hg : Integrable (fun x => 1 - f x) μ := (integrable_const (1 : ℝ)).sub hf
  have hgPos (x : ℝ) : 0 < 1 - f x := sub_pos.mpr (hLt x)
  have hOne : Function.support f = Set.univ := by ext x; simp [(hPos x).ne']
  have hTwo : Function.support (fun x => 1 - f x) = Set.univ := by
    ext x
    simp [(hgPos x).ne']
  have hp := (integral_pos_iff_support_of_nonneg (fun x => (hPos x).le) hf).2 (by simp [hOne])
  have hq := (integral_pos_iff_support_of_nonneg (fun x => (hgPos x).le) hg).2 (by simp [hTwo])
  rw [integral_sub (integrable_const (1 : ℝ)) hf] at hq
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hq
  change 0 < (∫ x, x ^ 0 * f x ∂μ) ∧ (∫ x, x ^ 0 * f x ∂μ) < 1
  simpa only [pow_zero, one_mul] using And.intro hp (sub_pos.mp hq)

private theorem tendsto_rowEnergy_atTop_zeroRight {q : ℝ} (hq : 0 < q) :
    Tendsto (rowEnergy q) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hE : Tendsto (fun u => Real.exp u - 1) atTop atTop :=
      by simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right _ (-1 : ℝ) Real.tendsto_exp_atTop
    have hInv := hE.inv_tendsto_atTop.const_mul q
    have hArg : Tendsto (fun u => 1 + q / (Real.exp u - 1)) atTop (𝓝 1) := by
      simpa only [div_eq_mul_inv, Pi.inv_apply, add_zero, mul_zero] using! hInv.const_add (1 : ℝ)
    simpa only [rowEnergy, Function.comp_def, Real.log_one] using!
      (Real.continuousAt_log one_ne_zero).tendsto.comp hArg
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hu => rowEnergy_pos hq hu

theorem tendsto_curveAtTilt_atTop_of_reflection (P : Parameters)
    (hRef : ∀ l, 0 < l →
      curveAbscissaAtTilt P (rowFreeEnergy P.weights l) = 1 - curveHeightAtTilt P l ∧
      curveHeightAtTilt P (rowFreeEnergy P.weights l) = 1 - curveAbscissaAtTilt P l) :
    Tendsto (curveAbscissaAtTilt P) atTop (𝓝 1) ∧
      Tendsto (curveHeightAtTilt P) atTop (𝓝 (1 - lowerEndpointAbscissa P)) := by
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  constructor
  · have he := ((tendsto_curveHeightAtTilt_zero P).comp
      (tendsto_rowEnergy_atTop_zeroRight hq)).const_sub (1 : ℝ)
    rw [sub_zero] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hp : 0 < rowFreeEnergy P.weights u := rowEnergy_pos hq hu
    have h := (hRef _ hp).1
    rw [rowFreeEnergy_eq_rowEnergy, rowEnergy_involution hq hu] at h
    exact h.symm
  · have he := ((tendsto_curveAbscissaAtTilt_zero P).comp
      (tendsto_rowEnergy_atTop_zeroRight hq)).const_sub (1 : ℝ)
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hp : 0 < rowFreeEnergy P.weights u := rowEnergy_pos hq hu
    have h := (hRef _ hp).2
    rw [rowFreeEnergy_eq_rowEnergy, rowEnergy_involution hq hu] at h
    exact h.symm

theorem tendsto_continuous_curveAbscissaAtTilt_atTop (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) : Tendsto (curveAbscissaAtTilt P) atTop (𝓝 1) :=
  (tendsto_curveAtTilt_atTop_of_reflection P (fun _ hl => continuous_curveAtTilt_reflection P hr hl)).1

theorem tendsto_continuous_curveHeightAtTilt_atTop (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) :
    Tendsto (curveHeightAtTilt P) atTop (𝓝 (1 - lowerEndpointAbscissa P)) :=
  (tendsto_curveAtTilt_atTop_of_reflection P (fun _ hl => continuous_curveAtTilt_reflection P hr hl)).2

end

end SixVertexJams.Spectral
