import AHMeasureCompat
import SixVertexJams.CurveAtTilt

/-!
# The range of the arctic coordinates

Strict covariance of the secant payoff and a nonconstant spectral
sample gives positive height. Reflection then gives the upper bounds
and shows that the curve stays on the southeast side of the diagonal.
-/

namespace SixVertexJams.Spectral

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

theorem strictMono_secantPayoff (P : Parameters) : StrictMono (secantPayoff P) := by
  intro x y hxy
  exact strictAntiOn_powerSecant (spectralBeta_gt_one P)
    (show spectralExponential P y ∈ Ioi 0 from Real.exp_pos _)
    (show spectralExponential P x ∈ Ioi 0 from Real.exp_pos _)
    (strictAnti_spectralExponential P hxy)

private theorem spectralProbability_not_ae_point (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (m : ℝ) :
    ¬ (∀ᵐ x ∂spectralProbability P u, x = m) := by
  intro h
  have hB := base_ae_of_spectralProbability_ae hu h
  by_cases hr : P.regime = .antiferroelectric
  · have hMeas : MeasurableSet {x : ℝ | x = m} := measurableSet_singleton m
    rw [baseMeasure, if_pos hr, Measure.ae_ennreal_smul_measure_iff (by norm_num),
      ae_map_iff measurable_evenSite.aemeasurable hMeas, Measure.ae_count_iff] at hB
    have h := (hB 0).trans (hB 1).symm
    norm_num [evenSite] at h
  · rw [baseMeasure, if_neg hr] at hB
    have hAll : (fun x : ℝ => x) = (fun _ => m) := Measure.eq_of_ae_eq hB continuous_id continuous_const
    have h₀ := congrFun hAll 0
    have h₁ := congrFun hAll 1
    linarith

private theorem covariance_id_strictMono_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : StrictMono f)
    (hId : Integrable id μ) (hF : Integrable f μ) (hBoth : Integrable (fun x => x * f x) μ)
    (hNot : ∀ m : ℝ, ¬(∀ᵐ x ∂μ, x = m)) :
    0 < covariance id f μ := by
  let m := ∫ x, x ∂μ
  let c := f m
  let G (x : ℝ) := (x - m) * (f x - c)
  let A (x : ℝ) := x * f x
  let B (x : ℝ) := x * c
  let C (x : ℝ) := m * f x
  let D (_ : ℝ) := m * c
  have hA : Integrable A μ := hBoth
  have hB : Integrable B μ := hId.mul_const c
  have hC : Integrable C μ := hF.const_mul m
  have hD : Integrable D μ := integrable_const _
  have hG : G = (A - B - C) + D := by
    funext x
    simp only [G, A, B, C, D, Pi.sub_apply, Pi.add_apply]
    ring
  have hInt : Integrable G μ := hG ▸ ((hA.sub hB).sub hC).add hD
  have hGEq : (∫ x, G x ∂μ) = covariance id f μ := by
    rw [covariance_eq_product_integral hId hF hBoth, hG]
    calc
      _ = (∫ x, (A - B - C) x ∂μ) + (∫ x, D x ∂μ) :=
        integral_add ((hA.sub hB).sub hC) hD
      _ = ((∫ x, (A - B) x ∂μ) - (∫ x, C x ∂μ)) + (∫ x, D x ∂μ) :=
        congrArg (· + (∫ x, D x ∂μ)) (integral_sub (hA.sub hB) hC)
      _ = _ := by
        have hAB : (∫ x, (A - B) x ∂μ) = (∫ x, A x ∂μ) - (∫ x, B x ∂μ) :=
          integral_sub hA hB
        rw [hAB]
        simp only [A, B, C, D, id_eq, integral_mul_const, integral_const_mul, integral_const,
          measureReal_univ_eq_one, one_smul]
        change _ - m * c - m * _ + m * c = _
        ring
  have hPos (x : ℝ) (hx : x ≠ m) : 0 < G x := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hf h))
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hf h))
  have hNN : 0 ≤ G := fun x => by
    by_cases h : x = m
    · simp [G, h]
    · exact (hPos x h).le
  rw [← hGEq]
  refine (integral_nonneg hNN).lt_of_ne' ?_
  intro heq
  apply hNot m
  filter_upwards [(integral_eq_zero_iff_of_nonneg hNN hInt).mp heq] with x hx
  by_contra h
  exact (hPos x h).ne' hx

theorem momentCovariance_secant_pos (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) : 0 < momentCovariance P (secantPayoff P) u := by
  have hStrip : u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hu.1, hu.2⟩
  letI : IsProbabilityMeasure (spectralProbability P u) :=
    isProbabilityMeasure_spectralProbability P hStrip
  rw [momentCovariance_eq_covariance P hu (HasSpectralGrowth.secantPayoff P)]
  apply covariance_id_strictMono_pos (strictMono_secantPayoff P) _ _ _
    (spectralProbability_not_ae_point P hStrip)
  · simpa only [pow_one, mul_one, id_eq] using!
      integrable_spectralMoment P hu (HasSpectralGrowth.const_one P) 1
  · simpa only [pow_zero, one_mul] using integrable_spectralMoment P hu (HasSpectralGrowth.secantPayoff P) 0
  · simpa only [pow_one] using integrable_spectralMoment P hu (HasSpectralGrowth.secantPayoff P) 1

theorem secantMeanAtTilt_pos_lt_one (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    0 < secantMeanAtTilt P lam ∧ secantMeanAtTilt P lam < 1 := by
  let u := P.inverse lam
  have hu : u ∈ Ioo 0 P.gammaMinus := P.inverse_mem_open hlam
  have hs : u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hu.1, hu.2⟩
  letI : IsProbabilityMeasure (spectralProbability P u) :=
    isProbabilityMeasure_spectralProbability P hs
  let f := secantPayoff P
  have hInt : Integrable f (spectralProbability P u) := by
    simpa only [pow_zero, one_mul] using integrable_spectralMoment P hu (HasSpectralGrowth.secantPayoff P) 0
  have hPos (x : ℝ) : 0 < f x := (secantPayoff_pos_lt_one P x).1
  have hPos' (x : ℝ) : 0 < 1 - f x := sub_pos.mpr (secantPayoff_pos_lt_one P x).2
  have hSupp : Function.support f = univ := by
    ext x
    simp [Function.mem_support, (hPos x).ne']
  have hSupp' : Function.support (fun x => 1 - f x) = univ := by
    ext x
    simp [Function.mem_support, (hPos' x).ne']
  have hInt' : Integrable (fun x => 1 - f x) (spectralProbability P u) :=
    (integrable_const (1 : ℝ)).sub hInt
  have hI := (integral_pos_iff_support_of_nonneg (fun x => (hPos x).le) hInt).2
    (by rw [hSupp, measure_univ]; exact zero_lt_one)
  have hI' := (integral_pos_iff_support_of_nonneg (fun x => (hPos' x).le) hInt').2
    (by rw [hSupp', measure_univ]; exact zero_lt_one)
  have hEq : (∫ x, 1 - f x ∂spectralProbability P u) =
      1 - ∫ x, f x ∂spectralProbability P u := by
    rw [integral_sub (integrable_const (1 : ℝ)) hInt]
    simp
  change 0 < (∫ x, x ^ 0 * f x ∂spectralProbability P u) ∧
    (∫ x, x ^ 0 * f x ∂spectralProbability P u) < 1
  simp only [pow_zero, one_mul]
  exact ⟨hI, sub_pos.mp (hEq ▸ hI')⟩

theorem curveHeightAtTilt_pos (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    0 < curveHeightAtTilt P lam := by
  have h := P.inverse_mem_open hlam
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (momentCovariance_secant_pos P h))
    (momentCovariance_exponential_neg P h)

theorem curveAbscissaAtTilt_identity (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    curveAbscissaAtTilt P lam =
      secantMeanAtTilt P lam + stepMean P.weights lam * curveHeightAtTilt P lam := by
  rw [curveAbscissaAtTilt_eq_arcticAbscissa P hlam]
  unfold arcticAbscissa tangentLine
  rw [← curveHeightAtTilt_eq_arcticHeight P hlam, stepMean_eq_rowSlope]

private theorem stepMean_at_complement_product (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    stepMean W (rowFreeEnergy W lam) * stepMean W lam = 1 := by
  have hq : 0 < (W.c / W.b) ^ (2 : ℕ) := pow_pos (div_pos W.c_pos W.b_pos) _
  have hLambda : 0 < rowFreeEnergy W lam := rowEnergy_pos hq hlam
  have hD := (hasDerivAt_rowFreeEnergy W hLambda).comp lam (hasDerivAt_rowFreeEnergy W hlam)
  have hEq : (fun x => rowFreeEnergy W (rowFreeEnergy W x)) =ᶠ[𝓝 lam] (fun x => x) := by
    filter_upwards [Ioi_mem_nhds hlam] with x hx
    exact rowEnergy_involution hq hx
  have he := (hD.congr_of_eventuallyEq hEq.symm).unique (hasDerivAt_id' lam)
  simpa only [neg_mul_neg] using he

theorem curveAtTilt_ranges_of_reflection (P : Parameters)
    (hRef : ∀ l, 0 < l →
      curveAbscissaAtTilt P (rowFreeEnergy P.weights l) = 1 - curveHeightAtTilt P l ∧
      curveHeightAtTilt P (rowFreeEnergy P.weights l) = 1 - curveAbscissaAtTilt P l)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < curveHeightAtTilt P lam ∧
      curveHeightAtTilt P lam < curveAbscissaAtTilt P lam ∧ curveAbscissaAtTilt P lam < 1 := by
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hLambda : 0 < rowFreeEnergy P.weights lam := rowEnergy_pos hq hlam
  have ⟨hXref, hYref⟩ := hRef lam hlam
  have hPos := curveHeightAtTilt_pos P hlam
  have hPosRef := curveHeightAtTilt_pos P hLambda
  have hLess (l : ℝ) (hl : 0 < l) (hv : 1 ≤ stepMean P.weights l) :
      curveHeightAtTilt P l < curveAbscissaAtTilt P l := by
    rw [curveAbscissaAtTilt_identity P hl]
    have he := (secantMeanAtTilt_pos_lt_one P hl).1
    linarith [mul_le_mul_of_nonneg_right hv (curveHeightAtTilt_pos P hl).le]
  refine ⟨hPos, ?_, by linarith⟩
  by_cases hv : 1 ≤ stepMean P.weights lam
  · exact hLess lam hlam hv
  · have h := stepMean_at_complement_product P.weights hlam
    have hSlope : 0 < stepMean P.weights (rowFreeEnergy P.weights lam) := rowSlope_pos hq hLambda
    have hvRef : 1 ≤ stepMean P.weights (rowFreeEnergy P.weights lam) := by
      have h' := mul_le_mul_of_nonneg_left (le_of_not_ge hv) hSlope.le
      linarith
    have href := hLess (rowFreeEnergy P.weights lam) hLambda hvRef
    rw [hXref, hYref] at href
    linarith

/-- The range and strict coordinate separation in Proposition 3.12, in D and C. -/
theorem continuous_curveAtTilt_ranges (P : Parameters) (hr : P.regime ≠ .antiferroelectric)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < curveHeightAtTilt P lam ∧
      curveHeightAtTilt P lam < curveAbscissaAtTilt P lam ∧ curveAbscissaAtTilt P lam < 1 :=
  curveAtTilt_ranges_of_reflection P (fun _ hl => continuous_curveAtTilt_reflection P hr hl) hlam

end

end SixVertexJams.Spectral
