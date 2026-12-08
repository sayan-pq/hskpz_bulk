import SixVertexJams.ProbeUniformIntegrability
import SixVertexJams.ContinuumProbeWindow
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Passing normalization through weak convergence and localization
-/

namespace SixVertexJams.Probe

open MeasureTheory Set Filter Spectral
open scoped ENNReal Topology BigOperators

noncomputable section

theorem integral_normalizedRejectionValue (P : Parameters) (n : ℕ) (u k : ℝ) :
    (∫ σ, normalizedRejectionValue P u k σ
      ∂Configuration.probabilityMeasure P.weights (n + 1)) =
      Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k) *
        meanRejectionTransform P.weights n u k := by
  unfold Configuration.probabilityMeasure
  rw [PMF.integral_eq_sum, meanRejectionTransform, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Configuration.probabilityPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (σ.probability_pos P.weights).le, normalizedRejectionValue, smul_eq_mul]
  ring

/-- The normalized finite expectation in Theorem 3.10(ii) tends to one
whenever the probe tilt tends to zero. -/
theorem tendsto_integral_normalizedRejectionValue (P : Parameters) (J : Set ℝ)
    (hJ : IsCompact J) (hPos : J ⊆ Ioi 0) {N : ℕ → ℕ} {u k : ℕ → ℝ}
    (hU : ∀ᶠ n in atTop, u n ∈ J) (hk : Tendsto k atTop (𝓝 0)) :
    Tendsto (fun n => ∫ σ, normalizedRejectionValue P (u n) (k n) σ
      ∂Configuration.probabilityMeasure P.weights (N n + 1)) atTop (𝓝 1) := by
  obtain ⟨k₀, C, hk₀, hC, _, h⟩ := arctic_meanRejection_small_probe P J hJ hPos
  have hSmall : ∀ᶠ n in atTop, |k n| < k₀ := (hk.abs).eventually_lt_const (by simpa using hk₀)
  have hB : Tendsto (fun n => C * |k n|) atTop (𝓝 0) := by simpa using hk.abs.const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hU, hSmall, hB.eventually_lt_const hε] with n hn hu hεn
  rw [Real.dist_eq, integral_normalizedRejectionValue]
  exact (h (N n) (u n) (k n) hn hu).trans_lt hεn

private theorem integral_nonneg_le_sqrt_secondMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (h₀ : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M)
    (hSq : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal M) :
    (∫ x, f x ∂μ) ≤ Real.sqrt M := by
  have hs : Integrable (fun x => f x ^ 2) μ := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg (f x))]
    exact hSq.trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable f μ := by
    apply ((integrable_const (1 : ℝ)).add hs).mono' hf.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (h₀ x)]
    change f x ≤ 1 + f x ^ 2
    nlinarith only [sq_nonneg (f x - 1 / 2)]
  let m := ∫ x, f x ∂μ
  have hInt : (∫ x, f x ^ 2 ∂μ) ≤ M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun x => sq_nonneg (f x))] at hSq
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hSq
  have hCenter (x : X) : (f x - m) ^ 2 = (f x ^ 2 - (2 * m) * f x) + m ^ 2 := by ring
  have hNonneg : 0 ≤ (∫ x, (f x - m) ^ 2 ∂μ) := integral_nonneg fun x => sq_nonneg _
  simp_rw [hCenter] at hNonneg
  change 0 ≤ (∫ x, ((fun y => f y ^ 2) - fun y => (2 * m) * f y) x +
    (fun _ : X => m ^ 2) x ∂μ) at hNonneg
  rw [integral_add (hs.sub (hi.const_mul _)) (integrable_const _)] at hNonneg
  simp only [Pi.sub_apply] at hNonneg
  rw [integral_sub hs (hi.const_mul _), integral_const_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hNonneg
  have hm : 0 ≤ m := integral_nonneg h₀
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - (2 * m) * m + m ^ 2 at hNonneg
  apply (sq_le_sq₀ hm (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hM]
  nlinarith only [hInt, hNonneg]

/-- Expected difference between the normalized rejection value and the
cut-restricted maximum, from full and exterior second moments. -/
theorem integral_normalizedProbeValue_error_le (P : Parameters) {n : ℕ} {u k : ℝ}
    (hu : 0 < u) (hk : 0 ≤ k) (S : Finset (Fin (n + 1))) (hS : S.Nonempty)
    (hOut : Sᶜ.Nonempty) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hFull : (∫⁻ σ, (normalizedProbeValue P hu k σ Finset.univ Finset.univ_nonempty) ^ 2
      ∂Configuration.probabilityMeasure P.weights (n + 1)) ≤ ENNReal.ofReal M)
    (hOuter : (∫⁻ σ, (normalizedProbeValue P hu k σ Sᶜ hOut) ^ 2
      ∂Configuration.probabilityMeasure P.weights (n + 1)) ≤ ENNReal.ofReal B) :
    |(∫ σ, normalizedRejectionValue P u k σ ∂Configuration.probabilityMeasure P.weights (n+1)) -
     (∫ σ, (normalizedProbeValue P hu k σ S hS).toReal
      ∂Configuration.probabilityMeasure P.weights (n + 1))| ≤
      (1 - Real.exp (-k)) * Real.sqrt M + Real.sqrt B := by
  let μ := Configuration.probabilityMeasure P.weights (n + 1)
  let F (σ : Configuration (n + 1)) := normalizedRejectionValue P u k σ
  let G (σ : Configuration (n + 1)) := (normalizedProbeValue P hu k σ S hS).toReal
  let A (σ : Configuration (n + 1)) := (normalizedProbeValue P hu k σ Finset.univ Finset.univ_nonempty).toReal
  let B' (σ : Configuration (n + 1)) := (normalizedProbeValue P hu k σ Sᶜ hOut).toReal
  let R := 1 - Real.exp (-k)
  have hR : 0 ≤ R := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk))
  have hdom (X : Finset (Fin (n + 1))) (hX : X.Nonempty) (L : ℝ)
      (hL : 0 ≤ L) (h : (∫⁻ σ, (normalizedProbeValue P hu k σ X hX) ^ 2 ∂μ) ≤ ENNReal.ofReal L) :
      (∫ σ, (normalizedProbeValue P hu k σ X hX).toReal ∂μ) ≤ Real.sqrt L := by
    apply integral_nonneg_le_sqrt_secondMoment μ (measurable_of_countable _) (fun _ => ENNReal.toReal_nonneg) hL
    refine (lintegral_mono fun σ => ?_).trans h
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le _
  have hI (f : Configuration (n + 1) → ℝ) : Integrable f μ := Integrable.of_finite
  calc
    _ = |∫ σ, F σ - G σ ∂μ| := by rw [integral_sub (hI F) (hI G)]
    _ ≤ ∫ σ, |F σ - G σ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ σ, R * A σ + B' σ ∂μ :=
      integral_mono (hI _) (hI _) (fun σ => normalizedRejectionValue_error_le P hu hk σ S hS hOut)
    _ = R * (∫ σ, A σ ∂μ) + (∫ σ, B' σ ∂μ) := by
      rw [integral_add ((hI A).const_mul _) (hI B'), integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hdom _ _ _ hM hFull) hR) (hdom _ _ _ hB hOuter)

set_option maxHeartbeats 1000000 in
private theorem truncatedContinuumProbe_monotone_nat (ν : Measure ContinuousPath) (r : ℝ) :
    Monotone (fun (T : ℕ) f => truncatedContinuumProbe ν r T f) := by
  intro T U h f
  unfold truncatedContinuumProbe
  apply mul_le_mul_left'
  apply lintegral_mono
  intro B
  rw [truncatedContinuumProbeSup_eq _ (Nat.cast_nonneg T), truncatedContinuumProbeSup_eq _ (Nat.cast_nonneg U)]
  apply iSup_le
  intro t
  have hTU : (T : ℝ) ≤ U := Nat.cast_le.mpr h
  let z : Icc (-(U : ℝ)) U := ⟨t.val, ⟨(neg_le_neg hTU).trans t.prop.1, t.prop.2.trans hTU⟩⟩
  exact le_iSup (fun s : Icc (-(U : ℝ)) U => continuumProbeAt r f B s) z

/-- Monotone exhaustion in both path expectations in Lemma 6.8. -/
theorem lintegral_continuumProbe_eq_iSup (μ ν : Measure ContinuousPath) [SFinite ν] (r : ℝ) :
    (∫⁻ f, continuumProbe ν r f ∂μ) = ⨆ T : ℕ, ∫⁻ f, truncatedContinuumProbe ν r T f ∂μ := by
  have hM (T : ℕ) : Measurable (truncatedContinuumProbe ν r T) :=
    measurable_const.mul ((measurable_truncatedContinuumProbeSup r T).lintegral_prod_right (ν := ν))
  calc
    _ = ∫⁻ f, ⨆ T : ℕ, truncatedContinuumProbe ν r T f ∂μ :=
      lintegral_congr fun f => (truncatedContinuumProbe_iSup ν r f).symm
    _ = _ := lintegral_iSup hM (truncatedContinuumProbe_monotone_nat ν r)

/-- The Gaussian localization error vanishes when the window is removed. -/
theorem lintegral_continuumProbe_eq_one_of_window_error (μ ν : Measure ContinuousPath) [SFinite ν]
    (r : ℝ) {K d : ℝ} (hd : 0 < d)
    (hTop : ∀ᶠ T : ℕ in atTop, (∫⁻ f, truncatedContinuumProbe ν r T f ∂μ) ≠ ∞)
    (hError : ∀ᶠ T : ℕ in atTop, |(∫⁻ f, truncatedContinuumProbe ν r T f ∂μ).toReal - 1| ≤
      K * Real.exp (-d * (T : ℝ) ^ 2)) :
    (∫⁻ f, continuumProbe ν r f ∂μ) = 1 := by
  let A (T : ℕ) := ∫⁻ f, truncatedContinuumProbe ν r T f ∂μ
  have hAtTop : Tendsto (fun T : ℕ => d * (T : ℝ) ^ 2) atTop atTop := by
    apply (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop |>.const_mul_atTop hd
  have hE : Tendsto (fun T : ℕ => K * Real.exp (-d * (T : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hAtTop).const_mul K
  have hA : Tendsto (fun T => (A T).toReal) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hE.eventually_lt_const hε, hError] with T hT hET
    rw [Real.dist_eq]
    exact hET.trans_lt hT
  have hL : Tendsto A atTop (𝓝 1) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA
    rw [ENNReal.ofReal_one] at h
    apply h.congr'
    filter_upwards [hTop] with T hT
    exact ENNReal.ofReal_toReal hT
  have hMono : Monotone A := fun _ _ h => lintegral_mono (truncatedContinuumProbe_monotone_nat ν r h)
  rw [lintegral_continuumProbe_eq_iSup]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hMono) hL

end

end SixVertexJams.Probe
