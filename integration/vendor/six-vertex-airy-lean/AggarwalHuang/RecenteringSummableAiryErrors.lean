import AHPortCompat
import AggarwalHuang.AiryRankTails
import AggarwalHuang.RecenteringBridgeLimit
import Mathlib.Analysis.PSeries

/-!
# Summable errors of the bottom Airy reference line

The fixed positive thresholds needed for convergence of the affine
coefficients in Section 20.1 follow from the Airy count variance bound.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem airyReferenceHeight_eq_classicalDepth (i : ℕ) (t : ℝ) :
    airyReferenceHeight i t = (-t^2 - airyClassicalDepth i) / Real.sqrt 2 := by
  have h2 : 0 < (2:ℝ) := by norm_num
  have h3 : 0 ≤ 3 * Real.pi := by positivity
  have hi : 0 ≤ (i : ℝ) + 1 := by positivity
  have he : (3 * Real.pi / 2) ^ (2/3:ℝ) / Real.sqrt 2 =
      (2 : ℝ) ^ (-(7/6:ℝ)) * (3 * Real.pi) ^ (2/3:ℝ) := by
    rw [Real.div_rpow h3 h2.le, Real.sqrt_eq_rpow, div_div, ← Real.rpow_add h2, div_eq_mul_inv,
      ← Real.rpow_neg h2.le, mul_comm]
    congr 2
    norm_num
  rw [airyReferenceHeight, airyClassicalDepth, Real.mul_rpow (by positivity) hi, sub_div, neg_div]
  rw [← he]
  ring

theorem scaledParabolicAiry_reference_error (L : Ensemble) (i : ℕ) (t : ℝ) :
    |scaledParabolicAiry L i t - airyReferenceHeight i t| =
      |L i t + airyClassicalDepth i| / Real.sqrt 2 := by
  rw [airyReferenceHeight_eq_classicalDepth]
  simp only [scaledParabolicAiry, affineParabolicAiry, parabola, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
    ContinuousMap.id_apply, ContinuousMap.const_apply, smul_eq_mul, zero_mul, add_zero,
    div_eq_mul_inv]
  rw [show (Real.sqrt 2)⁻¹ * (L i t - t^2) - (-t^2 - airyClassicalDepth i) * (Real.sqrt 2)⁻¹ =
      (L i t + airyClassicalDepth i)*(Real.sqrt 2)⁻¹ by ring, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

private def depthCoefficient := (3 * Real.pi / 2) ^ (2/3 : ℝ)

private theorem depthCoefficient_pos : 0 < depthCoefficient :=
  Real.rpow_pos_of_pos (by positivity) _

set_option maxHeartbeats 1000000 in
private theorem prop20ClassicalDepth (n : ℕ) :
    airyClassicalDepth (prop20Bottom n) = depthCoefficient * ((n:ℝ)+1)^10 := by
  have hN : 0 < (n+1)^15 := by positivity
  have hB : prop20Bottom n + 1 = (n+1)^15 := Nat.sub_add_cancel hN
  rw [airyClassicalDepth, ← Nat.cast_add_one, hB]
  push_cast
  have hP : (((n : ℝ)+1)^15) ^ (2/3:ℝ) = ((n : ℝ)+1)^10 := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)+1) 15 (2/3:ℝ)]
    norm_num [Real.rpow_natCast]
  rw [Real.mul_rpow (show 0 ≤ 3 * Real.pi / 2 by positivity)
    (show 0 ≤ ((n:ℝ)+1)^15 by positivity), hP]
  rfl

private theorem sqrt_prop20ClassicalDepth (n : ℕ) :
    Real.sqrt (airyClassicalDepth (prop20Bottom n)) =
      Real.sqrt depthCoefficient * ((n:ℝ)+1)^5 := by
  rw [prop20ClassicalDepth, Real.sqrt_mul depthCoefficient_pos.le]
  congr 1
  rw [show ((n:ℝ)+1)^10 = (((n:ℝ)+1)^5)^2 by ring, Real.sqrt_sq (by positivity)]

private theorem summable_of_eventually_le_ofReal {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n ≠ ∞)
    {f : ℕ → ℝ} (hf : Summable f) (h : ∀ᶠ n in atTop, p n ≤ ENNReal.ofReal (f n)) :
    (∑' n, p n) ≠ ∞ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hS : (∑' n, ENNReal.ofReal (f (N+n))) ≠ ∞ :=
    (hf.comp_injective (add_right_injective N)).tsum_ofReal_ne_top
  have hT : (∑' n, p (N+n)) ≠ ∞ :=
    ne_top_of_le_ne_top hS (ENNReal.tsum_le_tsum fun n => hN _ (Nat.le_add_right _ _))
  intro htop
  have hBad (k : ℕ) : (∑' n, p (k+n)) = ∞ := by
    induction k with
    | zero => simpa only [Nat.zero_add] using htop
    | succ k ih =>
      have h := ENNReal.tsum_add_one_eq_top (f := fun n => p (k+n)) ih (hp _)
      simpa only [← Nat.add_assoc, Nat.succ_add, Nat.add_succ] using h
  exact hT (hBad N)

/-- The high-rank errors used for comparing the recentering coefficients
are summable at every fixed positive threshold. -/
theorem hasSummableAiryEndpointErrors_of_stationaryLaw {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble)) :
    HasSummableAiryEndpointErrors ((A : Measure Ensemble).map scaledParabolicAiry)
      prop20Bottom prop20Radius := by
  intro ε hε
  obtain ⟨B,C,_,hC,hTail⟩ := airyRankDeviation_chebyshev
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  let q (n : ℕ) := airyClassicalDepth (prop20Bottom n)
  let u (n : ℕ) := (ε/2) * Real.sqrt (q n)
  let T := prop20Radius
  let K := 8 * C / (ε^2 * Real.sqrt depthCoefficient)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop atTop := by
    simp only [q, prop20ClassicalDepth]
    exact ((tendsto_pow_atTop (n := 10) (by norm_num)).comp hNat).const_mul_atTop depthCoefficient_pos
  have hu : Tendsto u atTop atTop := by
    simp only [u, q, sqrt_prop20ClassicalDepth, ← mul_assoc]
    exact ((tendsto_pow_atTop (n := 5) (by norm_num)).comp hNat).const_mul_atTop
      (mul_pos (half_pos hε) (Real.sqrt_pos.mpr depthCoefficient_pos))
  let p n := μ {L | ε ≤ endpointError (prop20Bottom n) (T n) L}
  have hsum : Summable (fun n : ℕ => (2*K) / ((n:ℝ)+1)^5) := by
    simp only [div_eq_mul_inv]
    have hP : Summable (fun n : ℕ => (((n : ℝ)+1)^5)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (5:ℕ)))
    exact hP.mul_left (2*K)
  refine summable_of_eventually_le_ofReal (p := p) (fun _ => measure_ne_top _ _) hsum ?_
  filter_upwards [hq.eventually_ge_atTop (max 4 ε), hu.eventually_ge_atTop B] with n hn hun
  have hq4 := (le_max_left _ _).trans hn
  have hqpos : 0 < q n := (by norm_num : (0:ℝ) < 4).trans_le hq4
  have hs := Real.sqrt_pos.mpr hqpos
  have hU : u n / Real.sqrt (q n) = ε / 2 := by
    dsimp only [u]
    exact mul_div_cancel_right₀ _ hs.ne'
  have hlocal : u n / Real.sqrt (q n) ≤ q n / 2 := by
    rw [hU]
    exact div_le_div_of_nonneg_right ((le_max_right _ _).trans hn) (by norm_num)
  have hLog : 2+Real.log (q n) ≤ 2 * Real.sqrt (q n) := by
    have h := Real.log_le_sub_one_of_pos hs
    have he : Real.log (q n) = 2*Real.log (Real.sqrt (q n)) := by
      simpa only [Real.sq_sqrt hqpos.le, Nat.cast_ofNat] using Real.log_pow (Real.sqrt (q n)) 2
    linarith only [h,he]
  have hTailK (t : ℝ) : (A : Measure Ensemble) {L | ε/2 < |L (prop20Bottom n) t + q n|} ≤
      ENNReal.ofReal (K / ((n:ℝ)+1)^5) := by
    have h := hTail hA t (prop20Bottom n) (u n) hun hq4 hlocal
    change (A : Measure Ensemble) {L | u n / Real.sqrt (q n) < |L (prop20Bottom n) t + q n|} ≤
      ENNReal.ofReal (C*(2+Real.log (q n)) / (u n)^2) at h
    rw [hU] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C*(2*Real.sqrt (q n))/(u n)^2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hC) (sq_nonneg _)
      _ = (8*C/ε^2) / Real.sqrt (q n) := by
        dsimp only [u]
        field_simp [hε.ne', hs.ne']
        ring
      _ = _ := by
        dsimp only [q]
        rw [sqrt_prop20ClassicalDepth]
        unfold K
        rw [div_div, div_div]
        ring
  let E : Set Ensemble := {L | ε ≤ endpointError (prop20Bottom n) (T n) L}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (((measurable_eval _ _).sub measurable_const).abs.max
      ((measurable_eval _ _).sub measurable_const).abs)
  have hEq : p n = (A : Measure Ensemble) (scaledParabolicAiry ⁻¹' E) :=
    Measure.map_apply measurable_scaledParabolicAiry hE
  rw [hEq]
  have hSub : scaledParabolicAiry ⁻¹' E ⊆
      {L | ε/2 < |L (prop20Bottom n) (-T n) + q n|} ∪
      {L | ε/2 < |L (prop20Bottom n) (T n) + q n|} := by
    intro L hL
    change ε ≤ endpointError (prop20Bottom n) (T n) (scaledParabolicAiry L) at hL
    simp only [endpointError, scaledParabolicAiry_reference_error, le_max_iff] at hL
    have hS : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hr (x : ℝ) (h : ε ≤ |x| / Real.sqrt 2) : ε/2 < |x| := by
      have hh := (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mp h
      exact (half_lt_self hε).trans_le ((le_mul_of_one_le_right hε.le hS).trans hh)
    exact hL.imp (hr _) (hr _)
  refine ((measure_mono hSub).trans (measure_union_le _ _)).trans
    ((add_le_add (hTailK (-T n)) (hTailK (T n))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, ← two_mul]

end

end AggarwalHuang
