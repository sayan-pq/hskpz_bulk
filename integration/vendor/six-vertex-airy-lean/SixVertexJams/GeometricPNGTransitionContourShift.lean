import SixVertexJams.GeometricPNGContourRescale
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Exact contour motion for the geometric forward transition -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set
open scoped Interval

noncomputable section

def pngTransitionEntire (a n₁ u₁ x₁ n₂ u₂ x₂ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (pngPhase a n₁ u₁ x₁ w - pngPhase a n₂ u₂ x₂ w)

def pngShiftedTransitionIntegrand (a n₁ u₁ x₁ n₂ u₂ x₂ ε c t : ℝ) : ℂ :=
  (Icc (-(Real.pi / ε)) (Real.pi / ε)).indicator (fun t =>
    pngTransitionEntire a n₁ u₁ x₁ n₂ u₂ x₂ ((ε : ℂ) * pngVerticalCoordinate c t)) t

def pngScaledShiftedTransition (a n₁ u₁ x₁ n₂ u₂ x₂ ε c : ℝ) : ℝ :=
  (∫ t : ℝ, pngShiftedTransitionIntegrand a n₁ u₁ x₁ n₂ u₂ x₂ ε c t).re/(2*Real.pi)

private theorem pngLog_analyticAt_of_exp {a : ℝ} (ha : 0 < a) {w : ℂ}
    (hw : a * Real.exp w.re < 1) : AnalyticAt ℂ (pngLog a) w := by
  unfold pngLog
  have h : AnalyticAt ℂ (fun z : ℂ => 1 - (a : ℂ) * Complex.exp z) w := by fun_prop
  apply h.clog
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  simpa only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    Complex.norm_exp] using hw

private theorem pngTransitionEntire_analyticAt {a : ℝ} (ha : 0 < a)
    (n₁ u₁ x₁ n₂ u₂ x₂ : ℝ) {w : ℂ}
    (hp : a * Real.exp w.re < 1) (hm : a * Real.exp (-w.re) < 1) :
    AnalyticAt ℂ (pngTransitionEntire a n₁ u₁ x₁ n₂ u₂ x₂) w := by
  have hP := pngLog_analyticAt_of_exp ha hp
  have hM : AnalyticAt ℂ (fun z => pngLog a (-z)) w :=
    (pngLog_analyticAt_of_exp ha (by simpa only [Complex.neg_re] using hm)).comp (by fun_prop)
  unfold pngTransitionEntire pngPhase pngOddPhase pngEvenPhase
  fun_prop

private theorem transitionEntire_eq_circularQuotient {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (p q p' q' : ℕ) (x y : ℤ) {w : ℂ} (hp : a*Real.exp w.re < 1) (hm : a*Real.exp (-w.re) < 1) :
    pngTransitionEntire a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y w =
    pngCircularWave a p q x (Complex.exp w) / pngCircularWave a p' q' y (Complex.exp w) := by
  rw [pngTransitionEntire, Complex.exp_sub, pngEndpointMid, pngEndpointTime, pngEndpointMid, pngEndpointTime,
    exp_pngPhase_eq_pngCircularWave ha ha' hp hm, exp_pngPhase_eq_pngCircularWave ha ha' hp hm]

private theorem transitionEntire_periodic_endpoints {a ν : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hp : a*Real.exp ν < 1) (hm : a*Real.exp (-ν) < 1)
    (p q p' q' : ℕ) (x y : ℤ) :
    pngTransitionEntire a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y (pngVerticalCoordinate ν (-Real.pi)) =
    pngTransitionEntire a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y (pngVerticalCoordinate ν Real.pi) := by
  have hR (t : ℝ) : (pngVerticalCoordinate ν t).re = ν := by simp [pngVerticalCoordinate, Complex.mul_re]
  rw [transitionEntire_eq_circularQuotient ha ha' _ _ _ _ _ _ (by rw [hR]; exact hp) (by rw [hR]; exact hm),
    transitionEntire_eq_circularQuotient ha ha' _ _ _ _ _ _ (by rw [hR]; exact hp) (by rw [hR]; exact hm)]
  unfold pngVerticalCoordinate
  have hE : Complex.exp ((ν : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((ν : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_add, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  rw [hE]

set_option maxHeartbeats 2000000 in
private theorem integral_transitionEntire_circle_eq {a r : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hr : a * Real.exp |r| < 1) (p q p' q' : ℕ) (x y : ℤ) :
    (∫ t : ℝ in -Real.pi..Real.pi,
      pngTransitionEntire a (pngEndpointMid p q) (pngEndpointTime p q) x
        (pngEndpointMid p' q') (pngEndpointTime p' q') y (pngVerticalCoordinate r t)) =
    ∫ t : ℝ in -Real.pi..Real.pi,
      pngTransitionEntire a (pngEndpointMid p q) (pngEndpointTime p q) x
        (pngEndpointMid p' q') (pngEndpointTime p' q') y (pngVerticalCoordinate 0 t) := by
  let G := pngTransitionEntire a (pngEndpointMid p q) (pngEndpointTime p q) x
    (pngEndpointMid p' q') (pngEndpointTime p' q') y
  have hW {ν : ℝ} (hν : ν ∈ uIcc 0 r) : a*Real.exp ν < 1 ∧ a*Real.exp (-ν) < 1 := by
    have hAbs : |ν| ≤ |r| := by
      rw [abs_le]
      exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg r)) (neg_abs_le r)).trans hν.1,
        hν.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    exact ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans hAbs)) ha.le).trans_lt hr,
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_le_abs _).trans hAbs)) ha.le).trans_lt hr⟩
  have hHol : DifferentiableOn ℂ G
      (uIcc 0 r ×ℂ uIcc (-Real.pi) Real.pi) := by
    intro w hw
    exact (pngTransitionEntire_analyticAt ha _ _ _ _ _ _
      (hW hw.1).1 (hW hw.1).2).differentiableAt.differentiableWithinAt
  have hB := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    (⟨0,-Real.pi⟩ : ℂ) (⟨r,Real.pi⟩ : ℂ) hHol
  have hH :
      (∫ v : ℝ in (0 : ℝ)..r, G (pngVerticalCoordinate v (-Real.pi))) =
      ∫ v : ℝ in (0 : ℝ)..r, G (pngVerticalCoordinate v Real.pi) := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact transitionEntire_periodic_endpoints ha ha' (hW hu).1 (hW hu).2 p q p' q' x y
  change (∫ t : ℝ in -Real.pi..Real.pi, G (pngVerticalCoordinate r t)) = _
  change (∫ v : ℝ in (0 : ℝ)..r, G (pngVerticalCoordinate v (-Real.pi))) -
    (∫ v : ℝ in (0 : ℝ)..r, G (pngVerticalCoordinate v Real.pi)) +
    Complex.I • (∫ t : ℝ in -Real.pi..Real.pi, G (pngVerticalCoordinate r t)) -
    Complex.I • (∫ t : ℝ in -Real.pi..Real.pi, G (pngVerticalCoordinate 0 t)) = 0 at hB
  rw [hH, sub_self, zero_add, ← smul_sub, smul_eq_mul, mul_eq_zero] at hB
  exact sub_eq_zero.mp (hB.resolve_left Complex.I_ne_zero)

/-- Moving the forward contour anywhere inside its annulus preserves
the coefficient. -/
theorem pngUnscaledTransition_eq_radial_zero {a r : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hr : a * Real.exp |r| < 1) (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ) :
    pngUnscaledTransition a p q x p' q' y r = pngUnscaledTransition a p q x p' q' y 0 := by
  let G := pngTransitionEntire a (pngEndpointMid p q) (pngEndpointTime p q) x
    (pngEndpointMid p' q') (pngEndpointTime p' q') y
  have hQ {v : ℝ} (hv : a*Real.exp |v| < 1) (t : ℝ) :
      G (pngVerticalCoordinate v t) =
      pngCircularWave a p q x (Complex.exp (pngVerticalCoordinate v t)) /
      pngCircularWave a p' q' y (Complex.exp (pngVerticalCoordinate v t)) := by
    have he : (pngVerticalCoordinate v t).re = v := by simp [pngVerticalCoordinate, Complex.mul_re]
    refine transitionEntire_eq_circularQuotient ha ha' p q p' q' x y ?_ ?_
    · rw [he]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _)) ha.le).trans_lt hv
    · rw [he]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_abs _)) ha.le).trans_lt hv
  have h₀ : a*Real.exp |(0 : ℝ)| < 1 := by simpa using ha'
  have hIn (v : ℝ) (hv : a*Real.exp |v| < 1) :
      pngUnscaledTransition a p q x p' q' y v =
      (∫ t : ℝ in -Real.pi..Real.pi, G (pngVerticalCoordinate v t)).re/(2*Real.pi) := by
    unfold pngUnscaledTransition pngAngularInterval
    simp_rw [← hQ hv]
    rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [hIn r hr, hIn 0 h₀, integral_transitionEntire_circle_eq ha ha' hr]

/-- A shift of the rescaled forward contour does not change the transition
on integer heights and rectangular endpoints. -/
theorem pngScaledShiftedTransition_eq_unshifted {a ε c : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hε : 0 < ε) (hr : a*Real.exp |ε*c| < 1)
    (p q p' q' : ℕ) (x y : ℤ) :
    pngScaledShiftedTransition a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y ε c =
    pngScaledTransition a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y ε := by
  let F (t : ℝ) := pngAngularInterval.indicator (fun t =>
    let Z := Complex.exp (pngVerticalCoordinate (ε*c) t)
    pngCircularWave a p q x Z / pngCircularWave a p' q' y Z) t
  have hPt (t : ℝ) :
      pngShiftedTransitionIntegrand a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y ε c t = F (ε*t) := by
    have hIn : ε*t ∈ pngAngularInterval ↔ t ∈ Icc (-(Real.pi/ε)) (Real.pi/ε) := by
      change (-Real.pi ≤ ε*t ∧ ε*t ≤ Real.pi) ↔ (-(Real.pi/ε) ≤ t ∧ t ≤ Real.pi/ε)
      rw [← abs_le, ← abs_le, abs_mul, abs_of_pos hε, le_div_iff₀' hε]
    unfold F pngShiftedTransitionIntegrand
    by_cases ht : t ∈ Icc (-(Real.pi/ε)) (Real.pi/ε)
    · rw [indicator_of_mem ht, indicator_of_mem (hIn.mpr ht)]
      have hZ : (ε : ℂ) * pngVerticalCoordinate c t = pngVerticalCoordinate (ε*c) (ε*t) := by
        unfold pngVerticalCoordinate
        push_cast
        ring
      rw [hZ]
      have hp : (pngVerticalCoordinate (ε*c) (ε*t)).re = ε*c := by
        simp [pngVerticalCoordinate, Complex.mul_re]
      exact transitionEntire_eq_circularQuotient ha ha' p q p' q' x y
        (by rw [hp]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _)) ha.le).trans_lt hr)
        (by rw [hp]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_abs _)) ha.le).trans_lt hr)
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hIn.mp h))]
  have he : pngScaledShiftedTransition a (pngEndpointMid p q) (pngEndpointTime p q) x
      (pngEndpointMid p' q') (pngEndpointTime p' q') y ε c =
      pngUnscaledTransition a p q x p' q' y (ε*c)/ε := by
    unfold pngScaledShiftedTransition pngUnscaledTransition
    simp_rw [hPt]
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hε),
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [he, pngUnscaledTransition_eq_radial_zero ha ha' hr, pngScaledTransition_eq_unscaled ha ha' hε]

end

end SixVertexJams.GeometricLPP
