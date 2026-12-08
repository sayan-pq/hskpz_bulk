import SixVertexJams.GeometricPNGAngularDecay
import SixVertexJams.AiryDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The one-contour Airy wave for geometric last passage -/

namespace SixVertexJams.GeometricLPP

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def pngContourIntegrand (a n u x ε c t : ℝ) : ℂ :=
  (Icc (-(Real.pi / ε)) (Real.pi / ε)).indicator
    (fun t => Complex.exp (pngPhase a n u x ((ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))) t

def pngScaledWave (a n u x ε c : ℝ) : ℝ :=
  (∫ t : ℝ, pngContourIntegrand a n u x ε c t).re / (2 * Real.pi)

theorem measurable_pngContourIntegrand (a n u x ε c : ℝ) :
    Measurable (pngContourIntegrand a n u x ε c) := by
  unfold pngContourIntegrand
  apply Measurable.indicator _ measurableSet_Icc
  unfold pngPhase pngOddPhase pngEvenPhase pngLog
  fun_prop

private theorem pngContourIntegrand_norm_le {a b n u x ε c D : ℝ}
    (ha : 0 < a) (hb : b < 1) (hε : 0 < ε) (hc : 0 < c) (hn : 0 ≤ n) (hD : 0 < D)
    (hpb : a * Real.exp (ε * c) ≤ b)
    (hd : D ≤ (n * ε^3) * a * c / (1 + 2 * pngAngularRate b) -
      |u * ε^2| * pngAngularRate b) (t : ℝ) :
    ‖pngContourIntegrand a n u x ε c t‖ ≤
      ‖Complex.exp (pngPhase a n u x ((ε : ℂ) * (c : ℂ)))‖ *
        Real.exp (-(D * (2 / Real.pi^2)) * t^2) := by
  by_cases ht : t ∈ Icc (-(Real.pi / ε)) (Real.pi / ε)
  · have hθ : |ε * t| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hε]
      exact (le_div_iff₀' hε).mp (abs_le.mpr ht)
    have hArg : (ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) =
        ((ε * c : ℝ) : ℂ) + ((ε * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hA :=
      pngPhase_re_sub_radial_le (n := n) (u := u) (x := x) ha hb (mul_nonneg hε.le hc.le) hpb hn (ε * t)
    have hε2 : 0 < ε^2 := sq_pos_of_pos hε
    let C := 1 + 2 * pngAngularRate b
    have hCoef : -n * (a * (ε * c)) / C + |u| * pngAngularRate b ≤ -D / ε^2 := by
      rw [le_div_iff₀ hε2]
      rw [abs_mul, abs_of_nonneg hε2.le] at hd
      have hEq : (-n * (a * (ε * c)) / C + |u| * pngAngularRate b) * ε^2 =
          -((n * ε^3) * a * c / C - |u| * ε^2 * pngAngularRate b) := by ring
      rw [hEq]
      exact neg_le_neg hd
    have hCos : 2 / Real.pi^2 * (ε*t)^2 ≤ 1 - Real.cos (ε*t) := by
      linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
    have hDecay : (pngPhase a n u x ((ε*c : ℝ) + ((ε*t : ℝ) : ℂ) * Complex.I)).re -
        (pngPhase a n u x ((ε*c : ℝ) : ℂ)).re ≤ -(D * (2 / Real.pi^2)) * t^2 := by
      calc
        _ ≤ (-n * (a * (ε*c)) / C + |u| * pngAngularRate b) * (1 - Real.cos (ε*t)) := hA
        _ ≤ (-D / ε^2) * (1 - Real.cos (ε*t)) :=
          mul_le_mul_of_nonneg_right hCoef (sub_nonneg.mpr (Real.cos_le_one _))
        _ ≤ (-D / ε^2) * (2 / Real.pi^2 * (ε*t)^2) :=
          mul_le_mul_of_nonpos_left hCos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) hε2.le)
        _ = _ := by rw [mul_pow]; field_simp [hε.ne']
    rw [pngContourIntegrand, indicator_of_mem ht, hArg, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_mul]
    linarith only [hDecay]
  · rw [pngContourIntegrand, indicator_of_notMem ht, norm_zero]
    positivity

theorem pngAiry_integral (τ ξ c : ℝ) (hc : τ < c) :
    (∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I)^3 / 3 -
      (τ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)^2 -
      ((ξ - τ^2 : ℝ) : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))).re / (2 * Real.pi) =
      Real.exp (τ^3 / 3 - ξ * τ) * Airy.ai ξ := by
  let B := Real.exp (τ^3 / 3 - ξ * τ)
  have hI (t : ℝ) : Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I)^3 / 3 -
      (τ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)^2 -
      ((ξ - τ^2 : ℝ) : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) =
      (B : ℂ) * Airy.airyVertical ξ (c - τ) t := by
    unfold B Airy.airyVertical Airy.airyEntire
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hI]
  rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_div_assoc, ← Airy.ai_eq_vertical ξ (sub_pos.mpr hc)]

/-- Uniform Gaussian domination for the absolute contour integrands
along every sequence with convergent Airy-scaled parameters. -/
theorem eventually_pngContourIntegrand_gaussian {ι : Type*} {l : Filter ι} {a b c : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (hc : 0 < c)
    {ε n u x : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ m in l, 0 < ε m)
    (hNpos : ∀ᶠ m in l, 0 ≤ n m)
    (hn : Tendsto (fun m => n m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ ξ : ℝ} (hu : Tendsto (fun m => u m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hx : Tendsto (fun m => (x m - pngHeightConstant a * n m) * ε m) l (𝓝 (ξ - τ^2)))
    (hDecay : 0 < (pngCubicConstant a)⁻¹ * a * c / (1 + 2 * pngAngularRate b) -
      |τ / pngQuadraticConstant a| * pngAngularRate b) :
    ∃ A > 0, ∃ D > 0, ∀ᶠ m in l, ∀ t : ℝ,
      ‖pngContourIntegrand a (n m) (u m) (x m) (ε m) c t‖ ≤ A * Real.exp (-D * t^2) := by
  let D := ((pngCubicConstant a)⁻¹ * a * c / (1 + 2 * pngAngularRate b) -
      |τ / pngQuadraticConstant a| * pngAngularRate b) / 2
  have hD : 0 < D := half_pos hDecay
  have hDt := (((hn.mul_const a).mul_const c).div_const (1 + 2 * pngAngularRate b)).sub
    (hu.abs.mul_const (pngAngularRate b))
  have hDlim : D < (pngCubicConstant a)⁻¹ * a * c / (1 + 2 * pngAngularRate b) -
      |τ / pngQuadraticConstant a| * pngAngularRate b := half_lt_self hDecay
  have hDelay := hDt.eventually (lt_mem_nhds hDlim)
  have hRadius : Tendsto (fun m => a * Real.exp (ε m * c)) l (𝓝 a) := by
    have h := he.mul_const c
    rw [zero_mul] at h
    simpa only [Real.exp_zero, mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp h).const_mul a
  let Z := Complex.exp ((c : ℂ)^3 / 3 - (τ : ℂ) * (c : ℂ)^2 - ((ξ - τ^2 : ℝ) : ℂ) * c)
  have hPhase : Tendsto
      (fun m => Complex.exp (pngPhase a (n m) (u m) (x m) ((ε m : ℂ) * (c : ℂ)))) l (𝓝 Z) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_pngPhase ha (hab.trans hb) he hpos hn hu hx _)
  have hRadial := hPhase.norm.eventually (gt_mem_nhds (lt_add_one ‖Z‖))
  refine ⟨‖Z‖ + 1, by positivity, D * (2 / Real.pi^2), by positivity, ?_⟩
  filter_upwards [hpos, hNpos, hDelay, hRadius.eventually (gt_mem_nhds hab), hRadial]
    with m hem hnm hdm hrm hEm t
  exact (pngContourIntegrand_norm_le ha hb hem hc hnm hD hrm.le hdm.le t).trans
    (mul_le_mul_of_nonneg_right hEm.le (Real.exp_pos _).le)

/-- One-contour Airy limit for the homogeneous geometric PNG kernel.
The displacement of the center and the time coordinate may vary independently. -/
theorem tendsto_pngScaledWave {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b c : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (hc : 0 < c)
    {ε n u x : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ m in l, 0 < ε m)
    (hNpos : ∀ᶠ m in l, 0 ≤ n m)
    (hn : Tendsto (fun m => n m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ ξ : ℝ} (hu : Tendsto (fun m => u m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hx : Tendsto (fun m => (x m - pngHeightConstant a * n m) * ε m) l (𝓝 (ξ - τ^2)))
    (hτ : τ < c)
    (hDecay : 0 < (pngCubicConstant a)⁻¹ * a * c / (1 + 2 * pngAngularRate b) -
      |τ / pngQuadraticConstant a| * pngAngularRate b) :
    Tendsto (fun m => pngScaledWave a (n m) (u m) (x m) (ε m) c) l
      (𝓝 (Real.exp (τ^3 / 3 - ξ * τ) * Airy.ai ξ)) := by
  let F (m : ι) := pngContourIntegrand a (n m) (u m) (x m) (ε m) c
  let G (t : ℝ) := Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I)^3 / 3 -
    (τ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)^2 -
    ((ξ - τ^2 : ℝ) : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))
  have hPhase (t : ℝ) :
      Tendsto (fun m => Complex.exp (pngPhase a (n m) (u m) (x m) ((ε m : ℂ) *
        ((c : ℂ) + (t : ℂ) * Complex.I)))) l (𝓝 (G t)) := by
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_pngPhase ha (hab.trans hb) he hpos hn hu hx _)
  have hFG (t : ℝ) : Tendsto (fun m => F m t) l (𝓝 (G t)) := by
    refine (hPhase t).congr' ?_
    have hts : Tendsto (fun m => ε m * |t|) l (𝓝 0) := by
      simpa only [zero_mul] using he.mul_const |t|
    filter_upwards [hpos, hts.eventually (gt_mem_nhds Real.pi_pos)] with m hm ht
    have hIn : t ∈ Icc (-(Real.pi / ε m)) (Real.pi / ε m) :=
      abs_le.mp (le_of_lt ((lt_div_iff₀' hm).mpr ht))
    symm
    unfold F pngContourIntegrand
    rw [indicator_of_mem hIn]
  obtain ⟨A, _, D, hD, hDom⟩ := eventually_pngContourIntegrand_gaussian ha hab hb hc
    he hpos hNpos hn hu hx hDecay
  have hI : Tendsto (fun m => ∫ t : ℝ, F m t) l (𝓝 (∫ t : ℝ, G t)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t => A * Real.exp (-D * t^2))
    · exact Eventually.of_forall fun m => (measurable_pngContourIntegrand _ _ _ _ _ _).aestronglyMeasurable
    · exact hDom.mono fun _ h => ae_of_all _ h
    · exact (integrable_exp_neg_mul_sq hD).const_mul _
    · exact ae_of_all _ hFG
  have hIR := (Complex.continuous_re.continuousAt.tendsto.comp hI).div_const (2 * Real.pi)
  rw [show (∫ t : ℝ, G t).re / (2 * Real.pi) =
    Real.exp (τ^3 / 3 - ξ * τ) * Airy.ai ξ from pngAiry_integral τ ξ c hτ] at hIR
  exact hIR

end

end SixVertexJams.GeometricLPP
