import SixVertexJams.GeometricPNGAiryContour
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Gaussian limit of the forward geometric PNG transition kernel -/

namespace SixVertexJams.GeometricLPP

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- Fourier integrand of the forward transition, after scaling its angle. -/
def pngTransitionIntegrand (a n₁ u₁ x₁ n₂ u₂ x₂ ε t : ℝ) : ℂ :=
  (Icc (-(Real.pi / ε)) (Real.pi / ε)).indicator (fun t =>
    let w := (ε : ℂ) * ((t : ℂ) * Complex.I)
    Complex.exp (pngPhase a n₁ u₁ x₁ w - pngPhase a n₂ u₂ x₂ w)) t

def pngScaledTransition (a n₁ u₁ x₁ n₂ u₂ x₂ ε : ℝ) : ℝ :=
  (∫ t : ℝ, pngTransitionIntegrand a n₁ u₁ x₁ n₂ u₂ x₂ ε t).re / (2 * Real.pi)

private theorem measurable_pngTransitionIntegrand (a n₁ u₁ x₁ n₂ u₂ x₂ ε : ℝ) :
    Measurable (pngTransitionIntegrand a n₁ u₁ x₁ n₂ u₂ x₂ ε) := by
  unfold pngTransitionIntegrand
  apply Measurable.indicator _ measurableSet_Icc
  unfold pngPhase pngOddPhase pngEvenPhase pngLog
  fun_prop

private theorem pngAngularLog_lower {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (θ : ℝ) :
    a / (1+2*pngAngularRate a) * (1-Real.cos θ) ≤ pngAngularLog a θ := by
  simpa only [pngAngularLog, pngAngularRate, zero_mul, zero_div, mul_zero, add_zero, Real.log_one,
    sub_zero] using pngAngularLog_sub_ge (m := 0) le_rfl ha le_rfl ha' θ

theorem pngPhase_re_imaginary {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (n u x θ : ℝ) :
    (pngPhase a n u x ((θ : ℂ) * Complex.I)).re = 2*u*pngAngularLog a θ := by
  have hPhase : pngPhase a n u x 0 = 0 := by simp [pngPhase, pngOddPhase, pngEvenPhase, two_mul]
  have h := pngPhase_re_sub_radial (η := 0) (n := n) (u := u) (x := x) ha
    (by simpa using ha') (by simpa using ha') θ
  simp only [Complex.ofReal_zero, zero_add, hPhase, Complex.zero_re, sub_zero, Real.exp_zero,
    mul_one, neg_zero, sub_self, mul_zero, zero_add] at h
  rw [h]
  ring

private theorem pngTransitionIntegrand_norm_le {a n₁ u₁ x₁ n₂ u₂ x₂ ε D : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hε : 0 < ε) (hD : 0 < D) (hu : u₁ ≤ u₂)
    (hd : D ≤ ((u₂-u₁)*ε^2) * (2*a / (1+2*pngAngularRate a))) (t : ℝ) :
    ‖pngTransitionIntegrand a n₁ u₁ x₁ n₂ u₂ x₂ ε t‖ ≤ Real.exp (-(D*(2 / Real.pi^2))*t^2) := by
  by_cases ht : t ∈ Icc (-(Real.pi / ε)) (Real.pi / ε)
  · have hθ : |ε*t| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hε]
      exact (le_div_iff₀' hε).mp (abs_le.mpr ht)
    have hArg : (ε : ℂ) * ((t : ℂ) * Complex.I) = ((ε*t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hCos : 2/Real.pi^2 * (ε*t)^2 ≤ 1-Real.cos (ε*t) := by
      linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
    have hC : 0 < 1+2*pngAngularRate a := by
      unfold pngAngularRate
      positivity
    have hx : -2*(u₂-u₁)*(a/(1+2*pngAngularRate a)) ≤ -D/ε^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      convert neg_le_neg hd using 1 <;> ring
    rw [pngTransitionIntegrand, indicator_of_mem ht, hArg, Complex.norm_exp, Complex.sub_re,
      pngPhase_re_imaginary ha ha', pngPhase_re_imaginary ha ha']
    apply Real.exp_le_exp.mpr
    calc
      _ = -2*(u₂-u₁)*pngAngularLog a (ε*t) := by ring
      _ ≤ -2*(u₂-u₁)*(a/(1+2*pngAngularRate a)*(1-Real.cos (ε*t))) :=
        mul_le_mul_of_nonpos_left (pngAngularLog_lower ha.le ha' _) (by linarith)
      _ = (-2*(u₂-u₁)*(a/(1+2*pngAngularRate a))) * (1-Real.cos (ε*t)) := by ring
      _ ≤ (-D/ε^2)*(1-Real.cos (ε*t)) := mul_le_mul_of_nonneg_right hx
        (sub_nonneg.mpr (Real.cos_le_one _))
      _ ≤ (-D/ε^2)*(2/Real.pi^2*(ε*t)^2) :=
        mul_le_mul_of_nonpos_left hCos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (sq_nonneg _))
      _ = _ := by rw [mul_pow]; field_simp [hε.ne']
  · rw [pngTransitionIntegrand, indicator_of_notMem ht, norm_zero]
    positivity

theorem integral_pngGaussian {d : ℝ} (hd : 0 < d) (b : ℝ) :
    (∫ t : ℝ, Complex.exp (-(d : ℂ)*(t : ℂ)^2 + (b : ℂ)*(t : ℂ)*Complex.I)).re / (2*Real.pi) =
      Real.sqrt (Real.pi/d) / (2*Real.pi) * Real.exp (-b^2/(4*d)) := by
  have h (t : ℝ) : Complex.exp (-(d : ℂ)*(t : ℂ)^2 + (b : ℂ)*(t : ℂ)*Complex.I) =
      Complex.exp (Complex.I*(b : ℂ)*(t : ℂ)) * Complex.exp (-(d : ℂ)*(t : ℂ)^2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [fourierIntegral_gaussian (show 0 < ((d : ℝ) : ℂ).re from hd) (b : ℂ)]
  have hGauss : ((Real.pi : ℂ) / (d : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi/d) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hd.le), Complex.ofReal_div]
    norm_num
  rw [hGauss, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    show (4 : ℂ) * (d : ℂ) = ((4*d : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Diffusive subtraction term in the geometric PNG extended kernel.
The two rectangular midpoints may vary independently. -/
theorem tendsto_pngScaledTransition {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {ε n₁ u₁ x₁ n₂ u₂ x₂ : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m)
    (hn₁ : Tendsto (fun m => n₁ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    (hn₂ : Tendsto (fun m => n₂ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ σ x y : ℝ}
    (hu₁ : Tendsto (fun m => u₁ m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hu₂ : Tendsto (fun m => u₂ m * (ε m)^2) l (𝓝 (σ / pngQuadraticConstant a)))
    (hx₁ : Tendsto (fun m => (x₁ m - pngHeightConstant a * n₁ m) * ε m) l (𝓝 (x - τ^2)))
    (hx₂ : Tendsto (fun m => (x₂ m - pngHeightConstant a * n₂ m) * ε m) l (𝓝 (y - σ^2)))
    (hτ : τ < σ) :
    Tendsto (fun m => pngScaledTransition a (n₁ m) (u₁ m) (x₁ m) (n₂ m) (u₂ m) (x₂ m) (ε m)) l
      (𝓝 (Real.sqrt (Real.pi/(σ-τ)) / (2*Real.pi) *
        Real.exp (-(y-x+τ^2-σ^2)^2/(4*(σ-τ))))) := by
  let F (m : ι) := pngTransitionIntegrand a (n₁ m) (u₁ m) (x₁ m) (n₂ m) (u₂ m) (x₂ m) (ε m)
  let G (t : ℝ) := Complex.exp (-((σ-τ : ℝ) : ℂ)*(t : ℂ)^2 +
    ((y-x+τ^2-σ^2 : ℝ) : ℂ)*(t : ℂ)*Complex.I)
  have hPt (t : ℝ) : Tendsto (fun m => F m t) l (𝓝 (G t)) := by
    let w := (t : ℂ)*Complex.I
    have h1 := tendsto_pngPhase ha ha' he hε hn₁ hu₁ hx₁ w
    have h2 := tendsto_pngPhase ha ha' he hε hn₂ hu₂ hx₂ w
    have h := Complex.continuous_exp.continuousAt.tendsto.comp (h1.sub h2)
    have hE : Complex.exp
        ((w^3/3-(τ : ℂ)*w^2-((x-τ^2 : ℝ) : ℂ)*w) -
          (w^3/3-(σ : ℂ)*w^2-((y-σ^2 : ℝ) : ℂ)*w)) = G t := by
      unfold w G
      congr 1
      push_cast
      simp only [mul_pow, Complex.I_sq]
      ring
    rw [hE] at h
    apply h.congr'
    have hts : Tendsto (fun m => ε m * |t|) l (𝓝 0) := by
      simpa only [zero_mul] using he.mul_const |t|
    filter_upwards [hε, hts.eventually (gt_mem_nhds Real.pi_pos)] with m hm ht
    have hin : t ∈ Icc (-(Real.pi / ε m)) (Real.pi / ε m) :=
      abs_le.mp (le_of_lt ((lt_div_iff₀' hm).mpr ht))
    unfold F pngTransitionIntegrand
    rw [indicator_of_mem hin]
    rfl
  have hQ := pngQuadraticConstant_pos ha ha'
  let K := 2*a / (1+2*pngAngularRate a)
  have hK : 0 < K := by unfold K pngAngularRate; positivity
  let Δ := σ / pngQuadraticConstant a - τ / pngQuadraticConstant a
  have hΔ : 0 < Δ := by
    unfold Δ
    rw [← sub_div]
    exact div_pos (sub_pos.mpr hτ) hQ
  have hStep : Tendsto (fun m => (u₂ m-u₁ m)*(ε m)^2) l (𝓝 Δ) := by
    simpa only [sub_mul] using hu₂.sub hu₁
  have hU := hStep.eventually (lt_mem_nhds hΔ)
  let D := Δ*K/2
  have hD : 0 < D := half_pos (mul_pos hΔ hK)
  have hBounds := (hStep.mul_const K).eventually (lt_mem_nhds (half_lt_self (mul_pos hΔ hK)))
  have hDom : ∀ᶠ m in l, ∀ᵐ t : ℝ, ‖F m t‖ ≤ Real.exp (-(D*(2 / Real.pi^2))*t^2) := by
    filter_upwards [hε, hU, hBounds] with m hem hum hbm
    have hu : u₁ m ≤ u₂ m := by
      have h := pos_of_mul_pos_left hum (sq_nonneg (ε m))
      linarith
    exact ae_of_all _ fun t => pngTransitionIntegrand_norm_le ha ha' hem hD hu hbm.le t
  have hI : Tendsto (fun m => ∫ t : ℝ, F m t) l (𝓝 (∫ t : ℝ, G t)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun _ => (measurable_pngTransitionIntegrand _ _ _ _ _ _ _ _).aestronglyMeasurable)
      hDom (integrable_exp_neg_mul_sq (by positivity)) (ae_of_all _ hPt)
  have h := (Complex.continuous_re.continuousAt.tendsto.comp hI).div_const (2*Real.pi)
  rw [show (∫ t : ℝ, G t).re / (2*Real.pi) = _ from integral_pngGaussian (sub_pos.mpr hτ) _] at h
  exact h

end

end SixVertexJams.GeometricLPP
