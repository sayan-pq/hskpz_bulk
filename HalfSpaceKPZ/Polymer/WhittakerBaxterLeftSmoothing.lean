module

public import HalfSpaceKPZ.Polymer.WhittakerHalfSquareComplex

/-! # Bounds for the scalar integrals of the Baxter-smoothed left boundary -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- A positive power times an exponential tail is bounded, with the
scale separated explicitly. -/
private theorem mul_log_sub_half_le {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    t*log v-v/2 ≤ t*(log (2*t)-1) := by
  have h2 : 0 < 2*t := by positivity
  have h := log_le_sub_one_of_pos (div_pos hv h2)
  rw [log_div hv.ne' h2.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h ht.le
  have he : t*(v/(2*t)-1) = v/2-t := by field_simp [ht.ne']
  rw [he] at hh
  linarith

private theorem sqrt_le_half_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqrt (x*y) ≤ (x+y)/2 := by
  have hs : 0 ≤ sqrt (x*y) := sqrt_nonneg _
  have he := sq_sqrt (mul_nonneg hx hy)
  by_contra! hh
  have hPos : 0 ≤ (x+y)/2 := by positivity
  nlinarith [sq_nonneg (x-y),mul_lt_mul_of_pos_right hh (show 0 < sqrt (x*y)+(x+y)/2 by linarith)]

/-- Each coordinate integral of the smoothed left boundary has an
exponential envelope in the geometric mean of its two positive scales. -/
theorem integral_whittakerLeftTwoEdge_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 < a → 0 < b →
      Integrable (fun u : ℝ ↦ exp ((t-s)*u-a*exp (-u)-b*exp u)) ∧
      (∫ u : ℝ, exp ((t-s)*u-a*exp (-u)-b*exp u)) ≤
        C*exp (-s*log a-t*log b-sqrt (a*b)) := by
  let C := Gamma s * exp (s*log 2+t*(log (2*t)-1))
  refine ⟨C,mul_pos (Gamma_pos_of_pos hs) (exp_pos _),?_⟩
  intro a b ha hb
  let F (u : ℝ) := exp ((t-s)*u-a*exp (-u)-b*exp u)
  let G (u : ℝ) := exp (-(a/2)*exp (-u)-s*u)
  let K := exp (t*(log (2*t)-1-log b)-sqrt (a*b))
  have hF : Continuous F := by unfold F; fun_prop
  have hG (u : ℝ) : complexScaledLogInverseGammaWeight (s:ℂ) (a/2) u = (G u:ℂ) := by
    unfold G complexScaledLogInverseGammaWeight
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hI : Integrable G := by
    have hi := (integrable_complexScaledLogInverseGammaWeight (z := (s:ℂ))
      (by simpa only [Complex.ofReal_re] using hs) (show 0 < a/2 by positivity)).re
    simpa only [hG,RCLike.re_eq_complex_re,Complex.ofReal_re] using hi
  have hM (u : ℝ) : F u ≤ K*G u := by
    unfold F K G
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hP := mul_log_sub_half_le ht (mul_pos hb (exp_pos u))
    rw [log_mul hb.ne' (exp_ne_zero u),log_exp] at hP
    have hE : (a*exp (-u))*(b*exp u) = a*b := by
      rw [mul_mul_mul_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]
    have hR := sqrt_le_half_add (mul_nonneg ha.le (exp_nonneg (-u))) (mul_nonneg hb.le (exp_nonneg u))
    rw [hE] at hR
    linarith
  have hIK := hI.const_mul K
  have hIF : Integrable F := hIK.mono' hF.aestronglyMeasurable (ae_of_all _ fun u ↦ by
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact hM u)
  refine ⟨hIF,(integral_mono hIF hIK hM).trans_eq ?_⟩
  have hGamma := integral_complexScaledLogInverseGammaWeight (z := (s:ℂ))
    (by simpa only [Complex.ofReal_re] using hs) (show 0 < a/2 by positivity)
  have hInt : (∫ u, G u) = exp (-s*log (a/2))*Gamma s := by
    simp_rw [hG, integral_complex_ofReal,Complex.Gamma_ofReal,
      ← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp] at hGamma
    rw [← Complex.ofReal_mul] at hGamma
    exact Complex.ofReal_injective hGamma
  rw [integral_const_mul,hInt]
  unfold C K
  rw [log_div ha.ne' (by norm_num : (2:ℝ) ≠ 0)]
  calc
    _ = Gamma s * (exp (t*(log (2*t)-1-log b)-sqrt (a*b)) *
      exp (-s*(log a-log 2))) := by ring
    _ = _ := by
      rw [← exp_add,mul_assoc,← exp_add]
      congr 2
      ring

end HalfSpaceKPZ.Polymer
