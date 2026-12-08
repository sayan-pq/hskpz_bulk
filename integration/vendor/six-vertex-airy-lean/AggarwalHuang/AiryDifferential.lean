import SixVertexJams.AiryTracyWidom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Airy differential equation

The defining contour permits differentiation under its integral. Integration
by parts along the contour gives the differential equation and then the
Wronskian and diagonal formulas for the Airy kernel.
-/

namespace AggarwalHuang

open MeasureTheory Set Filter Complex SixVertexJams Airy
open scoped Topology

noncomputable section

private def airyContourPoint (u : ℝ) : ℂ := 1 + (u : ℂ) * I

private def airyMomentIntegrand (k : ℕ) (x u : ℝ) : ℂ :=
  (-airyContourPoint u) ^ k * airyVertical x 1 u

private def airyMoment (k : ℕ) (x : ℝ) : ℂ := ∫ u, airyMomentIntegrand k x u

private def airyEnvelope (k : ℕ) (u : ℝ) : ℝ :=
  (|u| + 1) ^ k * Real.exp (-(u ^ 2))

private theorem integrable_airyEnvelope (k : ℕ) : Integrable (airyEnvelope k) := by
  change Integrable (fun u : ℝ => (|u| + 1) ^ k * Real.exp (-(u ^ 2)))
  simp_rw [add_pow, one_pow, mul_one, Finset.sum_mul]
  apply integrable_finsetSum
  intro j _
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (j : ℝ))
    zero_lt_one ((by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg j))).norm
  simp only [Real.rpow_natCast, norm_mul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (Real.exp_nonneg _), neg_one_mul] at h
  convert h.const_mul ((k.choose j : ℕ) : ℝ) using 1
  funext u
  ring

private theorem continuous_airyMomentIntegrand_right (k : ℕ) (x : ℝ) :
    Continuous (airyMomentIntegrand k x) := by
  unfold airyMomentIntegrand airyContourPoint airyVertical airyEntire
  fun_prop

private theorem norm_airyMomentIntegrand_le (k : ℕ) (x u : ℝ) :
    ‖airyMomentIntegrand k x u‖ ≤ Real.exp (1 / 3 - x) * airyEnvelope k u := by
  have hz : ‖airyContourPoint u‖ ≤ |u| + 1 := by
    unfold airyContourPoint
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_comm] using
      (norm_add_le (1 : ℂ) ((u : ℂ) * I))
  rw [airyMomentIntegrand, norm_mul, norm_pow, norm_neg, norm_airyVertical, airyEnvelope]
  have hExp : (1 : ℝ) ^ 3 / 3 - x * 1 - 1 * u ^ 2 = (1 / 3 - x) + -(u ^ 2) := by ring
  rw [hExp, Real.exp_add, ← mul_left_comm]
  gcongr

private theorem integrable_airyMomentIntegrand (k : ℕ) (x : ℝ) :
    Integrable (airyMomentIntegrand k x) :=
  ((integrable_airyEnvelope k).const_mul _).mono'
    (continuous_airyMomentIntegrand_right k x).aestronglyMeasurable
    (Eventually.of_forall (norm_airyMomentIntegrand_le k x))

private theorem hasDerivAt_airyMomentIntegrand_left (k : ℕ) (x u : ℝ) :
    HasDerivAt (fun q : ℝ => airyMomentIntegrand k q u) (airyMomentIntegrand (k + 1) x u) x := by
  let z := airyContourPoint u
  let v (q : ℂ) := ((1 / 3 : ℝ) : ℂ) * z ^ 3 - q * z
  have hv : HasDerivAt v (-z) (x : ℂ) := by
    simpa [v] using ((hasDerivAt_id (x : ℂ)).mul_const z).const_sub (((1 / 3 : ℝ) : ℂ) * z ^ 3)
  have h := (hv.cexp.const_mul ((-z) ^ k)).comp_ofReal
  convert h using 1
  · rfl
  unfold airyMomentIntegrand airyVertical airyEntire
  change (-z) ^ (k + 1) * Complex.exp (v x) = _
  rw [pow_succ]
  ring

private theorem hasDerivAt_airyMoment (k : ℕ) (x : ℝ) :
    HasDerivAt (airyMoment k) (airyMoment (k + 1) x) x := by
  have hm : ∀ᶠ q in 𝓝 x, AEStronglyMeasurable (airyMomentIntegrand k q) :=
    Eventually.of_forall fun q => (continuous_airyMomentIntegrand_right k q).aestronglyMeasurable
  have hB : ∀ᵐ u : ℝ, ∀ q ∈ Metric.ball x 1,
      ‖airyMomentIntegrand (k + 1) q u‖ ≤ Real.exp (1 / 3 - x + 1) * airyEnvelope (k + 1) u := by
    filter_upwards with u q hq
    have hq' : |q - x| < 1 := by simpa [Real.dist_eq] using hq
    refine (norm_airyMomentIntegrand_le (k + 1) q u).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hq').1]))
      (by unfold airyEnvelope; positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ zero_lt_one) hm
    (integrable_airyMomentIntegrand k x)
    (continuous_airyMomentIntegrand_right (k + 1) x).aestronglyMeasurable
    hB ((integrable_airyEnvelope (k + 1)).const_mul _)
    (Eventually.of_forall fun u q _ => hasDerivAt_airyMomentIntegrand_left k q u)).2

private theorem hasDerivAt_airyVertical_right (x u : ℝ) :
    HasDerivAt (airyVertical x 1)
      (I * (airyContourPoint u ^ 2 - (x : ℂ)) * airyVertical x 1 u) u := by
  let z (q : ℂ) := 1 + q * I
  have hz : HasDerivAt z I (u : ℂ) := by
    simpa [z] using ((hasDerivAt_id (u : ℂ)).mul_const I).const_add (1 : ℂ)
  have h := (((hz.pow 3).const_mul (((1 / 3 : ℝ) : ℂ))).sub (hz.const_mul (x : ℂ))).cexp.comp_ofReal
  convert h using 1
  · rfl
  unfold airyContourPoint airyVertical airyEntire
  norm_num [z]
  ring

private theorem tendsto_airyVertical_atTop (x : ℝ) :
    Tendsto (airyVertical x 1) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_airyVertical, one_pow, mul_one, one_mul,
    show ∀ u : ℝ, 1 / 3 - x - u ^ 2 = (1 / 3 - x) + -(u ^ 2) from fun u => by ring,
    Real.exp_add]
  have h : Tendsto (fun u : ℝ => -(u ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp h).const_mul (Real.exp (1 / 3 - x))

private theorem tendsto_airyVertical_atBot (x : ℝ) :
    Tendsto (airyVertical x 1) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_airyVertical_atTop x))).comp
    (tendsto_neg_atBot_atTop (G := ℝ))
  simpa only [Function.comp_def, norm_airyVertical, neg_sq] using h

private theorem airyMoment_two_eq (x : ℝ) : airyMoment 2 x = (x : ℂ) * airyMoment 0 x := by
  have he (u : ℝ) : I * (airyContourPoint u ^ 2 - (x : ℂ)) * airyVertical x 1 u =
      I * (airyMomentIntegrand 2 x u - (x : ℂ) * airyMomentIntegrand 0 x u) := by
    simp only [airyMomentIntegrand, neg_sq, pow_zero, one_mul]
    ring
  have hInt :
      Integrable (fun u => I * (airyContourPoint u ^ 2 - (x : ℂ)) * airyVertical x 1 u) := by
    simp_rw [he]
    exact ((integrable_airyMomentIntegrand 2 x).sub
      ((integrable_airyMomentIntegrand 0 x).const_mul _)).const_mul _
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_airyVertical_right x) hInt
    (tendsto_airyVertical_atBot x) (tendsto_airyVertical_atTop x)
  simp_rw [he] at h
  rw [integral_const_mul, integral_sub (integrable_airyMomentIntegrand 2 x)
      ((integrable_airyMomentIntegrand 0 x).const_mul _), integral_const_mul, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left I_ne_zero)

private theorem ai_eq_airyMoment_zero (x : ℝ) :
    ai x = (airyMoment 0 x).re / (2 * Real.pi) := by
  simp [ai, airyMoment, airyMomentIntegrand]

/-- The derivative of the Airy function, represented by its differentiated contour. -/
def aiPrime (x : ℝ) : ℝ := (airyMoment 1 x).re / (2 * Real.pi)

private theorem hasDerivAt_airyMoment_re (k : ℕ) (x : ℝ) :
    HasDerivAt (fun q => (airyMoment k q).re) (airyMoment (k + 1) x).re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_airyMoment k x)

theorem hasDerivAt_ai (x : ℝ) : HasDerivAt ai (aiPrime x) x := by
  rw [show ai = fun q => (airyMoment 0 q).re / (2 * Real.pi) from funext ai_eq_airyMoment_zero]
  exact (hasDerivAt_airyMoment_re 0 x).div_const (2 * Real.pi)

/-- The Airy function solves (y''(x)=xy(x)). -/
theorem hasDerivAt_aiPrime (x : ℝ) : HasDerivAt aiPrime (x * ai x) x := by
  have h := (hasDerivAt_airyMoment_re 1 x).div_const (2 * Real.pi)
  unfold aiPrime
  convert h using 1
  rw [show (1 + 1 : ℕ) = 2 by decide, airyMoment_two_eq, ai_eq_airyMoment_zero,
    Complex.re_ofReal_mul]
  ring

/-- An exponential bound for the first derivative on the positive half-line. -/
theorem exists_aiPrime_exp_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |aiPrime x| ≤ C * Real.exp (-x) := by
  let G := ∫ u, airyEnvelope 1 u
  have hG : 0 ≤ G := integral_nonneg fun u => by unfold airyEnvelope; positivity
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨Real.exp (1 / 3) * G / (2 * Real.pi), by positivity, ?_⟩
  intro x
  rw [aiPrime, abs_div, abs_of_pos hp]
  calc
    _ ≤ (∫ u, ‖airyMomentIntegrand 1 x u‖) / (2 * Real.pi) := by
      exact div_le_div_of_nonneg_right
        ((abs_re_le_norm _).trans (norm_integral_le_integral_norm _)) hp.le
    _ ≤ (∫ u, Real.exp (1 / 3 - x) * airyEnvelope 1 u) / (2 * Real.pi) := by
      exact div_le_div_of_nonneg_right (integral_mono
        (integrable_airyMomentIntegrand 1 x).norm ((integrable_airyEnvelope 1).const_mul _)
        (norm_airyMomentIntegrand_le 1 x)) hp.le
    _ = _ := by
      rw [integral_const_mul, sub_eq_add_neg, Real.exp_add]
      change Real.exp (1 / 3) * Real.exp (-x) * G / (2 * Real.pi) = _
      ring

private theorem tendsto_zero_of_ai_bound {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ x, |f x| ≤ C * Real.exp (-x)) : Tendsto f atTop (𝓝 0) := by
  have hExp := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))).const_mul C
  apply squeeze_zero_norm (fun x => by simpa using h x)
  simpa [Function.comp_def] using hExp

theorem tendsto_ai_atTop : Tendsto ai atTop (𝓝 0) := by
  obtain ⟨_, _, h⟩ := exists_ai_exp_bound zero_lt_one
  exact tendsto_zero_of_ai_bound (fun x => by simpa using h x)

theorem tendsto_aiPrime_atTop : Tendsto aiPrime atTop (𝓝 0) := by
  obtain ⟨_, _, h⟩ := exists_aiPrime_exp_bound
  exact tendsto_zero_of_ai_bound h

private theorem tendsto_mul_ai_atTop : Tendsto (fun x => x * ai x) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := exists_ai_exp_bound zero_lt_one
  apply squeeze_zero_norm' (f := fun x => x * ai x) (a := fun x => C * (x * Real.exp (-x)))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
    calc
      _ ≤ x * (C * Real.exp (-1 * x)) := mul_le_mul_of_nonneg_left (h x) hx
      _ = _ := by rw [neg_one_mul]; ring
  · simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C

private theorem hasDerivAt_ai_comp_add (x u : ℝ) :
    HasDerivAt (fun v => ai (x + v)) (aiPrime (x + u)) u := by
  simpa only [Function.comp_def, mul_one] using
    (hasDerivAt_ai (x + u)).comp u ((hasDerivAt_id u).const_add x)

private theorem hasDerivAt_aiPrime_comp_add (x u : ℝ) :
    HasDerivAt (fun v => aiPrime (x + v)) ((x + u) * ai (x + u)) u := by
  simpa only [Function.comp_def, mul_one] using
    (hasDerivAt_aiPrime (x + u)).comp u ((hasDerivAt_id u).const_add x)

theorem airyKernel_factor_integrable (x y : ℝ) :
    IntegrableOn (fun u : ℝ => ai (x + u) * ai (y + u)) (Ioi 0) := by
  simpa using extendedKernel_integrable 0 x 0 y

/-- The Christoffel–Darboux formula for the off-diagonal Airy kernel. -/
theorem airyKernel_offDiag {x y : ℝ} (hxy : x ≠ y) :
    airyKernel x y = (ai x * aiPrime y - aiPrime x * ai y) / (x - y) := by
  let W (u : ℝ) := ai (x + u) * aiPrime (y + u) - aiPrime (x + u) * ai (y + u)
  have hDeriv (u : ℝ) :
      HasDerivAt W ((y - x) * (ai (x + u) * ai (y + u))) u := by
    convert ((hasDerivAt_ai_comp_add x u).mul (hasDerivAt_aiPrime_comp_add y u)).sub
      ((hasDerivAt_aiPrime_comp_add x u).mul (hasDerivAt_ai_comp_add y u)) using 1
    ring
  have hX : Tendsto (fun u : ℝ => x + u) atTop atTop :=
    tendsto_atTop_add_const_left _ x tendsto_id
  have hY : Tendsto (fun u : ℝ => y + u) atTop atTop :=
    tendsto_atTop_add_const_left _ y tendsto_id
  have hW : Tendsto W atTop (𝓝 0) := by
    simpa only [W, Function.comp_def, mul_zero, sub_self] using
      (((tendsto_ai_atTop.comp hX).mul (tendsto_aiPrime_atTop.comp hY)).sub
        ((tendsto_aiPrime_atTop.comp hX).mul (tendsto_ai_atTop.comp hY)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun u _ => hDeriv u)
    ((airyKernel_factor_integrable x y).const_mul _) hW
  rw [integral_const_mul, zero_sub] at h
  change (y - x) * airyKernel x y = -W 0 at h
  simp only [W, add_zero] at h
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).2
  linarith only [h, show airyKernel x y * (x - y) = -((y - x) * airyKernel x y) by ring]

private def airyDiagonal (x : ℝ) : ℝ := aiPrime x ^ 2 - x * ai x ^ 2

private theorem hasDerivAt_airyDiagonal (x : ℝ) :
    HasDerivAt airyDiagonal (-(ai x ^ 2)) x := by
  convert ((hasDerivAt_aiPrime x).pow 2).sub ((hasDerivAt_id x).mul ((hasDerivAt_ai x).pow 2)) using 1
  · rfl
  · simp only [airyDiagonal, id_eq, Pi.pow_apply]
    ring

private theorem tendsto_airyDiagonal_atTop : Tendsto airyDiagonal atTop (𝓝 0) := by
  have h := (tendsto_aiPrime_atTop.pow 2).sub (tendsto_mul_ai_atTop.mul tendsto_ai_atTop)
  convert h using 1
  · funext x
    unfold airyDiagonal
    ring
  · norm_num

/-- The diagonal Airy kernel is the squared derivative minus (x) times the squared function. -/
theorem airyKernel_diag (x : ℝ) : airyKernel x x = aiPrime x ^ 2 - x * ai x ^ 2 := by
  have hDeriv (u : ℝ) :
      HasDerivAt (fun v => airyDiagonal (x + v)) (-(ai (x + u) ^ 2)) u := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_airyDiagonal (x + u)).comp u ((hasDerivAt_id u).const_add x)
  have hT : Tendsto (fun u : ℝ => x + u) atTop atTop :=
    tendsto_atTop_add_const_left _ x tendsto_id
  have hInt : IntegrableOn (fun u => -(ai (x + u) ^ 2)) (Ioi 0) := by
    rw [show (fun u => -(ai (x + u) ^ 2)) = -(fun u => ai (x + u) * ai (x + u)) from by ext; simp [pow_two]]
    exact (airyKernel_factor_integrable x x).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun u _ => hDeriv u) hInt (tendsto_airyDiagonal_atTop.comp hT)
  rw [integral_neg, zero_sub, neg_inj, add_zero] at h
  simpa only [airyKernel, pow_two, airyDiagonal] using h

theorem hasDerivAt_airyKernel_diag (x : ℝ) :
    HasDerivAt (fun y => airyKernel y y) (-(ai x ^ 2)) x := by
  rw [show (fun y => airyKernel y y) = airyDiagonal from funext airyKernel_diag]
  exact hasDerivAt_airyDiagonal x

private theorem tendsto_mul_airyDiagonal_atTop :
    Tendsto (fun x => x * airyDiagonal x) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, _, h⟩ := exists_extendedKernel_exp_bound 0 0
  let g (x : ℝ) := (C / (2 * c)) * ((2 * c * x) * Real.exp (-(2 * c * x)))
  apply squeeze_zero_norm' (f := fun x => x * airyDiagonal x) (a := g)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, show airyDiagonal x = airyKernel x x from
      (airyKernel_diag x).symm]
    have hK := h x x
    rw [extendedKernel_same_time] at hK
    calc
      _ ≤ x * (C * Real.exp (-c * (x + x))) := mul_le_mul_of_nonneg_left hK hx
      _ = g x := by
        unfold g
        rw [show -c * (x + x) = -(2 * c * x) by ring]
        field_simp
  · have hExp : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hScale : Tendsto (fun x : ℝ => 2 * c * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa only [g, Function.comp_def, mul_zero] using (hExp.comp hScale).const_mul (C / (2 * c))

/-- The primitive of the diagonal Airy kernel gives its exact integral over a half-line. -/
theorem integral_Ioi_airyKernel_diag (s : ℝ) :
    (∫ x in Ioi s, airyKernel x x) =
      -(2 * s * airyKernel s s + ai s * aiPrime s) / 3 := by
  let F (x : ℝ) := (2 * x * airyDiagonal x + ai x * aiPrime x) / 3
  have hDeriv (x : ℝ) : HasDerivAt F (airyKernel x x) x := by
    rw [airyKernel_diag]
    convert ((((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_airyDiagonal x)).add
      ((hasDerivAt_ai x).mul (hasDerivAt_aiPrime x))).div_const 3 using 1
    · funext y
      simp [F, Pi.add_apply, Pi.mul_apply]
    · simp only [airyDiagonal, id_eq, Pi.pow_apply]
      ring
  have hInt : IntegrableOn (fun x => airyKernel x x) (Ioi s) := by
    obtain ⟨c, C, hc, _, h⟩ := exists_extendedKernel_exp_bound 0 0
    have hCont : Continuous (fun x => airyKernel x x) := by
      simp_rw [airyKernel_diag]
      exact (show Differentiable ℝ airyDiagonal from fun x =>
        (hasDerivAt_airyDiagonal x).differentiableAt).continuous
    refine ((integrableOn_exp_mul_Ioi (show -2 * c < 0 by linarith) s).const_mul C).mono'
      hCont.aestronglyMeasurable ?_
    filter_upwards with x
    have hx := h x x
    rw [extendedKernel_same_time] at hx
    simpa only [Real.norm_eq_abs, show -c * (x + x) = -2 * c * x by ring] using hx
  have hF : Tendsto F atTop (𝓝 0) := by
    have h := ((tendsto_mul_airyDiagonal_atTop.const_mul 2).add
      (tendsto_ai_atTop.mul tendsto_aiPrime_atTop)).div_const (3 : ℝ)
    simpa [F, mul_assoc] using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hDeriv x) hInt hF]
  simp only [F, zero_sub, ← neg_div]
  rw [airyKernel_diag]
  rfl

end

end AggarwalHuang
