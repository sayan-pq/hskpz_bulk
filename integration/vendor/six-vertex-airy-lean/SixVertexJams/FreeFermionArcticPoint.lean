import SixVertexJams.FreeFermionRows
import SixVertexJams.ArcticEnsembleScaling

/-!
# The free-fermion arctic point at row density one quarter

The coordinates and scale are evaluated in the manuscript's spectral
parameterization, at the point used for the Krawtchouk edge calculation.
-/

namespace SixVertexJams.FreeFermion

open Set Filter Spectral BoundaryTransform
open scoped Topology

noncomputable section

def parameters : Parameters :=
  ⟨.disordered, Real.pi / 4, Real.pi / 4, by positivity, by positivity, by
    intro _
    rw [max_self]
    linarith [Real.pi_pos]⟩

private theorem parameters_a : parameters.a = Real.sqrt 2 / 2 := by
  simp [Parameters.a, Parameters.aAt, parameters, sine]
private theorem parameters_b : parameters.b = Real.sqrt 2 / 2 := by
  simpa [Parameters.b, Parameters.bAt, parameters, sine] using Real.sin_pi_div_four
private theorem parameters_c : parameters.c = 1 := by
  change Real.sin (Real.pi / 4 + Real.pi / 4) = 1
  rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]

theorem parameters_weights_scale :
    parameters.weights.scale (Real.sqrt 2) (by positivity) = weights := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold Parameters.weights Weights.scale
  simp only [parameters_a, parameters_b, parameters_c, mul_one]
  have h : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by nlinarith
  simp only [h]
  rfl

theorem probability_parameters_eq_weights {N : ℕ} (σ : Configuration N) :
    σ.probability parameters.weights = σ.probability weights := by
  rw [← parameters_weights_scale, Configuration.probability_scale]

private theorem parameters_q : (parameters.weights.c / parameters.weights.b) ^ 2 = 2 := by
  change (parameters.c / parameters.b) ^ 2 = 2
  rw [parameters_c, parameters_b, div_pow, one_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem parameters_kappa : Reference.kappa parameters = 2 := by
  unfold Reference.kappa Reference.gamma
  change Real.pi / (2 * ((Real.pi / 4 + Real.pi / 4) / 2)) = 2
  field_simp [Real.pi_pos.ne']
  <;> ring

/-- At these weights the spectral boundary free energy has an elementary form. -/
theorem boundaryFreeEnergy_parameters {u : ℝ} (hu : 0 < u) :
    boundaryFreeEnergyCandidate parameters (continuousHReal parameters) u =
      Real.log ((1 + Real.exp u) / 2) := by
  let x := parameters.inverse u
  have hx := parameters.inverse_mem_open hu
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by
    have h : x < Real.pi / 4 := hx.2
    linarith [Real.pi_pos])
  have ha : 0 < parameters.aAt x :=
    parameters.aAt_pos ⟨(neg_lt_zero.mpr parameters.gammaPlus_pos).trans hx.1, hx.2⟩
  have hb : 0 < parameters.bAt x :=
    parameters.bAt_pos ⟨(neg_lt_zero.mpr parameters.gammaPlus_pos).trans hx.1, hx.2⟩
  have hsum : parameters.aAt x + parameters.bAt x = Real.sqrt 2 * Real.cos x := by
    change Real.sin (Real.pi / 4 - x) + Real.sin (Real.pi / 4 + x) = _
    rw [Real.sin_sub, Real.sin_add, Real.sin_pi_div_four]
    ring
  have hprod : Real.cos (2 * x) = 2 * parameters.aAt x * parameters.bAt x := by
    change Real.cos (2 * x) =
      2 * Real.sin (Real.pi / 4 - x) * Real.sin (Real.pi / 4 + x)
    rw [Real.cos_two_mul, Real.sin_sub, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [hsqrt, Real.sin_sq_add_cos_sq x,
      congrArg (fun a : ℝ => a * Real.cos x ^ 2) hsqrt,
      congrArg (fun a : ℝ => a * Real.sin x ^ 2) hsqrt]
  have ht : Real.exp u = parameters.bAt x / parameters.aAt x := by
    rw [← parameters.tilt_inverse hu.le, Parameters.tilt, Real.exp_log
      (parameters.tiltArg_pos ⟨(neg_lt_zero.mpr parameters.gammaPlus_pos).trans hx.1, hx.2⟩),
      Parameters.tiltArg, parameters_a, parameters_b, mul_div_mul_left _ _ (by positivity)]
  unfold boundaryFreeEnergyCandidate boundaryGrowthBase continuousHReal
  congr 1
  change parameters.bAt x / parameters.b *
      ((Real.sin (Reference.kappa parameters * parameters.gammaPlus) / Reference.kappa parameters) *
        (Real.sin (Reference.kappa parameters * x) / Reference.kappa parameters) /
        (Real.sin x * (Real.sin (Reference.kappa parameters * (parameters.gammaPlus + x)) /
          Reference.kappa parameters))) = _
  rw [parameters_kappa, parameters_b,
    show (2 : ℝ) * parameters.gammaPlus = Real.pi / 2 by
      change (2 : ℝ) * (Real.pi / 4) = _
      ring,
    show (2 : ℝ) * (parameters.gammaPlus + x) = Real.pi / 2 + 2 * x by
      change (2 : ℝ) * (Real.pi / 4 + x) = _
      ring,
    Real.sin_pi_div_two, show Real.sin (Real.pi / 2 + 2 * x) = Real.cos (2 * x) by
      rw [add_comm, Real.sin_add_pi_div_two], Real.sin_two_mul, hprod, ht]
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [hs.ne', ha.ne', hb.ne', (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
  rw [hsum, ← mul_assoc, ← pow_two, hsq]

private def logistic (u : ℝ) : ℝ := Real.exp u / (1 + Real.exp u)

private theorem hasDerivAt_logistic (u : ℝ) :
    HasDerivAt logistic (Real.exp u / (1 + Real.exp u) ^ 2) u := by
  have he := Real.hasDerivAt_exp u
  have hd : (1 + Real.exp u) ≠ 0 := by positivity
  refine (he.div (he.const_add 1) hd).congr_deriv ?_
  ring

private theorem secantMean_parameters {u : ℝ} (hu : 0 < u) :
    secantMeanAtTilt parameters u = logistic u := by
  have hD := hasDerivAt_continuous_boundaryFreeEnergy parameters (by decide) hu
  have he := Real.hasDerivAt_exp u
  have hpos : 0 < (1 + Real.exp u) / 2 := by positivity
  have hL : HasDerivAt (fun t => Real.log ((1 + Real.exp t) / 2)) (logistic u) u := by
    refine ((he.const_add 1).div_const 2 |>.log hpos.ne').congr_deriv ?_
    unfold logistic
    field_simp [hpos.ne', show (1 + Real.exp u) ≠ 0 by positivity]
  have h := hL.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hu)
    (fun _ ht => boundaryFreeEnergy_parameters ht))
  exact hD.unique h

private theorem secantMeanDerivative_parameters {u : ℝ} (hu : 0 < u) :
    secantMeanDerivativeAtTilt parameters u = Real.exp u / (1 + Real.exp u) ^ 2 := by
  have hD := hasDerivAt_secantMeanAtTilt parameters hu
  exact hD.unique ((hasDerivAt_logistic u).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hu) (fun _ ht => secantMean_parameters ht)))

private def rowFraction (u : ℝ) : ℝ := (Real.exp u - 1) ^ 2 / (2 * (Real.exp u ^ 2 + 1))

theorem curveHeightAtTilt_parameters {u : ℝ} (hu : 0 < u) :
    curveHeightAtTilt parameters u = rowFraction u := by
  have he : 1 < Real.exp u := by simpa using Real.exp_lt_exp.mpr hu
  have hp := Real.exp_pos u
  rw [curveHeightAtTilt_eq_arcticHeight parameters hu, parameters_q, arcticHeight,
    secantMeanDerivative_parameters hu, rowFraction, rowVariance]
  have h₁ : Real.exp u - 1 ≠ 0 := by linarith
  have h₂ : Real.exp u - 1 + 2 ≠ 0 := by linarith
  have h₃ : Real.exp u ^ 2 + 2 - 1 ≠ 0 := by linarith only [sq_nonneg (Real.exp u)]
  have h₄ : Real.exp u ^ 2 + 1 ≠ 0 := by positivity
  have h₅ : 1 + Real.exp u ≠ 0 := by positivity
  field_simp [h₁, h₂, h₃, h₄, h₅, hp.ne']
  <;> ring

theorem curveAbscissaAtTilt_parameters {u : ℝ} (hu : 0 < u) :
    curveAbscissaAtTilt parameters u = Real.exp u ^ 2 / (Real.exp u ^ 2 + 1) := by
  have he : 1 < Real.exp u := by simpa using Real.exp_lt_exp.mpr hu
  rw [curveAbscissaAtTilt_eq_arcticAbscissa parameters hu, arcticAbscissa, tangentLine,
    ← curveHeightAtTilt_eq_arcticHeight parameters hu, curveHeightAtTilt_parameters hu,
    secantMean_parameters hu, parameters_q]
  unfold logistic rowFraction rowSlope
  have h₁ : Real.exp u - 1 ≠ 0 := by linarith
  have h₂ : Real.exp u - 1 + 2 ≠ 0 := by linarith
  have h₃ : Real.exp u ^ 2 + 1 ≠ 0 := by positivity
  have h₄ : 1 + Real.exp u ≠ 0 := by positivity
  field_simp [h₁, h₂, h₃, h₄]
  <;> ring

/-- At the symmetric free-fermion weights, the southeast arctic arc
lies on the circle inscribed in the unit square. -/
theorem arcticCoordinates_mem_inscribedCircle {u : ℝ} (hu : 0 < u) :
    (curveAbscissaAtTilt parameters u - 1 / 2) ^ 2 +
      (curveHeightAtTilt parameters u - 1 / 2) ^ 2 = 1 / 4 := by
  rw [curveAbscissaAtTilt_parameters hu, curveHeightAtTilt_parameters hu, rowFraction]
  have h : Real.exp u ^ 2 + 1 ≠ 0 := by positivity
  field_simp [h]
  <;> ring

private theorem hasDerivAt_rowFraction (u : ℝ) :
    HasDerivAt rowFraction
      (Real.exp u * (Real.exp u ^ 2 - 1) / (Real.exp u ^ 2 + 1) ^ 2) u := by
  have he := Real.hasDerivAt_exp u
  have hD : 2 * (Real.exp u ^ 2 + 1) ≠ 0 := by positivity
  refine (((he.sub_const 1).pow 2).div (((he.pow 2).add_const 1).const_mul 2) hD).congr_deriv ?_
  have hD' : Real.exp u ^ 2 + 1 ≠ 0 := by positivity
  simp only [Pi.pow_apply]
  field_simp [hD, hD']
  <;> ring

/-- The walk tilt whose arctic row is at density one quarter. -/
def quarterTilt : ℝ := Real.log (2 + Real.sqrt 3)

theorem quarterTilt_pos : 0 < quarterTilt :=
  Real.log_pos (by linarith only [Real.sqrt_nonneg 3])

theorem exp_quarterTilt : Real.exp quarterTilt = 2 + Real.sqrt 3 :=
  Real.exp_log (by positivity)

private theorem expQuarter_sq_add : Real.exp quarterTilt ^ 2 + 1 = 4 * Real.exp quarterTilt := by
  rw [exp_quarterTilt]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem expQuarter_sq_sub :
    Real.exp quarterTilt ^ 2 - 1 = 2 * Real.sqrt 3 * Real.exp quarterTilt := by
  rw [exp_quarterTilt]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem curveHeightAtTilt_quarter : curveHeightAtTilt parameters quarterTilt = 1 / 4 := by
  rw [curveHeightAtTilt_parameters quarterTilt_pos, rowFraction, expQuarter_sq_add]
  have h : (Real.exp quarterTilt - 1) ^ 2 = 2 * Real.exp quarterTilt := by
    nlinarith only [expQuarter_sq_add]
  rw [h]
  field_simp [(Real.exp_pos quarterTilt).ne']

theorem curveAbscissaAtTilt_quarter :
    curveAbscissaAtTilt parameters quarterTilt = 1 / 2 + Real.sqrt 3 / 4 := by
  rw [curveAbscissaAtTilt_parameters quarterTilt_pos, expQuarter_sq_add,
    show Real.exp quarterTilt ^ 2 = (Real.exp quarterTilt) * Real.exp quarterTilt by ring,
    mul_comm (4 : ℝ), mul_div_mul_left _ _ (Real.exp_pos quarterTilt).ne', exp_quarterTilt]
  ring

theorem curveHeightAtTilt_deriv_quarter :
    deriv (curveHeightAtTilt parameters) quarterTilt = Real.sqrt 3 / 8 := by
  have hD := (hasDerivAt_rowFraction quarterTilt).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds quarterTilt_pos)
      (fun _ ht => curveHeightAtTilt_parameters ht))
  rw [hD.deriv, expQuarter_sq_add, expQuarter_sq_sub]
  field_simp [(Real.exp_pos quarterTilt).ne']
  <;> ring

theorem rowVariance_quarter :
    rowVariance ((parameters.weights.c / parameters.weights.b) ^ 2) quarterTilt = 2 / 3 := by
  rw [parameters_q, rowVariance]
  conv_lhs =>
    congr
    · rw [show Real.exp quarterTilt ^ 2 + 2 - 1 = Real.exp quarterTilt ^ 2 + 1 by ring,
        expQuarter_sq_add]
    · rw [← mul_pow, show (Real.exp quarterTilt - 1) * (Real.exp quarterTilt - 1 + 2) =
        Real.exp quarterTilt ^ 2 - 1 by ring, expQuarter_sq_sub]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp [(Real.exp_pos quarterTilt).ne']
  <;> ring

theorem arcticPhaseScale_quarter_cube :
    arcticPhaseScale parameters quarterTilt ^ 3 = Real.sqrt 3 / 24 := by
  unfold arcticPhaseScale
  rw [arcticCubicScale_cube (by rw [parameters_q]; norm_num) quarterTilt_pos
    (by rw [curveHeightAtTilt_deriv_quarter]; positivity), rowVariance_quarter,
    curveHeightAtTilt_deriv_quarter]
  ring

end

end SixVertexJams.FreeFermion
