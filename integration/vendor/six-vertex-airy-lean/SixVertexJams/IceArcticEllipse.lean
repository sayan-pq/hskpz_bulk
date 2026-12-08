import SixVertexJams.CurveAtTilt
import SixVertexJams.FreePathAction

/-!
# The ice-point arctic ellipse

At the symmetric ice parameters, the positive spectral shift
parametrizes the lower-right arc of the ellipse.
-/

namespace SixVertexJams.IcePoint

open Set Filter Spectral BoundaryTransform
open scoped Topology

noncomputable section

private abbrev gamma : ℝ := Real.pi / 3
private abbrev sGamma : ℝ := Real.sin gamma

/-- Symmetric ice spectral parameters, with three equal positive vertex weights. -/
def parameters : Parameters :=
  ⟨.disordered, gamma, gamma, by positivity, by positivity, by
    intro _
    rw [max_self]
    dsimp [gamma]
    linarith [Real.pi_pos]⟩

theorem parameters_equal_weights :
    parameters.a = parameters.b ∧ parameters.b = parameters.c := by
  constructor
  · simp [Parameters.a, Parameters.b, Parameters.aAt, Parameters.bAt, parameters, sine]
  · simp only [Parameters.b, Parameters.bAt, Parameters.c, parameters, add_zero, sine]
    rw [show gamma + gamma = Real.pi - gamma by dsimp [gamma]; ring, Real.sin_pi_sub]

private theorem sinGamma_pos : 0 < sGamma :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by dsimp [gamma]; linarith [Real.pi_pos])

private theorem parameters_q : (parameters.weights.c / parameters.weights.b) ^ 2 = 1 := by
  change (parameters.c / parameters.b) ^ 2 = 1
  rw [← parameters_equal_weights.2, div_self parameters.b_pos.ne', one_pow]

private theorem parameters_kappa : Reference.kappa parameters = 3 / 2 := by
  unfold Reference.kappa
  rw [Reference.two_mul_gamma]
  change Real.pi / (gamma + gamma) = 3 / 2
  field_simp [Real.pi_ne_zero]
  ring

private theorem sin_add_gamma (x : ℝ) : Real.sin (gamma + x) = sGamma * Real.cos x + Real.sin x / 2 := by
  rw [Real.sin_add, Real.cos_pi_div_three]
  ring

private theorem sin_sub_gamma (x : ℝ) : Real.sin (gamma - x) = sGamma * Real.cos x - Real.sin x / 2 := by
  rw [Real.sin_sub, Real.cos_pi_div_three]
  ring

private theorem cos_add_gamma (x : ℝ) : Real.cos (gamma + x) = Real.cos x / 2 - sGamma * Real.sin x := by
  rw [Real.cos_add, Real.cos_pi_div_three]
  ring

private theorem cos_sub_gamma (x : ℝ) : Real.cos (gamma - x) = Real.cos x / 2 + sGamma * Real.sin x := by
  rw [Real.cos_sub, Real.cos_pi_div_three]
  ring

private theorem sin_product_gamma (x : ℝ) :
    Real.sin (gamma - x) * Real.sin (gamma + x) = 3 / 4 - Real.sin x ^ 2 := by
  rw [sin_sub_gamma, sin_add_gamma]
  linear_combination Real.cos x ^ 2 * Real.sq_sin_pi_div_three +
    (3 / 4 : ℝ) * Real.sin_sq_add_cos_sq x

private theorem sin_three_mul_gamma (x : ℝ) :
    Real.sin (3 * x) = 4 * Real.sin x * Real.sin (gamma - x) * Real.sin (gamma + x) := by
  rw [Real.sin_three_mul, mul_assoc (4 * Real.sin x), sin_product_gamma]
  ring

private theorem sin_X_pos {x : ℝ} (hx : x ∈ Ioo 0 gamma) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by dsimp [gamma]; linarith [Real.pi_pos]))

private theorem strip_mem {x : ℝ} (hx : x ∈ Ioo 0 gamma) :
    x ∈ Ioo (-parameters.gammaPlus) parameters.gammaMinus :=
  ⟨(neg_lt_zero.mpr parameters.gammaPlus_pos).trans hx.1, hx.2⟩

private theorem rowSlope_parameters {u : ℝ} (hu : 0 < u) :
    rowSlope ((parameters.weights.c / parameters.weights.b) ^ 2) u =
      sGamma * Real.cos (parameters.inverse u) / Real.sin (parameters.inverse u) - 1 / 2 := by
  let x := parameters.inverse u
  have hx : x ∈ Ioo 0 gamma := parameters.inverse_mem_open hu
  have hxS := strip_mem hx
  have hA : 0 < Real.sin (gamma - x) := parameters.aAt_pos hxS
  have hS := sin_X_pos hx
  have hE : Real.exp u = Real.sin (gamma + x) / Real.sin (gamma - x) := by
    rw [← parameters.tilt_inverse hu.le, Parameters.tilt, Real.exp_log (parameters.tiltArg_pos hxS),
      Parameters.tiltArg, parameters_equal_weights.1, mul_div_mul_left _ _ parameters.b_pos.ne']
    rfl
  have hE₁ : Real.exp u - 1 = Real.sin x / Real.sin (gamma - x) := by
    rw [hE]
    have hdiff : Real.sin (gamma + x) - Real.sin (gamma - x) = Real.sin x := by
      rw [sin_add_gamma, sin_sub_gamma]
      ring
    rw [← hdiff, sub_div, div_self hA.ne']
  rw [parameters_q, rowSlope]
  have hD : Real.exp u - 1 + 1 = Real.exp u := by ring
  rw [hD, one_mul]
  have hcancel (a b : ℝ) (hb : b ≠ 0) : b / (a * b) = 1 / a := by
    rw [mul_comm a b, ← mul_div_mul_left (1 : ℝ) a hb, mul_one]
  rw [hcancel _ _ (Real.exp_ne_zero _), hE₁, one_div_div, sin_sub_gamma]
  change (sGamma * Real.cos x - Real.sin x / 2) / Real.sin x =
    sGamma * Real.cos x / Real.sin x - 1 / 2
  rw [sub_div, div_right_comm, div_self hS.ne']

private theorem reference_logDerivative_pair {x : ℝ} (hx : x ∈ Ioo 0 gamma) :
    Real.cos (Reference.kappa parameters * x) / continuousHReal parameters x -
      Real.cos (Reference.kappa parameters * (parameters.gammaPlus + x)) /
        continuousHReal parameters (parameters.gammaPlus + x) = 3 / Real.sin (3 * x) := by
  let z := (3 / 2 : ℝ) * x
  have hz₀ : 0 < z := mul_pos (by norm_num) hx.1
  have hz₁ : z < Real.pi / 2 := by
    have h := hx.2
    change x < Real.pi / 3 at h
    dsimp [z]
    linarith
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz₀ (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos z := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hz₁⟩
  have h₁ : (3 / 2 : ℝ) * (parameters.gammaPlus + x) = z + Real.pi / 2 := by
    change (3 / 2 : ℝ) * (gamma + x) = _
    dsimp [z, gamma]
    ring
  have h₂ : 3 * x = 2 * z := by dsimp [z]; ring
  unfold continuousHReal
  rw [parameters_kappa, h₁, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, h₂, Real.sin_two_mul]
  change Real.cos z / (Real.sin z / (3 / 2)) - -Real.sin z / (Real.cos z / (3 / 2)) =
    3 / (2 * Real.sin z * Real.cos z)
  field_simp [hs.ne', hc.ne']
  linear_combination Real.sin_sq_add_cos_sq z

private theorem secantMean_parameters {u : ℝ} (hu : 0 < u) :
    secantMeanAtTilt parameters u =
      1 / 2 + sGamma * (1 - Real.cos (parameters.inverse u)) / Real.sin (parameters.inverse u) := by
  let x := parameters.inverse u
  have hx : x ∈ Ioo 0 gamma := parameters.inverse_mem_open hu
  have hxS := strip_mem hx
  have hS := sin_X_pos hx
  have hA : 0 < Real.sin (gamma - x) := parameters.aAt_pos hxS
  have hB : 0 < Real.sin (gamma + x) := parameters.bAt_pos hxS
  have hD := hasDerivAt_log_growthBase parameters (continuousHReal parameters) (x := x) hx
    (fun _ hz => continuousHReal_pos parameters hz)
    (fun y _ => (continuousHReal_hasDerivAt parameters y).differentiableAt)
  rw [(continuousHReal_hasDerivAt parameters x).deriv,
      (continuousHReal_hasDerivAt parameters (parameters.gammaPlus + x)).deriv] at hD
  have hD' := hD.comp u (parameters.hasDerivAt_inverse hu)
  have hL := hasDerivAt_continuous_boundaryFreeEnergy parameters (by decide) hu
  rw [hL.unique hD']
  have hK : parameters.kernel x = sGamma / (Real.sin (gamma - x) * Real.sin (gamma + x)) := by
    unfold Parameters.kernel
    rw [← parameters_equal_weights.2]
    simp [Parameters.b, Parameters.bAt, Parameters.aAt, parameters, sine]
  rw [hK]
  have he :
      Parameters.cotangent parameters.regime (parameters.gammaPlus + x) -
        Parameters.cotangent parameters.regime x +
        Real.cos (Reference.kappa parameters * x) / continuousHReal parameters x -
        Real.cos (Reference.kappa parameters * (parameters.gammaPlus + x)) /
          continuousHReal parameters (parameters.gammaPlus + x) =
      Real.cos (gamma + x) / Real.sin (gamma + x) - Real.cos x / Real.sin x + 3 / Real.sin (3 * x) := by
    rw [add_sub_assoc, reference_logDerivative_pair hx]
    rfl
  rw [he, sin_three_mul_gamma, inv_div]
  have hPB : Real.cos (gamma + x) * Real.sin (gamma - x) =
      sGamma / 2 - Real.cos x * Real.sin x := by
    rw [cos_add_gamma, sin_sub_gamma]
    linear_combination (-Real.cos x * Real.sin x) * Real.sq_sin_pi_div_three +
      (sGamma / 2) * Real.sin_sq_add_cos_sq x
  have hElim (a b s k c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (hk : k ≠ 0) :
      (d / b - c / s + 3 / (4 * s * a * b)) * (a * b / k) =
      (d * a - c * (a * b) / s + (3 / 4 : ℝ) / s) / k := by
    field_simp [ha, hb, hs, hk]
  rw [hElim _ _ _ _ _ _ hA.ne' hB.ne' hS.ne' sinGamma_pos.ne', hPB, sin_product_gamma]
  have hEnd (k s c : ℝ) (hs : s ≠ 0) (hk : k ≠ 0) (hK : k ^ 2 = 3 / 4) :
      (k / 2 - c * s - c * (3 / 4 - s ^ 2) / s + (3 / 4 : ℝ) / s) / k =
      1 / 2 + k * (1 - c) / s := by
    field_simp [hs, hk]
    linear_combination (8 * c - 8) * hK
  exact hEnd _ _ _ hS.ne' sinGamma_pos.ne' Real.sq_sin_pi_div_three

private theorem hasDerivAt_secant_of_shift {x : ℝ} (hx : x ∈ Ioo 0 gamma) :
    HasDerivAt (fun z : ℝ => 1 / 2 + sGamma * (1 - Real.cos z) / Real.sin z)
      (sGamma * (1 - Real.cos x) / Real.sin x ^ 2) x := by
  refine ((((Real.hasDerivAt_cos x).const_sub 1).const_mul sGamma).div
    (Real.hasDerivAt_sin x) (sin_X_pos hx).ne' |>.const_add (1 / 2)).congr_deriv ?_
  field_simp [(sin_X_pos hx).ne']
  linear_combination Real.sin_sq_add_cos_sq x

private theorem hasDerivAt_slope_of_shift {x : ℝ} (hx : x ∈ Ioo 0 gamma) :
    HasDerivAt (fun z : ℝ => sGamma * Real.cos z / Real.sin z - 1 / 2)
      (-sGamma / Real.sin x ^ 2) x := by
  refine (((Real.hasDerivAt_cos x).const_mul sGamma).div
    (Real.hasDerivAt_sin x) (sin_X_pos hx).ne' |>.sub_const (1 / 2)).congr_deriv ?_
  field_simp [(sin_X_pos hx).ne']
  linear_combination -Real.sin_sq_add_cos_sq x

private theorem secantMeanDerivative_parameters {u : ℝ} (hu : 0 < u) :
    secantMeanDerivativeAtTilt parameters u =
      (sGamma / Real.sin (parameters.inverse u) ^ 2) * (parameters.kernel (parameters.inverse u))⁻¹ *
        (1 - Real.cos (parameters.inverse u)) := by
  have hx := parameters.inverse_mem_open hu
  have h := ((hasDerivAt_secant_of_shift hx).comp u (parameters.hasDerivAt_inverse hu)).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hu) (fun _ hz => secantMean_parameters hz))
  rw [(hasDerivAt_secantMeanAtTilt parameters hu).unique h]
  ring

private theorem rowVariance_parameters {u : ℝ} (hu : 0 < u) :
    rowVariance ((parameters.weights.c / parameters.weights.b) ^ 2) u =
      (sGamma / Real.sin (parameters.inverse u) ^ 2) * (parameters.kernel (parameters.inverse u))⁻¹ := by
  have hq : 0 < (parameters.weights.c / parameters.weights.b) ^ 2 := by rw [parameters_q]; norm_num
  have hx := parameters.inverse_mem_open hu
  have h := ((hasDerivAt_slope_of_shift hx).comp u (parameters.hasDerivAt_inverse hu)).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hu) (fun _ hz => rowSlope_parameters hz))
  have he := (hasDerivAt_rowSlope hq hu).unique h
  simpa only [neg_div, neg_mul, neg_inj] using he

/-- At the ice point the shift ξ gives the parameter θ = π/3 − ξ of the arctic arc. -/
theorem curveAtTilt_coordinates {u : ℝ} (hu : 0 < u) :
    curveAbscissaAtTilt parameters u = Real.cos (gamma - parameters.inverse u) ∧
      curveHeightAtTilt parameters u = 1 - Real.cos (parameters.inverse u) := by
  let x := parameters.inverse u
  have hx : x ∈ Ioo 0 gamma := parameters.inverse_mem_open hu
  have hV : 0 < (sGamma / Real.sin x ^ 2) * (parameters.kernel x)⁻¹ :=
    mul_pos (div_pos sinGamma_pos (pow_pos (sin_X_pos hx) _))
      (inv_pos.mpr (parameters.kernel_pos (strip_mem hx)))
  have hY : curveHeightAtTilt parameters u = 1 - Real.cos x := by
    rw [curveHeightAtTilt_eq_arcticHeight parameters hu, arcticHeight,
      secantMeanDerivative_parameters hu, rowVariance_parameters hu]
    change (sGamma / Real.sin x ^ 2 * (parameters.kernel x)⁻¹ * (1 - Real.cos x)) /
      (sGamma / Real.sin x ^ 2 * (parameters.kernel x)⁻¹) = _
    field_simp [hV.ne', (sin_X_pos hx).ne', sinGamma_pos.ne',
      (parameters.kernel_pos (strip_mem hx)).ne']
  refine ⟨?_, hY⟩
  rw [curveAbscissaAtTilt_eq_arcticAbscissa parameters hu, arcticAbscissa, tangentLine,
    ← curveHeightAtTilt_eq_arcticHeight parameters hu, hY, rowSlope_parameters hu,
    secantMean_parameters hu, cos_sub_gamma]
  change 1 / 2 + sGamma * (1 - Real.cos x) / Real.sin x +
    (sGamma * Real.cos x / Real.sin x - 1 / 2) * (1 - Real.cos x) =
    Real.cos x / 2 + sGamma * Real.sin x
  field_simp [(sin_X_pos hx).ne']
  linear_combination -2 * sGamma * Real.sin_sq_add_cos_sq x

/-- Every angle strictly between zero and π/3 occurs on the arctic arc. -/
theorem exists_tilt_curveAtAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 3)) :
    ∃ u > 0, curveAbscissaAtTilt parameters u = Real.cos θ ∧
      curveHeightAtTilt parameters u = 1 - Real.cos (Real.pi / 3 - θ) := by
  let x := gamma - θ
  have hx : x ∈ Ioo 0 gamma := ⟨sub_pos.mpr hθ.2, sub_lt_self _ hθ.1⟩
  let u := parameters.tilt x
  have hu : 0 < u := parameters.tilt_pos hx
  have hi : parameters.inverse u = x := parameters.inverse_tilt ⟨hx.1.le, hx.2⟩
  refine ⟨u, hu, ?_⟩
  rw [curveAtTilt_coordinates hu |>.1, curveAtTilt_coordinates hu |>.2, hi]
  rw [show gamma - x = θ by dsimp [x]; ring]
  exact ⟨rfl, rfl⟩

/-- The arctic curve is exactly the open ellipse arc parametrized in §1.3. -/
theorem curveAtTilt_image :
    (fun u => (curveAbscissaAtTilt parameters u, curveHeightAtTilt parameters u)) '' Ioi 0 =
      (fun θ => (Real.cos θ, 1 - Real.cos (Real.pi / 3 - θ))) '' Ioo 0 (Real.pi / 3) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hξ := parameters.inverse_mem_open hu
    let θ := gamma - parameters.inverse u
    refine ⟨θ, ⟨sub_pos.mpr hξ.2, sub_lt_self _ hξ.1⟩, ?_⟩
    have he : gamma - θ = parameters.inverse u := by dsimp [θ]; ring
    change (Real.cos θ, 1 - Real.cos (gamma - θ)) = _
    rw [he]
    exact (Prod.ext (curveAtTilt_coordinates hu).1 (curveAtTilt_coordinates hu).2).symm
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨u, hu, hX, hY⟩ := exists_tilt_curveAtAngle hθ
    exact ⟨u, hu, Prod.ext hX hY⟩

/-- The symmetric ice curve lies on the manuscript's ellipse. -/
theorem curveAtTilt_ellipse {u : ℝ} (hu : 0 < u) :
    let X := curveAbscissaAtTilt parameters u
    let Y := curveHeightAtTilt parameters u
    X ^ 2 - X * (1 - Y) + (1 - Y) ^ 2 = 3 / 4 := by
  dsimp only
  rw [curveAtTilt_coordinates hu |>.1, curveAtTilt_coordinates hu |>.2]
  let x := parameters.inverse u
  rw [show (1 - (1 - Real.cos x)) = Real.cos x by ring, cos_sub_gamma]
  linear_combination Real.sin x ^ 2 * Real.sq_sin_pi_div_three +
    (3 / 4 : ℝ) * Real.sin_sq_add_cos_sq x

/-- At equal weights the free-path action is the negative entropy density of weak compositions. -/
theorem freePathAction_eq_entropy {w : ℝ} (hw : 0 ≤ w) :
    freePathAction parameters.weights w =
      w * Real.log w - (1 + w) * Real.log (1 + w) := by
  rcases eq_or_lt_of_le hw with h | h
  · subst w
    rw [freePathAction_zero]
    simp
  let u := Real.log ((1 + w) / w)
  have h₁ : 0 < 1 + w := by positivity
  have hU : 0 < u := Real.log_pos ((lt_div_iff₀ h).mpr (by linarith))
  have hE : Real.exp u = (1 + w) / w := Real.exp_log (div_pos h₁ h)
  have hE₁ : Real.exp u - 1 = 1 / w := by
    rw [hE, add_div, div_self h.ne']
    ring
  have hV : stepMean parameters.weights u = w := by
    rw [stepMean_eq_rowSlope, parameters_q, rowSlope, one_mul,
      show (Real.exp u - 1 + 1) = Real.exp u by ring, hE₁, hE]
    field_simp [h.ne', h₁.ne']
  have hΛ : rowFreeEnergy parameters.weights u = Real.log (1 + w) := by
    rw [rowFreeEnergy_eq_rowEnergy, parameters_q, rowEnergy, hE₁, one_div_div, div_one]
  rw [← hV, freePathAction_at_mean parameters.weights hU, freePathSupport, hV, hΛ]
  unfold u
  rw [Real.log_div h₁.ne' h.ne']
  ring

end

end SixVertexJams.IcePoint
