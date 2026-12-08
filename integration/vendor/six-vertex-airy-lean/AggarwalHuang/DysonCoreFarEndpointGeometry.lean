import AggarwalHuang.DysonCoreFarTypeIOneSidedBound
import AggarwalHuang.DysonMorseOwnLeftEndpoint
import AggarwalHuang.DysonMorseCoreLogDefectZero
import AggarwalHuang.DysonExponentialCutCoreGauge
import AggarwalHuang.DysonDampedCutEndpointGeometry
import AggarwalHuang.DysonUndampedEndpointGeometry
import AggarwalHuang.DysonDampedSignedMorseDomination
import AggarwalHuang.UndampedPhaseDomination

/-! # Sharp `10 * r` left-endpoint geometry, zero branch defect, and log-cut bounds

This module establishes the geometric and logarithmic estimates for the left cutoff
endpoint `z₀ = S(-10 * r)` (at phase `100 * (P^2)⁻¹`):
1. Sharp `8/7` Morse inverse bound and `(5/2) * r` real-part shift of `S(-10 * r)`,
   yielding a uniform `r / 2` real-part gap to the entire core and local descent sheet.
2. Exact vanishing of `nativeReflectedSimplePoleLogDefect` on the full open core `(-r, r)`
   and its conjugate for the left far arm `[-T, -10 * r]`.
3. Uniform exponential-cut gauge, logarithmic distance, and `ExponentialCutFarGeometryData`
   estimates for the `100 * (P^2)⁻¹` endpoint against all core points `r_core ∈ (0, (P^2)⁻¹)`
   and all descent points `q > 0`.
-/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

/-- Sharp `8/7` lower bound on the Dyson saddle Morse coordinate inside `ball s (v / 400)`. -/
theorem dysonSaddleMorseCoordinate_sub_norm_sharp_lower {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {w z : ℂ}
    (hw : w ∈ Metric.ball ((u : ℂ) + (v : ℂ) * I) (v / 400))
    (hz : z ∈ Metric.ball ((u : ℂ) + (v : ℂ) * I) (v / 400)) :
    ‖z - w‖ ≤ (8 / 7 : ℝ) * ‖dysonSaddleMorseCoordinate x t u v z - dysonSaddleMorseCoordinate x t u v w‖ := by
  let C := dysonSaddleMorseCoordinate x t u v
  let s := (u : ℂ) + (v : ℂ) * I
  let R := fun q : ℂ => C q - (q - s)
  obtain ⟨hDiff, -, -, -⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  have hD (q : ℂ) (hq : q ∈ Metric.ball s (v / 400)) : HasDerivAt C (deriv C q) q := by
    have hq' : q ∈ Metric.ball s (v / 100) := by
      rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
      linarith only [hq, hv]
    exact (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hq')).hasDerivAt
  have hBound (q : ℂ) (hq : q ∈ Metric.ball s (v / 400)) : ‖deriv C q - 1‖ ≤ (1 / 8 : ℝ) :=
    norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hq
  have hR (q : ℂ) (hq : q ∈ Metric.ball s (v / 400)) : HasDerivAt R (deriv C q - 1) q :=
    (hD q hq).sub ((hasDerivAt_id q).sub_const s)
  have hError := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (hR q hq).hasDerivWithinAt) hBound (convex_ball s (v / 400)) hw hz
  have hTri := norm_sub_le (C z - C w) (R z - R w)
  have hId : (C z - C w) - (R z - R w) = z - w := by dsimp only [R]; ring
  rw [hId] at hTri
  linarith only [hTri, hError]

/-- Any upper-half-plane point with steep phase shift `±q` (`0 ≤ q ≤ (P^2)⁻¹`) lies within
`(8/7) * dysonResidueRadialCutoff x u v P` of the saddle. -/
theorem dyson_small_phase_point_norm_sub_saddle_le_eight_sevenths_radius {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u v P σ q : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im -
      Real.pi * ((k : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hσ : σ = 1 ∨ σ = -1) (hq : 0 ≤ q) (hCore : q ≤ (P ^ 2)⁻¹)
    {w : ℂ} (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) + ((σ * q : ℝ) : ℂ)) :
    ‖w - stieltjesSpectralPoint u v‖ ≤ (8 / 7 : ℝ) * dysonResidueRadialCutoff x u v P := by
  let s := stieltjesSpectralPoint u v
  let r := dysonResidueRadialCutoff x u v P
  let κ := ‖dysonSaddleHessian x u v‖
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr, hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change κ * r ^ 2 / 2 = (P ^ 2)⁻¹ at hScale
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hClose := dyson_small_phase_point_norm_sub_saddle_le (σ := σ) x ht hv hMass k hBand hP
    hσ hq hCore hw (by simpa only [Complex.ofReal_mul, mul_comm] using hPhase)
  have hwBall400 : w ∈ Metric.ball ((u : ℂ) + (v : ℂ) * I) (v / 400) := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖w - s‖ < v / 400
    linarith only [hClose, hv]
  have hwBall100 : w ∈ Metric.ball ((u : ℂ) + (v : ℂ) * I) (v / 100) := by
    rw [Metric.mem_ball, dist_eq_norm] at hwBall400 ⊢
    linarith only [hwBall400, hv]
  have hsBall400 : s ∈ Metric.ball ((u : ℂ) + (v : ℂ) * I) (v / 400) :=
    Metric.mem_ball_self (by positivity)
  have hProps := dysonSaddleMorseCoordinate_properties x ht hv hMass
  have hCZero : dysonSaddleMorseCoordinate x t u v s = 0 := hProps.2.1
  have hQuad : finiteDysonPhase t (dysonGraphEdge t x u v) x w -
      finiteDysonPhase t (dysonGraphEdge t x u v) x s =
      dysonSaddleHessian x u v * (dysonSaddleMorseCoordinate x t u v w) ^ 2 / 2 :=
    hProps.2.2.1 w hwBall100
  have hσAbs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hNormPhase : ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w -
      finiteDysonPhase t (dysonGraphEdge t x u v) x s‖ = q := by
    rw [hPhase, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσAbs,
      one_mul, abs_of_nonneg hq]
  have hCNormSq : κ * ‖dysonSaddleMorseCoordinate x t u v w‖ ^ 2 / 2 = q := by
    have h := congrArg norm hQuad
    rw [hNormPhase, norm_div, norm_mul, norm_pow, Complex.norm_ofNat] at h
    exact h.symm
  have hCNorm : ‖dysonSaddleMorseCoordinate x t u v w‖ ≤ r := by
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    apply (mul_le_mul_iff_right₀ hκ).mp
    linarith only [hCNormSq, hCore, hScale]
  have hSharp := dysonSaddleMorseCoordinate_sub_norm_sharp_lower x ht hv hMass hsBall400 hwBall400
  rw [hCZero, sub_zero] at hSharp
  exact hSharp.trans (mul_le_mul_of_nonneg_left hCNorm (by norm_num))

/-- Geometry of the left `10 * r` cutoff endpoint `z₀ = S(-10 * r)`:
real part shifted left by at least `(5/2) * r`, norm within `12 * r` of the saddle,
and height at least `Real.sqrt t / 8`. -/
theorem dyson_ten_left_endpoint_geometry {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im -
      Real.pi * ((k : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P)
    (γ : VerticalGraph) (hSaddle : γ.path v = stieltjesSpectralPoint u v)
    (hGraph : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0 = stieltjesSpectralPoint u v)
    (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * p ^ 2 / 2 : ℝ) : ℂ))
    (hOwnCut : ∀ p, (γ.path (S p).im).re < (S p).re ↔ 0 < p) :
    let r := dysonResidueRadialCutoff x u v P
    let z₀ := S (-(10 * r))
    10 * r ≤ v / 6400 ∧
      z₀.re ≤ u - (5 / 2 : ℝ) * r ∧
      ‖z₀ - stieltjesSpectralPoint u v‖ ≤ 12 * r ∧
      Real.sqrt t / 8 ≤ z₀.im ∧
      finiteDysonPhase t (dysonGraphEdge t x u v) x z₀ =
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
          (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)) := by
  intro r z₀
  let s := stieltjesSpectralPoint u v
  let κ := ‖dysonSaddleHessian x u v‖
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr, hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change κ * r ^ 2 / 2 = (P ^ 2)⁻¹ at hScale
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  obtain ⟨G, hG, hSrc, hTarget, -, -⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  change G.source = Metric.ball s (v / 400) at hSrc
  obtain ⟨-, c, -, hc, -, hDirection, -, -, hcRe⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  have h10r : 10 * r ≤ v / 6400 := by
    have hNormHalf : ‖dysonSaddleHessian x u v * c ^ 2 / 2‖ = κ / 2 := by
      simp only [norm_div, norm_mul, norm_pow, hc, one_pow, mul_one, Complex.norm_ofNat, κ]
    have hInv10 : ((P / 10) ^ 2)⁻¹ = 100 * (P ^ 2)⁻¹ := by field_simp [hP0.ne']; ring
    have hScale10 : ‖dysonSaddleHessian x u v * c ^ 2 / 2‖ * (10 * r) ^ 2 = ((P / 10) ^ 2)⁻¹ := by
      rw [hNormHalf, hInv10]; nlinarith only [hScale]
    have hS10 := dysonMorse_scaled_radius_le_height_div_25600 x ht hv k
      (show 100000 ≤ P / 10 by linarith only [hP]) (by rw [hc]; norm_num)
      (hBand.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hScale10
    linarith only [hS10, hv]
  have hScale100 : κ * (10 * r) ^ 2 / 2 = 100 * (P ^ 2)⁻¹ := by nlinarith only [hScale]
  have hNear := dyson_band_radial_morse_coordinate_oriented x ht hv hMass k
    (hBand.trans_lt (by norm_num)) hG hSrc hTarget hc hcRe hDirection (by positivity : 0 ≤ 10 * r)
    h10r (by positivity : 0 < 100 * (P ^ 2)⁻¹) hScale100.ge γ hSaddle hGraph S hS hZero hUpper hPhase hOwnCut
  have hZ₀Ray : z₀ = dysonMorseRay G c (-(10 * r)) := by
    dsimp only [z₀]
    exact hNear (-(10 * r)) (by simpa only [neg_sq] using hScale100.le)
  have h0Ray : s = dysonMorseRay G c 0 := by
    dsimp only [s]
    rw [← hZero]
    exact hNear 0 (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div]; positivity)
  have hGrowth := dysonMorse_inverse_ray_projected_growth x ht hv hMass hG hSrc hTarget c hc
    Complex.reCLM (fun z => Complex.abs_re_le_norm z) hcRe
    (by rw [abs_neg, abs_of_pos (by positivity : 0 < 10 * r)]; linarith only [h10r, hv])
    (by rw [abs_zero]; positivity) (by linarith only [hr] : -(10 * r) ≤ 0)
  change (0 - -(10 * r)) / 4 ≤ (dysonMorseRay G c 0).re - (dysonMorseRay G c (-(10 * r))).re at hGrowth
  rw [← h0Ray, ← hZ₀Ray, stieltjesSpectralPoint_re] at hGrowth
  have hReLe : z₀.re ≤ u - (5 / 2 : ℝ) * r := by linarith only [hGrowth]
  have hPt := dysonMorseRay_point_data x hv G hG hSrc hTarget (by rw [hc]; norm_num) h10r
    (by rw [abs_neg, abs_of_pos (by positivity : 0 < 10 * r)])
  have hsBall : s ∈ Metric.ball ((u : ℂ) + (v : ℂ) * I) (v / 400) := Metric.mem_ball_self (by positivity)
  have hSharp := dysonSaddleMorseCoordinate_sub_norm_sharp_lower x ht hv hMass hsBall hPt.2.1
  have hCZero : dysonSaddleMorseCoordinate x t u v s = 0 :=
    (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  rw [hPt.2.2, hCZero, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 10 * r), hc, mul_one] at hSharp
  have hDist : ‖z₀ - s‖ ≤ 12 * r := by
    rw [hZ₀Ray]; linarith only [hSharp, hr]
  have hIm : Real.sqrt t / 8 ≤ z₀.im := by
    have hV := (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv hMass k
      (hBand.trans (by norm_num))).le
    have hAbs := (Complex.abs_im_le_norm (z₀ - s)).trans hDist
    rw [Complex.sub_im, stieltjesSpectralPoint_im] at hAbs
    linarith only [(abs_le.mp hAbs).1, h10r, hV, hv, hr]
  have hPh : finiteDysonPhase t (dysonGraphEdge t x u v) x z₀ =
      finiteDysonPhase t (dysonGraphEdge t x u v) x s + (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)) := by
    dsimp only [z₀]
    rw [hPhase (-(10 * r))]
    congr 1; congr 1
    rw [neg_sq]; exact hScale100
  exact ⟨h10r, hReLe, hDist, hIm, hPh⟩

/-- Real-part gap `r₂ / 2 ≤ w.re - z₀.re` from `z₀` (with `z₀.re ≤ u₂ - 5/2 * r₂`)
to any point `w` within `(8/7) * r₁` of a nearby (or identical) saddle `s₁`. -/
theorem dyson_ten_cutoff_real_gap {u₁ v₁ u₂ v₂ r₁ r₂ : ℝ} {w z₀ : ℂ}
    (hr₁ : 0 < r₁) (_hr₂ : 0 < r₂)
    (hNear : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤ r₂ / 100)
    (hRatio : r₁ ≤ (4 / 3 : ℝ) * r₂)
    (hz₀ : z₀.re ≤ u₂ - (5 / 2 : ℝ) * r₂)
    (hw : ‖w - stieltjesSpectralPoint u₁ v₁‖ ≤ (8 / 7 : ℝ) * r₁) :
    r₂ / 2 ≤ w.re - z₀.re := by
  have hReW : |w.re - u₁| ≤ (8 / 7 : ℝ) * r₁ := by
    have h := (Complex.abs_re_le_norm (w - stieltjesSpectralPoint u₁ v₁)).trans hw
    simpa only [Complex.sub_re, stieltjesSpectralPoint_re] using h
  have hReS : |u₂ - u₁| ≤ r₂ / 100 := by
    have h := (Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁)).trans hNear
    simpa only [Complex.sub_re, stieltjesSpectralPoint_re] using h
  linarith only [(abs_le.mp hReW).1, (abs_le.mp hReS).2, hRatio, hz₀, hr₁]

/-- Upper-half-plane arc has zero simple-pole log defect at any lower-half-plane point. -/
theorem nativeSimplePoleLogDefect_zero_of_upper_at_lower
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hUpper : ∀ q ∈ Icc a b, 0 ≤ (U.path q).im) {v : ℂ} (hv : v.im < 0) :
    nativeSimplePoleLogDefect U v = 0 := by
  have hSlit (q : ℝ) (hq : q ∈ Icc a b) : (-1 : ℂ) * (U.path q - v) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    have hNeg : (v - U.path q).im < 0 := by
      rw [Complex.sub_im]; linarith only [hv, hUpper q hq]
    have hEq : (-1 : ℂ) * (U.path q - v) = v - U.path q := by ring
    rw [hEq]
    exact hNeg.ne
  have hI := U.integral_simplePole_of_slit hab v (-1) (by norm_num) hSlit
  have hEq (w : ℂ) : (-1 : ℂ) * (w - v) = v - w := by ring
  simp only [hEq] at hI
  unfold nativeSimplePoleLogDefect
  rw [hI, sub_self]

/-- Exact vanishing of `nativeReflectedSimplePoleLogDefect U (dysonConjugateIf f (S₁ p))`
for ALL `p ∈ Ioo (-r₁) r₁` and BOTH `f : Bool`, where `U` is the left far arc `S₂[-T, -10 * r₂]`. -/
theorem dyson_left_ten_far_arc_reflected_log_defect_zero_on_core {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ P T : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P ^ 10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (γ₁ : VerticalGraph) (hSaddle₁ : γ₁.path v₁ = stieltjesSpectralPoint u₁ v₁)
    (hReflect₁ : ∀ y, γ₁.path (-y) = conj (γ₁.path y))
    (S₁ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hZero₁ : S₁ 0 = stieltjesSpectralPoint u₁ v₁)
    (hUpper₁ : ∀ p, 0 < (S₁ p).im)
    (hPhase₁ : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * p ^ 2 / 2 : ℝ) : ℂ))
    (S₂ : ℝ → ℂ) (hDiff₂ : Differentiable ℝ S₂) (hDeriv₂ : Continuous (deriv S₂))
    (hUpper₂ : ∀ p, 0 < (S₂ p).im)
    (hPhase₂ : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * p ^ 2 / 2 : ℝ) : ℂ))
    (hT : 10 * dysonResidueRadialCutoff x u₂ v₂ P ≤ T)
    (hLeft : ∀ q ∈ Icc (-T) (-(10 * dysonResidueRadialCutoff x u₂ v₂ P)),
      (S₂ q).re < (γ₁.path (S₂ q).im).re)
    (hCutoffRe : (S₂ (-(10 * dysonResidueRadialCutoff x u₂ v₂ P))).re ≤
      u₂ - (5 / 2 : ℝ) * dysonResidueRadialCutoff x u₂ v₂ P)
    (hRemoteRe : (S₂ (-T)).re < u₁ - 4 * dysonResidueRadialCutoff x u₁ v₁ P) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let U := c1DysonContourArc S₂ hDiff₂ hDeriv₂ (-T) (-(10 * r₂))
    ∀ p ∈ Ioo (-r₁) r₁, ∀ f : Bool,
      nativeReflectedSimplePoleLogDefect U (dysonConjugateIf f (S₁ p)) = 0 := by
  intro r₁ r₂ U p hp f
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁, hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂, hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  have hκ₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hκ₂ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ :=
    (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨-, hNear₂, hRatio₁, -, -, -⟩ := dyson_mixed_intrinsic_cutoff_radii_comparable
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  change ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤ r₂ / 100 at hNear₂
  change r₁ ≤ (4 / 3 : ℝ) * r₂ at hRatio₁
  have hOrd : -T ≤ -(10 * r₂) := neg_le_neg hT
  have hDist₁ (s : ℝ) (hs : s ∈ Ioo (-r₁) r₁) :
      ‖S₁ s - stieltjesSpectralPoint u₁ v₁‖ ≤ (8 / 7 : ℝ) * r₁ := by
    have hsAbs : |s| ≤ r₁ := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    have hqLe : ‖dysonSaddleHessian x u₁ v₁‖ * s ^ 2 / 2 ≤ (P ^ 2)⁻¹ := by
      have hSq : s ^ 2 ≤ r₁ ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hsAbs 2
      rw [← hScale₁]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ₁.le) (by norm_num)
    exact dyson_small_phase_point_norm_sub_saddle_le_eight_sevenths_radius x ht hv₁ hMass₁ k₁ hBand₁
      hP (Or.inl rfl) (by positivity) hqLe (hUpper₁ s) (by simpa only [one_mul] using hPhase₁ s)
  have hNoU (s : ℝ) (hs : s ∈ Ioo (-r₁) r₁) : S₁ s ∉ U.path '' Icc (-T) (-(10 * r₂)) := by
    rintro ⟨q, hq, he⟩
    have hqFar : 10 * r₂ ≤ -q := by linarith only [hq.2]
    have hZFar : 100 * (P ^ 2)⁻¹ ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ q) -
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖ := by
      rw [hPhase₂ q, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hSq : (10 * r₂) ^ 2 ≤ q ^ 2 := by
        simpa only [neg_sq] using pow_le_pow_left₀ (by positivity) hqFar 2
      have hMul := mul_le_mul_of_nonneg_left hSq hκ₂.le
      nlinarith only [hMul, hScale₂]
    have hSep := dyson_full_core_far_ascent_separation x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hInv hShift hCenters S₁ hUpper₁ hPhase₁ (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) (hUpper₂ q).le hZFar false false
    change r₁ / 2 ≤ ‖S₂ q - S₁ s‖ at hSep
    change S₂ q = S₁ s at he
    rw [he, sub_self, norm_zero] at hSep
    linarith only [hSep, hr₁]
  have hEndSlit (s : ℝ) (hs : s ∈ Ioo (-r₁) r₁) : S₁ s - U.path (-(10 * r₂)) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    change 0 < (S₁ s).re - (S₂ (-(10 * r₂))).re
    have hGap := dyson_ten_cutoff_real_gap hr₁ hr₂ hNear₂ hRatio₁ hCutoffRe (hDist₁ s hs)
    linarith only [hGap, hr₂]
  have hStartSlit (s : ℝ) (hs : s ∈ Ioo (-r₁) r₁) : S₁ s - U.path (-T) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hRe := (Complex.abs_re_le_norm (S₁ s - stieltjesSpectralPoint u₁ v₁)).trans (hDist₁ s hs)
    rw [Complex.sub_re, stieltjesSpectralPoint_re] at hRe
    change 0 < (S₁ s).re - (S₂ (-T)).re
    linarith only [(abs_le.mp hRe).1, hRemoteRe, hr₁]
  have h0Mem : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith only [hr₁], hr₁⟩
  cases f
  · -- f = false: S₁ p (upper half-plane)
    change nativeReflectedSimplePoleLogDefect U (S₁ p) = 0
    rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference]
    have hAtZero : nativeSimplePoleLogDefect U (S₁ 0) = 0 := by
      rw [hZero₁]
      apply nativeSimplePoleLogDefect_eq_zero_of_graph_right hOrd U γ₁ hLeft
      change (γ₁.path (stieltjesSpectralPoint u₁ v₁).im).re ≤ (stieltjesSpectralPoint u₁ v₁).re
      rw [stieltjesSpectralPoint_im, hSaddle₁]
    have hOwn : nativeSimplePoleLogDefect U (S₁ p) = 0 := by
      rw [nativeSimplePoleLogDefect_eq_along_curve hOrd U S₁ hDiff₁.differentiableOn hNoU hEndSlit hStartSlit hp h0Mem,
        hAtZero]
    have hConj : nativeSimplePoleLogDefect U.conjugate (S₁ p) = 0 :=
      nativeSimplePoleLogDefect_conjugate_zero_of_nonneg_height hOrd U (fun q _ => (hUpper₂ q).le) (hUpper₁ p)
    rw [hOwn, hConj, sub_self]
  · -- f = true: conj (S₁ p) (lower half-plane)
    change nativeReflectedSimplePoleLogDefect U (conj (S₁ p)) = 0
    rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference]
    have hOwn : nativeSimplePoleLogDefect U (conj (S₁ p)) = 0 :=
      nativeSimplePoleLogDefect_zero_of_upper_at_lower hOrd U (fun q _ => (hUpper₂ q).le)
        (by rw [Complex.conj_im]; exact neg_lt_zero.mpr (hUpper₁ p))
    let P_conj : ℝ → ℂ := fun s => conj (S₁ s)
    have hPConjDiff : DifferentiableOn ℝ P_conj (Ioo (-r₁) r₁) :=
      (Complex.conjCLE.differentiable.comp hDiff₁).differentiableOn
    have hNoUConj (s : ℝ) (hs : s ∈ Ioo (-r₁) r₁) :
        P_conj s ∉ U.conjugate.path '' Icc (-T) (-(10 * r₂)) := by
      rintro ⟨q, hq, he⟩
      apply hNoU s hs
      refine ⟨q, hq, ?_⟩
      have h := congrArg conj he
      simpa only [P_conj, DysonContourArc.conjugate, Complex.conj_conj] using h
    have hEndSlitC (s : ℝ) (hs : s ∈ Ioo (-r₁) r₁) :
        P_conj s - U.conjugate.path (-(10 * r₂)) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      have hGap := dyson_ten_cutoff_real_gap hr₁ hr₂ hNear₂ hRatio₁ hCutoffRe (hDist₁ s hs)
      change 0 < (conj (S₁ s)).re - (conj (S₂ (-(10 * r₂)))).re
      simp only [Complex.conj_re]
      linarith only [hGap, hr₂]
    have hStartSlitC (s : ℝ) (hs : s ∈ Ioo (-r₁) r₁) :
        P_conj s - U.conjugate.path (-T) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      have hRe := (Complex.abs_re_le_norm (S₁ s - stieltjesSpectralPoint u₁ v₁)).trans (hDist₁ s hs)
      rw [Complex.sub_re, stieltjesSpectralPoint_re] at hRe
      change 0 < (conj (S₁ s)).re - (conj (S₂ (-T))).re
      simp only [Complex.conj_re]
      linarith only [(abs_le.mp hRe).1, hRemoteRe, hr₁]
    have hLeftC (q : ℝ) (hq : q ∈ Icc (-T) (-(10 * r₂))) :
        (U.conjugate.path q).re < (γ₁.path (U.conjugate.path q).im).re := by
      change (conj (S₂ q)).re < (γ₁.path (conj (S₂ q)).im).re
      rw [Complex.conj_im, hReflect₁, Complex.conj_re, Complex.conj_re]
      exact hLeft q hq
    have hAtZeroC : nativeSimplePoleLogDefect U.conjugate (P_conj 0) = 0 := by
      dsimp only [P_conj]
      rw [hZero₁]
      apply nativeSimplePoleLogDefect_eq_zero_of_graph_right hOrd U.conjugate γ₁ hLeftC
      rw [Complex.conj_im, stieltjesSpectralPoint_im, hReflect₁, hSaddle₁]
    have hConj : nativeSimplePoleLogDefect U.conjugate (conj (S₁ p)) = 0 := by
      change nativeSimplePoleLogDefect U.conjugate (P_conj p) = 0
      rw [nativeSimplePoleLogDefect_eq_along_curve hOrd U.conjugate P_conj hPConjDiff hNoUConj
        hEndSlitC hStartSlitC hp h0Mem, hAtZeroC]
    rw [hOwn, hConj, sub_self]

/-- Exponential-cut gauge bound `≤ 3` for ANY endpoint `z₀` with `z₀.re ≤ u₁` when `b < a`! -/
theorem dyson_left_endpoint_exponential_cut_gauge_le_three {m : ℕ} (x : Fin (m + 1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁ = a) (hGraph₂ : dysonGraphEdge t x u₂ v₂ = b)
    (k₁ : ℕ) (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (hShift : |a - b| ≤ (10000 * P ^ 10)⁻¹)
    (hOrder : b < a) {z₀ : ℂ} (hz₀Re : z₀.re ≤ u₁) :
    let δ := (a - b) / t
    Real.exp ((finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re -
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re - δ * (a + b) / 2) *
        Real.exp (δ * z₀.re) ≤ 3 := by
  intro δ
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hSaddle := dyson_small_phase_exponential_cut_gauge_le_three
    (q := 0) (z := stieltjesSpectralPoint u₁ v₁) x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ k₁ hBand₁ hP hN hT hInv ha hb hShift le_rfl (by positivity)
    (by simpa only [stieltjesSpectralPoint_im] using hv₁)
    (by simp only [Complex.ofReal_zero, add_zero])
  rw [stieltjesSpectralPoint_re] at hSaddle
  have hExpLe : Real.exp (δ * z₀.re) ≤ Real.exp (δ * u₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz₀Re hδ.le)
  exact (mul_le_mul_of_nonneg_left hExpLe (Real.exp_nonneg _)).trans hSaddle

/-- Log-distance bounds between a core ascent point `v` (`0 < q_v ≤ (P^2)⁻¹`) and a `100 * (P^2)⁻¹`
endpoint `z₀` (of the same or nearby saddle). -/
theorem dyson_hundred_endpoint_core_log_distances {m : ℕ} (x : Fin (m + 1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q_v : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁ = a) (hGraph₂ : dysonGraphEdge t x u₂ v₂ = b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im - Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im - Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a - b| ≤ (10000 * P ^ 10)⁻¹)
    {z₀ v : ℂ} (hz₀ : 0 < z₀.im) (hz₀Im : Real.sqrt t / 8 ≤ z₀.im)
    (hZ₀ : finiteDysonPhase t a x z₀ =
      finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁) + (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)))
    (hqv : 0 < q_v) (hqvLe : q_v ≤ (P ^ 2)⁻¹)
    (hvU : 0 < v.im)
    (hV : finiteDysonPhase t b x v =
      finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) + (q_v : ℂ)) :
    v ≠ z₀ ∧ v ≠ conj z₀ ∧
      |Real.log ‖v - z₀‖| ≤ dysonNearFarLogConstant P + 11 * q_v ∧
      |Real.log ‖v - conj z₀‖| ≤ dysonNearFarLogConstant P + 11 * q_v := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε : 0 < (P ^ 2)⁻¹ := by positivity
  have h100ε : 100 * (P ^ 2)⁻¹ ≤ 1 := by
    have hP2 : (1000000 : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP 2
    rw [show 100 * (P ^ 2)⁻¹ = 100 / P ^ 2 by ring, div_le_one (by positivity)]
    linarith only [hP2]
  have hε1 : (P ^ 2)⁻¹ ≤ 1 := by linarith only [h100ε, hε]
  let B := dysonMixedSourceRadius x ht a b A
  let H := Real.sqrt t / 4
  let H' := H / 2 * Real.exp (-4)
  have hB := dysonMixedSourceRadius_bounds x ht (a := a) (b := b) hA
  have hB1 : 1 ≤ B := hB.1
  have hH : 0 < H := by dsimp only [H]; positivity
  have hH' : 0 < H' := by dsimp only [H']; positivity
  have hRadius := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP1 hN hT hInv hA hAP hX ha hb
  have hCrit₁ := dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁
  have hCrit₂ := dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂
  have hZPhase : finiteDysonPhase t a x z₀ = dysonCriticalPhase x ht a + (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)) := by
    rw [hCrit₁]; exact hZ₀
  have hVPhase : finiteDysonPhase t b x v = dysonCriticalPhase x ht b + (q_v : ℂ) := by
    rw [hCrit₂]; exact hV
  have hNorm₀ := norm_steep_point_le_source_radius (σ := 1) (q := 100 * (P ^ 2)⁻¹) x ht hA hX (by positivity)
    (by norm_num) (by simpa only [one_mul] using hZPhase)
  have hNormV := norm_steep_point_le_source_radius (σ := 1) (q := q_v) x ht hA hX hqv.le
    (by norm_num) (by simpa only [one_mul] using hVPhase)
  have hBa : dysonPhasePairRadiusBase (m + 1) t a A (dysonCriticalPhase x ht a) ≤ B := le_max_left _ _
  have hBb : dysonPhasePairRadiusBase (m + 1) t b A (dysonCriticalPhase x ht b) ≤ B := le_max_right _ _
  have hNorm₀' : ‖z₀‖ ≤ 2 * B + q_v := by linarith only [hNorm₀, hBa, hB1, h100ε, hqv]
  have hNormV' : ‖v‖ ≤ 2 * B + q_v := by linarith only [hNormV, hBb, hB1]
  have hShiftOne : |a - b| ≤ 1 := hShift.trans (inv_le_one_of_one_le₀ (by
    have h10 : 1 ≤ P ^ 10 := one_le_pow₀ hP1; nlinarith only [h10]))
  have hNorm₀B : ‖z₀‖ ≤ B + 1 := by linarith only [hNorm₀, hBa, h100ε]
  have hObsErr := dyson_mixed_observation_phase_error_le x ht hP1 hN hInv hShiftOne hB.2.1 hB.2.2
    (show ‖z₀‖ ≤ B + (1 : ℝ) by exact hNorm₀B)
  have hErrSmall : |a - b| * P * (3 + 2 * B + 1) ≤ (P ^ 2)⁻¹ := by
    have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
    have h3B : 3 + 2 * B + 1 ≤ 516 * P ^ 3 := by linarith only [hRadius, hP3]
    have hB0 : 0 ≤ B := zero_le_one.trans hB1
    have hProd := mul_le_mul (mul_le_mul_of_nonneg_right hShift hP0.le) h3B (by positivity) (by positivity)
    have hP4 : (1000000 : ℝ) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num) hP 4
    have hEq1 : (10000 * P ^ 10)⁻¹ * P * (516 * P ^ 3) = 516 / (10000 * P ^ 6) := by field_simp [hP0.ne']
    have hEq2 : (P ^ 2)⁻¹ = 1 / P ^ 2 := (one_div (P ^ 2)).symm
    have hBound : (10000 * P ^ 10)⁻¹ * P * (516 * P ^ 3) ≤ (P ^ 2)⁻¹ := by
      rw [hEq1, hEq2, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hP4, sq_nonneg P]
    exact hProd.trans hBound
  let c := (finiteDysonPhase t b x z₀ - dysonCriticalPhase x ht b).re
  have hcDiff : |c - 100 * (P ^ 2)⁻¹| ≤ (P ^ 2)⁻¹ := by
    have hId : finiteDysonPhase t b x z₀ - dysonCriticalPhase x ht b - (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)) =
        (dysonCriticalPhase x ht a - dysonCriticalPhase x ht b) -
          (finiteDysonPhase t a x z₀ - finiteDysonPhase t b x z₀) := by
      rw [hZPhase]; ring
    have hRe : |c - 100 * (P ^ 2)⁻¹| ≤ ‖finiteDysonPhase t b x z₀ - dysonCriticalPhase x ht b -
        (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ))‖ := by
      simpa only [c, Complex.sub_re, Complex.ofReal_re] using
        Complex.abs_re_le_norm (finiteDysonPhase t b x z₀ - dysonCriticalPhase x ht b - (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)))
    rw [hId] at hRe
    exact hRe.trans (((norm_sub_le _ _).trans hObsErr).trans hErrSmall)
  have hcLo : 99 * (P ^ 2)⁻¹ ≤ c := by linarith only [(abs_le.mp hcDiff).1]
  have hcHi : c ≤ 101 * (P ^ 2)⁻¹ := by linarith only [(abs_le.mp hcDiff).2]
  have hOff : q_v ≠ c := by linarith only [hqvLe, hcLo, hε]
  have hGapLo : (P ^ 2)⁻¹ ≤ |q_v - c| := by
    rw [abs_of_neg (by linarith only [hqvLe, hcLo, hε])]; linarith only [hqvLe, hcLo, hε]
  have hGapHi : |q_v - c| ≤ 1 := by
    rw [abs_of_neg (by linarith only [hqvLe, hcLo, hε])]
    have hP2 : (1000000 : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP 2
    have h101 : 101 * (P ^ 2)⁻¹ ≤ 1 := by
      rw [show 101 * (P ^ 2)⁻¹ = 101 / P ^ 2 by ring, div_le_one (by positivity)]
      linarith only [hP2]
    linarith only [hqv, hcHi, h101]
  have hLogGap : |Real.log (|q_v - c|)| ≤ 2 * Real.log P := by
    have hGapPos : 0 < |q_v - c| := hε.trans_le hGapLo
    have hNeg : Real.log (|q_v - c|) ≤ 0 := Real.log_nonpos hGapPos.le hGapHi
    rw [abs_of_nonpos hNeg]
    have hL := Real.log_le_log hε hGapLo
    rw [Real.log_inv, Real.log_pow] at hL
    push_cast at hL
    linarith only [hL]
  have hHeightV : Real.sqrt t / 8 ≤ v.im :=
    dyson_small_ascent_point_half_height x ht hv₂ hMass₂ k₂ (by rw [hGraph₂]; exact hBand₂) hP hqv.le hqvLe hvU
      (by rw [hGraph₂]; exact hV)
  have hHBound : H' ≤ Real.sqrt t / 8 := by
    have hExp : Real.exp (-4 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [H', H]
    have h := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ Real.sqrt t / 8)
    nlinarith only [h]
  have hExpLe : Real.exp (-4 * q_v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hqv])
  have hVH : H' * Real.exp (-4 * q_v) ≤ v.im :=
    ((mul_le_mul_of_nonneg_left hExpLe hH'.le).trans_eq (mul_one _)).trans (hHBound.trans hHeightV)
  have hZH : H' * Real.exp (-4 * q_v) ≤ z₀.im :=
    ((mul_le_mul_of_nonneg_left hExpLe hH'.le).trans_eq (mul_one _)).trans (hHBound.trans hz₀Im)
  have hE : |b| ≤ 2 * B := by linarith only [hB.2.2, hB1]
  have hSame := dyson_fixed_phase_point_log_distance_budget (σ := 1) x ht
    (by linarith only [hB1] : 1 ≤ 2 * B) hH' (by norm_num : (0 : ℝ) ≤ 4) hE hqv.le
    hNormV' hNorm₀' hVH hZH (by simpa only [one_mul] using hVPhase)
    (by simpa only [one_mul] using hOff)
  have hCross := dyson_cross_pair_log_distance_budget (by linarith only [hB1] : 1 ≤ 2 * B)
    hH' (by norm_num : (0 : ℝ) ≤ 4) hqv.le hNormV' hNorm₀' hVH hz₀.le
  have hPref := dyson_mixed_radius_log_prefactors_le_commonCap x ht hP1 hN hInv hA hRadius
  have hHalf := mixed_radius_log_prefactors_half_height_le (zero_lt_one.trans_le hB1) ht
    (show 0 ≤ ((m + 1 : ℕ) : ℝ) by positivity) hH
  have hScale := log_prefactors_double_radius_exponential_height_le (zero_lt_one.trans_le hB1) ht
    (show 0 ≤ ((m + 1 : ℕ) : ℝ) by positivity) (half_pos hH)
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLog768 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLog2Up : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢; exact h
  have hvNe : v ≠ z₀ := by
    intro he; apply hOff
    dsimp only [c]; rw [← he, hVPhase, add_sub_cancel_left, Complex.ofReal_re]
  have hvNeConj : v ≠ conj z₀ := by
    intro he; have hi := congrArg Complex.im he; rw [Complex.conj_im] at hi; linarith only [hi, hvU, hz₀]
  dsimp only [B, H, H'] at hSame hCross hPref hHalf hScale
  simp only [one_mul] at hSame
  change |Real.log ‖v - z₀‖| ≤ _ + _ + |Real.log (|q_v - c|)| at hSame
  refine ⟨hvNe, hvNeConj, ?_, ?_⟩
  · dsimp only [dysonNearFarLogConstant]
    nlinarith only [hSame, hLogGap, hPref.1, hHalf.1, hScale.1, hLogP, hLog768, hLog2, hLog2Up, hqv]
  · change |Real.log ‖v - star z₀‖| ≤ _
    dsimp only [dysonNearFarLogConstant]
    nlinarith only [hCross.2, hPref.2, hHalf.2, hScale.2, hLogP, hLog768, hLog2, hLog2Up, hqv]

/-- Undamped rational-arm cut bound `≤ 300 * C * (1 + q)` for a `100 * (P^2)⁻¹` endpoint `z₀`
against ANY descent point `w` (`q > 0`) and core ascent point `v` (`0 < q_v ≤ (P^2)⁻¹`). -/
theorem dyson_hundred_endpoint_undamped_cut_le {m : ℕ} (x : Fin (m + 1) → ℝ)
    {t u₁ v₁ u₂ v₂ A P q q_v : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P ^ 10)⁻¹)
    {z₀ w v : ℂ} (hz₀ : 0 < z₀.im) (hz₀Im : Real.sqrt t / 8 ≤ z₀.im)
    (hZ₀ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀ =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)))
    (hq : 0 < q) (hwIm : Real.sqrt t / 8 * Real.exp (-4 * q) ≤ w.im)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) - (q : ℂ))
    (hqv : 0 < q_v) (hqvLe : q_v ≤ (P ^ 2)⁻¹) (hvU : 0 < v.im)
    (hV : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x v =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) + (q_v : ℂ))
    (e f : Bool) :
    ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ ≤
      300 * dysonNearFarLogConstant P * (1 + q) := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let C := dysonNearFarLogConstant P
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < (P ^ 2)⁻¹ := by positivity
  have h100ε : 100 * (P ^ 2)⁻¹ ≤ 1 := by
    have hP2' : (1000000 : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP 2
    rw [show 100 * (P ^ 2)⁻¹ = 100 / P ^ 2 by ring, div_le_one (by positivity)]; linarith only [hP2']
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hVLogs := dyson_hundred_endpoint_core_log_distances x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha
    (by simpa only [abs_sub_comm] using hShift) hz₀ hz₀Im hZ₀ hqv hqvLe hvU hV
  have hWc : finiteDysonPhase t a x w = dysonCriticalPhase x ht a + (((-1 : ℝ) * q : ℝ) : ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    simpa only [neg_one_mul, Complex.ofReal_neg, sub_eq_add_neg] using hW
  have hZc : finiteDysonPhase t b x z₀ = dysonCriticalPhase x ht b - (((-1 : ℝ) * (100 * (P ^ 2)⁻¹) : ℝ) : ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
    simpa only [neg_one_mul, Complex.ofReal_neg, sub_neg_eq_add] using hZ₀
  have hCoreHalf : Real.sqrt t / 8 * Real.exp (-4 * (100 * (P ^ 2)⁻¹)) ≤ z₀.im :=
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith only [hε]))).trans hz₀Im
  have hOpp := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hq.le (by positivity)
    (by linarith only [hq, hε] : (P ^ 2)⁻¹ ≤ q + 100 * (P ^ 2)⁻¹)
    (by norm_num : |(-1 : ℝ)| = 1) hWc hZc hwIm hCoreHalf
  simp only [Complex.star_def] at hOpp
  have hWDiff : |Real.log ‖w - z₀‖ - Real.log ‖w - conj z₀‖| ≤ C + 11 * q := by
    have hLog : Real.log (‖w - conj z₀‖ / ‖w - z₀‖) = Real.log ‖w - conj z₀‖ - Real.log ‖w - z₀‖ :=
      Real.log_div hOpp.2.1.ne' hOpp.1.ne'
    rw [hLog, abs_sub_comm] at hOpp
    dsimp only [C, dysonNearFarLogConstant]
    linarith only [hOpp.2.2, h100ε]
  have hVDiff : |Real.log ‖v - z₀‖ - Real.log ‖v - conj z₀‖| ≤ 2 * C + 22 * q_v :=
    (abs_sub (Real.log ‖v - z₀‖) (Real.log ‖v - conj z₀‖)).trans (by linarith only [hVLogs.2.2.1, hVLogs.2.2.2])
  have hCut := norm_rationalArmLogCut_conjugateIf_le_log_differences w v z₀ e f
  have hπ : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hqv1 : q_v ≤ 1 := hqvLe.trans (by linarith only [h100ε, hε])
  have hCq : 0 ≤ (C - 11) * q := mul_nonneg (sub_nonneg.mpr hC) hq.le
  nlinarith only [hCut, hWDiff, hVDiff, hC, hπ, hqv1, hCq, hq]

/-- `ExponentialCutFarGeometryData` for the `100 * (P^2)⁻¹` endpoint `z₀` (with `z₀.re ≤ u₁`)
against any descent point `w` (`q > 0`) and core ascent point `v` (`0 < q_v ≤ (P^2)⁻¹`). -/
theorem dyson_hundred_endpoint_damped_cut_data {m : ℕ} (x : Fin (m + 1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q q_v : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁ = a) (hGraph₂ : dysonGraphEdge t x u₂ v₂ = b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im - Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im - Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a - b| = (10000 * P ^ 10)⁻¹) (hOrder : b < a)
    {z₀ w v : ℂ} (hz₀ : 0 < z₀.im) (hz₀Im : Real.sqrt t / 8 ≤ z₀.im) (hz₀Re : z₀.re ≤ u₁)
    (hZ₀ : finiteDysonPhase t a x z₀ =
      finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁) + (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)))
    (hq : 0 < q) (hwIm : Real.sqrt t / 8 * Real.exp (-4 * q) ≤ w.im)
    (hW : finiteDysonPhase t a x w = finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁) - (q : ℂ))
    (hqv : 0 < q_v) (hqvLe : q_v ≤ (P ^ 2)⁻¹) (hvU : 0 < v.im)
    (hV : finiteDysonPhase t b x v = finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) + (q_v : ℂ)) :
    let δ := (a - b) / t
    let C := dysonNearFarLogConstant P
    let C₀ := (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re -
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re - δ * (a + b) / 2
    ExponentialCutFarGeometryData δ C₀ (2 * C) (2 * C + 11 * (q + q_v)) (1 + (q + q_v) / 4) w v z₀ := by
  intro δ C C₀
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε : 0 < (P ^ 2)⁻¹ := by positivity
  have h100ε : 100 * (P ^ 2)⁻¹ ≤ 1 := by
    have hP2' : (1000000 : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP 2
    rw [show 100 * (P ^ 2)⁻¹ = 100 / P ^ 2 by ring, div_le_one (by positivity)]; linarith only [hP2']
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLog768 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hGauge : Real.exp C₀ * Real.exp (δ * z₀.re) ≤ 3 :=
    dyson_left_endpoint_exponential_cut_gauge_le_three x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
      k₁ hBand₁ hP hN hT hInv ha hb hShift.le hOrder hz₀Re
  have hVLogs := dyson_hundred_endpoint_core_log_distances x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le hz₀ hz₀Im hZ₀ hqv hqvLe hvU hV
  have hCoreHalf : Real.sqrt t / 8 * Real.exp (-4 * (100 * (P ^ 2)⁻¹)) ≤ z₀.im :=
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith only [hε]))).trans hz₀Im
  have hOpp := dyson_opposite_core_half_height_log_distances x ht hv₁ hMass₁ hP1 hN hT hInv hA hAP hX ha
    hq.le (by positivity) (by linarith only [hq, hε] : (P ^ 2)⁻¹ ≤ q + 100 * (P ^ 2)⁻¹) hW hZ₀ hwIm hCoreHalf
  have hδEq : δ = (10000 * P ^ 10)⁻¹ / t := by
    dsimp only [δ]; rw [← hShift, abs_of_pos (sub_pos.mpr hOrder)]
  have hδLog : |Real.log δ| ≤ C := by
    have h := abs_log_fixed_shift_div_time_le_twelve hP ht hT hInv
    rw [← hδEq] at h
    dsimp only [C, dysonNearFarLogConstant]
    linarith only [h, hLogP, hLog768, hLog2]
  -- Scaled distances `δ * ‖·‖ ≤ 1 + (q + q_v) / 4`
  let B := dysonMixedSourceRadius x ht a b A
  have hRadius := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP1 hN hT hInv hA hAP hX ha hb
  have hBa : dysonPhasePairRadiusBase (m + 1) t a A (dysonCriticalPhase x ht a) ≤ B := le_max_left _ _
  have hBb : dysonPhasePairRadiusBase (m + 1) t b A (dysonCriticalPhase x ht b) ≤ B := le_max_right _ _
  have hNormW : ‖w‖ ≤ B + q := by
    have hWc : finiteDysonPhase t a x w = dysonCriticalPhase x ht a + (((-1 : ℝ) * q : ℝ) : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁]
      simpa only [neg_one_mul, Complex.ofReal_neg, sub_eq_add_neg] using hW
    exact (norm_steep_point_le_source_radius (σ := -1) x ht hA hX hq.le (by norm_num) hWc).trans (by linarith only [hBa])
  have hNormV : ‖v‖ ≤ B + q_v := by
    have hVc : finiteDysonPhase t b x v = dysonCriticalPhase x ht b + (((1 : ℝ) * q_v : ℝ) : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂]; simpa only [one_mul] using hV
    exact (norm_steep_point_le_source_radius (σ := 1) x ht hA hX hqv.le (by norm_num) hVc).trans (by linarith only [hBb])
  have hNormZ₀ : ‖z₀‖ ≤ B + 1 := by
    have hZc : finiteDysonPhase t a x z₀ = dysonCriticalPhase x ht a + (((1 : ℝ) * (100 * (P ^ 2)⁻¹) : ℝ) : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁]; simpa only [one_mul] using hZ₀
    have h := norm_steep_point_le_source_radius (σ := 1) x ht hA hX (by positivity) (by norm_num) hZc
    linarith only [h, hBa, h100ε]
  have hδLe : δ ≤ (10000 * P ^ 9)⁻¹ := by
    rw [hδEq, div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ (10000 * P ^ 10)⁻¹)
    have hEq : (10000 * P ^ 10)⁻¹ * P = (10000 * P ^ 9)⁻¹ := by field_simp [hP0.ne']
    exact h1.trans_eq hEq
  have hScaledOf (u : ℂ) (hu : ‖u‖ ≤ B + (q + q_v)) (j : Bool) :
      δ * ‖u - dysonConjugateIf j z₀‖ ≤ 1 + (q + q_v) / 4 := by
    have hNormSub : ‖u - dysonConjugateIf j z₀‖ ≤ 2 * B + 1 + (q + q_v) := by
      have h1 := norm_sub_le u (dysonConjugateIf j z₀)
      rw [norm_dysonConjugateIf] at h1
      linarith only [h1, hu, hNormZ₀]
    have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
    have h2B1 : 2 * B + 1 ≤ 513 * P ^ 3 := by linarith only [hRadius, hP3]
    have hδBig : δ * (513 * P ^ 3) ≤ 1 := by
      have hEq : (10000 * P ^ 9)⁻¹ * (513 * P ^ 3) = 513 / (10000 * P ^ 6) := by field_simp [hP0.ne']
      have h1 : δ * (513 * P ^ 3) ≤ 513 / (10000 * P ^ 6) :=
        (mul_le_mul_of_nonneg_right hδLe (by positivity : 0 ≤ 513 * P ^ 3)).trans_eq hEq
      have hP6 : (1000000 : ℝ) ^ 6 ≤ P ^ 6 := pow_le_pow_left₀ (by norm_num) hP 6
      exact h1.trans ((div_le_one (by positivity)).mpr (by linarith only [hP6]))
    have hδQuarter : δ ≤ 1 / 4 := hδLe.trans (by
      have hP9 : 1 ≤ P ^ 9 := one_le_pow₀ hP1
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [hP9])
    have hSub513 : ‖u - dysonConjugateIf j z₀‖ ≤ 513 * P ^ 3 + (q + q_v) := by
      linarith only [hNormSub, h2B1]
    have h1 := mul_le_mul_of_nonneg_left hSub513 hδ.le
    have h2 := mul_le_mul_of_nonneg_right hδQuarter (by positivity : 0 ≤ q + q_v)
    nlinarith only [h1, h2, hδBig]
  exact {
    delta_pos := hδ
    gauge := hGauge
    w_ne := sub_ne_zero.mp (norm_ne_zero_iff.mp hOpp.1.ne')
    w_ne_conj := sub_ne_zero.mp (norm_ne_zero_iff.mp hOpp.2.1.ne')
    v_ne := hVLogs.1
    v_ne_conj := hVLogs.2.1
    scaled_w := hScaledOf w (by linarith only [hNormW, hqv]) false
    scaled_w_conj := hScaledOf w (by linarith only [hNormW, hqv]) true
    scaled_v := hScaledOf v (by linarith only [hNormV, hq]) false
    scaled_v_conj := hScaledOf v (by linarith only [hNormV, hq]) true
    log_delta := by linarith only [hδLog, hC]
    log_w := by
      dsimp only [C, dysonNearFarLogConstant]
      linarith only [hOpp.2.2.1, h100ε, hq, hqv, hLogP, hLog768, hLog2]
    log_w_conj := by
      dsimp only [C, dysonNearFarLogConstant]
      linarith only [hOpp.2.2.2, h100ε, hq, hqv, hLogP, hLog768, hLog2]
    log_v := by linarith only [hVLogs.2.2.1, hC, hq]
    log_v_conj := by linarith only [hVLogs.2.2.2, hC, hq] }

end
end AggarwalHuang
