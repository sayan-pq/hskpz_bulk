import SixVertexJams.GeometricPNGContourPhase

/-! # Airy scaling of the geometric PNG contour exponent -/

namespace SixVertexJams.GeometricLPP

open Filter Asymptotics
open scoped Topology

noncomputable section

/-- Logarithm of Johansson's normalized contour factor. The coordinate
`w` parametrizes the contour by `z = exp w`. -/
def pngPhase (a n u x : ℝ) (w : ℂ) : ℂ :=
  (n : ℂ) * pngOddPhase a w + (u : ℂ) * pngEvenPhase a w -
    ((x - pngHeightConstant a * n : ℝ) : ℂ) * w

theorem pngCubicConstant_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    0 < pngCubicConstant a :=
  div_pos (mul_pos ha (by linarith)) (pow_pos (sub_pos.mpr ha') _)

theorem pngQuadraticConstant_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    0 < pngQuadraticConstant a :=
  div_pos ha (pow_pos (sub_pos.mpr ha') _)

private theorem scaled_png_remainder_tendsto_zero {ι : Type*} {l : Filter ι}
    {f : ℂ → ℂ} {n : ℕ} {ε : ι → ℝ} (he : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ m in l, 0 < ε m) (z : ℂ)
    (hf : f =O[𝓝 0] fun w => ‖w‖^(n+1)) :
    Tendsto (fun m => f ((ε m : ℂ) * z) / (ε m : ℂ)^n) l (𝓝 0) := by
  have hw : Tendsto (fun m => (ε m : ℂ) * z) l (𝓝 0) := by
    have he' : Tendsto (fun m => (ε m : ℂ)) l (𝓝 0) := by
      simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp he
    simpa only [zero_mul] using he'.mul_const z
  obtain ⟨C, hC⟩ := hf.exists_nonneg
  have hBound := hw.eventually hC.2.bound
  have hε : Tendsto (fun m => (C * ‖z‖^(n+1)) * ε m) l (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (C * ‖z‖^(n+1))
  apply squeeze_zero_norm' _ hε
  filter_upwards [hBound, hpos] with m hm hpm
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpm]
  apply (div_le_iff₀ (pow_pos hpm _)).mpr
  simp only [Real.norm_eq_abs, norm_mul, Complex.norm_real, abs_of_pos hpm,
    abs_pow, abs_of_nonneg (norm_nonneg z), mul_pow, pow_succ (ε m) n] at hm
  convert hm using 1
  ring

private theorem pngPhase_ratio_tendsto {ι : Type*} {l : Filter ι}
    {f : ℂ → ℂ} {n : ℕ} {ε : ι → ℝ} (he : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ m in l, 0 < ε m) (z b : ℂ)
    (hf : (fun w => f w - b * w^n) =O[𝓝 0] fun w => ‖w‖^(n+1)) :
    Tendsto (fun m => f ((ε m : ℂ) * z) / (ε m : ℂ)^n) l (𝓝 (b * z^n)) := by
  have h := (scaled_png_remainder_tendsto_zero he hpos z hf).add_const (b * z^n)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [hpos] with m hm
  have hne : (ε m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_pow]
  field_simp [hne]
  ring

/-- The cubic/quadratic phase limit. Time and centered space can be
rounded on their respective scales. -/
theorem tendsto_pngPhase {ι : Type*} {l : Filter ι} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {ε n u x : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ m in l, 0 < ε m)
    (hn : Tendsto (fun m => n m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ ξ : ℝ} (hu : Tendsto (fun m => u m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hx : Tendsto (fun m => (x m - pngHeightConstant a * n m) * ε m) l (𝓝 (ξ - τ^2)))
    (z : ℂ) :
    Tendsto (fun m => pngPhase a (n m) (u m) (x m) ((ε m : ℂ) * z)) l
      (𝓝 (z^3 / 3 - (τ : ℂ) * z^2 - ((ξ - τ^2 : ℝ) : ℂ) * z)) := by
  have hOdd := pngPhase_ratio_tendsto he hpos z ((pngCubicConstant a : ℂ) / 3)
    (pngOddPhase_remainder ha ha')
  have hEvenR : (fun w => pngEvenPhase a w - (-(pngQuadraticConstant a : ℂ)) * w^2)
      =O[𝓝 0] fun w => ‖w‖^(2+1) := by
    have hSmall : (fun w : ℂ => ‖w‖^4) =O[𝓝 0] fun w => ‖w‖^3 := by
      refine IsBigO.of_bound 1 ?_
      have h₀ : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < 1 := by
        have hb : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Metric.ball (0 : ℂ) 1 :=
          Metric.ball_mem_nhds _ zero_lt_one
        exact hb.mono (fun w hw => by simpa only [Metric.mem_ball, dist_zero_right] using hw)
      filter_upwards [h₀] with w hw
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg w) _),
        abs_of_nonneg (pow_nonneg (norm_nonneg w) _), one_mul, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) _) hw.le
    simp only [neg_mul, sub_neg_eq_add]
    exact (pngEvenPhase_remainder ha ha').trans hSmall
  have hEven := pngPhase_ratio_tendsto he hpos z (-(pngQuadraticConstant a : ℂ)) hEvenR
  have hN := Complex.continuous_ofReal.continuousAt.tendsto.comp hn
  have hU := Complex.continuous_ofReal.continuousAt.tendsto.comp hu
  have hX := Complex.continuous_ofReal.continuousAt.tendsto.comp hx
  have h := ((hN.mul hOdd).add (hU.mul hEven)).sub (hX.mul_const z)
  have hA : (pngCubicConstant a : ℂ) ≠ 0 := by
    exact_mod_cast (pngCubicConstant_pos ha ha').ne'
  have hB : (pngQuadraticConstant a : ℂ) ≠ 0 := by
    exact_mod_cast (pngQuadraticConstant_pos ha ha').ne'
  have hL :
      ((pngCubicConstant a)⁻¹ : ℝ) * ((pngCubicConstant a : ℂ) / 3 * z^3) +
        ((τ / pngQuadraticConstant a : ℝ) : ℂ) * (-(pngQuadraticConstant a : ℂ) * z^2) -
          ((ξ - τ^2 : ℝ) : ℂ) * z = z^3 / 3 - (τ : ℂ) * z^2 - ((ξ - τ^2 : ℝ) : ℂ) * z := by
    push_cast
    field_simp [hA, hB]
    ring
  rw [hL] at h
  apply h.congr'
  filter_upwards [hpos] with m hm
  have hm' : (ε m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold pngPhase
  simp only [Function.comp_apply]
  push_cast
  field_simp [hm']

end

end SixVertexJams.GeometricLPP
