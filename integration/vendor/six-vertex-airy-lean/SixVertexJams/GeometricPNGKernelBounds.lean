import SixVertexJams.GeometricPNGExtendedKernel

/-! # Uniform spatial estimates for the geometric PNG kernel -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem pngPhase_add_height (a n u x h : ℝ) (w : ℂ) :
    pngPhase a n u (x+h) w = pngPhase a n u x w - (h : ℂ)*w := by
  unfold pngPhase
  push_cast
  ring

theorem norm_pngContourIntegrand_add_height (a n u x h ε c t : ℝ) :
    ‖pngContourIntegrand a n u (x+h) ε c t‖ = Real.exp (-h*ε*c) *
      ‖pngContourIntegrand a n u x ε c t‖ := by
  by_cases ht : t ∈ Icc (-(Real.pi/ε)) (Real.pi/ε)
  · rw [pngContourIntegrand, pngContourIntegrand, indicator_of_mem ht, indicator_of_mem ht,
      pngPhase_add_height, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_zero, add_zero, sub_zero]
    ring
  · rw [pngContourIntegrand, pngContourIntegrand, indicator_of_notMem ht, indicator_of_notMem ht,
      norm_zero, mul_zero]

/-- Once the two reference heights lie at the edge, the scaled positive
part has a separated exponential envelope for every real pair of heights. -/
theorem eventually_pngScaledPositiveKernel_exp_bound {ι : Type*} {l : Filter ι}
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hc : 0 < c) (hd : 0 < d)
    {ε n₁ u₁ x₁ n₂ u₂ x₂ : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m)
    (hn₁p : ∀ᶠ m in l, 0 ≤ n₁ m) (hn₂p : ∀ᶠ m in l, 0 ≤ n₂ m)
    (hn₁ : Tendsto (fun m => n₁ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    (hn₂ : Tendsto (fun m => n₂ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ σ x y : ℝ}
    (hu₁ : Tendsto (fun m => u₁ m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hu₂ : Tendsto (fun m => u₂ m * (ε m)^2) l (𝓝 (σ / pngQuadraticConstant a)))
    (hx₁ : Tendsto (fun m => (x₁ m - pngHeightConstant a * n₁ m) * ε m) l (𝓝 (x - τ^2)))
    (hx₂ : Tendsto (fun m => (x₂ m - pngHeightConstant a * n₂ m) * ε m) l (𝓝 (y - σ^2)))
    (hDecay₁ : 0 < (pngCubicConstant a)⁻¹ * a * c / (1 + 2 * pngAngularRate b) -
      |τ / pngQuadraticConstant a| * pngAngularRate b)
    (hDecay₂ : 0 < (pngCubicConstant a)⁻¹ * a * d / (1 + 2 * pngAngularRate b) -
      |σ / pngQuadraticConstant a| * pngAngularRate b) :
    ∃ C > 0, ∀ᶠ m in l, ∀ X Y : ℝ,
      |pngScaledPositiveKernel a (n₁ m) (u₁ m) (x₁ m+X/(ε m))
          (n₂ m) (u₂ m) (x₂ m+Y/(ε m)) (ε m) c d| ≤ C * Real.exp (-c*X-d*Y) := by
  have hu₂' : Tendsto (fun m => (-u₂ m) * (ε m)^2) l (𝓝 (-σ / pngQuadraticConstant a)) := by
    simpa only [neg_mul, neg_div] using hu₂.neg
  have hx₂' : Tendsto (fun m => (x₂ m - pngHeightConstant a * n₂ m) * ε m) l (𝓝 (y - (-σ)^2)) := by
    simpa only [neg_sq] using hx₂
  have hDecay₂' : 0 < (pngCubicConstant a)⁻¹ * a * d / (1 + 2 * pngAngularRate b) -
      |-σ / pngQuadraticConstant a| * pngAngularRate b := by simpa only [neg_div, abs_neg] using hDecay₂
  obtain ⟨A,hA,D,hD,hDem⟩ :=
    eventually_pngContourIntegrand_gaussian ha hab hb hc he hε hn₁p hn₁ hu₁ hx₁ hDecay₁
  obtain ⟨B,hB,E,hE,hEn⟩ :=
    eventually_pngContourIntegrand_gaussian ha hab hb hd he hε hn₂p hn₂ hu₂' hx₂' hDecay₂'
  let K := (1+(c+d))/(c+d) * A * B
  let H (z : ℝ × ℝ) := Real.exp (-D*z.1^2) * Real.exp (-E*z.2^2)
  let C := 1 + K * (∫ z : ℝ × ℝ, H z) / (2*Real.pi)^2
  have hK : 0 < K := by unfold K; positivity
  have hH : Integrable H := (integrable_exp_neg_mul_sq hD).mul_prod (integrable_exp_neg_mul_sq hE)
  have hHi : 0 ≤ ∫ z : ℝ × ℝ, H z := integral_nonneg fun _ => by unfold H; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hε, he.eventually (gt_mem_nhds zero_lt_one), hDem, hEn]
    with m hem he₁ hDm hEm X Y
  let S := Real.exp (-c*X-d*Y)
  let F (z : ℝ × ℝ) := pngContourIntegrand a (n₁ m) (u₁ m) (x₁ m+X/(ε m)) (ε m) c z.1 *
    pngContourIntegrand a (n₂ m) (-u₂ m) (x₂ m+Y/(ε m)) (ε m) d z.2 *
    pngScaledContourDenominator (ε m) c d z.1 z.2
  have hM : Measurable F := by
    have hDen : Measurable (fun z : ℝ × ℝ => pngScaledContourDenominator (ε m) c d z.1 z.2) := by
      unfold pngScaledContourDenominator pngVerticalCoordinate
      fun_prop
    exact (((measurable_pngContourIntegrand a (n₁ m) (u₁ m) (x₁ m+X/(ε m)) (ε m) c).comp
      measurable_fst).mul ((measurable_pngContourIntegrand a (n₂ m) (-u₂ m) (x₂ m+Y/(ε m))
      (ε m) d).comp measurable_snd)).mul hDen
  have hBnd (z : ℝ × ℝ) : ‖F z‖ ≤ S * K * H z := by
    have hCd := pngScaledContourDenominator_bound hem he₁.le (add_pos hc hd) z.1 z.2
    have hX : -(X/(ε m))*(ε m)*c = -c*X := by field_simp [hem.ne']
    have hY : -(Y/(ε m))*(ε m)*d = -d*Y := by field_simp [hem.ne']
    unfold F
    rw [norm_mul, norm_mul, norm_pngContourIntegrand_add_height, norm_pngContourIntegrand_add_height, hX, hY]
    apply (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (hDm z.1) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left (hEm z.2) (Real.exp_pos _).le)
        (by positivity) (by positivity))
      hCd (by positivity) (by positivity)).trans_eq
    unfold S K H
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hI : Integrable F := (hH.const_mul (S*K)).mono' hM.aestronglyMeasurable (ae_of_all _ hBnd)
  have hN := (Complex.abs_re_le_norm (∫ z : ℝ × ℝ, F z)).trans
    ((norm_integral_le_integral_norm F).trans (integral_mono hI.norm (hH.const_mul (S*K)) hBnd))
  rw [integral_const_mul] at hN
  change |(∫ z, F z).re/(2*Real.pi)^2| ≤ C*S
  rw [abs_div, abs_of_nonneg (sq_nonneg (2*Real.pi))]
  apply (div_le_div_of_nonneg_right hN (sq_nonneg _)).trans
  unfold C
  have hS : 0 ≤ S := Real.exp_nonneg _
  linarith only [hS, show S*K*(∫ z, H z)/(2*Real.pi)^2 =
    K*(∫ z, H z)/(2*Real.pi)^2*S by ring]

end

end SixVertexJams.GeometricLPP
