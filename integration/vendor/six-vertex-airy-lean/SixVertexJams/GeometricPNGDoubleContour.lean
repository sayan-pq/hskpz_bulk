import SixVertexJams.GeometricPNGWaveLimit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod

/-! # Passing the rescaled geometric double contour to its Airy limit -/

namespace SixVertexJams.GeometricLPP

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def pngVerticalCoordinate (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * Complex.I

def pngScaledContourDenominator (ε c d t s : ℝ) : ℂ :=
  (ε : ℂ) / (1 - Complex.exp (-(ε : ℂ) * (pngVerticalCoordinate c t + pngVerticalCoordinate d s)))

theorem pngVerticalCoordinate_add_re (c d t s : ℝ) :
    (pngVerticalCoordinate c t + pngVerticalCoordinate d s).re = c + d := by
  simp [pngVerticalCoordinate, Complex.mul_re]

theorem pngScaledContourDenominator_bound {ε c d : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcd : 0 < c+d) (t s : ℝ) :
    ‖pngScaledContourDenominator ε c d t s‖ ≤ (1 + (c+d)) / (c+d) := by
  let Z := pngVerticalCoordinate c t + pngVerticalCoordinate d s
  have hZ : Z.re = c+d := pngVerticalCoordinate_add_re c d t s
  let E := Complex.exp (-(ε : ℂ) * Z)
  have hE : ‖E‖ = Real.exp (-(ε*(c+d))) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, hZ, ← neg_mul]
  have hT : 0 < ε*(c+d) := mul_pos hε hcd
  have hsmall : ‖E‖ < 1 := by rw [hE]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  have hden : 1 - ‖E‖ ≤ ‖1 - E‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) E
  have hExp : ε*(c+d) / (1+ε*(c+d)) ≤ 1 - ‖E‖ := by
    have hP : 0 < 1 + ε*(c+d) := by positivity
    have hG : (Real.exp (ε*(c+d)))⁻¹ ≤ (1 + ε*(c+d))⁻¹ :=
      inv_le_inv₀ (Real.exp_pos _) hP |>.mpr (by simpa only [add_comm] using Real.add_one_le_exp (ε*(c+d)))
    rw [hE, Real.exp_neg]
    calc
      _ = 1 - (1+ε*(c+d))⁻¹ := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hG _
  have hB : ε / (1 - ‖E‖) ≤ (1 + (c+d))/(c+d) := by
    have hL : 0 < ε*(c+d)/(1+ε*(c+d)) := div_pos hT (by positivity)
    calc
      _ ≤ ε / (ε*(c+d)/(1+ε*(c+d))) :=
        div_le_div_of_nonneg_left hε.le hL hExp
      _ = (1+ε*(c+d))/(c+d) := by field_simp [hε.ne', hcd.ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        (add_le_add_left (mul_le_of_le_one_left hcd.le hε') _) hcd.le
  unfold pngScaledContourDenominator
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  exact (div_le_div_of_nonneg_left hε.le (sub_pos.mpr hsmall) hden).trans hB

private theorem tendsto_pngScaledContourDenominator {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m) {c d : ℝ} (hcd : 0 < c+d) (t s : ℝ) :
    Tendsto (fun m => pngScaledContourDenominator (ε m) c d t s) l
      (𝓝 (pngVerticalCoordinate c t + pngVerticalCoordinate d s)⁻¹) := by
  let Z := pngVerticalCoordinate c t + pngVerticalCoordinate d s
  let f (w : ℂ) := 1 - Complex.exp (-w * Z)
  have hZ : Z ≠ 0 := by
    intro h
    have hR := pngVerticalCoordinate_add_re c d t s
    change Z.re = c+d at hR
    rw [h, Complex.zero_re] at hR
    linarith
  have hG : HasDerivAt f Z (0 : ℂ) := by
    have h₁ : HasDerivAt (fun w : ℂ => -w * Z) (-Z) 0 :=
      ((hasDerivAt_id 0).neg.mul_const Z).congr_deriv (by simp)
    apply ((hasDerivAt_const _ (1 : ℂ)).sub ((Complex.hasDerivAt_exp _).comp _ h₁)).congr_deriv
    simp
  have hu : Tendsto (fun m => (ε m : ℂ)) l (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp he,
      hε.mono fun m hm => by simp [hm.ne']⟩
  have hSlope := ((hasDerivAt_iff_tendsto_slope.mp hG).comp hu).inv₀ hZ
  apply hSlope.congr'
  filter_upwards [hε] with m hm
  simp only [Function.comp_apply, slope, f, sub_zero, Complex.exp_zero, zero_mul, neg_zero, sub_self,
    vsub_eq_sub, smul_eq_mul, pngScaledContourDenominator]
  rw [mul_comm, ← div_eq_mul_inv, inv_div]

/-- Product dominated convergence for the centered pair of geometric
contours and their Cauchy factor. -/
theorem tendsto_pngDoubleContour {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ε : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m)
    {c d : ℝ} (hcd : 0 < c+d) {f g : ι → ℝ → ℂ} {F G : ℝ → ℂ}
    (hf : ∀ m, Measurable (f m)) (hg : ∀ m, Measurable (g m))
    (hfL : ∀ t : ℝ, Tendsto (fun m => f m t) l (𝓝 (F t)))
    (hgL : ∀ s : ℝ, Tendsto (fun m => g m s) l (𝓝 (G s)))
    {A B D₁ D₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hDom₁ : ∀ᶠ m in l, ∀ t : ℝ, ‖f m t‖ ≤ A * Real.exp (-D₁*t^2))
    (hDom₂ : ∀ᶠ m in l, ∀ s : ℝ, ‖g m s‖ ≤ B * Real.exp (-D₂*s^2)) :
    Tendsto (fun m => ∫ z : ℝ × ℝ,
      f m z.1 * g m z.2 * pngScaledContourDenominator (ε m) c d z.1 z.2) l
      (𝓝 (∫ z : ℝ × ℝ, F z.1 * G z.2 *
        (pngVerticalCoordinate c z.1 + pngVerticalCoordinate d z.2)⁻¹)) := by
  let L := (1 + (c+d))/(c+d)
  let env₁ (t : ℝ) := A * Real.exp (-D₁*t^2)
  let env₂ (s : ℝ) := B * Real.exp (-D₂*s^2)
  have hI₁ : Integrable env₁ := (integrable_exp_neg_mul_sq hD₁).const_mul A
  have hI₂ : Integrable env₂ := (integrable_exp_neg_mul_sq hD₂).const_mul B
  have hI : Integrable (fun z : ℝ × ℝ => L * (env₁ z.1 * env₂ z.2)) :=
    (hI₁.mul_prod hI₂).const_mul L
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ × ℝ => L * (env₁ z.1 * env₂ z.2)) ?_ ?_ hI ?_
  · refine Eventually.of_forall fun m => Measurable.aestronglyMeasurable ?_
    have hD : Measurable (fun z : ℝ × ℝ => pngScaledContourDenominator (ε m) c d z.1 z.2) := by
      unfold pngScaledContourDenominator pngVerticalCoordinate
      fun_prop
    exact (((hf m).comp measurable_fst).mul ((hg m).comp measurable_snd)).mul hD
  · filter_upwards [hε, he.eventually (gt_mem_nhds zero_lt_one), hDom₁, hDom₂] with m hm hm' h₁ h₂
    apply ae_of_all
    intro z
    rw [norm_mul, norm_mul, mul_comm L]
    exact mul_le_mul (mul_le_mul (h₁ z.1) (h₂ z.2) (norm_nonneg _)
      (mul_nonneg hA (Real.exp_pos _).le))
      (pngScaledContourDenominator_bound hm hm'.le hcd z.1 z.2)
      (norm_nonneg _) (mul_nonneg (mul_nonneg hA (Real.exp_pos _).le)
        (mul_nonneg hB (Real.exp_pos _).le))
  · exact ae_of_all _ fun z => ((hfL z.1).mul (hgL z.2)).mul
      (tendsto_pngScaledContourDenominator he hε hcd z.1 z.2)

end

end SixVertexJams.GeometricLPP
