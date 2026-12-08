import AggarwalHuang.ContinuumCauchyTaylor
import AggarwalHuang.InverseHeightAdmissibility
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Characteristic Holomorphic Coordinate via 2D Green's Theorem & Schwarz Reflection (Section 10.3)

This module constructs the holomorphic characteristic slope function `F` of Proposition 10.5
(`Main1.tex` Section 10.3) without requiring real analyticity, Sard's theorem, the Riemann
mapping theorem, or general topological degree (`degreed`):

1. **Morera & Schwarz Reflection on a Disk (`holomorphic_of_rect_integral_zero`,
   `schwarzReflection_disk`)**: From Mathlib's `integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`
   and `DifferentiableOn.deriv`, any continuous function on a closed half-disk that is holomorphic
   on the open lower half-disk and real on the real diameter extends holomorphically to the full
   open disk with the same sup-norm bound.
2. **2D Rectangle Green's Theorem & Smooth Radial Bump (`green_rect_complex`, `radialBump`)**:
   Exact 2D Green's identity on `[t₁, t₂] × [y₁, y₂]` for `C¹` vector fields, and a `C¹` radial
   cutoff `χ(‖ζ‖² / ε²)` whose associated nonnegative bump `ψ_ε(ζ) = (π ε²)⁻¹ χ'(‖ζ‖² / ε²)`
   integrates to `1` over `ℂ`.
3. **Winding Number via Linear Homotopy (`winding_rectLoop_eq_int`, `winding_axisRect_cw_eq_one`)**:
   Every closed piecewise-`C¹` boundary loop avoiding `w` has an integer winding number, constant
   under continuous homotopies avoiding `w`, and equal to `1` for an explicit clockwise rectangle
   enclosing `w`.
4. **Green–Cauchy Representation & Full Vertical-Slice Identification
   (`exists_characteristic_holomorphic_slope`)**: For any `C²` inverse-height solution `G` with
   `G_y < 0`, `f_ch = G_t - i π G_y⁻¹` and `z_ch = G - (t - t₀) f_ch` satisfy the exact rank-coordinate
   Cauchy–Riemann relation `∂_t h = i π ρ̃² ∂_y h`, so `df_ch ∧ dz_ch ≡ 0` and `-det(Dz_ch) = π ρ̃² ‖z_ch_y‖² ≥ 0`.
   Green's theorem identifies the holomorphic boundary Cauchy integral `F_cauchy(w)` with an
   expectation of `f_ch` against the probability measure `ψ_ε(z_ch - w) |det Dz_ch| dt dy`, yielding:
   - `‖F_cauchy(w)‖ ≤ M` on the lower half-disk `W`,
   - `F_cauchy(w) → γ'(t*)` as `w → z_ch(t*, 0)` (by compactness + strict monotonicity of `z_ch(t, 0)`),
   - holomorphic Schwarz reflection across the real diameter,
   - `F_cauchy(z_ch(p)) = f_ch(p)` at every regular point (by `integral_target_eq_integral_abs_det_fderiv_smul`),
   - and `F_cauchy(z_ch(t, y)) = f_ch(t, y)` at EVERY point of `z_ch⁻¹(W)` (by a 10-line vertical-slice
     MVT argument using strict monotonicity of `y ↦ G(t, y)`!).
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Complex
open scoped Topology Real ENNReal BigOperators Interval

noncomputable section

/-! ### Part 1: Morera's Theorem on Rectangles and Schwarz Reflection on a Disk -/

/-- If `f` is complex-differentiable at `star z`, then `w ↦ star (f (star w))` is
complex-differentiable at `z` with derivative `star f'`. -/
theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' (star z)) :
    HasDerivAt (fun w : ℂ => star (f (star w))) (star f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hCont : ContinuousAt (fun w : ℂ => star w) z := continuous_star.continuousAt
  have hMap : Tendsto (fun w : ℂ => star w) (𝓝[≠] z) (𝓝[≠] (star z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hCont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun hEq => hw (by simpa using congrArg star hEq)
  have hComp := (continuous_star.tendsto f').comp (hf.comp hMap)
  refine hComp.congr fun w => ?_
  simp only [Function.comp_apply, slope_def_field, Complex.star_def, map_div₀, map_sub,
    starRingEnd_self_apply]

/-- Morera's theorem on an open set `U ⊆ ℂ`: if `f` is continuous on `U` and its boundary
integral around every closed axis-aligned rectangle contained in `U` vanishes, then `f` is
holomorphic (`DifferentiableOn ℂ f U`) on `U`. -/
theorem holomorphic_of_rect_integral_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hfCont : ContinuousOn f U)
    (hRect : ∀ z w : ℂ, ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ U →
      (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) = 0) :
    DifferentiableOn ℂ f U := by
  intro z₀ hz₀
  obtain ⟨r, hrPos, hrSub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let s : ℝ := r / 2
  have hsPos : 0 < s := half_pos hrPos
  let B : Set ℂ := Ioo (z₀.re - s) (z₀.re + s) ×ℂ Ioo (z₀.im - s) (z₀.im + s)
  have hBOpen : IsOpen B := isOpen_Ioo.reProdIm isOpen_Ioo
  have hBSub : B ⊆ Metric.ball z₀ r := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm]
    have hRe : |(w - z₀).re| < s := by
      rw [Complex.sub_re, abs_lt]; exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hIm : |(w - z₀).im| < s := by
      rw [Complex.sub_im, abs_lt]; exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hNorm : ‖w - z₀‖ ≤ |(w - z₀).re| + |(w - z₀).im| := Complex.norm_le_abs_re_add_abs_im _
    linarith only [hNorm, hRe, hIm, show 2 * s = r by dsimp only [s]; ring]
  have hBSubU : B ⊆ U := hBSub.trans hrSub
  have hBoxSub {z w : ℂ} (hz : z ∈ B) (hw : w ∈ B) :
      ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ B := by
    intro p hp
    refine ⟨?_, ?_⟩
    · have h1 : min z.re w.re ∈ Ioo (z₀.re - s) (z₀.re + s) :=
        ⟨lt_min hz.1.1 hw.1.1, (min_le_left _ _).trans_lt hz.1.2⟩
      have h2 : max z.re w.re ∈ Ioo (z₀.re - s) (z₀.re + s) :=
        ⟨hz.1.1.trans_le (le_max_left _ _), max_lt hz.1.2 hw.1.2⟩
      exact ⟨h1.1.trans_le hp.1.1, hp.1.2.trans_lt h2.2⟩
    · have h1 : min z.im w.im ∈ Ioo (z₀.im - s) (z₀.im + s) :=
        ⟨lt_min hz.2.1 hw.2.1, (min_le_left _ _).trans_lt hz.2.2⟩
      have h2 : max z.im w.im ∈ Ioo (z₀.im - s) (z₀.im + s) :=
        ⟨hz.2.1.trans_le (le_max_left _ _), max_lt hz.2.2 hw.2.2⟩
      exact ⟨h1.1.trans_le hp.2.1, hp.2.2.trans_lt h2.2⟩
  -- Define primitive `P` on `B`
  let P (w : ℂ) : ℂ :=
    (∫ x : ℝ in z₀.re..w.re, f (x + z₀.im * I)) +
      I * (∫ y : ℝ in z₀.im..w.im, f (w.re + y * I))
  have hIntHor {w₁ w₂ : ℂ} (h1 : w₁ ∈ B) (h2 : w₂ ∈ B) (y : ℝ) (hy : y ∈ Ioo (z₀.im - s) (z₀.im + s)) :
      IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume w₁.re w₂.re := by
    refine ContinuousOn.intervalIntegrable fun x hx => ?_
    have hMem : (x : ℂ) + (y : ℂ) * I ∈ B := by
      refine ⟨?_, ?_⟩
      · change ((x : ℂ) + (y : ℂ) * I).re ∈ Ioo (z₀.re - s) (z₀.re + s)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        exact ⟨(lt_min h1.1.1 h2.1.1).trans_le hx.1, hx.2.trans_lt (max_lt h1.1.2 h2.1.2)⟩
      · change ((x : ℂ) + (y : ℂ) * I).im ∈ Ioo (z₀.im - s) (z₀.im + s)
        simpa using hy
    have hMap : Continuous (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hComp : ContinuousAt (f ∘ fun t : ℝ => (t : ℂ) + (y : ℂ) * I) x :=
      ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (hfCont.continuousAt (hU.mem_nhds (hBSubU hMem))) hMap.continuousAt
    exact hComp.continuousWithinAt
  have hIntVer {w₁ w₂ : ℂ} (h1 : w₁ ∈ B) (h2 : w₂ ∈ B) (x : ℝ) (hx : x ∈ Ioo (z₀.re - s) (z₀.re + s)) :
      IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume w₁.im w₂.im := by
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    have hMem : (x : ℂ) + (y : ℂ) * I ∈ B := by
      refine ⟨?_, ?_⟩
      · change ((x : ℂ) + (y : ℂ) * I).re ∈ Ioo (z₀.re - s) (z₀.re + s)
        simpa using hx
      · change ((x : ℂ) + (y : ℂ) * I).im ∈ Ioo (z₀.im - s) (z₀.im + s)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        exact ⟨(lt_min h1.2.1 h2.2.1).trans_le hy.1, hy.2.trans_lt (max_lt h1.2.2 h2.2.2)⟩
    have hMap : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hComp : ContinuousAt (f ∘ fun t : ℝ => (x : ℂ) + (t : ℂ) * I) y :=
      ContinuousAt.comp (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * I)
        (hfCont.continuousAt (hU.mem_nhds (hBSubU hMem))) hMap.continuousAt
    exact hComp.continuousWithinAt
  have hz₀B : z₀ ∈ B := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- For any `w, w' ∈ B`, `P w' - P w` equals the L-shaped path integral from `w` to `w'`!
  have hPSub {w w' : ℂ} (hw : w ∈ B) (hw' : w' ∈ B) :
      P w' - P w = (∫ x : ℝ in w.re..w'.re, f (x + w.im * I)) +
        I * (∫ y : ℝ in w.im..w'.im, f (w'.re + y * I)) := by
    have hMidB : (w.re : ℂ) + (z₀.im : ℂ) * I ∈ B := by
      rw [Complex.mem_reProdIm]; exact ⟨by simpa using hw.1, by simpa using hz₀B.2⟩
    have hCornerB : (w'.re : ℂ) + (w.im : ℂ) * I ∈ B := by
      rw [Complex.mem_reProdIm]; exact ⟨by simpa using hw'.1, by simpa using hw.2⟩
    have hSplitX := intervalIntegral.integral_add_adjacent_intervals
      (hIntHor hz₀B hw z₀.im hz₀B.2) (hIntHor hw hw' z₀.im hz₀B.2)
    have hSplitY := intervalIntegral.integral_add_adjacent_intervals
      (hIntVer hz₀B hw w'.re hw'.1) (hIntVer hw hw' w'.re hw'.1)
    have hR2 := hRect ((w.re : ℂ) + (z₀.im : ℂ) * I) ((w'.re : ℂ) + (w.im : ℂ) * I) ((hBoxSub hMidB hCornerB).trans hBSubU)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hR2
    -- Combine `P w' - P w`, `hSplitX`, `hSplitY`, and `hR2`:
    dsimp only [P]
    linear_combination -hSplitX - I * hSplitY + hR2
  -- Show `HasDerivAt P (f w) w` for every `w ∈ B`
  have hPDeriv : ∀ w ∈ B, HasDerivAt P (f w) w := by
    intro w hw
    rw [hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hfc : ContinuousAt f w := hfCont.continuousAt (hU.mem_nhds (hBSubU hw))
    obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := Metric.continuousAt_iff.mp hfc (c / 2) (half_pos hc)
    obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.isOpen_iff.mp hBOpen w hw
    let δ : ℝ := min δ₁ δ₂
    have hδPos : 0 < δ := lt_min hδ₁Pos hδ₂Pos
    filter_upwards [Metric.ball_mem_nhds w hδPos] with w' hw'Ball
    have hw'B : w' ∈ B := hδ₂ (Metric.ball_subset_ball (min_le_right _ _) hw'Ball)
    have hDistLt : ‖w' - w‖ < δ₁ := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hw'Ball)
    rw [hPSub hw hw'B]
    have hDiffEq : (∫ x : ℝ in w.re..w'.re, f (x + w.im * I)) +
        I * (∫ y : ℝ in w.im..w'.im, f (w'.re + y * I)) - (w' - w) * f w =
        (∫ x : ℝ in w.re..w'.re, (f (x + w.im * I) - f w)) +
        I * (∫ y : ℝ in w.im..w'.im, (f (w'.re + y * I) - f w)) := by
      rw [intervalIntegral.integral_sub (hIntHor hw hw'B w.im hw.2) intervalIntegrable_const,
        intervalIntegral.integral_sub (hIntVer hw hw'B w'.re hw'B.1) intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        Complex.real_smul, Complex.real_smul]
      have hwSub : w' - w = ((w'.re - w.re : ℝ) : ℂ) + I * ((w'.im - w.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hwSub]; ring
    simp only [smul_eq_mul]
    rw [hDiffEq]
    have hXBound : ‖∫ x : ℝ in w.re..w'.re, (f (x + w.im * I) - f w)‖ ≤ (c / 2) * |w'.re - w.re| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      have hNear : dist ((x : ℂ) + (w.im : ℂ) * I) w < δ₁ := by
        rw [dist_eq_norm]
        have hSub : ((x : ℂ) + (w.im : ℂ) * I) - w = ((x - w.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [hSub, Complex.norm_real, Real.norm_eq_abs]
        have hAbsLe : |x - w.re| ≤ |w'.re - w.re| := by
          rw [Set.uIoc_eq_union] at hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact hAbsLe.trans_lt ((Complex.abs_re_le_norm (w' - w)).trans_lt hDistLt)
      exact le_of_lt (by simpa [dist_eq_norm] using hδ₁ hNear)
    have hYBound : ‖∫ y : ℝ in w.im..w'.im, (f (w'.re + y * I) - f w)‖ ≤ (c / 2) * |w'.im - w.im| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      have hNear : dist ((w'.re : ℂ) + (y : ℂ) * I) w < δ₁ := by
        rw [dist_eq_norm]
        have hSq1 : ‖((w'.re : ℂ) + (y : ℂ) * I) - w‖ ^ 2 = (w'.re - w.re) ^ 2 + (y - w.im) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        have hSq2 : ‖w' - w‖ ^ 2 = (w'.re - w.re) ^ 2 + (w'.im - w.im) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        have hAbsY : |y - w.im| ≤ |w'.im - w.im| := by
          rw [Set.uIoc_eq_union] at hy
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hSqLe : ‖((w'.re : ℂ) + (y : ℂ) * I) - w‖ ^ 2 ≤ ‖w' - w‖ ^ 2 := by
          rw [hSq1, hSq2]; nlinarith [sq_abs (y - w.im), sq_abs (w'.im - w.im), hAbsY, abs_nonneg (y - w.im)]
        have hNormLe : ‖((w'.re : ℂ) + (y : ℂ) * I) - w‖ ≤ ‖w' - w‖ := by
          nlinarith [norm_nonneg (((w'.re : ℂ) + (y : ℂ) * I) - w), norm_nonneg (w' - w), hSqLe]
        exact hNormLe.trans_lt hDistLt
      exact le_of_lt (by simpa [dist_eq_norm] using hδ₁ hNear)
    have hReLe : |w'.re - w.re| ≤ ‖w' - w‖ := Complex.abs_re_le_norm (w' - w)
    have hImLe : |w'.im - w.im| ≤ ‖w' - w‖ := Complex.abs_im_le_norm (w' - w)
    calc ‖(∫ x : ℝ in w.re..w'.re, (f (x + w.im * I) - f w)) +
            I * (∫ y : ℝ in w.im..w'.im, (f (w'.re + y * I) - f w))‖
        ≤ ‖∫ x : ℝ in w.re..w'.re, (f (x + w.im * I) - f w)‖ +
          ‖I * (∫ y : ℝ in w.im..w'.im, (f (w'.re + y * I) - f w))‖ := norm_add_le _ _
      _ = ‖∫ x : ℝ in w.re..w'.re, (f (x + w.im * I) - f w)‖ +
          ‖∫ y : ℝ in w.im..w'.im, (f (w'.re + y * I) - f w)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ (c / 2) * |w'.re - w.re| + (c / 2) * |w'.im - w.im| := add_le_add hXBound hYBound
      _ ≤ (c / 2) * ‖w' - w‖ + (c / 2) * ‖w' - w‖ := by nlinarith [hc, hReLe, hImLe]
      _ = c * ‖w' - w‖ := by ring
  -- `P` is complex-differentiable on `B` with `deriv P = f` on `B`, so `f = deriv P` is complex-differentiable at `z₀`!
  have hPDiffOn : DifferentiableOn ℂ P B := fun w hw => (hPDeriv w hw).differentiableAt.differentiableWithinAt
  have hDerivDiff := (hPDiffOn.deriv hBOpen).differentiableAt (hBOpen.mem_nhds hz₀B)
  have hEqOn : deriv P =ᶠ[𝓝 z₀] f := Filter.eventually_of_mem (hBOpen.mem_nhds hz₀B) fun w hw => (hPDeriv w hw).deriv
  exact (hDerivDiff.congr_of_eventuallyEq hEqOn.symm).differentiableWithinAt

/-- **Schwarz Reflection Principle on a Disk**: a function continuous on the closed lower
half-disk, holomorphic on the open lower half-disk, and real-valued on the real diameter
extends by `z ↦ star (F (star z))` to a holomorphic function on the full open disk with
identical sup-norm bound. -/
theorem schwarzReflection_disk {x₀ R M : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hCont : ContinuousOn F {z : ℂ | z ∈ Metric.ball (x₀ : ℂ) R ∧ z.im ≤ 0})
    (hDiff : DifferentiableOn ℂ F {z : ℂ | z ∈ Metric.ball (x₀ : ℂ) R ∧ z.im < 0})
    (hReal : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) R → (F (x : ℂ)).im = 0)
    (hBnd : ∀ z ∈ {z : ℂ | z ∈ Metric.ball (x₀ : ℂ) R ∧ z.im ≤ 0}, ‖F z‖ ≤ M) :
    ∃ F_ext : ℂ → ℂ,
      DifferentiableOn ℂ F_ext (Metric.ball (x₀ : ℂ) R) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) R, ‖F_ext z‖ ≤ M) ∧
      (∀ z ∈ {z : ℂ | z ∈ Metric.ball (x₀ : ℂ) R ∧ z.im ≤ 0}, F_ext z = F z) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) R, F_ext (star z) = star (F_ext z)) := by
  let F_ext : ℂ → ℂ := fun z => if z.im ≤ 0 then F z else star (F (star z))
  have hStarOpen (z : ℂ) (hz : z ∈ Metric.ball (x₀ : ℂ) R) :
      star z ∈ Metric.ball (x₀ : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hEq : star z - (x₀ : ℂ) = star (z - (x₀ : ℂ)) := by simp
    rw [hEq, norm_star]; exact hz
  have hF_extReal (z : ℂ) (hz : z ∈ Metric.ball (x₀ : ℂ) R) (him : z.im = 0) :
      star (F (star z)) = F z := by
    have hzEq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hIm0 := hReal z.re (hzEq ▸ hz)
    rw [hzEq]
    apply Complex.ext <;> simp [hIm0]
  have hSymm (z : ℂ) (hz : z ∈ Metric.ball (x₀ : ℂ) R) : F_ext (star z) = star (F_ext z) := by
    dsimp only [F_ext]
    by_cases h1 : z.im < 0
    · rw [if_pos h1.le, if_neg (by simp; linarith), star_star]
    · by_cases h2 : z.im = 0
      · rw [if_pos h2.le, if_pos (by simp [h2])]
        have hEq := hF_extReal z hz h2
        have hZ : star z = z := by apply Complex.ext <;> simp [h2]
        rw [hZ]; rw [hZ] at hEq; exact hEq.symm
      · have hPos : 0 < z.im := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        rw [if_neg (not_le.mpr hPos), if_pos (by simp; linarith), star_star]
  have hBndAll (z : ℂ) (hz : z ∈ Metric.ball (x₀ : ℂ) R) : ‖F_ext z‖ ≤ M := by
    dsimp only [F_ext]
    split_ifs with h1
    · exact hBnd z ⟨hz, h1⟩
    · rw [norm_star]; exact hBnd (star z) ⟨hStarOpen z hz, by simp; linarith⟩
  have hContF_ext : ContinuousOn F_ext (Metric.ball (x₀ : ℂ) R) := by
    let S₁ : Set ℂ := {z : ℂ | z ∈ Metric.ball (x₀ : ℂ) R ∧ z.im ≤ 0}
    let S₂ : Set ℂ := {z : ℂ | z ∈ Metric.ball (x₀ : ℂ) R ∧ 0 ≤ z.im}
    have hC1 : ContinuousOn F_ext S₁ := hCont.congr fun z hz => by dsimp only [F_ext]; rw [if_pos hz.2]
    have hC2 : ContinuousOn F_ext S₂ := by
      have hComp : ContinuousOn (fun z : ℂ => star (F (star z))) S₂ :=
        continuous_star.comp_continuousOn (hCont.comp continuous_star.continuousOn fun z hz =>
          ⟨hStarOpen z hz.1, by simp [hz.2]⟩)
      refine hComp.congr fun z hz => ?_
      dsimp only [F_ext]
      by_cases h0 : z.im = 0
      · rw [if_pos h0.le]; exact (hF_extReal z hz.1 h0).symm
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne hz.2 (Ne.symm h0)))]
    have hUn : Metric.ball (x₀ : ℂ) R = S₁ ∪ S₂ := by
      ext z; simp only [S₁, S₂, mem_union, mem_setOf_eq]
      exact ⟨fun h => (le_total z.im 0).imp (And.intro h) (And.intro h), fun h => h.elim And.left And.left⟩
    rw [hUn]
    intro z hz
    have hzBall : z ∈ Metric.ball (x₀ : ℂ) R := hz.elim And.left And.left
    rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
    constructor
    · by_cases h1 : z ∈ S₁
      · exact hC1 z h1
      · have hzPos : 0 < z.im := by by_contra h; exact h1 ⟨hzBall, not_lt.mp h⟩
        have hEmpty : 𝓝[S₁] z = ⊥ := by
          rw [nhdsWithin, Filter.inf_principal_eq_bot]
          exact Filter.mem_of_superset ((isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (0:ℝ))) Complex.continuous_im).mem_nhds hzPos)
            fun w hw hw1 => hw.not_ge hw1.2
        rw [hEmpty]; exact tendsto_bot
    · by_cases h2 : z ∈ S₂
      · exact hC2 z h2
      · have hzNeg : z.im < 0 := by by_contra h; exact h2 ⟨hzBall, not_lt.mp h⟩
        have hEmpty : 𝓝[S₂] z = ⊥ := by
          rw [nhdsWithin, Filter.inf_principal_eq_bot]
          exact Filter.mem_of_superset ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hzNeg)
            fun w hw hw2 => hw.not_ge hw2.2
        rw [hEmpty]; exact tendsto_bot
  have hDiffUpper : DifferentiableOn ℂ F_ext {z : ℂ | z ∈ Metric.ball (x₀ : ℂ) R ∧ 0 < z.im} := by
    intro z hz
    have hOpen : IsOpen {w : ℂ | w ∈ Metric.ball (x₀ : ℂ) R ∧ 0 < w.im} :=
      Metric.isOpen_ball.inter (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (0:ℝ))) Complex.continuous_im)
    have hOpenL : IsOpen {w : ℂ | w ∈ Metric.ball (x₀ : ℂ) R ∧ w.im < 0} :=
      Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
    have hStarMem : star z ∈ {w : ℂ | w ∈ Metric.ball (x₀ : ℂ) R ∧ w.im < 0} :=
      ⟨hStarOpen z hz.1, by simp [hz.2]⟩
    have hfAt := (hDiff.differentiableAt (hOpenL.mem_nhds hStarMem)).hasDerivAt
    have hD := hasDerivAt_conj_comp_conj hfAt
    have hEv : (fun w => star (F (star w))) =ᶠ[𝓝 z] F_ext :=
      Filter.eventually_of_mem (hOpen.mem_nhds hz) fun w hw => by dsimp only [F_ext]; rw [if_neg (not_le.mpr hw.2)]
    exact (hD.congr_of_eventuallyEq hEv.symm).differentiableAt.differentiableWithinAt
  have hDiffLower : DifferentiableOn ℂ F_ext {z : ℂ | z ∈ Metric.ball (x₀ : ℂ) R ∧ z.im < 0} := by
    intro z hz
    have hOpenL : IsOpen {w : ℂ | w ∈ Metric.ball (x₀ : ℂ) R ∧ w.im < 0} :=
      Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
    have hEv : F =ᶠ[𝓝 z] F_ext :=
      Filter.eventually_of_mem (hOpenL.mem_nhds hz) fun w hw => by dsimp only [F_ext]; rw [if_pos hw.2.le]
    exact ((hDiff.differentiableAt (hOpenL.mem_nhds hz)).congr_of_eventuallyEq hEv.symm).differentiableWithinAt
  -- Apply `holomorphic_of_rect_integral_zero` on `Metric.ball (x₀ : ℂ) R`!
  have hDiffBall : DifferentiableOn ℂ F_ext (Metric.ball (x₀ : ℂ) R) := by
    refine holomorphic_of_rect_integral_zero Metric.isOpen_ball hContF_ext fun z w hSub => ?_
    -- Helper: Cauchy-Goursat on any rectangle lying completely in `{Im ≤ 0}` or `{Im ≥ 0}`
    have hHalfRect (a b : ℂ) (habSub : ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) ⊆ Metric.ball (x₀ : ℂ) R)
        (hSign : (a.im ≤ 0 ∧ b.im ≤ 0) ∨ (0 ≤ a.im ∧ 0 ≤ b.im)) :
        (∫ x : ℝ in a.re..b.re, F_ext (x + a.im * I)) - (∫ x : ℝ in a.re..b.re, F_ext (x + b.im * I)) +
          I • (∫ y : ℝ in a.im..b.im, F_ext (b.re + y * I)) -
          I • (∫ y : ℝ in a.im..b.im, F_ext (a.re + y * I)) = 0 := by
      refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F_ext a b
        (hContF_ext.mono habSub) ?_
      rcases hSign with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine hDiffLower.mono fun p hp => ⟨habSub ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, ?_⟩
        exact hp.2.2.trans_le (max_le ha hb)
      · refine hDiffUpper.mono fun p hp => ⟨habSub ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, ?_⟩
        exact (le_min ha hb).trans_lt hp.2.1
    by_cases hNeg : z.im ≤ 0 ∧ w.im ≤ 0
    · exact hHalfRect z w hSub (Or.inl hNeg)
    · by_cases hPos : 0 ≤ z.im ∧ 0 ≤ w.im
      · exact hHalfRect z w hSub (Or.inr hPos)
      · -- `z.im` and `w.im` have opposite signs: split along `y = 0`!
        have h0Mem : (0 : ℝ) ∈ [[z.im, w.im]] := by
          rw [Set.mem_uIcc]
          rcases le_total z.im 0 with hz | hz
          · exact Or.inl ⟨hz, (not_le.mp fun hw => hNeg ⟨hz, hw⟩).le⟩
          · exact Or.inr ⟨(not_le.mp fun hw => hPos ⟨hz, hw⟩).le, hz⟩
        have hSub1 : ([[z.re, w.re]] ×ℂ [[z.im, (0 : ℝ)]]) ⊆ Metric.ball (x₀ : ℂ) R := fun p hp =>
          hSub ⟨hp.1, Set.uIcc_subset_uIcc Set.left_mem_uIcc h0Mem hp.2⟩
        have hSub2 : ([[z.re, w.re]] ×ℂ [[(0 : ℝ), w.im]]) ⊆ Metric.ball (x₀ : ℂ) R := fun p hp =>
          hSub ⟨hp.1, Set.uIcc_subset_uIcc h0Mem Set.right_mem_uIcc hp.2⟩
        have hR1 := hHalfRect z (w.re + (0 : ℝ) * I) (by simpa using hSub1) (by
          simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_im]
          rcases le_total z.im 0 with h | h
          · exact Or.inl ⟨h, le_rfl⟩
          · exact Or.inr ⟨h, le_rfl⟩)
        have hR2 := hHalfRect (z.re + (0 : ℝ) * I) w (by simpa using hSub2) (by
          simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_im]
          rcases le_total w.im 0 with h | h
          · exact Or.inl ⟨le_rfl, h⟩
          · exact Or.inr ⟨le_rfl, h⟩)
        simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re, Complex.ofReal_im,
          smul_eq_mul] at hR1 hR2 ⊢
        have hIntY (x : ℝ) (hx : x ∈ [[z.re, w.re]]) (a b : ℝ) (ha : a ∈ [[z.im, w.im]]) (hb : b ∈ [[z.im, w.im]]) :
            IntervalIntegrable (fun y : ℝ => F_ext (x + y * I)) volume a b := by
          refine ContinuousOn.intervalIntegrable fun y hy => ?_
          have hMap : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          have hIn : (x : ℂ) + (y : ℂ) * I ∈ Metric.ball (x₀ : ℂ) R :=
            hSub ⟨by simpa using hx, by simpa using Set.uIcc_subset_uIcc ha hb hy⟩
          have hComp : ContinuousAt (F_ext ∘ fun t : ℝ => (x : ℂ) + (t : ℂ) * I) y :=
            ContinuousAt.comp (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * I)
              (hContF_ext.continuousAt (Metric.isOpen_ball.mem_nhds hIn)) hMap.continuousAt
          exact hComp.continuousWithinAt
        have hSplitW := intervalIntegral.integral_add_adjacent_intervals
          (hIntY w.re Set.right_mem_uIcc z.im 0 Set.left_mem_uIcc h0Mem)
          (hIntY w.re Set.right_mem_uIcc 0 w.im h0Mem Set.right_mem_uIcc)
        have hSplitZ := intervalIntegral.integral_add_adjacent_intervals
          (hIntY z.re Set.left_mem_uIcc z.im 0 Set.left_mem_uIcc h0Mem)
          (hIntY z.re Set.left_mem_uIcc 0 w.im h0Mem Set.right_mem_uIcc)
        linear_combination hR1 + hR2 - I * hSplitW + I * hSplitZ
  exact ⟨F_ext, hDiffBall, hBndAll, fun z hz => by dsimp only [F_ext]; rw [if_pos hz.2], hSymm⟩

/-! ### Part 2: 2D Rectangle Green's Theorem and Smooth Radial Bump -/

/-- Exact 2D Green's theorem on `[t₁, t₂] × [y₁, y₂]` for `ℂ`-valued functions `(P, Q)` with
continuous partial derivatives `∂_y P` and `∂_t Q`. -/
theorem green_rect_complex {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ ≤ t₂) (hy : y₁ ≤ y₂)
    {P Q Py Qt : ℝ × ℝ → ℂ}
    (hPy : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => P (t, s)) (Py (t, y)) y)
    (hQt : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => Q (s, y)) (Qt (t, y)) t)
    (hPyCont : ContinuousOn Py (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hQtCont : ContinuousOn Qt (Icc t₁ t₂ ×ˢ Icc y₁ y₂)) :
    (∫ t in t₁..t₂, ∫ y in y₁..y₂, (Qt (t, y) - Py (t, y))) =
      (∫ y in y₁..y₂, (Q (t₂, y) - Q (t₁, y))) - (∫ t in t₁..t₂, (P (t, y₂) - P (t, y₁))) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc t₁ t₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioc y₁ y₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hIntBox {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F (Icc t₁ t₂ ×ˢ Icc y₁ y₂)) :
      Integrable F ((volume.restrict (Ioc t₁ t₂)).prod (volume.restrict (Ioc y₁ y₂))) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
    have hProdEq : (volume.restrict (Ioc t₁ t₂)).prod (volume.restrict (Ioc y₁ y₂)) =
        (volume.prod volume).restrict (Ioc t₁ t₂ ×ˢ Ioc y₁ y₂) :=
      Measure.prod_restrict (Ioc t₁ t₂) (Ioc y₁ y₂)
    have hMeas : AEStronglyMeasurable F ((volume.restrict (Ioc t₁ t₂)).prod (volume.restrict (Ioc y₁ y₂))) := by
      rw [hProdEq]
      exact (hF.mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc)
    refine (integrable_const (max B 0)).mono' hMeas ?_
    rw [hProdEq]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp =>
      (hB p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ 0)
  have hIntQt := hIntBox hQtCont
  have hIntPy := hIntBox hPyCont
  have hSubSplit : (∫ t in t₁..t₂, ∫ y in y₁..y₂, (Qt (t, y) - Py (t, y))) =
      (∫ t in t₁..t₂, ∫ y in y₁..y₂, Qt (t, y)) - (∫ t in t₁..t₂, ∫ y in y₁..y₂, Py (t, y)) := by
    simp_rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hy]
    have h1 := integral_prod (fun p : ℝ × ℝ => Qt p - Py p) (hIntQt.sub hIntPy)
    have h2 := integral_prod Qt hIntQt
    have h3 := integral_prod Py hIntPy
    rw [← h1, integral_sub hIntQt hIntPy, h2, h3]
  rw [hSubSplit]
  have hTerm1 : (∫ t in t₁..t₂, ∫ y in y₁..y₂, Qt (t, y)) = ∫ y in y₁..y₂, (Q (t₂, y) - Q (t₁, y)) := by
    simp_rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hy]
    rw [integral_integral_swap (f := fun t y => Qt (t, y)) hIntQt]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hyMem => ?_
    have hyIcc : y ∈ Icc y₁ y₂ := Ioc_subset_Icc_self hyMem
    rw [← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t htMem => hQt t (by rwa [uIcc_of_le ht] at htMem) y hyIcc)
      ((hQtCont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t htMem => ⟨by rwa [uIcc_of_le ht] at htMem, hyIcc⟩).intervalIntegrable)
  have hTerm2 : (∫ t in t₁..t₂, ∫ y in y₁..y₂, Py (t, y)) = ∫ t in t₁..t₂, (P (t, y₂) - P (t, y₁)) := by
    refine intervalIntegral.integral_congr fun t htMem => ?_
    have htIcc : t ∈ Icc t₁ t₂ := by rwa [uIcc_of_le ht] at htMem
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hyMem => hPy t htIcc y (by rwa [uIcc_of_le hy] at hyMem))
      ((hPyCont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hyMem => ⟨htIcc, by rwa [uIcc_of_le hy] at hyMem⟩).intervalIntegrable)
  rw [hTerm1, hTerm2]

/-- Explicit `C¹` monotone cubic Hermite cutoff equal to `0` on `(-∞, 1/4]` and `1` on `[1, ∞)`. -/
def radialCutoff (s : ℝ) : ℝ :=
  if s ≤ 1 / 4 then 0
  else if 1 ≤ s then 1
  else
    let u := (4 / 3 : ℝ) * (s - 1 / 4)
    u ^ 2 * (3 - 2 * u)

/-- Continuous derivative of `radialCutoff`. -/
def radialCutoffDeriv (s : ℝ) : ℝ :=
  if s ≤ 1 / 4 then 0
  else if 1 ≤ s then 0
  else
    let u := (4 / 3 : ℝ) * (s - 1 / 4)
    8 * u * (1 - u)

lemma radialCutoff_eq_zero {s : ℝ} (hs : s ≤ 1 / 4) : radialCutoff s = 0 := by
  unfold radialCutoff; rw [if_pos hs]

lemma radialCutoff_eq_one {s : ℝ} (hs : 1 ≤ s) : radialCutoff s = 1 := by
  unfold radialCutoff; rw [if_neg (by linarith), if_pos hs]

lemma radialCutoffDeriv_nonneg (s : ℝ) : 0 ≤ radialCutoffDeriv s := by
  unfold radialCutoffDeriv
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · push_neg at h1 h2
    have hu0 : 0 ≤ (4 / 3 : ℝ) * (s - 1 / 4) := by linarith
    have hu1 : (4 / 3 : ℝ) * (s - 1 / 4) ≤ 1 := by linarith
    nlinarith

lemma radialCutoffDeriv_eq_zero_of_le {s : ℝ} (hs : s ≤ 1 / 4) : radialCutoffDeriv s = 0 := by
  unfold radialCutoffDeriv; rw [if_pos hs]

lemma radialCutoffDeriv_eq_zero_of_ge {s : ℝ} (hs : 1 ≤ s) : radialCutoffDeriv s = 0 := by
  unfold radialCutoffDeriv; rw [if_neg (by linarith), if_pos hs]

lemma continuous_radialCutoffDeriv : Continuous radialCutoffDeriv := by
  let g (s : ℝ) : ℝ := 8 * ((4 / 3 : ℝ) * (s - 1 / 4)) * (1 - (4 / 3 : ℝ) * (s - 1 / 4))
  have hg : Continuous g := by fun_prop
  have hEq : radialCutoffDeriv = fun s => if s ≤ 1 / 4 then 0 else if s ≤ 1 then g s else 0 := by
    funext s; unfold radialCutoffDeriv
    by_cases h1 : s ≤ 1 / 4
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : s = 1
      · subst h2; simp [g]; norm_num
      · by_cases h3 : 1 ≤ s
        · rw [if_pos h3, if_neg (by linarith [lt_of_le_of_ne h3 (Ne.symm h2)])]
        · rw [if_neg h3, if_pos (le_of_not_ge h3)]
  rw [hEq]
  refine Continuous.if_le continuous_const
    (Continuous.if_le hg continuous_const continuous_id continuous_const fun s hs => by simp [g, hs]; norm_num)
    continuous_id continuous_const fun s hs => ?_
  rw [if_pos (by linarith : s ≤ 1)]; simp [g, hs]

lemma radialCutoff_hasDerivAt (s : ℝ) : HasDerivAt radialCutoff (radialCutoffDeriv s) s := by
  let g (x : ℝ) : ℝ := ((4 / 3 : ℝ) * (x - 1 / 4)) ^ 2 * (3 - 2 * ((4 / 3 : ℝ) * (x - 1 / 4)))
  have hgDeriv (x : ℝ) : HasDerivAt g (8 * ((4 / 3 : ℝ) * (x - 1 / 4)) * (1 - (4 / 3 : ℝ) * (x - 1 / 4))) x := by
    have hu : HasDerivAt (fun x : ℝ => (4 / 3 : ℝ) * (x - 1 / 4)) (4 / 3) x := by
      simpa using ((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).const_mul (4 / 3 : ℝ)
    have h1 := (hu.pow 2).mul ((hasDerivAt_const x (3 : ℝ)).sub (hu.const_mul 2))
    convert h1 using 1; norm_num; ring
  have hEq (x : ℝ) : radialCutoff x = if x ≤ 1 / 4 then 0 else if 1 ≤ x then 1 else g x := rfl
  by_cases hLt : s < 1 / 4
  · have hEv : radialCutoff =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hLt) fun x hx => radialCutoff_eq_zero (le_of_lt hx)
    rw [radialCutoffDeriv_eq_zero_of_le hLt.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hEv
  · by_cases hGt : 1 < s
    · have hEv : radialCutoff =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hGt) fun x hx => radialCutoff_eq_one (le_of_lt hx)
      rw [radialCutoffDeriv_eq_zero_of_ge hGt.le]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hEv
    · by_cases hMid : 1 / 4 < s ∧ s < 1
      · have hEv : radialCutoff =ᶠ[𝓝 s] g :=
          Filter.eventually_of_mem (Ioo_mem_nhds hMid.1 hMid.2) fun x hx => by
            rw [hEq, if_neg (not_le.mpr hx.1), if_neg (not_le.mpr hx.2)]
        have hD : radialCutoffDeriv s = 8 * ((4 / 3 : ℝ) * (s - 1 / 4)) * (1 - (4 / 3 : ℝ) * (s - 1 / 4)) := by
          unfold radialCutoffDeriv; rw [if_neg (not_le.mpr hMid.1), if_neg (not_le.mpr hMid.2)]
        rw [hD]; exact (hgDeriv s).congr_of_eventuallyEq hEv
      · -- Boundary points `s = 1/4` or `s = 1`: left and right derivatives both equal `0`!
        have hCases : s = 1 / 4 ∨ s = 1 := by
          push_neg at hLt hGt hMid
          rcases hLt.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr (le_antisymm hGt (hMid h))
        rcases hCases with rfl | rfl
        · rw [radialCutoffDeriv_eq_zero_of_le le_rfl]
          have hLeft : HasDerivWithinAt radialCutoff 0 (Iic (1 / 4 : ℝ)) (1 / 4 : ℝ) :=
            (hasDerivWithinAt_const (1 / 4 : ℝ) _ (0 : ℝ)).congr (fun x hx => radialCutoff_eq_zero hx)
              (radialCutoff_eq_zero le_rfl)
          have hRight : HasDerivWithinAt radialCutoff 0 (Ici (1 / 4 : ℝ)) (1 / 4 : ℝ) := by
            have hg0 : HasDerivWithinAt g 0 (Ici (1 / 4 : ℝ)) (1 / 4 : ℝ) := by
              have h := (hgDeriv (1 / 4 : ℝ)).hasDerivWithinAt (s := Ici (1 / 4 : ℝ))
              norm_num at h; exact h
            refine hg0.congr_of_eventuallyEq ?_ (by rw [radialCutoff_eq_zero le_rfl]; simp [g])
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1)),
              self_mem_nhdsWithin] with x hx1 hx2
            rcases eq_or_lt_of_le (show (1 / 4 : ℝ) ≤ x from hx2) with rfl | hxGt
            · rw [radialCutoff_eq_zero le_rfl]; simp [g]
            · rw [hEq, if_neg (not_le.mpr hxGt), if_neg (not_le.mpr hx1)]
          exact (hLeft.union hRight).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
        · rw [radialCutoffDeriv_eq_zero_of_ge le_rfl]
          have hRight : HasDerivWithinAt radialCutoff 0 (Ici (1 : ℝ)) (1 : ℝ) :=
            (hasDerivWithinAt_const (1 : ℝ) _ (1 : ℝ)).congr (fun x hx => radialCutoff_eq_one hx)
              (radialCutoff_eq_one le_rfl)
          have hLeft : HasDerivWithinAt radialCutoff 0 (Iic (1 : ℝ)) (1 : ℝ) := by
            have hg1 : HasDerivWithinAt g 0 (Iic (1 : ℝ)) (1 : ℝ) := by
              have h := (hgDeriv (1 : ℝ)).hasDerivWithinAt (s := Iic (1 : ℝ))
              norm_num at h; exact h
            refine hg1.congr_of_eventuallyEq ?_ (by rw [radialCutoff_eq_one le_rfl]; simp [g]; norm_num)
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1)),
              self_mem_nhdsWithin] with x hx1 hx2
            rcases eq_or_lt_of_le (show x ≤ (1 : ℝ) from hx2) with rfl | hxLt
            · rw [radialCutoff_eq_one le_rfl]; simp [g]; norm_num
            · rw [hEq, if_neg (not_le.mpr hx1), if_neg (not_le.mpr hxLt)]
          exact (hLeft.union hRight).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

/-- Smooth nonnegative radial bump `ψ_ε(ζ) = (π ε²)⁻¹ χ'(‖ζ‖² / ε²)` supported in `closedBall 0 ε`
with unit integral over `ℂ`. -/
def radialBump (ε : ℝ) (ζ : ℂ) : ℝ :=
  (Real.pi * ε ^ 2)⁻¹ * radialCutoffDeriv (‖ζ‖ ^ 2 / ε ^ 2)

lemma radialBump_nonneg {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) : 0 ≤ radialBump ε ζ :=
  mul_nonneg (by positivity) (radialCutoffDeriv_nonneg _)

lemma radialBump_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {ζ : ℂ} (hζ : ε ≤ ‖ζ‖) :
    radialBump ε ζ = 0 := by
  unfold radialBump
  have h1 : 1 ≤ ‖ζ‖ ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε)).mpr (by nlinarith [hε, hζ])
  rw [radialCutoffDeriv_eq_zero_of_ge h1, mul_zero]

lemma continuous_radialBump (ε : ℝ) : Continuous (radialBump ε) :=
  continuous_const.mul (continuous_radialCutoffDeriv.comp ((continuous_norm.pow 2).div_const _))

lemma integral_radialBump {ε : ℝ} (hε : 0 < ε) : (∫ ζ : ℂ, radialBump ε ζ) = 1 := by
  rw [← Complex.integral_comp_polarCoord_symm]
  rw [polarCoord_target]
  have hVal : ∀ p : ℝ × ℝ, p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi →
      p.1 • radialBump ε (Complex.polarCoord.symm p) =
        p.1 * ((Real.pi * ε ^ 2)⁻¹ * radialCutoffDeriv (p.1 ^ 2 / ε ^ 2)) := by
    intro p hp
    simp only [smul_eq_mul, radialBump, Complex.norm_polarCoord_symm, sq_abs]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hVal]
  let g (r : ℝ) : ℝ := r * ((Real.pi * ε ^ 2)⁻¹ * radialCutoffDeriv (r ^ 2 / ε ^ 2))
  have hgCont : Continuous g := by
    dsimp only [g]
    exact continuous_id.mul (continuous_const.mul (continuous_radialCutoffDeriv.comp ((continuous_id.pow 2).div_const _)))
  have hgZero (r : ℝ) (hr : ε ≤ r) : g r = 0 := by
    dsimp only [g]
    have h1 : 1 ≤ r ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε)).mpr (by nlinarith [hε, hr])
    rw [radialCutoffDeriv_eq_zero_of_ge h1, mul_zero, mul_zero]
  have hgIntIoi : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    have hIoc : IntegrableOn g (Ioc (0 : ℝ) ε) volume :=
      hgCont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hSplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) ε ∪ Ioi ε := (Set.Ioc_union_Ioi_eq_Ioi hε.le).symm
    rw [hSplit]
    refine hIoc.union ?_
    have hZ : Set.EqOn g 0 (Ioi ε) := fun r hr => hgZero r (le_of_lt hr)
    exact (integrableOn_zero (μ := volume) (s := Ioi ε)).congr_fun hZ.symm measurableSet_Ioi
  have hProd : IntegrableOn (fun p : ℝ × ℝ => g p.1) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hgIntIoi.mul_prod h1
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hInner (r : ℝ) : (∫ _ in Ioo (-Real.pi) Real.pi, g r) = (2 * r / ε ^ 2) * radialCutoffDeriv (r ^ 2 / ε ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    dsimp only [g]
    field_simp [Real.pi_ne_zero, hε.ne']; ring
  change (∫ r in Ioi (0 : ℝ), ∫ _ in Ioo (-Real.pi) Real.pi, g r) = 1
  simp_rw [hInner]
  have hEqIoc : (∫ r in Ioi (0 : ℝ), (2 * r / ε ^ 2) * radialCutoffDeriv (r ^ 2 / ε ^ 2)) =
      ∫ r in Ioc (0 : ℝ) ε, (2 * r / ε ^ 2) * radialCutoffDeriv (r ^ 2 / ε ^ 2) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi]
    · have hZ : (∫ r in Ioi ε, (2 * r / ε ^ 2) * radialCutoffDeriv (r ^ 2 / ε ^ 2)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun r hr => by
          have h1 : 1 ≤ r ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε)).mpr (by nlinarith [hε, hr.out])
          rw [radialCutoffDeriv_eq_zero_of_ge h1, mul_zero]
      rw [hZ, add_zero]
    · exact ((continuous_const.mul continuous_id).div_const _ |>.mul
        (continuous_radialCutoffDeriv.comp ((continuous_id.pow 2).div_const _))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (integrableOn_zero (μ := volume) (s := Ioi ε)).congr_fun (fun r hr => by
        have h1 : 1 ≤ r ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε)).mpr (by nlinarith [hε, hr.out])
        simp [radialCutoffDeriv_eq_zero_of_ge h1]) measurableSet_Ioi
  rw [hEqIoc, ← intervalIntegral.integral_of_le hε.le]
  have hDeriv (r : ℝ) : HasDerivAt (fun x : ℝ => radialCutoff (x ^ 2 / ε ^ 2))
      ((2 * r / ε ^ 2) * radialCutoffDeriv (r ^ 2 / ε ^ 2)) r := by
    have hIn : HasDerivAt (fun x : ℝ => x ^ 2 / ε ^ 2) (2 * r / ε ^ 2) r := by
      simpa using ((hasDerivAt_pow 2 r).div_const (ε ^ 2))
    convert (radialCutoff_hasDerivAt (r ^ 2 / ε ^ 2)).comp r hIn using 1
    · rfl
    · ring
  have hContD : Continuous (fun r : ℝ => (2 * r / ε ^ 2) * radialCutoffDeriv (r ^ 2 / ε ^ 2)) :=
    ((continuous_const.mul continuous_id).div_const _).mul
      (continuous_radialCutoffDeriv.comp ((continuous_id.pow 2).div_const _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hDeriv r) (hContD.intervalIntegrable 0 ε)]
  rw [div_self (sq_pos_of_pos hε).ne', zero_pow (by norm_num), zero_div,
    radialCutoff_eq_one le_rfl, radialCutoff_eq_zero (by norm_num), sub_zero]

/-! ### Part 3: Winding Number for Clockwise Rectangle Boundary Loops -/

/-- Clockwise boundary contour integral `-(2π i)⁻¹ ∮_{∂([t₁,t₂]×[y₁,y₂])} h · dγ / (γ - w)`. -/
def rectLoopIntegral (γ γt γy h : ℝ × ℝ → ℂ) (t₁ t₂ y₁ y₂ : ℝ) (w : ℂ) : ℂ :=
  -(2 * Real.pi * I)⁻¹ *
    ((∫ t in t₁..t₂, h (t, y₁) * γt (t, y₁) / (γ (t, y₁) - w)) +
     (∫ y in y₁..y₂, h (t₂, y) * γy (t₂, y) / (γ (t₂, y) - w)) -
     (∫ t in t₁..t₂, h (t, y₂) * γt (t, y₂) / (γ (t, y₂) - w)) -
     (∫ y in y₁..y₂, h (t₁, y) * γy (t₁, y) / (γ (t₁, y) - w)))

/-- Along any `C¹` curve `α : [a, b] → ℂ` avoiding `w`, `exp(∫_a^b α'/(α - w)) = (α b - w) / (α a - w)`. -/
lemma exp_integral_deriv_div_sub {a b : ℝ} (hab : a ≤ b) {α α' : ℝ → ℂ} {w : ℂ}
    (hD : ∀ s ∈ Icc a b, HasDerivAt α (α' s) s)
    (hC : ContinuousOn α' (Icc a b))
    (hNe : ∀ s ∈ Icc a b, α s ≠ w) :
    Complex.exp (∫ s in a..b, α' s / (α s - w)) = (α b - w) / (α a - w) := by
  have hContα : ContinuousOn α (Icc a b) := fun s hs => (hD s hs).continuousAt.continuousWithinAt
  have hContQ : ContinuousOn (fun s => α' s / (α s - w)) (Icc a b) :=
    hC.div (hContα.sub continuousOn_const) fun s hs => sub_ne_zero.mpr (hNe s hs)
  let I_fn (t : ℝ) : ℂ := ∫ s in a..t, α' s / (α s - w)
  let g (t : ℝ) : ℂ := Complex.exp (-I_fn t) * (α t - w)
  have hgDeriv : ∀ t ∈ Ioo a b, HasDerivAt g 0 t := by
    intro t ht
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hInt : IntervalIntegrable (fun s => α' s / (α s - w)) volume a t :=
      (hContQ.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    have hAt : ContinuousAt (fun s => α' s / (α s - w)) t :=
      hContQ.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hID : HasDerivAt I_fn (α' t / (α t - w)) t :=
      intervalIntegral.integral_hasDerivAt_right hInt
        ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, (hContQ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩ hAt
    have hExpD : HasDerivAt (fun s => Complex.exp (-I_fn s))
        (Complex.exp (-I_fn t) * -(α' t / (α t - w))) t := (hID.neg).cexp
    have hProd := hExpD.mul ((hD t htIcc).sub_const w)
    convert hProd using 1
    have hNeT : α t - w ≠ 0 := sub_ne_zero.mpr (hNe t htIcc)
    field_simp [hNeT]; ring
  have hgCont : ContinuousOn g (Icc a b) := by
    have hIntFull : IntegrableOn (fun s => α' s / (α s - w)) (uIcc a b) volume := by
      rw [uIcc_of_le hab]; exact hContQ.integrableOn_Icc
    have hPrimCont : ContinuousOn I_fn (Icc a b) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval hIntFull
      rwa [uIcc_of_le hab] at h1
    exact (Complex.continuous_exp.comp_continuousOn hPrimCont.neg).mul (hContα.sub continuousOn_const)
  have hgEq : g b = g a := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hgCont hgDeriv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hFTC
    exact sub_eq_zero.mp hFTC.symm
  dsimp only [g, I_fn] at hgEq
  rw [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul] at hgEq
  have hNeA : α a - w ≠ 0 := sub_ne_zero.mpr (hNe a ⟨le_rfl, hab⟩)
  rw [eq_div_iff hNeA]
  calc Complex.exp (∫ s in a..b, α' s / (α s - w)) * (α a - w)
      = Complex.exp (∫ s in a..b, α' s / (α s - w)) * (Complex.exp (-(∫ s in a..b, α' s / (α s - w))) * (α b - w)) := by
        rw [hgEq]
    _ = (Complex.exp (∫ s in a..b, α' s / (α s - w)) * Complex.exp (-(∫ s in a..b, α' s / (α s - w)))) * (α b - w) := by ring
    _ = α b - w := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- The winding number `rectLoopIntegral γ γt γy 1 t₁ t₂ y₁ y₂ w` is always an integer. -/
theorem winding_rectLoop_eq_int {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ ≤ t₂) (hy : y₁ ≤ y₂)
    {γ γt γy : ℝ × ℝ → ℂ} {w : ℂ}
    (hDt1 : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s => γ (s, y₁)) (γt (t, y₁)) t)
    (hDt2 : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s => γ (s, y₂)) (γt (t, y₂)) t)
    (hDy1 : ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => γ (t₁, s)) (γy (t₁, y)) y)
    (hDy2 : ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => γ (t₂, s)) (γy (t₂, y)) y)
    (hCt1 : ContinuousOn (fun t => γt (t, y₁)) (Icc t₁ t₂))
    (hCt2 : ContinuousOn (fun t => γt (t, y₂)) (Icc t₁ t₂))
    (hCy1 : ContinuousOn (fun y => γy (t₁, y)) (Icc y₁ y₂))
    (hCy2 : ContinuousOn (fun y => γy (t₂, y)) (Icc y₁ y₂))
    (hNeN : ∀ t ∈ Icc t₁ t₂, γ (t, y₁) ≠ w) (hNeS : ∀ t ∈ Icc t₁ t₂, γ (t, y₂) ≠ w)
    (hNeW : ∀ y ∈ Icc y₁ y₂, γ (t₁, y) ≠ w) (hNeE : ∀ y ∈ Icc y₁ y₂, γ (t₂, y) ≠ w) :
    ∃ k : ℤ, rectLoopIntegral γ γt γy (fun _ => 1) t₁ t₂ y₁ y₂ w = (k : ℂ) := by
  let I1 := ∫ t in t₁..t₂, γt (t, y₁) / (γ (t, y₁) - w)
  let I2 := ∫ y in y₁..y₂, γy (t₂, y) / (γ (t₂, y) - w)
  let I3 := ∫ t in t₁..t₂, γt (t, y₂) / (γ (t, y₂) - w)
  let I4 := ∫ y in y₁..y₂, γy (t₁, y) / (γ (t₁, y) - w)
  have hE1 : Complex.exp I1 = (γ (t₂, y₁) - w) / (γ (t₁, y₁) - w) :=
    exp_integral_deriv_div_sub ht hDt1 hCt1 hNeN
  have hE2 : Complex.exp I2 = (γ (t₂, y₂) - w) / (γ (t₂, y₁) - w) :=
    exp_integral_deriv_div_sub hy hDy2 hCy2 hNeE
  have hE3 : Complex.exp I3 = (γ (t₂, y₂) - w) / (γ (t₁, y₂) - w) :=
    exp_integral_deriv_div_sub ht hDt2 hCt2 hNeS
  have hE4 : Complex.exp I4 = (γ (t₁, y₂) - w) / (γ (t₁, y₁) - w) :=
    exp_integral_deriv_div_sub hy hDy1 hCy1 hNeW
  have hExp1 : Complex.exp (I1 + I2 - I3 - I4) = 1 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_neg, Complex.exp_neg, hE1, hE2, hE3, hE4]
    have h1 : γ (t₁, y₁) - w ≠ 0 := sub_ne_zero.mpr (hNeN t₁ ⟨le_rfl, ht⟩)
    have h2 : γ (t₂, y₁) - w ≠ 0 := sub_ne_zero.mpr (hNeN t₂ ⟨ht, le_rfl⟩)
    have h3 : γ (t₂, y₂) - w ≠ 0 := sub_ne_zero.mpr (hNeS t₂ ⟨ht, le_rfl⟩)
    have h4 : γ (t₁, y₂) - w ≠ 0 := sub_ne_zero.mpr (hNeS t₁ ⟨le_rfl, ht⟩)
    field_simp [h1, h2, h3, h4]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hExp1
  refine ⟨-m, ?_⟩
  unfold rectLoopIntegral
  simp only [one_mul]
  change -(2 * Real.pi * I)⁻¹ * (I1 + I2 - I3 - I4) = ((-m : ℤ) : ℂ)
  rw [hm]
  have hPiI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  push_cast; field_simp [hPiI]

/-- Any continuous function `g : [0, 1] → ℂ` taking integer values is constant on `[0, 1]`. -/
lemma intValued_continuous_const {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hInt : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, g s = (k : ℂ)) :
    g 1 = g 0 := by
  obtain ⟨k₀, hk₀⟩ := hInt 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨k₁, hk₁⟩ := hInt 1 ⟨zero_le_one, le_rfl⟩
  suffices hEq : (k₁ : ℝ) = (k₀ : ℝ) by rw [hk₁, hk₀]; exact_mod_cast hEq
  by_contra hNe
  have hReCont : ContinuousOn (fun s => (g s).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hg
  -- Pick `k₀ + 1/2` (if `k₀ < k₁`) or `k₁ + 1/2` (if `k₁ < k₀`) — never an integer!
  rcases lt_or_gt_of_ne hNe with h | h
  · have hLt : (k₁ : ℝ) + 1 / 2 ∈ Icc (g 1).re (g 0).re := by
      rw [hk₀, hk₁, Complex.intCast_re, Complex.intCast_re]
      have hStep : (k₁ : ℤ) + 1 ≤ k₀ := by
        have hIntLt : k₁ < k₀ := by exact_mod_cast h
        omega
      have hStepR : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hStep
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hReCont hLt
    obtain ⟨ks, hks⟩ := hInt s hs
    dsimp only at hgs
    rw [hks, Complex.intCast_re] at hgs
    have h2 : ((2 * ks : ℤ) : ℝ) = ((2 * k₁ + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2Z : 2 * ks = 2 * k₁ + 1 := by exact_mod_cast h2
    omega
  · have hLt : (k₀ : ℝ) + 1 / 2 ∈ Icc (g 0).re (g 1).re := by
      rw [hk₀, hk₁, Complex.intCast_re, Complex.intCast_re]
      have hStep : (k₀ : ℤ) + 1 ≤ k₁ := by
        have hIntLt : k₀ < k₁ := by exact_mod_cast h
        omega
      have hStepR : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hStep
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hReCont hLt
    obtain ⟨ks, hks⟩ := hInt s hs
    dsimp only at hgs
    rw [hks, Complex.intCast_re] at hgs
    have h2 : ((2 * ks : ℤ) : ℝ) = ((2 * k₀ + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2Z : 2 * ks = 2 * k₀ + 1 := by exact_mod_cast h2
    omega

set_option maxHeartbeats 1200000 in
/-- **Exact Green–Cauchy Characteristic Identity**:
If `γ : ℝ × ℝ → ℂ` is `C²` on a neighborhood of `R = [t₁, t₂] × [y₁, y₂]` and `h : ℝ × ℝ → ℂ`
is `C¹` on a neighborhood of `R` with `∂_t h · ∂_y γ = ∂_y h · ∂_t γ` everywhere on `R`, and
`ε ≤ ‖γ p - w‖` on all four edges of `∂R` (`ε > 0`), then:
`rectLoopIntegral γ γ_t γ_y h t₁ t₂ y₁ y₂ w = - ∫_{t₁}^{t₂} ∫_{y₁}^{y₂} h · radialBump ε (γ - w) · det(Dγ)`. -/
theorem green_characteristic_identity {t₁ t₂ y₁ y₂ ε : ℝ} (ht : t₁ ≤ t₂) (hy : y₁ ≤ y₂) (hε : 0 < ε)
    {γ γt γy γty h ht' hy' : ℝ × ℝ → ℂ} {w : ℂ}
    (hγt : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => γ (s, y)) (γt (t, y)) t)
    (hγy : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => γ (t, s)) (γy (t, y)) y)
    (hγty1 : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => γt (t, s)) (γty (t, y)) y)
    (hγty2 : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => γy (s, y)) (γty (t, y)) t)
    (hht : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => h (s, y)) (ht' (t, y)) t)
    (hhy : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => h (t, s)) (hy' (t, y)) y)
    (hContγ : ContinuousOn γ (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hContγt : ContinuousOn γt (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hContγy : ContinuousOn γy (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hContγty : ContinuousOn γty (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hConth : ContinuousOn h (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hContht' : ContinuousOn ht' (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hConthy' : ContinuousOn hy' (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hWedge : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, ht' p * γy p = hy' p * γt p)
    (hBdryN : ∀ t ∈ Icc t₁ t₂, ε ≤ ‖γ (t, y₁) - w‖)
    (hBdryS : ∀ t ∈ Icc t₁ t₂, ε ≤ ‖γ (t, y₂) - w‖)
    (hBdryW : ∀ y ∈ Icc y₁ y₂, ε ≤ ‖γ (t₁, y) - w‖)
    (hBdryE : ∀ y ∈ Icc y₁ y₂, ε ≤ ‖γ (t₂, y) - w‖) :
    rectLoopIntegral γ γt γy h t₁ t₂ y₁ y₂ w =
      - ∫ t in t₁..t₂, ∫ y in y₁..y₂,
          h (t, y) * (((radialBump ε (γ (t, y) - w)) *
            ((γt (t, y)).re * (γy (t, y)).im - (γt (t, y)).im * (γy (t, y)).re) : ℝ) : ℂ) := by
  let c₀ : ℂ := (2 * Real.pi * I)⁻¹
  let ζ (p : ℝ × ℝ) : ℂ := γ p - w
  let α (p : ℝ × ℝ) : ℝ := radialCutoff (‖ζ p‖ ^ 2 / ε ^ 2)
  let α' (p : ℝ × ℝ) : ℝ := radialCutoffDeriv (‖ζ p‖ ^ 2 / ε ^ 2)
  let P (p : ℝ × ℝ) : ℂ := c₀ * (h p * (α p : ℂ) * (γt p / ζ p))
  let Q (p : ℝ × ℝ) : ℂ := c₀ * (h p * (α p : ℂ) * (γy p / ζ p))
  -- Derivatives of `‖ζ‖² = (ζ.re)² + (ζ.im)²` along `t` and `y`
  have hNormSqDerivT (t : ℝ) (htM : t ∈ Icc t₁ t₂) (y : ℝ) (hyM : y ∈ Icc y₁ y₂) :
      HasDerivAt (fun s => ‖ζ (s, y)‖ ^ 2) (2 * ((ζ (t, y)).re * (γt (t, y)).re + (ζ (t, y)).im * (γt (t, y)).im)) t := by
    have hD := (hγt t htM y hyM).sub_const w
    have hRe : HasDerivAt (fun s => (ζ (s, y)).re) (γt (t, y)).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hD
    have hIm : HasDerivAt (fun s => (ζ (s, y)).im) (γt (t, y)).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hD
    have hEq : (fun s => ‖ζ (s, y)‖ ^ 2) = fun s => (ζ (s, y)).re ^ 2 + (ζ (s, y)).im ^ 2 := by
      funext s; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [hEq]; convert (hRe.pow 2).add (hIm.pow 2) using 1; ring
  have hNormSqDerivY (t : ℝ) (htM : t ∈ Icc t₁ t₂) (y : ℝ) (hyM : y ∈ Icc y₁ y₂) :
      HasDerivAt (fun s => ‖ζ (t, s)‖ ^ 2) (2 * ((ζ (t, y)).re * (γy (t, y)).re + (ζ (t, y)).im * (γy (t, y)).im)) y := by
    have hD := (hγy t htM y hyM).sub_const w
    have hRe : HasDerivAt (fun s => (ζ (t, s)).re) (γy (t, y)).re y := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hD
    have hIm : HasDerivAt (fun s => (ζ (t, s)).im) (γy (t, y)).im y := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hD
    have hEq : (fun s => ‖ζ (t, s)‖ ^ 2) = fun s => (ζ (t, s)).re ^ 2 + (ζ (t, s)).im ^ 2 := by
      funext s; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [hEq]; convert (hRe.pow 2).add (hIm.pow 2) using 1; ring
  -- Explicit formula for `Py` and `Qt` on the box (vanishing identically where `‖ζ‖ ≤ ε / 2`!)
  let Py (p : ℝ × ℝ) : ℂ :=
    if ‖ζ p‖ ≤ ε / 2 then 0
    else c₀ * ((hy' p * (α p : ℂ) + h p * (((α' p * (2 * ((ζ p).re * (γy p).re + (ζ p).im * (γy p).im)) / ε ^ 2 : ℝ) : ℂ))) *
      (γt p / ζ p) + h p * (α p : ℂ) * ((γty p * ζ p - γt p * γy p) / (ζ p) ^ 2))
  let Qt (p : ℝ × ℝ) : ℂ :=
    if ‖ζ p‖ ≤ ε / 2 then 0
    else c₀ * ((ht' p * (α p : ℂ) + h p * (((α' p * (2 * ((ζ p).re * (γt p).re + (ζ p).im * (γt p).im)) / ε ^ 2 : ℝ) : ℂ))) *
      (γy p / ζ p) + h p * (α p : ℂ) * ((γty p * ζ p - γy p * γt p) / (ζ p) ^ 2))
  have hDiffEq (p : ℝ × ℝ) (hp : p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂) :
      Qt p - Py p = h p * (((radialBump ε (ζ p)) *
        ((γt p).re * (γy p).im - (γt p).im * (γy p).re) : ℝ) : ℂ) := by
    dsimp only [Qt, Py]
    by_cases hSmall : ‖ζ p‖ ≤ ε / 2
    · rw [if_pos hSmall, if_pos hSmall, sub_self]
      have hSqLe : ‖ζ p‖ ^ 2 / ε ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hε)]
        nlinarith [norm_nonneg (ζ p), hSmall, hε]
      simp [radialBump, radialCutoffDeriv_eq_zero_of_le hSqLe]
    · rw [if_neg hSmall, if_neg hSmall]
      have hζNe : ζ p ≠ 0 := by intro h0; apply hSmall; rw [h0, norm_zero]; positivity
      have hW := hWedge p hp
      have hDetAlg :
          ((2 * ((ζ p).re * (γt p).re + (ζ p).im * (γt p).im) : ℝ) : ℂ) * γy p -
          ((2 * ((ζ p).re * (γy p).re + (ζ p).im * (γy p).im) : ℝ) : ℂ) * γt p =
          2 * I * ζ p * (((γt p).re * (γy p).im - (γt p).im * (γy p).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have hPiI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      dsimp only [c₀, α', radialBump]
      -- Cancel `ht' * γy - hy' * γt = 0` and `(γty * ζ - γy * γt) - (γty * ζ - γt * γy) = 0`!
      have hCancel :
          (ht' p * (α p : ℂ) + h p * (((α' p * (2 * ((ζ p).re * (γt p).re + (ζ p).im * (γt p).im)) / ε ^ 2 : ℝ) : ℂ))) * (γy p / ζ p) +
            h p * (α p : ℂ) * ((γty p * ζ p - γy p * γt p) / (ζ p) ^ 2) -
          ((hy' p * (α p : ℂ) + h p * (((α' p * (2 * ((ζ p).re * (γy p).re + (ζ p).im * (γy p).im)) / ε ^ 2 : ℝ) : ℂ))) * (γt p / ζ p) +
            h p * (α p : ℂ) * ((γty p * ζ p - γt p * γy p) / (ζ p) ^ 2)) =
          h p * ((α' p : ℂ) / (ε : ℂ) ^ 2) *
            ((((2 * ((ζ p).re * (γt p).re + (ζ p).im * (γt p).im) : ℝ) : ℂ) * γy p -
              ((2 * ((ζ p).re * (γy p).re + (ζ p).im * (γy p).im) : ℝ) : ℂ) * γt p) / ζ p) := by
        push_cast
        have h1 : ht' p * γy p - hy' p * γt p = 0 := sub_eq_zero.mpr hW
        field_simp [hζNe, hεC]
        linear_combination (α p : ℂ) * ζ p * (ε : ℂ) ^ 2 * h1
      rw [← mul_sub, hCancel, hDetAlg]
      push_cast
      field_simp [hζNe, hPiI, hεC]
      ring
  -- Check `HasDerivAt` for `P` in `y` and `Q` in `t`, plus continuity of `Py` and `Qt`!
  -- Notice: if `‖ζ (t, y)‖ < ε / 2`, then `α ≡ 0` near `(t, y)` so `P ≡ 0` and `Q ≡ 0` near `(t, y)`!
  -- If `‖ζ (t, y)‖ = ε / 2`, then BOTH `α = 0` AND `α' = 0` at `(t, y)`, and `ζ ≠ 0` near `(t, y)` so product/quotient rule ALSO gives `0`!
  have hPyDeriv : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => P (t, s)) (Py (t, y)) y := by
    intro t htM y hyM
    by_cases hLt : ‖ζ (t, y)‖ < ε / 2
    · have hEv : (fun s => P (t, s)) =ᶠ[𝓝 y] fun _ => 0 := by
        have hContS : ContinuousAt (fun s => ‖ζ (t, s)‖) y :=
          continuous_norm.continuousAt.comp ((hγy t htM y hyM).sub_const w).continuousAt
        filter_upwards [hContS.eventually (Iio_mem_nhds hLt)] with s hs
        have hSqLe : ‖ζ (t, s)‖ ^ 2 / ε ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hε)]; nlinarith [norm_nonneg (ζ (t, s)), hs.le, hε]
        simp [P, α, radialCutoff_eq_zero hSqLe]
      have hPy0 : Py (t, y) = 0 := by dsimp only [Py]; rw [if_pos hLt.le]
      rw [hPy0]; exact (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hEv
    · have hGe : ε / 2 ≤ ‖ζ (t, y)‖ := not_lt.mp hLt
      have hζNe : ζ (t, y) ≠ 0 := by intro h0; rw [h0, norm_zero] at hGe; linarith
      have hαD : HasDerivAt (fun s => (α (t, s) : ℂ))
          (((α' (t, y) * (2 * ((ζ (t, y)).re * (γy (t, y)).re + (ζ (t, y)).im * (γy (t, y)).im)) / ε ^ 2 : ℝ) : ℂ)) y := by
        have hR := (radialCutoff_hasDerivAt (‖ζ (t, y)‖ ^ 2 / ε ^ 2)).comp y
          ((hNormSqDerivY t htM y hyM).div_const (ε ^ 2))
        convert hR.ofReal_comp using 1
        · rfl
        · dsimp only [α']; congr 1; ring
      have hQD : HasDerivAt (fun s => γt (t, s) / ζ (t, s))
          ((γty (t, y) * ζ (t, y) - γt (t, y) * γy (t, y)) / (ζ (t, y)) ^ 2) y :=
        (hγty1 t htM y hyM).div ((hγy t htM y hyM).sub_const w) hζNe
      have hFull := (((hhy t htM y hyM).mul hαD).mul hQD).const_mul c₀
      have hFunEq : (fun s => P (t, s)) = fun s => c₀ * (h (t, s) * (α (t, s) : ℂ) * (γt (t, s) / ζ (t, s))) := rfl
      rw [hFunEq]
      convert hFull using 1
      dsimp only [Py]
      by_cases hEq : ‖ζ (t, y)‖ = ε / 2
      · rw [if_pos hEq.le]
        have hSqEq : ‖ζ (t, y)‖ ^ 2 / ε ^ 2 = 1 / 4 := by rw [hEq]; field_simp [hε.ne']; ring
        have hα0 : α (t, y) = 0 := radialCutoff_eq_zero hSqEq.le
        have hα'0 : α' (t, y) = 0 := radialCutoffDeriv_eq_zero_of_le hSqEq.le
        simp [hα0, hα'0]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne hGe (Ne.symm hEq)))]; simp only [Pi.mul_apply]
  have hQtDeriv : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => Q (s, y)) (Qt (t, y)) t := by
    intro t htM y hyM
    by_cases hLt : ‖ζ (t, y)‖ < ε / 2
    · have hEv : (fun s => Q (s, y)) =ᶠ[𝓝 t] fun _ => 0 := by
        have hContS : ContinuousAt (fun s => ‖ζ (s, y)‖) t :=
          continuous_norm.continuousAt.comp ((hγt t htM y hyM).sub_const w).continuousAt
        filter_upwards [hContS.eventually (Iio_mem_nhds hLt)] with s hs
        have hSqLe : ‖ζ (s, y)‖ ^ 2 / ε ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hε)]; nlinarith [norm_nonneg (ζ (s, y)), hs.le, hε]
        simp [Q, α, radialCutoff_eq_zero hSqLe]
      have hQt0 : Qt (t, y) = 0 := by dsimp only [Qt]; rw [if_pos hLt.le]
      rw [hQt0]; exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hEv
    · have hGe : ε / 2 ≤ ‖ζ (t, y)‖ := not_lt.mp hLt
      have hζNe : ζ (t, y) ≠ 0 := by intro h0; rw [h0, norm_zero] at hGe; linarith
      have hαD : HasDerivAt (fun s => (α (s, y) : ℂ))
          (((α' (t, y) * (2 * ((ζ (t, y)).re * (γt (t, y)).re + (ζ (t, y)).im * (γt (t, y)).im)) / ε ^ 2 : ℝ) : ℂ)) t := by
        have hR := (radialCutoff_hasDerivAt (‖ζ (t, y)‖ ^ 2 / ε ^ 2)).comp t
          ((hNormSqDerivT t htM y hyM).div_const (ε ^ 2))
        convert hR.ofReal_comp using 1
        · rfl
        · dsimp only [α']; congr 1; ring
      have hQD : HasDerivAt (fun s => γy (s, y) / ζ (s, y))
          ((γty (t, y) * ζ (t, y) - γy (t, y) * γt (t, y)) / (ζ (t, y)) ^ 2) t :=
        (hγty2 t htM y hyM).div ((hγt t htM y hyM).sub_const w) hζNe
      have hFull := (((hht t htM y hyM).mul hαD).mul hQD).const_mul c₀
      have hFunEq : (fun s => Q (s, y)) = fun s => c₀ * (h (s, y) * (α (s, y) : ℂ) * (γy (s, y) / ζ (s, y))) := rfl
      rw [hFunEq]
      convert hFull using 1
      dsimp only [Qt]
      by_cases hEq : ‖ζ (t, y)‖ = ε / 2
      · rw [if_pos hEq.le]
        have hSqEq : ‖ζ (t, y)‖ ^ 2 / ε ^ 2 = 1 / 4 := by rw [hEq]; field_simp [hε.ne']; ring
        have hα0 : α (t, y) = 0 := radialCutoff_eq_zero hSqEq.le
        have hα'0 : α' (t, y) = 0 := radialCutoffDeriv_eq_zero_of_le hSqEq.le
        simp [hα0, hα'0]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne hGe (Ne.symm hEq)))]; simp only [Pi.mul_apply]
  -- Continuity of `Py` and `Qt` on the closed box `R = Icc t₁ t₂ ×ˢ Icc y₁ y₂`:
  let R : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc y₁ y₂
  have hContζ : ContinuousOn ζ R := hContγ.sub continuousOn_const
  have hContα : ContinuousOn α R := by
    have hCutCont : Continuous radialCutoff := continuous_iff_continuousAt.mpr fun x => (radialCutoff_hasDerivAt x).continuousAt
    exact hCutCont.comp_continuousOn ((hContζ.norm.pow 2).div_const _)
  have hContα' : ContinuousOn α' R :=
    continuous_radialCutoffDeriv.comp_continuousOn ((hContζ.norm.pow 2).div_const _)
  have hContPiece {F_hi : ℝ × ℝ → ℂ} (hF : ContinuousOn F_hi {p ∈ R | ε / 2 ≤ ‖ζ p‖})
      (hMatch : ∀ p ∈ R, ‖ζ p‖ = ε / 2 → F_hi p = 0) :
      ContinuousOn (fun p => if ‖ζ p‖ ≤ ε / 2 then 0 else F_hi p) R := by
    let S₁ : Set (ℝ × ℝ) := {p ∈ R | ‖ζ p‖ ≤ ε / 2}
    let S₂ : Set (ℝ × ℝ) := {p ∈ R | ε / 2 ≤ ‖ζ p‖}
    have hEq1 : ContinuousOn (fun p => if ‖ζ p‖ ≤ ε / 2 then 0 else F_hi p) S₁ :=
      continuousOn_const.congr fun p hp => if_pos hp.2
    have hEq2 : ContinuousOn (fun p => if ‖ζ p‖ ≤ ε / 2 then 0 else F_hi p) S₂ :=
      hF.congr fun p hp => by
        by_cases h0 : ‖ζ p‖ = ε / 2
        · rw [if_pos h0.le, hMatch p hp.1 h0]
        · rw [if_neg (not_le.mpr (lt_of_le_of_ne hp.2 (Ne.symm h0)))]
    have hClR : IsClosed R := isClosed_Icc.prod isClosed_Icc
    have hCl1 : IsClosed S₁ := by
      have h1 : IsClosed {p : ℝ × ℝ | p ∈ R ∧ ‖ζ p‖ ≤ ε / 2} :=
        (hContζ.norm.preimage_isClosed_of_isClosed hClR isClosed_Iic)
      exact h1
    have hCl2 : IsClosed S₂ :=
      (hContζ.norm.preimage_isClosed_of_isClosed hClR isClosed_Ici)
    have hUn : R = S₁ ∪ S₂ := by
      ext p; simp only [S₁, S₂, mem_union, mem_setOf_eq]
      exact ⟨fun h => (le_total ‖ζ p‖ (ε / 2)).imp (And.intro h) (And.intro h), fun h => h.elim And.left And.left⟩
    rw [hUn]
    intro p hp
    rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
    constructor
    · by_cases h1 : p ∈ S₁
      · exact hEq1 p h1
      · have hBot : 𝓝[S₁] p = ⊥ := by
          by_contra hNe; exact h1 (hCl1.closure_eq ▸ mem_closure_iff_nhdsWithin_neBot.mpr ⟨hNe⟩)
        rw [hBot]; exact tendsto_bot
    · by_cases h2 : p ∈ S₂
      · exact hEq2 p h2
      · have hBot : 𝓝[S₂] p = ⊥ := by
          by_contra hNe; exact h2 (hCl2.closure_eq ▸ mem_closure_iff_nhdsWithin_neBot.mpr ⟨hNe⟩)
        rw [hBot]; exact tendsto_bot
  have hSubS2 : {p ∈ R | ε / 2 ≤ ‖ζ p‖} ⊆ R := fun _ h => h.1
  have hζNeS2 : ∀ p ∈ {p ∈ R | ε / 2 ≤ ‖ζ p‖}, ζ p ≠ 0 := fun p hp h0 => by
    have := hp.2; rw [h0, norm_zero] at this; linarith
  have hPyCont : ContinuousOn Py R := by
    refine hContPiece ?_ fun p _ hEq => ?_
    · refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
      · refine ContinuousOn.mul (ContinuousOn.add ?_ ?_) ((hContγt.mono hSubS2).div (hContζ.mono hSubS2) hζNeS2)
        · exact (hConthy'.mono hSubS2).mul (Complex.continuous_ofReal.comp_continuousOn (hContα.mono hSubS2))
        · refine (hConth.mono hSubS2).mul (Complex.continuous_ofReal.comp_continuousOn ?_)
          exact (((hContα'.mono hSubS2).mul (continuousOn_const.mul
            (((Complex.continuous_re.comp_continuousOn (hContζ.mono hSubS2)).mul
              (Complex.continuous_re.comp_continuousOn (hContγy.mono hSubS2))).add
            ((Complex.continuous_im.comp_continuousOn (hContζ.mono hSubS2)).mul
              (Complex.continuous_im.comp_continuousOn (hContγy.mono hSubS2)))))).div_const _)
      · exact ((hConth.mono hSubS2).mul (Complex.continuous_ofReal.comp_continuousOn (hContα.mono hSubS2))).mul
          ((((hContγty.mono hSubS2).mul (hContζ.mono hSubS2)).sub
            ((hContγt.mono hSubS2).mul (hContγy.mono hSubS2))).div
            ((hContζ.mono hSubS2).pow 2) fun p hp => pow_ne_zero 2 (hζNeS2 p hp))
    · have hSqEq : ‖ζ p‖ ^ 2 / ε ^ 2 = 1 / 4 := by rw [hEq]; field_simp [hε.ne']; ring
      simp [α, α', radialCutoff_eq_zero hSqEq.le, radialCutoffDeriv_eq_zero_of_le hSqEq.le]
  have hQtCont : ContinuousOn Qt R := by
    refine hContPiece ?_ fun p _ hEq => ?_
    · refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
      · refine ContinuousOn.mul (ContinuousOn.add ?_ ?_) ((hContγy.mono hSubS2).div (hContζ.mono hSubS2) hζNeS2)
        · exact (hContht'.mono hSubS2).mul (Complex.continuous_ofReal.comp_continuousOn (hContα.mono hSubS2))
        · refine (hConth.mono hSubS2).mul (Complex.continuous_ofReal.comp_continuousOn ?_)
          exact (((hContα'.mono hSubS2).mul (continuousOn_const.mul
            (((Complex.continuous_re.comp_continuousOn (hContζ.mono hSubS2)).mul
              (Complex.continuous_re.comp_continuousOn (hContγt.mono hSubS2))).add
            ((Complex.continuous_im.comp_continuousOn (hContζ.mono hSubS2)).mul
              (Complex.continuous_im.comp_continuousOn (hContγt.mono hSubS2)))))).div_const _)
      · exact ((hConth.mono hSubS2).mul (Complex.continuous_ofReal.comp_continuousOn (hContα.mono hSubS2))).mul
          ((((hContγty.mono hSubS2).mul (hContζ.mono hSubS2)).sub
            ((hContγy.mono hSubS2).mul (hContγt.mono hSubS2))).div
            ((hContζ.mono hSubS2).pow 2) fun p hp => pow_ne_zero 2 (hζNeS2 p hp))
    · have hSqEq : ‖ζ p‖ ^ 2 / ε ^ 2 = 1 / 4 := by rw [hEq]; field_simp [hε.ne']; ring
      simp [α, α', radialCutoff_eq_zero hSqEq.le, radialCutoffDeriv_eq_zero_of_le hSqEq.le]
  -- Apply `green_rect_complex`!
  have hGreen := green_rect_complex ht hy hPyDeriv hQtDeriv hPyCont hQtCont
  -- On all four boundary edges, `ε ≤ ‖ζ‖`, so `α = 1`!
  have hα1 {p : ℝ × ℝ} (hp : ε ≤ ‖ζ p‖) : α p = 1 :=
    radialCutoff_eq_one ((one_le_div (sq_pos_of_pos hε)).mpr (by nlinarith [hε, hp]))
  have hRHS : (∫ y in y₁..y₂, (Q (t₂, y) - Q (t₁, y))) - (∫ t in t₁..t₂, (P (t, y₂) - P (t, y₁))) =
      - rectLoopIntegral γ γt γy h t₁ t₂ y₁ y₂ w := by
    have hEdgeCont {a b : ℝ} {F₁ F₂ F₃ : ℝ → ℂ}
        (h1 : ContinuousOn F₁ (Icc a b)) (h2 : ContinuousOn F₂ (Icc a b)) (h3 : ContinuousOn F₃ (Icc a b))
        (hNe : ∀ s ∈ Icc a b, F₃ s ≠ 0) (hab : a ≤ b) :
        IntervalIntegrable (fun s => c₀ * (F₁ s * (F₂ s / F₃ s))) volume a b := by
      rw [← uIcc_of_le hab] at h1 h2 h3
      exact (continuousOn_const.mul (h1.mul (h2.div h3 fun s hs => hNe s (by rwa [uIcc_of_le hab] at hs)))).intervalIntegrable
    have hQ2 : (∫ y in y₁..y₂, Q (t₂, y)) = c₀ * ∫ y in y₁..y₂, h (t₂, y) * γy (t₂, y) / (γ (t₂, y) - w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hyM => ?_
      rw [uIcc_of_le hy] at hyM
      dsimp only [Q, ζ]; rw [hα1 (hBdryE y hyM)]; push_cast; ring
    have hQ1 : (∫ y in y₁..y₂, Q (t₁, y)) = c₀ * ∫ y in y₁..y₂, h (t₁, y) * γy (t₁, y) / (γ (t₁, y) - w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hyM => ?_
      rw [uIcc_of_le hy] at hyM
      dsimp only [Q, ζ]; rw [hα1 (hBdryW y hyM)]; push_cast; ring
    have hP2 : (∫ t in t₁..t₂, P (t, y₂)) = c₀ * ∫ t in t₁..t₂, h (t, y₂) * γt (t, y₂) / (γ (t, y₂) - w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t htM => ?_
      rw [uIcc_of_le ht] at htM
      dsimp only [P, ζ]; rw [hα1 (hBdryS t htM)]; push_cast; ring
    have hP1 : (∫ t in t₁..t₂, P (t, y₁)) = c₀ * ∫ t in t₁..t₂, h (t, y₁) * γt (t, y₁) / (γ (t, y₁) - w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t htM => ?_
      rw [uIcc_of_le ht] at htM
      dsimp only [P, ζ]; rw [hα1 (hBdryN t htM)]; push_cast; ring
    have hIQ2 : IntervalIntegrable (fun y => Q (t₂, y)) volume y₁ y₂ := by
      have hC : ContinuousOn (fun y => Q (t₂, y)) (Icc y₁ y₂) := by
        refine ((continuousOn_const (c := c₀)).mul ((hConth.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨ht, le_rfl⟩, hyM⟩).mul
          ((hContγy.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨ht, le_rfl⟩, hyM⟩).div
            (hContζ.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨ht, le_rfl⟩, hyM⟩)
            fun y hyM h0 => by have := hBdryE y hyM; change ε ≤ ‖ζ (t₂, y)‖ at this; rw [show ζ (t₂, y) = 0 from h0, norm_zero] at this; linarith))).congr fun y hyM => ?_
        dsimp only [Q, Function.comp_def,Pi.div_def,Pi.mul_def,id_eq]; rw [hα1 (hBdryE y hyM)]; push_cast; ring
      rw [← uIcc_of_le hy] at hC; exact hC.intervalIntegrable
    have hIQ1 : IntervalIntegrable (fun y => Q (t₁, y)) volume y₁ y₂ := by
      have hC : ContinuousOn (fun y => Q (t₁, y)) (Icc y₁ y₂) := by
        refine ((continuousOn_const (c := c₀)).mul ((hConth.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨le_rfl, ht⟩, hyM⟩).mul
          ((hContγy.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨le_rfl, ht⟩, hyM⟩).div
            (hContζ.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨le_rfl, ht⟩, hyM⟩)
            fun y hyM h0 => by have := hBdryW y hyM; change ε ≤ ‖ζ (t₁, y)‖ at this; rw [show ζ (t₁, y) = 0 from h0, norm_zero] at this; linarith))).congr fun y hyM => ?_
        dsimp only [Q, Function.comp_def,Pi.div_def,Pi.mul_def,id_eq]; rw [hα1 (hBdryW y hyM)]; push_cast; ring
      rw [← uIcc_of_le hy] at hC; exact hC.intervalIntegrable
    have hIP2 : IntervalIntegrable (fun t => P (t, y₂)) volume t₁ t₂ := by
      have hC : ContinuousOn (fun t => P (t, y₂)) (Icc t₁ t₂) := by
        refine ((continuousOn_const (c := c₀)).mul ((hConth.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨hy, le_rfl⟩⟩).mul
          ((hContγt.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨hy, le_rfl⟩⟩).div
            (hContζ.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨hy, le_rfl⟩⟩)
            fun t htM h0 => by have := hBdryS t htM; change ε ≤ ‖ζ (t, y₂)‖ at this; rw [show ζ (t, y₂) = 0 from h0, norm_zero] at this; linarith))).congr fun t htM => ?_
        dsimp only [P, Function.comp_def,Pi.div_def,Pi.mul_def,id_eq]; rw [hα1 (hBdryS t htM)]; push_cast; ring
      rw [← uIcc_of_le ht] at hC; exact hC.intervalIntegrable
    have hIP1 : IntervalIntegrable (fun t => P (t, y₁)) volume t₁ t₂ := by
      have hC : ContinuousOn (fun t => P (t, y₁)) (Icc t₁ t₂) := by
        refine ((continuousOn_const (c := c₀)).mul ((hConth.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hy⟩⟩).mul
          ((hContγt.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hy⟩⟩).div
            (hContζ.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hy⟩⟩)
            fun t htM h0 => by have := hBdryN t htM; change ε ≤ ‖ζ (t, y₁)‖ at this; rw [show ζ (t, y₁) = 0 from h0, norm_zero] at this; linarith))).congr fun t htM => ?_
        dsimp only [P, Function.comp_def,Pi.div_def,Pi.mul_def,id_eq]; rw [hα1 (hBdryN t htM)]; push_cast; ring
      rw [← uIcc_of_le ht] at hC; exact hC.intervalIntegrable
    rw [intervalIntegral.integral_sub hIQ2 hIQ1, intervalIntegral.integral_sub hIP2 hIP1,
      hQ2, hQ1, hP2, hP1]
    unfold rectLoopIntegral; dsimp only [c₀]; ring
  have hLHS : (∫ t in t₁..t₂, ∫ y in y₁..y₂, (Qt (t, y) - Py (t, y))) =
      ∫ t in t₁..t₂, ∫ y in y₁..y₂,
        h (t, y) * (((radialBump ε (γ (t, y) - w)) *
          ((γt (t, y)).re * (γy (t, y)).im - (γt (t, y)).im * (γy (t, y)).re) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t htM => ?_
    rw [uIcc_of_le ht] at htM
    refine intervalIntegral.integral_congr fun y hyM => ?_
    rw [uIcc_of_le hy] at hyM
    exact hDiffEq (t, y) ⟨htM, hyM⟩
  rw [hLHS, hRHS] at hGreen
  exact (neg_eq_iff_eq_neg.mp hGreen.symm)

/-- The explicit clockwise axis-aligned rectangle `(t, y) ↦ t - i y` on `[a, b] × [0, H]`
enclosing `w` (`a < w.re < b`, `-H < w.im < 0`) has clockwise winding number `1`! -/
theorem winding_axisRect_cw_eq_one {a b H : ℝ} {w : ℂ}
    (ha : a < w.re) (hb : w.re < b) (hH1 : -H < w.im) (hH2 : w.im < 0) :
    rectLoopIntegral (fun p => (p.1 : ℂ) - I * (p.2 : ℂ)) (fun _ => 1) (fun _ => -I) (fun _ => 1)
      a b 0 H w = 1 := by
  let ε : ℝ := min (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)) / 2
  have hε : 0 < ε := by
    have h1 : 0 < w.re - a := sub_pos.mpr ha
    have h2 : 0 < b - w.re := sub_pos.mpr hb
    have h3 : 0 < -w.im := neg_pos.mpr hH2
    have h4 : 0 < w.im + H := by linarith
    dsimp only [ε]; positivity
  have hBdry (p : ℝ × ℝ) (hDist : ε ≤ |(p.1 : ℝ) - w.re| ∨ ε ≤ |(-p.2 : ℝ) - w.im|) :
      ε ≤ ‖(p.1 : ℂ) - I * (p.2 : ℂ) - w‖ := by
    rcases hDist with h | h
    · exact h.trans (by
        have hRe : ((p.1 : ℂ) - I * (p.2 : ℂ) - w).re = p.1 - w.re := by simp
        rw [← hRe]; exact Complex.abs_re_le_norm _)
    · exact h.trans (by
        have hIm : ((p.1 : ℂ) - I * (p.2 : ℂ) - w).im = -p.2 - w.im := by simp
        rw [← hIm]; exact Complex.abs_im_le_norm _)
  have hGreen := green_characteristic_identity (t₁ := a) (t₂ := b) (y₁ := 0) (y₂ := H) (ε := ε)
    (by linarith) (by linarith) hε
    (γ := fun p => (p.1 : ℂ) - I * (p.2 : ℂ)) (γt := fun _ => 1) (γy := fun _ => -I) (γty := fun _ => 0)
    (h := fun _ => 1) (ht' := fun _ => 0) (hy' := fun _ => 0)
    (fun t _ y _ => by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (I * (y : ℂ)))
    (fun t _ y _ => by
      have h1 : HasDerivAt (fun s : ℝ => I * (s : ℂ)) I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul I
      simpa only [Pi.sub_def,zero_sub] using (hasDerivAt_const y (t : ℂ)).sub h1)
    (fun _ _ _ _ => hasDerivAt_const _ _) (fun _ _ _ _ => hasDerivAt_const _ _)
    (fun _ _ _ _ => hasDerivAt_const _ _) (fun _ _ _ _ => hasDerivAt_const _ _)
    ((Complex.continuous_ofReal.comp continuous_fst).sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ => by ring)
    (fun t _ => hBdry (t, 0) (Or.inr (by simp only [neg_zero, zero_sub, abs_neg, abs_of_neg hH2]; dsimp only [ε]; linarith [min_le_right (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)), min_le_left (-w.im) (w.im + H)])))
    (fun t _ => hBdry (t, H) (Or.inr (by rw [abs_of_nonpos (by linarith)]; dsimp only [ε]; linarith [min_le_right (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)), min_le_right (-w.im) (w.im + H)])))
    (fun y _ => hBdry (a, y) (Or.inl (by rw [abs_of_nonpos (by linarith)]; dsimp only [ε]; linarith [min_le_left (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)), min_le_left (w.re - a) (b - w.re)])))
    (fun y _ => hBdry (b, y) (Or.inl (by rw [abs_of_nonneg (by linarith)]; dsimp only [ε]; linarith [min_le_left (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)), min_le_right (w.re - a) (b - w.re)])))
  rw [hGreen]
  -- Simplify determinant `1 * (-1) - 0 * 0 = -1` and evaluate integral = `1`!
  simp only [one_mul, Complex.one_re, Complex.one_im, Complex.neg_im, Complex.I_im, Complex.neg_re, Complex.I_re,
    mul_neg, mul_one, zero_mul, neg_zero, sub_zero, Complex.ofReal_neg, intervalIntegral.integral_neg, neg_neg]
  have hReal : (∫ t in a..b, ∫ y in (0 : ℝ)..H, Complex.ofReal (radialBump ε ((t : ℂ) - I * (y : ℂ) - w))) =
      Complex.ofReal (∫ t in a..b, ∫ y in (0 : ℝ)..H, radialBump ε ((t : ℂ) - I * (y : ℂ) - w)) := by
    have hIn (t : ℝ) : (∫ y in (0 : ℝ)..H, Complex.ofReal (radialBump ε ((t : ℂ) - I * (y : ℂ) - w))) =
        Complex.ofReal (∫ y in (0 : ℝ)..H, radialBump ε ((t : ℂ) - I * (y : ℂ) - w)) :=
      intervalIntegral.integral_ofReal
    simp_rw [hIn]
    exact intervalIntegral.integral_ofReal
  rw [hReal]
  suffices h1 : (∫ t in a..b, ∫ y in (0 : ℝ)..H, radialBump ε ((t : ℂ) - I * (y : ℂ) - w)) = 1 by
    rw [h1, Complex.ofReal_one]
  -- Change of variables `(t, y) ↦ (t - w.re, -y - w.im)` maps `(a, b) × (0, H)` onto a box containing `B_ε(0)`!
  have hSubY (t : ℝ) : (∫ y in (0 : ℝ)..H, radialBump ε ((t : ℂ) - I * (y : ℂ) - w)) =
      ∫ v in (-H - w.im)..(-w.im), radialBump ε (((t - w.re : ℝ) : ℂ) + I * (v : ℂ)) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun v => radialBump ε (((t - w.re : ℝ) : ℂ) + I * (v : ℂ))) (-w.im) (a := 0) (b := H)
    rw [sub_zero, show -w.im - H = -H - w.im by ring] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; apply Complex.ext <;> simp <;> ring
  simp_rw [hSubY]
  have hFullY (t : ℝ) : (∫ v in (-H - w.im)..(-w.im), radialBump ε (((t - w.re : ℝ) : ℂ) + I * (v : ℂ))) =
      ∫ v : ℝ, radialBump ε (((t - w.re : ℝ) : ℂ) + I * (v : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
    refine radialBump_eq_zero_of_ge hε ?_
    have hAbsV : ε ≤ |v| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hv
      rcases hv with h | h
      · rw [abs_of_nonpos (by linarith)]; dsimp only [ε]; linarith [min_le_right (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)), min_le_right (-w.im) (w.im + H)]
      · rw [abs_of_pos (by linarith)]; dsimp only [ε]; linarith [min_le_right (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)), min_le_left (-w.im) (w.im + H)]
    have hIm : (((t - w.re : ℝ) : ℂ) + I * (v : ℂ)).im = v := by simp
    calc ε ≤ |v| := hAbsV
      _ = |(((t - w.re : ℝ) : ℂ) + I * (v : ℂ)).im| := by rw [hIm]
      _ ≤ ‖((t - w.re : ℝ) : ℂ) + I * (v : ℂ)‖ := Complex.abs_im_le_norm _
  simp_rw [hFullY]
  have hSubX : (∫ t in a..b, ∫ v : ℝ, radialBump ε (((t - w.re : ℝ) : ℂ) + I * (v : ℂ))) =
      ∫ u in (a - w.re)..(b - w.re), ∫ v : ℝ, radialBump ε ((u : ℂ) + I * (v : ℂ)) :=
    intervalIntegral.integral_comp_sub_right (fun u => ∫ v : ℝ, radialBump ε ((u : ℂ) + I * (v : ℂ))) w.re
  rw [hSubX, intervalIntegral.integral_of_le (by linarith)]
  have hFullX : (∫ u in Ioc (a - w.re) (b - w.re), ∫ v : ℝ, radialBump ε ((u : ℂ) + I * (v : ℂ))) =
      ∫ u : ℝ, ∫ v : ℝ, radialBump ε ((u : ℂ) + I * (v : ℂ)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    refine integral_eq_zero_of_ae (ae_of_all _ fun v => radialBump_eq_zero_of_ge hε ?_)
    have hAbsU : ε ≤ |u| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_nonpos (by linarith)]; dsimp only [ε]; linarith [min_le_left (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)), min_le_left (w.re - a) (b - w.re)]
      · rw [abs_of_pos (by linarith)]; dsimp only [ε]; linarith [min_le_left (min (w.re - a) (b - w.re)) (min (-w.im) (w.im + H)), min_le_right (w.re - a) (b - w.re)]
    have hRe : ((u : ℂ) + I * (v : ℂ)).re = u := by simp
    calc ε ≤ |u| := hAbsU
      _ = |((u : ℂ) + I * (v : ℂ)).re| := by rw [hRe]
      _ ≤ ‖(u : ℂ) + I * (v : ℂ)‖ := Complex.abs_re_le_norm _
  rw [hFullX]
  -- Convert `∫ u, ∫ v, radialBump ε (u + i v)` to `∫ ζ : ℂ, radialBump ε ζ = 1`!
  have hComp : HasCompactSupport (fun p : ℝ × ℝ => radialBump ε (Complex.equivRealProdCLM.symm p)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε) |>.prod (isCompact_Icc (a := -ε) (b := ε)))
      fun p hp => by
        by_contra hNot; apply hp
        refine radialBump_eq_zero_of_ge hε ?_
        rw [mem_prod, mem_Icc, mem_Icc] at hNot
        have hEq : Complex.equivRealProdCLM.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
          apply Complex.ext <;> simp
        have hRe : (Complex.equivRealProdCLM.symm p).re = p.1 := by simp [hEq]
        have hIm : (Complex.equivRealProdCLM.symm p).im = p.2 := by simp [hEq]
        have h1 : ε ≤ |p.1| ∨ ε ≤ |p.2| := by
          by_contra hBoth; push_neg at hBoth; apply hNot
          exact ⟨abs_le.mp hBoth.1.le, abs_le.mp hBoth.2.le⟩
        rcases h1 with h | h
        · rw [← hRe] at h; exact h.trans (Complex.abs_re_le_norm _)
        · rw [← hIm] at h; exact h.trans (Complex.abs_im_le_norm _)
  have hIntProd : Integrable (fun p : ℝ × ℝ => radialBump ε (Complex.equivRealProdCLM.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((continuous_radialBump ε).comp Complex.equivRealProdCLM.symm.continuous).integrable_of_hasCompactSupport hComp
  have hEqPair : (∫ u : ℝ, ∫ v : ℝ, radialBump ε ((u : ℂ) + I * (v : ℂ))) =
      ∫ p : ℝ × ℝ, radialBump ε (Complex.equivRealProdCLM.symm p) := by
    rw [Measure.volume_eq_prod, integral_prod _ hIntProd]
    congr 1; funext u; congr 1; funext v; congr 1; apply Complex.ext <;> simp
  rw [hEqPair]
  have hPres := Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding (radialBump ε)
  exact hPres.trans (integral_radialBump hε)

/-- Affine reparametrization of `winding_axisRect_cw_eq_one` to `[t₁, t₂] × [y₁, y₂]`. -/
theorem winding_affineRect_cw_eq_one {t₁ t₂ y₁ y₂ a b H : ℝ} {w : ℂ}
    (ht : t₁ < t₂) (hy : y₁ < y₂)
    (ha : a < w.re) (hb : w.re < b) (hH1 : -H < w.im) (hH2 : w.im < 0) :
    let γ_r (p : ℝ × ℝ) : ℂ :=
      ((a + (b - a) * ((p.1 - t₁) / (t₂ - t₁)) : ℝ) : ℂ) -
      I * ((H * ((p.2 - y₁) / (y₂ - y₁)) : ℝ) : ℂ)
    let γt_r : ℝ × ℝ → ℂ := fun _ => (((b - a) / (t₂ - t₁) : ℝ) : ℂ)
    let γy_r : ℝ × ℝ → ℂ := fun _ => -I * ((H / (y₂ - y₁) : ℝ) : ℂ)
    rectLoopIntegral γ_r γt_r γy_r (fun _ => 1) t₁ t₂ y₁ y₂ w = 1 := by
  intro γ_r γt_r γy_r
  have hdt : t₂ - t₁ ≠ 0 := (sub_pos.mpr ht).ne'
  have hdy : y₂ - y₁ ≠ 0 := (sub_pos.mpr hy).ne'
  have hba : b - a ≠ 0 := (by linarith : 0 < b - a).ne'
  have hH0 : H ≠ 0 := (by linarith : 0 < H).ne'
  -- Change of variables on each of the 4 edges reduces directly to `winding_axisRect_cw_eq_one`!
  have hEdgeT (y : ℝ) (y_im : ℝ) (hyEq : H * ((y - y₁) / (y₂ - y₁)) = y_im) :
      (∫ t in t₁..t₂, γt_r (t, y) / (γ_r (t, y) - w)) =
        ∫ u in a..b, (1 : ℂ) / ((u : ℂ) - I * (y_im : ℂ) - w) := by
    let α : ℝ := (b - a) / (t₂ - t₁)
    let β : ℝ := a - α * t₁
    have hαNe : α ≠ 0 := div_ne_zero hba hdt
    have hSub := intervalIntegral.integral_comp_mul_add
      (f := fun u : ℝ => (1 : ℂ) / ((u : ℂ) - I * (y_im : ℂ) - w)) (a := t₁) (b := t₂) (c := α)
      hαNe β
    have hLo : α * t₁ + β = a := by dsimp only [β]; ring
    have hHi : α * t₂ + β = b := by dsimp only [α, β]; field_simp [hdt]; ring
    rw [hLo, hHi, Complex.real_smul] at hSub
    have hSub' : (∫ u in a..b, (1 : ℂ) / ((u : ℂ) - I * (y_im : ℂ) - w)) =
        (α : ℂ) * ∫ t in t₁..t₂, (1 : ℂ) / (((α * t + β : ℝ) : ℂ) - I * (y_im : ℂ) - w) := by
      rw [hSub, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hαNe, Complex.ofReal_one, one_mul]
    rw [hSub', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hRe : a + (b - a) * ((t - t₁) / (t₂ - t₁)) = α * t + β := by dsimp only [α, β]; field_simp [hdt]; ring
    dsimp only [γ_r, γt_r]
    rw [hRe, hyEq]; dsimp only [α]; push_cast; ring
  have hEdgeY (t : ℝ) (x_re : ℝ) (hxEq : a + (b - a) * ((t - t₁) / (t₂ - t₁)) = x_re) :
      (∫ y in y₁..y₂, γy_r (t, y) / (γ_r (t, y) - w)) =
        ∫ v in (0 : ℝ)..H, (-I) / ((x_re : ℂ) - I * (v : ℂ) - w) := by
    let α : ℝ := H / (y₂ - y₁)
    let β : ℝ := -α * y₁
    have hαNe : α ≠ 0 := div_ne_zero hH0 hdy
    have hSub := intervalIntegral.integral_comp_mul_add
      (f := fun v : ℝ => (-I) / ((x_re : ℂ) - I * (v : ℂ) - w)) (a := y₁) (b := y₂) (c := α)
      hαNe β
    have hLo : α * y₁ + β = 0 := by dsimp only [β]; ring
    have hHi : α * y₂ + β = H := by dsimp only [α, β]; field_simp [hdy]; ring
    rw [hLo, hHi, Complex.real_smul] at hSub
    have hSub' : (∫ v in (0 : ℝ)..H, (-I) / ((x_re : ℂ) - I * (v : ℂ) - w)) =
        (α : ℂ) * ∫ y in y₁..y₂, (-I) / ((x_re : ℂ) - I * ((α * y + β : ℝ) : ℂ) - w) := by
      rw [hSub, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hαNe, Complex.ofReal_one, one_mul]
    rw [hSub', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hIm : H * ((y - y₁) / (y₂ - y₁)) = α * y + β := by dsimp only [α, β]; field_simp [hdy]; ring
    dsimp only [γ_r, γy_r]
    rw [hxEq, hIm]; dsimp only [α]; push_cast; ring
  have h1 := hEdgeT y₁ 0 (by simp)
  have h2 := hEdgeT y₂ H (by rw [div_self hdy, mul_one])
  have h3 := hEdgeY t₁ a (by simp)
  have h4 := hEdgeY t₂ b (by rw [div_self hdt, mul_one]; ring)
  unfold rectLoopIntegral
  simp only [one_mul]
  rw [h1, h2, h3, h4]
  simpa only [rectLoopIntegral, one_mul] using winding_axisRect_cw_eq_one ha hb hH1 hH2

set_option maxHeartbeats 1200000 in
/-- **Linear-Homotopy Winding Number Theorem**:
If `γ : ℝ × ℝ → ℂ` is `C¹` on the boundary of `[t₁, t₂] × [y₁, y₂]` and separates `w` on the
four edges (`Im γ(t, y₁) > w.im`, `Im γ(t, y₂) < w.im`, `Re γ(t₁, y) < w.re`, `Re γ(t₂, y) > w.re`),
then its clockwise winding number around `w` equals `1`! -/
theorem winding_homotopy_eq_one {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂)
    {γ γt γy : ℝ × ℝ → ℂ} {w : ℂ}
    (hDt1 : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s => γ (s, y₁)) (γt (t, y₁)) t)
    (hDt2 : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s => γ (s, y₂)) (γt (t, y₂)) t)
    (hDy1 : ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => γ (t₁, s)) (γy (t₁, y)) y)
    (hDy2 : ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun s => γ (t₂, s)) (γy (t₂, y)) y)
    (hCt1 : ContinuousOn (fun t => γt (t, y₁)) (Icc t₁ t₂))
    (hCt2 : ContinuousOn (fun t => γt (t, y₂)) (Icc t₁ t₂))
    (hCy1 : ContinuousOn (fun y => γy (t₁, y)) (Icc y₁ y₂))
    (hCy2 : ContinuousOn (fun y => γy (t₂, y)) (Icc y₁ y₂))
    (hNorth : ∀ t ∈ Icc t₁ t₂, w.im < (γ (t, y₁)).im)
    (hSouth : ∀ t ∈ Icc t₁ t₂, (γ (t, y₂)).im < w.im)
    (hWest : ∀ y ∈ Icc y₁ y₂, (γ (t₁, y)).re < w.re)
    (hEast : ∀ y ∈ Icc y₁ y₂, w.re < (γ (t₂, y)).re)
    (hImW : w.im < 0) :
    rectLoopIntegral γ γt γy (fun _ => 1) t₁ t₂ y₁ y₂ w = 1 := by
  let a : ℝ := w.re - 1
  let b : ℝ := w.re + 1
  let H : ℝ := -w.im + 1
  let γ_r (p : ℝ × ℝ) : ℂ :=
    ((a + (b - a) * ((p.1 - t₁) / (t₂ - t₁)) : ℝ) : ℂ) -
    I * ((H * ((p.2 - y₁) / (y₂ - y₁)) : ℝ) : ℂ)
  let γt_r : ℝ × ℝ → ℂ := fun _ => (((b - a) / (t₂ - t₁) : ℝ) : ℂ)
  let γy_r : ℝ × ℝ → ℂ := fun _ => -I * ((H / (y₂ - y₁) : ℝ) : ℂ)
  let Γ (s : ℝ) (p : ℝ × ℝ) : ℂ := ((1 - s : ℝ) : ℂ) * γ p + (s : ℂ) * γ_r p
  let Γt (s : ℝ) (p : ℝ × ℝ) : ℂ := ((1 - s : ℝ) : ℂ) * γt p + (s : ℂ) * γt_r p
  let Γy (s : ℝ) (p : ℝ × ℝ) : ℂ := ((1 - s : ℝ) : ℂ) * γy p + (s : ℂ) * γy_r p
  have hdt : t₂ - t₁ ≠ 0 := (sub_pos.mpr ht).ne'
  have hdy : y₂ - y₁ ≠ 0 := (sub_pos.mpr hy).ne'
  -- Along the linear homotopy `s ∈ [0, 1]`, none of the 4 edges ever crosses `w`!
  have hNeN (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (htM : t ∈ Icc t₁ t₂) : Γ s (t, y₁) ≠ w := by
    intro hEq
    have hIm := congrArg Complex.im hEq
    have hSimp : (Γ s (t, y₁)).im = (1 - s) * (γ (t, y₁)).im := by
      dsimp only [Γ, γ_r]
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, sub_self, zero_div, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
    rw [hSimp] at hIm
    have h1 := hNorth t htM
    rcases eq_or_lt_of_le hs.2 with rfl | hsLt <;> nlinarith [hs.1, hs.2, hImW, h1]
  have hNeS (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (htM : t ∈ Icc t₁ t₂) : Γ s (t, y₂) ≠ w := by
    intro hEq
    have hIm := congrArg Complex.im hEq
    have hSimp : (Γ s (t, y₂)).im = (1 - s) * (γ (t, y₂)).im - s * H := by
      dsimp only [Γ, γ_r]; rw [div_self hdy, mul_one]
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]; ring
    rw [hSimp] at hIm
    have h1 := hSouth t htM
    dsimp only [H] at hIm
    rcases eq_or_lt_of_le hs.2 with rfl | hsLt <;> nlinarith [hs.1, hs.2, h1]
  have hNeW (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) (hyM : y ∈ Icc y₁ y₂) : Γ s (t₁, y) ≠ w := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    have hSimp : (Γ s (t₁, y)).re = (1 - s) * (γ (t₁, y)).re + s * a := by
      dsimp only [Γ, γ_r]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, sub_self, zero_div, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    rw [hSimp] at hRe
    have h1 := hWest y hyM
    dsimp only [a] at hRe
    rcases eq_or_lt_of_le hs.2 with rfl | hsLt <;> nlinarith [hs.1, hs.2, h1]
  have hNeE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) (hyM : y ∈ Icc y₁ y₂) : Γ s (t₂, y) ≠ w := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    have hSimp : (Γ s (t₂, y)).re = (1 - s) * (γ (t₂, y)).re + s * b := by
      dsimp only [Γ, γ_r]; rw [div_self hdt, mul_one]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]; ring
    rw [hSimp] at hRe
    have h1 := hEast y hyM
    dsimp only [b] at hRe
    rcases eq_or_lt_of_le hs.2 with rfl | hsLt <;> nlinarith [hs.1, hs.2, h1]
  -- Each `s ∈ [0, 1]` yields an integer winding number
  let g (s : ℝ) : ℂ := rectLoopIntegral (Γ s) (Γt s) (Γy s) (fun _ => 1) t₁ t₂ y₁ y₂ w
  have hΓrDt (t y : ℝ) : HasDerivAt (fun u => γ_r (u, y)) (γt_r (t, y)) t := by
    have h1 : HasDerivAt (fun u : ℝ => a + (b - a) * ((u - t₁) / (t₂ - t₁))) ((b - a) / (t₂ - t₁)) t := by
      have h := (((hasDerivAt_id t).sub_const t₁).div_const (t₂ - t₁)).const_mul (b - a)
      convert h.const_add a using 1
      · rfl
      · ring
    have h2 : HasDerivAt (fun u : ℝ => ((a + (b - a) * ((u - t₁) / (t₂ - t₁)) : ℝ) : ℂ)) (((b - a) / (t₂ - t₁) : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    exact h2.sub_const (I * ((H * ((y - y₁) / (y₂ - y₁)) : ℝ) : ℂ))
  have hΓrDy (t y : ℝ) : HasDerivAt (fun u => γ_r (t, u)) (γy_r (t, y)) y := by
    have h1 : HasDerivAt (fun u : ℝ => H * ((u - y₁) / (y₂ - y₁))) (H / (y₂ - y₁)) y := by
      have h := (((hasDerivAt_id y).sub_const y₁).div_const (y₂ - y₁)).const_mul H
      convert h using 1
      · rfl
      · ring
    have h2 : HasDerivAt (fun u : ℝ => I * ((H * ((u - y₁) / (y₂ - y₁)) : ℝ) : ℂ)) (I * ((H / (y₂ - y₁) : ℝ) : ℂ)) y :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h1).const_mul I
    have h3 : HasDerivAt (fun u : ℝ => ((a + (b - a) * ((t - t₁) / (t₂ - t₁)) : ℝ) : ℂ) -
        I * ((H * ((u - y₁) / (y₂ - y₁)) : ℝ) : ℂ)) (0 - I * ((H / (y₂ - y₁) : ℝ) : ℂ)) y :=
      (hasDerivAt_const y (((a + (b - a) * ((t - t₁) / (t₂ - t₁)) : ℝ) : ℂ))).sub h2
    exact h3.congr_deriv (by dsimp only [γy_r]; ring)
  have hInt : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, g s = (k : ℂ) := fun s hs =>
    winding_rectLoop_eq_int ht.le hy.le
      (fun t htM => ((hDt1 t htM).const_mul _).add ((hΓrDt t y₁).const_mul _))
      (fun t htM => ((hDt2 t htM).const_mul _).add ((hΓrDt t y₂).const_mul _))
      (fun y hyM => ((hDy1 y hyM).const_mul _).add ((hΓrDy t₁ y).const_mul _))
      (fun y hyM => ((hDy2 y hyM).const_mul _).add ((hΓrDy t₂ y).const_mul _))
      ((continuousOn_const.mul hCt1).add (continuousOn_const : ContinuousOn (fun _ => (s : ℂ) * (((b - a) / (t₂ - t₁) : ℝ) : ℂ)) _))
      ((continuousOn_const.mul hCt2).add (continuousOn_const : ContinuousOn (fun _ => (s : ℂ) * (((b - a) / (t₂ - t₁) : ℝ) : ℂ)) _))
      ((continuousOn_const.mul hCy1).add (continuousOn_const : ContinuousOn (fun _ => (s : ℂ) * (-I * ((H / (y₂ - y₁) : ℝ) : ℂ))) _))
      ((continuousOn_const.mul hCy2).add (continuousOn_const : ContinuousOn (fun _ => (s : ℂ) * (-I * ((H / (y₂ - y₁) : ℝ) : ℂ))) _))
      (hNeN s hs) (hNeS s hs) (hNeW s hs) (hNeE s hs)
  -- Continuity of `g` on `[0, 1]` by parametric interval integral continuity on each edge
  have hContEdge {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) {A B A' B' : ℝ → ℂ}
      (hAC : ContinuousOn A (Icc u₁ u₂)) (hBC : ContinuousOn B (Icc u₁ u₂))
      (hA'C : ContinuousOn A' (Icc u₁ u₂)) (hB'C : ContinuousOn B' (Icc u₁ u₂))
      (hNe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc u₁ u₂, ((1 - s : ℝ) : ℂ) * A u + (s : ℂ) * B u ≠ w) :
      ContinuousOn (fun s : ℝ => ∫ u in u₁..u₂,
        (((1 - s : ℝ) : ℂ) * A' u + (s : ℂ) * B' u) / (((1 - s : ℝ) : ℂ) * A u + (s : ℂ) * B u - w)) (Icc 0 1) := by
    let F (p : ℝ × ℝ) : ℂ :=
      (((1 - p.1 : ℝ) : ℂ) * A' p.2 + (p.1 : ℂ) * B' p.2) /
      (((1 - p.1 : ℝ) : ℂ) * A p.2 + (p.1 : ℂ) * B p.2 - w)
    let S := Icc (0:ℝ) 1 ×ˢ Icc u₁ u₂
    have hMap : MapsTo (Prod.snd : ℝ × ℝ → ℝ) S (Icc u₁ u₂) := fun _ h => h.2
    have hCA := hAC.comp continuousOn_snd hMap
    have hCB := hBC.comp continuousOn_snd hMap
    have hCA' := hA'C.comp continuousOn_snd hMap
    have hCB' := hB'C.comp continuousOn_snd hMap
    have h₁ : ContinuousOn (fun p : ℝ × ℝ => ((1-p.1:ℝ):ℂ)) S :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn
    have h₂ : ContinuousOn (fun p : ℝ × ℝ => (p.1:ℂ)) S :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have hNum := (h₁.mul hCA').add (h₂.mul hCB')
    have hDen := ((h₁.mul hCA).add (h₂.mul hCB)).sub (continuousOn_const (c := w))
    have hNonzero (p : ℝ × ℝ) (hp : p ∈ S) :
        ((1 - p.1 : ℝ) : ℂ) * A p.2 + (p.1 : ℂ) * B p.2 - w ≠ 0 :=
      sub_ne_zero.mpr (hNe p.1 hp.1 p.2 hp.2)
    have hFCont : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc u₁ u₂) := by
      have h := hNum.div hDen hNonzero
      exact h
    -- Uniform continuity on compact box `Icc 0 1 ×ˢ Icc u₁ u₂` gives `ContinuousOn` of the integral!
    intro s₀ hs₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hUC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFCont
    rw [Metric.uniformContinuousOn_iff] at hUC
    have hDenPos : 0 < u₂ - u₁ + 1 := by linarith
    obtain ⟨δ, hδPos, hδ⟩ := hUC (ε / (u₂ - u₁ + 1)) (div_pos hε hDenPos)
    refine ⟨δ, hδPos, fun s hs hDist => ?_⟩
    have hIntS : IntervalIntegrable (fun u => F (s, u)) volume u₁ u₂ := by
      have hC : ContinuousOn (fun u => F (s, u)) (Icc u₁ u₂) :=
        hFCont.comp (continuous_const.prodMk continuous_id).continuousOn fun u huM => ⟨hs, huM⟩
      rw [← uIcc_of_le hu] at hC; exact hC.intervalIntegrable
    have hIntS0 : IntervalIntegrable (fun u => F (s₀, u)) volume u₁ u₂ := by
      have hC : ContinuousOn (fun u => F (s₀, u)) (Icc u₁ u₂) :=
        hFCont.comp (continuous_const.prodMk continuous_id).continuousOn fun u huM => ⟨hs₀, huM⟩
      rw [← uIcc_of_le hu] at hC; exact hC.intervalIntegrable
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hIntS hIntS0]
    have hBound : ‖∫ u in u₁..u₂, (F (s, u) - F (s₀, u))‖ ≤ (ε / (u₂ - u₁ + 1)) * |u₂ - u₁| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u huM => ?_
      rw [uIoc_of_le hu] at huM
      have hPairDist : dist (s, u) (s₀, u) < δ := by
        simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hDist
      exact le_of_lt (by simpa [dist_eq_norm] using hδ (s, u) ⟨hs, Ioc_subset_Icc_self huM⟩ (s₀, u) ⟨hs₀, Ioc_subset_Icc_self huM⟩ hPairDist)
    refine hBound.trans_lt ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    have hFrac : (u₂ - u₁) / (u₂ - u₁ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc (ε / (u₂ - u₁ + 1)) * (u₂ - u₁) = ε * ((u₂ - u₁) / (u₂ - u₁ + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hFrac hε
      _ = ε := mul_one _
  have hContγ1 : ContinuousOn (fun t => γ (t, y₁)) (Icc t₁ t₂) := fun t htM => (hDt1 t htM).continuousAt.continuousWithinAt
  have hContγ2 : ContinuousOn (fun t => γ (t, y₂)) (Icc t₁ t₂) := fun t htM => (hDt2 t htM).continuousAt.continuousWithinAt
  have hContγW : ContinuousOn (fun y => γ (t₁, y)) (Icc y₁ y₂) := fun y hyM => (hDy1 y hyM).continuousAt.continuousWithinAt
  have hContγE : ContinuousOn (fun y => γ (t₂, y)) (Icc y₁ y₂) := fun y hyM => (hDy2 y hyM).continuousAt.continuousWithinAt
  have hContγr : Continuous γ_r := by dsimp only [γ_r]; fun_prop
  have hgCont : ContinuousOn g (Icc 0 1) := by
    dsimp only [g]; unfold rectLoopIntegral
    simp only [one_mul]
    refine continuousOn_const.mul (ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_) ?_)
    · exact hContEdge ht.le hContγ1 (hContγr.comp (continuous_id.prodMk continuous_const)).continuousOn hCt1 continuousOn_const hNeN
    · exact hContEdge hy.le hContγE (hContγr.comp (continuous_const.prodMk continuous_id)).continuousOn hCy2 continuousOn_const hNeE
    · exact hContEdge ht.le hContγ2 (hContγr.comp (continuous_id.prodMk continuous_const)).continuousOn hCt2 continuousOn_const hNeS
    · exact hContEdge hy.le hContγW (hContγr.comp (continuous_const.prodMk continuous_id)).continuousOn hCy1 continuousOn_const hNeW
  have hgEq := intValued_continuous_const hgCont hInt
  have hg0 : g 0 = rectLoopIntegral γ γt γy (fun _ => 1) t₁ t₂ y₁ y₂ w := by
    dsimp only [g, Γ, Γt, Γy]; simp
  have hg1 : g 1 = 1 := by
    have h1 : g 1 = rectLoopIntegral γ_r γt_r γy_r (fun _ => 1) t₁ t₂ y₁ y₂ w := by
      dsimp only [g, Γ, Γt, Γy]; simp
    rw [h1]
    exact winding_affineRect_cw_eq_one ht hy (by dsimp only [a]; linarith) (by dsimp only [b]; linarith)
      (by dsimp only [H]; linarith) hImW
  rw [← hg0, ← hgEq, hg1]

/-- Holomorphicity of a Cauchy-type line integral `w ↦ ∫_a^b f(u) / (α(u) - w) du` on any open
set avoiding `α([a, b])`. -/
lemma hasDerivAt_cauchyEdgeIntegral {a b : ℝ} (hab : a ≤ b) {f α : ℝ → ℂ} {w₀ : ℂ}
    (hf : ContinuousOn f (Icc a b)) (hα : ContinuousOn α (Icc a b))
    (hNe : ∀ u ∈ Icc a b, α u ≠ w₀) :
    HasDerivAt (fun w : ℂ => ∫ u in a..b, f u / (α u - w))
      (∫ u in a..b, f u / (α u - w₀) ^ 2) w₀ := by
  -- Minimum distance `d > 0` from `w₀` to compact `α([a, b])`
  have hNon : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨u_min, hu_min, hMin⟩ := isCompact_Icc.exists_isMinOn hNon (hα.sub continuousOn_const).norm
  let d : ℝ := ‖α u_min - w₀‖
  have hdPos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (hNe u_min hu_min))
  have hdLe : ∀ u ∈ Icc a b, d ≤ ‖α u - w₀‖ := fun u hu => hMin hu
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hBf0 : 0 ≤ max Bf 0 := le_max_right _ _
  -- Check `HasDerivAt` directly via difference quotients!
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let C_rem : ℝ := (max Bf 0) * (b - a) / ((d / 2) * d ^ 2)
  have hCrem0 : 0 ≤ C_rem := div_nonneg (mul_nonneg hBf0 (sub_nonneg.mpr hab)) (by positivity)
  let δ : ℝ := min (d / 2) (c / (C_rem + 1))
  have hδPos : 0 < δ := lt_min (half_pos hdPos) (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds w₀ hδPos] with w hw
  have hDist := Metric.mem_ball.mp hw
  rw [dist_eq_norm] at hDist
  have hNormLt : ‖w - w₀‖ < d / 2 := hDist.trans_le (min_le_left _ _)
  have hNormLeC : ‖w - w₀‖ ≤ c / (C_rem + 1) := hDist.le.trans (min_le_right _ _)
  have hDenW (u : ℝ) (hu : u ∈ Icc a b) : d / 2 ≤ ‖α u - w‖ := by
    have h1 := hdLe u hu
    have hTri : ‖α u - w₀‖ ≤ ‖α u - w‖ + ‖w - w₀‖ := by
      have hEq : α u - w₀ = (α u - w) + (w - w₀) := by ring
      rw [hEq]; exact norm_add_le _ _
    linarith only [h1, hTri, hNormLt]
  have hInt1 : IntervalIntegrable (fun u => f u / (α u - w)) volume a b := by
    have hC : ContinuousOn (fun u => f u / (α u - w)) (Icc a b) :=
      hf.div (hα.sub continuousOn_const) fun u hu h0 => by have := hDenW u hu; rw [h0, norm_zero] at this; linarith
    rw [← uIcc_of_le hab] at hC; exact hC.intervalIntegrable
  have hInt0 : IntervalIntegrable (fun u => f u / (α u - w₀)) volume a b := by
    have hC : ContinuousOn (fun u => f u / (α u - w₀)) (Icc a b) :=
      hf.div (hα.sub continuousOn_const) fun u hu => sub_ne_zero.mpr (hNe u hu)
    rw [← uIcc_of_le hab] at hC; exact hC.intervalIntegrable
  have hIntD : IntervalIntegrable (fun u => f u / (α u - w₀) ^ 2) volume a b := by
    have hC : ContinuousOn (fun u => f u / (α u - w₀) ^ 2) (Icc a b) :=
      hf.div ((hα.sub continuousOn_const).pow 2) fun u hu => pow_ne_zero 2 (sub_ne_zero.mpr (hNe u hu))
    rw [← uIcc_of_le hab] at hC; exact hC.intervalIntegrable
  have hAlg : (∫ u in a..b, f u / (α u - w)) - (∫ u in a..b, f u / (α u - w₀)) -
      (w - w₀) * (∫ u in a..b, f u / (α u - w₀) ^ 2) =
      ∫ u in a..b, f u * (w - w₀) ^ 2 / ((α u - w) * (α u - w₀) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hInt1 hInt0,
      ← intervalIntegral.integral_sub (hInt1.sub hInt0) (hIntD.const_mul _)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hab] at hu
    have hNe1 : α u - w ≠ 0 := by intro h0; have := hDenW u hu; rw [h0, norm_zero] at this; linarith
    have hNe2 : α u - w₀ ≠ 0 := sub_ne_zero.mpr (hNe u hu)
    field_simp [hNe1, hNe2]; ring
  rw [smul_eq_mul, hAlg]
  have hEst : ‖∫ u in a..b, f u * (w - w₀) ^ 2 / ((α u - w) * (α u - w₀) ^ 2)‖ ≤
      ((max Bf 0) * ‖w - w₀‖ ^ 2 / ((d / 2) * d ^ 2)) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le hab] at hu
    have huIcc := Ioc_subset_Icc_self hu
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    have hNum : ‖f u‖ * ‖w - w₀‖ ^ 2 ≤ max Bf 0 * ‖w - w₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((hBf u huIcc).trans (le_max_left _ 0)) (sq_nonneg _)
    have hDen : (d / 2) * d ^ 2 ≤ ‖α u - w‖ * ‖α u - w₀‖ ^ 2 :=
      mul_le_mul (hDenW u huIcc) (pow_le_pow_left₀ hdPos.le (hdLe u huIcc) 2) (sq_nonneg d) (norm_nonneg _)
    exact div_le_div₀ (by positivity) hNum (by positivity) hDen
  refine hEst.trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have h1 : (max Bf 0 * ‖w - w₀‖ ^ 2 / (d / 2 * d ^ 2)) * (b - a) = C_rem * ‖w - w₀‖ * ‖w - w₀‖ := by
    dsimp only [C_rem]; ring
  rw [h1]
  have hCrem0 : 0 ≤ C_rem := by dsimp only [C_rem]; exact div_nonneg (mul_nonneg hBf0 (sub_nonneg.mpr hab)) (by positivity)
  have hSmall : C_rem * ‖w - w₀‖ ≤ c := by
    calc C_rem * ‖w - w₀‖ ≤ C_rem * (c / (C_rem + 1)) := mul_le_mul_of_nonneg_left hNormLeC hCrem0
      _ = c * (C_rem / (C_rem + 1)) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hc.le
      _ = c := mul_one _
  exact mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)

/-- Holomorphicity of `w ↦ rectLoopIntegral γ γt γy h t₁ t₂ y₁ y₂ w` at any point `w₀` away from
the four boundary edges of `[t₁, t₂] × [y₁, y₂]`. -/
theorem rectLoopIntegral_differentiableAt {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ ≤ t₂) (hy : y₁ ≤ y₂)
    {γ γt γy h : ℝ × ℝ → ℂ} {w₀ : ℂ}
    (hContγ : ContinuousOn γ (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hContγt : ContinuousOn γt (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hContγy : ContinuousOn γy (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hConth : ContinuousOn h (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hNeN : ∀ t ∈ Icc t₁ t₂, γ (t, y₁) ≠ w₀) (hNeS : ∀ t ∈ Icc t₁ t₂, γ (t, y₂) ≠ w₀)
    (hNeW : ∀ y ∈ Icc y₁ y₂, γ (t₁, y) ≠ w₀) (hNeE : ∀ y ∈ Icc y₁ y₂, γ (t₂, y) ≠ w₀) :
    DifferentiableAt ℂ (rectLoopIntegral γ γt γy h t₁ t₂ y₁ y₂) w₀ := by
  unfold rectLoopIntegral
  have h1 := hasDerivAt_cauchyEdgeIntegral ht
    ((hConth.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hy⟩⟩).mul
      (hContγt.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hy⟩⟩))
    (hContγ.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hy⟩⟩) hNeN
  have h2 := hasDerivAt_cauchyEdgeIntegral hy
    ((hConth.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨ht, le_rfl⟩, hyM⟩).mul
      (hContγy.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨ht, le_rfl⟩, hyM⟩))
    (hContγ.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨ht, le_rfl⟩, hyM⟩) hNeE
  have h3 := hasDerivAt_cauchyEdgeIntegral ht
    ((hConth.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨hy, le_rfl⟩⟩).mul
      (hContγt.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨hy, le_rfl⟩⟩))
    (hContγ.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨hy, le_rfl⟩⟩) hNeS
  have h4 := hasDerivAt_cauchyEdgeIntegral hy
    ((hConth.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨le_rfl, ht⟩, hyM⟩).mul
      (hContγy.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨le_rfl, ht⟩, hyM⟩))
    (hContγ.comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨le_rfl, ht⟩, hyM⟩) hNeW
  exact ((((h1.add h2).sub h3).sub h4).const_mul _).differentiableAt

/-! ### Part 4: Rank-Coordinate Cauchy–Riemann, Green–Cauchy Holomorphicity & Vertical-Slice Identification -/

/-- Explicit `2 × 2` determinant formula for a continuous linear endomorphism of `ℝ × ℝ`. -/
private lemma det_prod_clm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun v => (v 0, v 1)
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun c p => by ext i; fin_cases i <;> rfl
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  have hb0 : b 0 = (1, 0) := by
    have h := b.equivFun_apply 0
    apply e.injective
    ext i; fin_cases i <;> simp [b, e]
  have hb1 : b 1 = (0, 1) := by
    apply e.injective
    ext i; fin_cases i <;> simp [b, e]
  rw [← LinearMap.det_toMatrix b (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, b, Module.Basis.ofEquivFun_repr_apply, e]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
    ↓reduceIte, one_ne_zero]
  ring

/-- Explicit `2 × 2` inverse constructing a `ContinuousLinearEquiv` from a `CLM` on `ℝ × ℝ`
with nonvanishing determinant. -/
private def clmProdEquiv (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hDet : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let a : ℝ := (L (1, 0)).1
  let c : ℝ := (L (1, 0)).2
  let b : ℝ := (L (0, 1)).1
  let d : ℝ := (L (0, 1)).2
  let Δ : ℝ := a * d - c * b
  have hΔ : Δ ≠ 0 := hDet
  have hLApply (p : ℝ × ℝ) : L p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]
    ext <;> simp [a, b, c, d] <;> ring
  refine
    { toLinearEquiv :=
        { toFun := L
          invFun := fun q => ((d * q.1 - b * q.2) / Δ, (-c * q.1 + a * q.2) / Δ)
          map_add' := L.map_add
          map_smul' := L.map_smul
          left_inv := fun p => by
            rw [hLApply p]
            ext <;> dsimp only <;> field_simp [hΔ] <;> dsimp only [Δ] <;> ring
          right_inv := fun q => by
            rw [hLApply]
            ext <;> dsimp only <;> field_simp [hΔ] <;> dsimp only [Δ] <;> ring }
      continuous_toFun := L.continuous
      continuous_invFun := by
        change Continuous fun q : ℝ × ℝ => ((d * q.1 - b * q.2) / Δ, (-c * q.1 + a * q.2) / Δ)
        fun_prop }

private lemma clmProdEquiv_coe (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hDet : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 ≠ 0) :
    (clmProdEquiv L hDet : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
  ext p <;> rfl

/-- Partial derivatives and Schwarz/Clairaut mixed-partial symmetry for any `C²` map on an open
subset of `ℝ × ℝ`. -/
private lemma contDiffOn_two_partial_derivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    (∀ p ∈ U, HasDerivAt (fun s => f (s, p.2)) (fderiv ℝ f p (1, 0)) p.1) ∧
    (∀ p ∈ U, HasDerivAt (fun s => f (p.1, s)) (fderiv ℝ f p (0, 1)) p.2) ∧
    (∀ p ∈ U, HasDerivAt (fun s => fderiv ℝ f (p.1, s) (1, 0))
      (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)) p.2) ∧
    (∀ p ∈ U, HasDerivAt (fun s => fderiv ℝ f (s, p.2) (0, 1))
      (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)) p.1) ∧
    ContinuousOn (fun p => fderiv ℝ f p (1, 0)) U ∧
    ContinuousOn (fun p => fderiv ℝ f p (0, 1)) U ∧
    ContinuousOn (fun p => fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)) U := by
  have hCDAt : ∀ p ∈ U, ContDiffAt ℝ 2 f p := fun p hp => hf.contDiffAt (hU.mem_nhds hp)
  have hDf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hFtCD : ContDiffOn ℝ 1 (fun q => fderiv ℝ f q (1, 0)) U :=
    hDf1.clm_apply contDiffOn_const
  have hFyCD : ContDiffOn ℝ 1 (fun q => fderiv ℝ f q (0, 1)) U :=
    hDf1.clm_apply contDiffOn_const
  have hSymm (p : ℝ × ℝ) (hp : p ∈ U) :
      fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
      fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1) := by
    have hD2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hDf1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
    have hE1 : fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p =
        (ContinuousLinearMap.apply ℝ E (0, 1)).comp (fderiv ℝ (fderiv ℝ f) p) := by
      have h := (ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp p hD2.hasFDerivAt
      exact h.fderiv
    have hE2 : fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p =
        (ContinuousLinearMap.apply ℝ E (1, 0)).comp (fderiv ℝ (fderiv ℝ f) p) := by
      have h := (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp p hD2.hasFDerivAt
      exact h.fderiv
    rw [hE1, hE2]
    change fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)
    exact second_derivative_symmetric_of_eventually_of_real
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => ((hCDAt q hq).differentiableAt (by norm_num)).hasFDerivAt)
      hD2.hasFDerivAt (1, 0) (0, 1)
  refine ⟨?_, ?_, ?_, ?_, hFtCD.continuousOn, hFyCD.continuousOn, ?_⟩
  · intro p hp
    exact ((hCDAt p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  · intro p hp
    exact ((hCDAt p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  · intro p hp
    exact ((hFtCD.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  · intro p hp
    rw [← hSymm p hp]
    exact ((hFyCD.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  · exact (hFtCD.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const

/-- Exact rank-coordinate Cauchy–Riemann relations `∂_t f_ch = i π ρ² ∂_y f_ch`,
`∂_t z_ch = i π ρ² ∂_y z_ch`, `df_ch ∧ dz_ch = 0`, and `det(Dz_ch) = -π ρ² ‖∂_y z_ch‖²` for any `C³` solution
`G` of the elliptic inverse-height PDE `G_tt + π² G_y⁻⁴ G_yy = 0` with `G_y < 0`. -/
private lemma rank_cauchy_riemann_identities {t₀ : ℝ} {U : Set (ℝ × ℝ)} {G u ρ : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hG3 : ContDiffOn ℝ 3 G U)
    (hGyNeg : ∀ p ∈ U, fderiv ℝ G p (0, 1) < 0)
    (hPDE : ∀ p ∈ U,
      fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p (1, 0) +
      Real.pi ^ 2 * (fderiv ℝ G p (0, 1))⁻¹ ^ 4 *
        fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (0, 1) = 0)
    (huEq : ∀ p ∈ U, u p = fderiv ℝ G p (1, 0))
    (hρEq : ∀ p ∈ U, ρ p = -(fderiv ℝ G p (0, 1))⁻¹) :
    let f_ch : ℝ × ℝ → ℂ := fun p => (u p : ℂ) + (Real.pi * ρ p : ℂ) * I
    let z_ch : ℝ × ℝ → ℂ := fun p => (G p : ℂ) - ((p.1 - t₀ : ℝ) : ℂ) * f_ch p
    ContDiffOn ℝ 2 f_ch U ∧ ContDiffOn ℝ 2 z_ch U ∧
    (∀ p ∈ U, fderiv ℝ f_ch p (1, 0) = (I * ((Real.pi * (ρ p) ^ 2 : ℝ) : ℂ)) * fderiv ℝ f_ch p (0, 1)) ∧
    (∀ p ∈ U, fderiv ℝ z_ch p (1, 0) = (I * ((Real.pi * (ρ p) ^ 2 : ℝ) : ℂ)) * fderiv ℝ z_ch p (0, 1)) ∧
    (∀ p ∈ U, fderiv ℝ f_ch p (1, 0) * fderiv ℝ z_ch p (0, 1) = fderiv ℝ f_ch p (0, 1) * fderiv ℝ z_ch p (1, 0)) ∧
    (∀ p ∈ U, (fderiv ℝ z_ch p (1, 0)).re * (fderiv ℝ z_ch p (0, 1)).im -
        (fderiv ℝ z_ch p (1, 0)).im * (fderiv ℝ z_ch p (0, 1)).re =
      -(Real.pi * (ρ p) ^ 2 * ‖fderiv ℝ z_ch p (0, 1)‖ ^ 2)) := by
  intro f_ch z_ch
  have hDfG : ContDiffOn ℝ 2 (fderiv ℝ G) U := hG3.fderiv_of_isOpen hU (by norm_num)
  have hGtCD : ContDiffOn ℝ 2 (fun q => fderiv ℝ G q (1, 0)) U := hDfG.clm_apply contDiffOn_const
  have hGyCD : ContDiffOn ℝ 2 (fun q => fderiv ℝ G q (0, 1)) U := hDfG.clm_apply contDiffOn_const
  have huCD : ContDiffOn ℝ 2 u U := hGtCD.congr huEq
  have hρCD : ContDiffOn ℝ 2 ρ U :=
    (hGyCD.inv fun p hp => (hGyNeg p hp).ne).neg.congr hρEq
  have hfCD : ContDiffOn ℝ 2 f_ch U := by
    have h1 : ContDiffOn ℝ 2 (fun p => (u p : ℂ)) U := Complex.ofRealCLM.contDiff.comp_contDiffOn huCD
    have h2 : ContDiffOn ℝ 2 (fun p => (Real.pi * ρ p : ℂ) * I) U :=
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hρCD)).mul contDiffOn_const
    exact h1.add h2
  have hzCD : ContDiffOn ℝ 2 z_ch U := by
    have h1 : ContDiffOn ℝ 2 (fun p => (G p : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hG3.of_le (by norm_num))
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => ((p.1 - t₀ : ℝ) : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_fst.sub contDiffOn_const)
    exact h1.sub (h2.mul hfCD)
  have hSymmG (p : ℝ × ℝ) (hp : p ∈ U) :
      fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (1, 0) =
      fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p (0, 1) := by
    have hD2 : DifferentiableAt ℝ (fderiv ℝ G) p :=
      (hDfG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
    have hE1 : fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p =
        (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).comp (fderiv ℝ (fderiv ℝ G) p) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp p hD2.hasFDerivAt).fderiv
    have hE2 : fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p =
        (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).comp (fderiv ℝ (fderiv ℝ G) p) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp p hD2.hasFDerivAt).fderiv
    rw [hE1, hE2]
    change fderiv ℝ (fderiv ℝ G) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ G) p (0, 1) (1, 0)
    exact second_derivative_symmetric_of_eventually_of_real
      (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => ((hG3.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt)
      hD2.hasFDerivAt (1, 0) (0, 1)
  have hCRf (p : ℝ × ℝ) (hp : p ∈ U) :
      fderiv ℝ f_ch p (1, 0) = (I * ((Real.pi * (ρ p) ^ 2 : ℝ) : ℂ)) * fderiv ℝ f_ch p (0, 1) := by
    have hUmem : U ∈ 𝓝 p := hU.mem_nhds hp
    have huD := (huCD.contDiffAt hUmem).differentiableAt (by norm_num)
    have hρD := (hρCD.contDiffAt hUmem).differentiableAt (by norm_num)
    have hGtD := (hGtCD.contDiffAt hUmem).differentiableAt (by norm_num)
    have hGyD := (hGyCD.contDiffAt hUmem).differentiableAt (by norm_num)
    have hGy0 : fderiv ℝ G p (0, 1) ≠ 0 := (hGyNeg p hp).ne
    have hρVal : ρ p = -(fderiv ℝ G p (0, 1))⁻¹ := hρEq p hp
    -- Identify `fderiv ℝ u p` and `fderiv ℝ ρ p` via `fderiv ℝ G_t` and `fderiv ℝ G_y`
    have huF : fderiv ℝ u p = fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hUmem huEq)
    have hρInv : HasFDerivAt (fun q => -(fderiv ℝ G q (0, 1))⁻¹)
        (((fderiv ℝ G p (0, 1)) ^ 2)⁻¹ • fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p) p := by
      have h1 := ((hasDerivAt_inv hGy0).neg.hasFDerivAt).comp p hGyD.hasFDerivAt
      convert h1 using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro v
        simp [ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.comp_apply,mul_comm,neg_neg]
    have hρF : fderiv ℝ ρ p = ((fderiv ℝ G p (0, 1)) ^ 2)⁻¹ • fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p := by
      have hEq : ρ =ᶠ[𝓝 p] fun q => -(fderiv ℝ G q (0, 1))⁻¹ := Filter.eventually_of_mem hUmem hρEq
      exact (hρInv.congr_of_eventuallyEq hEq).fderiv
    have hρt : fderiv ℝ ρ p (1, 0) = (ρ p) ^ 2 * fderiv ℝ u p (0, 1) := by
      rw [hρF, ContinuousLinearMap.smul_apply, smul_eq_mul, hSymmG p hp, ← huF, hρVal]
      field_simp [hGy0]
    have hut : fderiv ℝ u p (1, 0) = -Real.pi ^ 2 * (ρ p) ^ 2 * fderiv ℝ ρ p (0, 1) := by
      rw [huF, hρF, ContinuousLinearMap.smul_apply, smul_eq_mul, hρVal]
      have hP := hPDE p hp
      have hAlg : -Real.pi ^ 2 * (-(fderiv ℝ G p (0, 1))⁻¹) ^ 2 *
          (((fderiv ℝ G p (0, 1)) ^ 2)⁻¹ * fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (0, 1)) =
          -(Real.pi ^ 2 * (fderiv ℝ G p (0, 1))⁻¹ ^ 4 * fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (0, 1)) := by
        field_simp [hGy0]
      rw [hAlg]; linarith only [hP]
    -- Compute `fderiv ℝ f_ch p v` for `v = (1, 0)` and `v = (0, 1)`
    have hfD : HasFDerivAt f_ch
        ((Complex.ofRealCLM.comp (fderiv ℝ u p)) +
          ((Real.pi : ℂ) * I) • (Complex.ofRealCLM.comp (fderiv ℝ ρ p))) p := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp p huD.hasFDerivAt
      have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp p hρD.hasFDerivAt).const_mul ((Real.pi : ℂ) * I))
      have hEq : f_ch = fun q => (u q : ℂ) + ((Real.pi : ℂ) * I) * (ρ q : ℂ) := by
        funext q; dsimp only [f_ch]; push_cast; ring
      rw [hEq]
      exact h1.add h2
    have hfV (v : ℝ × ℝ) : fderiv ℝ f_ch p v = (fderiv ℝ u p v : ℂ) + ((Real.pi : ℂ) * I) * (fderiv ℝ ρ p v : ℂ) := by
      rw [hfD.fderiv]; simp [smul_eq_mul]
    rw [hfV (1, 0), hfV (0, 1), hut, hρt]
    push_cast
    linear_combination -(Real.pi : ℂ) ^ 2 * (ρ p : ℂ) ^ 2 * (fderiv ℝ ρ p (0, 1) : ℂ) * Complex.I_sq
  have hCRz (p : ℝ × ℝ) (hp : p ∈ U) :
      fderiv ℝ z_ch p (1, 0) = (I * ((Real.pi * (ρ p) ^ 2 : ℝ) : ℂ)) * fderiv ℝ z_ch p (0, 1) := by
    have hUmem : U ∈ 𝓝 p := hU.mem_nhds hp
    have hGD := ((hG3.contDiffAt hUmem).differentiableAt (by norm_num)).hasFDerivAt
    have hfD := ((hfCD.contDiffAt hUmem).differentiableAt (by norm_num)).hasFDerivAt
    have htD : HasFDerivAt (fun q : ℝ × ℝ => ((q.1 - t₀ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 - t₀) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const t₀
      exact Complex.ofRealCLM.hasFDerivAt.comp p h1
    have hzD : HasFDerivAt z_ch
        (Complex.ofRealCLM.comp (fderiv ℝ G p) -
          (((p.1 - t₀ : ℝ) : ℂ) • fderiv ℝ f_ch p +
            f_ch p • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
      (Complex.ofRealCLM.hasFDerivAt.comp p hGD).sub (htD.mul hfD)
    have hzt : fderiv ℝ z_ch p (1, 0) = (fderiv ℝ G p (1, 0) : ℂ) -
        (f_ch p + ((p.1 - t₀ : ℝ) : ℂ) * fderiv ℝ f_ch p (1, 0)) := by
      rw [hzD.fderiv]; simp [smul_eq_mul]; ring
    have hzy : fderiv ℝ z_ch p (0, 1) = (fderiv ℝ G p (0, 1) : ℂ) -
        ((p.1 - t₀ : ℝ) : ℂ) * fderiv ℝ f_ch p (0, 1) := by
      rw [hzD.fderiv]; simp [smul_eq_mul]
    have hGy0 : fderiv ℝ G p (0, 1) ≠ 0 := (hGyNeg p hp).ne
    have hρVal : ρ p = -(fderiv ℝ G p (0, 1))⁻¹ := hρEq p hp
    have hProd : (ρ p) ^ 2 * fderiv ℝ G p (0, 1) = -ρ p := by rw [hρVal]; field_simp [hGy0]
    rw [hzt, hzy, hCRf p hp, ← huEq p hp]
    dsimp only [f_ch]
    have hProdC : ((Real.pi * (ρ p) ^ 2 : ℝ) : ℂ) * (fderiv ℝ G p (0, 1) : ℂ) =
        -((Real.pi * ρ p : ℝ) : ℂ) := by
      exact_mod_cast (show Real.pi * (ρ p) ^ 2 * fderiv ℝ G p (0, 1) = -(Real.pi * ρ p) by
        rw [mul_assoc, hProd]; ring)
    push_cast at hProdC ⊢
    linear_combination -I * hProdC
  refine ⟨hfCD, hzCD, hCRf, hCRz, ?_, ?_⟩
  · intro p hp
    rw [hCRf p hp, hCRz p hp]; ring
  · intro p hp
    rw [hCRz p hp]
    set c : ℝ := Real.pi * (ρ p) ^ 2
    set w : ℂ := fderiv ℝ z_ch p (0, 1)
    have hMul : (I * (c : ℂ)) * w = ((-(c * w.im) : ℝ) : ℂ) + ((c * w.re : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hMul]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring

/-- Translation-invariant integral of `radialBump ε` over `ℝ × ℝ` via `Complex.equivRealProdCLM`. -/
private lemma integral_radialBump_prod {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    (∫ q : ℝ × ℝ, radialBump ε (Complex.equivRealProdCLM.symm q - w)) = 1 := by
  have h1 := Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding (fun ζ => radialBump ε (ζ - w))
  exact h1.trans (by rw [integral_sub_right_eq_self (radialBump ε) w]; exact integral_radialBump hε)

/-- **Regular-Point Identification via Change of Variables**:
If `z_ch` is `C²` on an open set `U ⊇ [t₁, t₂] × [η, Y₀]`, satisfies `-det(Dz_ch) = π ρ² ‖z_ch_y‖²`, and
`F_val` equals the expectation of `f_ch` against `ψ_ε(z_ch - z_ch(p₀)) π ρ² ‖z_ch_y‖²` for all sufficiently
small `ε > 0`, then at every interior regular point `p₀ ∈ (t₁, t₂) × (η, Y₀)` with `ρ(p₀) > 0`
and `z_ch_y(p₀) ≠ 0`, we have `F_val = f_ch(p₀)`. -/
private lemma regular_point_characteristic_id {t₁ t₂ η Y₀ M_f : ℝ} {U : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ} {f_ch z_ch : ℝ × ℝ → ℂ} {p₀ : ℝ × ℝ} {F_val : ℂ}
    (ht : t₁ < t₂) (hη : η < Y₀) (hU : IsOpen U)
    (hBoxU : Icc t₁ t₂ ×ˢ Icc η Y₀ ⊆ U)
    (hp₀ : p₀ ∈ Ioo t₁ t₂ ×ˢ Ioo η Y₀)
    (hfCont : ContinuousOn f_ch U) (hz2 : ContDiffOn ℝ 2 z_ch U)
    (hρCont : ContinuousOn ρ U) (hρPos : ∀ p ∈ U, 0 < ρ p)
    (hBound : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc η Y₀, ‖f_ch p‖ ≤ M_f)
    (hDetEq : ∀ p ∈ U, (fderiv ℝ z_ch p (1, 0)).re * (fderiv ℝ z_ch p (0, 1)).im -
        (fderiv ℝ z_ch p (1, 0)).im * (fderiv ℝ z_ch p (0, 1)).re =
      -(Real.pi * (ρ p) ^ 2 * ‖fderiv ℝ z_ch p (0, 1)‖ ^ 2))
    (hzyNe : fderiv ℝ z_ch p₀ (0, 1) ≠ 0)
    (hProb : ∃ ε_max > 0, ∀ ε ∈ Ioo 0 ε_max,
      (∫ t in t₁..t₂, ∫ y in η..Y₀,
        radialBump ε (z_ch (t, y) - z_ch p₀) * (Real.pi * (ρ (t, y)) ^ 2 * ‖fderiv ℝ z_ch (t, y) (0, 1)‖ ^ 2)) = 1 ∧
      F_val = ∫ t in t₁..t₂, ∫ y in η..Y₀,
        f_ch (t, y) * (((radialBump ε (z_ch (t, y) - z_ch p₀) *
          (Real.pi * (ρ (t, y)) ^ 2 * ‖fderiv ℝ z_ch (t, y) (0, 1)‖ ^ 2)) : ℝ) : ℂ)) :
    F_val = f_ch p₀ := by
  have hMf0 : 0 ≤ M_f := (norm_nonneg (f_ch p₀)).trans (hBound p₀ ⟨Ioo_subset_Icc_self hp₀.1, Ioo_subset_Icc_self hp₀.2⟩)
  have hp₀U : p₀ ∈ U := hBoxU ⟨Ioo_subset_Icc_self hp₀.1, Ioo_subset_Icc_self hp₀.2⟩
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => Complex.equivRealProdCLM (z_ch p)
  have hΦCD : ContDiffOn ℝ 2 Φ U := Complex.equivRealProdCLM.contDiff.comp_contDiffOn hz2
  have hΦFDeriv (p : ℝ × ℝ) (hp : p ∈ U) :
      HasFDerivAt Φ (Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ z_ch p)) p :=
    Complex.equivRealProdCLM.hasFDerivAt.comp p
      ((hz2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hΦDet (p : ℝ × ℝ) (hp : p ∈ U) :
      LinearMap.det ((fderiv ℝ Φ p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      -(Real.pi * (ρ p) ^ 2 * ‖fderiv ℝ z_ch p (0, 1)‖ ^ 2) := by
    rw [det_prod_clm, (hΦFDeriv p hp).fderiv]
    exact hDetEq p hp
  have hDet0Ne : (fderiv ℝ Φ p₀ (1, 0)).1 * (fderiv ℝ Φ p₀ (0, 1)).2 -
      (fderiv ℝ Φ p₀ (1, 0)).2 * (fderiv ℝ Φ p₀ (0, 1)).1 ≠ 0 := by
    rw [← det_prod_clm, hΦDet p₀ hp₀U]
    have hρ0 : 0 < ρ p₀ := hρPos p₀ hp₀U
    have hNorm : 0 < ‖fderiv ℝ z_ch p₀ (0, 1)‖ := norm_pos_iff.mpr hzyNe
    exact neg_ne_zero.mpr (by positivity)
  let L₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := clmProdEquiv (fderiv ℝ Φ p₀) hDet0Ne
  have hStrict0 : HasStrictFDerivAt Φ (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ := by
    rw [clmProdEquiv_coe]
    exact (hΦCD.contDiffAt (hU.mem_nhds hp₀U)).hasStrictFDerivAt_fderiv (by norm_num)
  let e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := hStrict0.toOpenPartialHomeomorph Φ
  have hp₀Src : p₀ ∈ e.source := hStrict0.mem_toOpenPartialHomeomorph_source
  -- Prove `‖F_val - f_ch p₀‖ ≤ δ` for every `δ > 0`!
  refine eq_of_forall_dist_le fun δ hδ => ?_
  rw [dist_eq_norm]
  -- Choose open neighborhood `V ⊆ e.source ∩ ((t₁, t₂) × (η, Y₀))` where `‖f_ch p - f_ch p₀‖ < δ`!
  have hfAt : ContinuousAt f_ch p₀ := hfCont.continuousAt (hU.mem_nhds hp₀U)
  obtain ⟨r, hrPos, hr⟩ := Metric.continuousAt_iff.mp hfAt δ hδ
  let B_open : Set (ℝ × ℝ) := Ioo t₁ t₂ ×ˢ Ioo η Y₀
  let V : Set (ℝ × ℝ) := e.source ∩ (Metric.ball p₀ r ∩ B_open)
  have hVOpen : IsOpen V := e.open_source.inter (Metric.isOpen_ball.inter (isOpen_Ioo.prod isOpen_Ioo))
  have hp₀V : p₀ ∈ V := ⟨hp₀Src, Metric.mem_ball_self hrPos, hp₀⟩
  have hVSubBox : V ⊆ B_open := fun _ h => h.2.2
  have hVSubU : V ⊆ U := fun p hp => hBoxU ⟨Ioo_subset_Icc_self (hVSubBox hp).1, Ioo_subset_Icc_self (hVSubBox hp).2⟩
  -- Since `e` is an open partial homeomorphism, `Φ '' V = e '' V = e.symm ⁻¹' V ∩ e.target` is open!
  have hImEq : Φ '' V = e.target ∩ e.symm ⁻¹' V := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpS : p ∈ e.source := hp.1
      have hEq : Φ p = e p := rfl
      rw [hEq]
      exact ⟨e.map_source hpS, by simpa [e.left_inv hpS] using hp⟩
    · rintro ⟨hqT, hqV⟩
      refine ⟨e.symm q, hqV, ?_⟩
      change e (e.symm q) = q
      exact e.right_inv hqT
  have hImOpen : IsOpen (Φ '' V) := by
    rw [hImEq]
    exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hVOpen
  have hΦp₀Mem : Φ p₀ ∈ Φ '' V := ⟨p₀, hp₀V, rfl⟩
  obtain ⟨ε₀, hε₀Pos, hBallSub⟩ := Metric.isOpen_iff.mp hImOpen (Φ p₀) hΦp₀Mem
  obtain ⟨ε_max, hεmaxPos, hεProp⟩ := hProb
  let ε : ℝ := min (ε₀ / 2) (ε_max / 2)
  have hεPos : 0 < ε := lt_min (half_pos hε₀Pos) (half_pos hεmaxPos)
  have hεLtMax : ε < ε_max := (min_le_right _ _).trans_lt (half_lt_self hεmaxPos)
  have hεLt0 : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀Pos)
  obtain ⟨hMass1, hFRep⟩ := hεProp ε ⟨hεPos, hεLtMax⟩
  let W_wt (p : ℝ × ℝ) : ℝ :=
    radialBump ε (z_ch p - z_ch p₀) * (Real.pi * (ρ p) ^ 2 * ‖fderiv ℝ z_ch p (0, 1)‖ ^ 2)
  have hWNN (p : ℝ × ℝ) : 0 ≤ W_wt p :=
    mul_nonneg (radialBump_nonneg hεPos _) (by positivity)
  have hWCont : ContinuousOn W_wt (Icc t₁ t₂ ×ˢ Icc η Y₀) := by
    have hSub : Icc t₁ t₂ ×ˢ Icc η Y₀ ⊆ U := hBoxU
    refine ((continuous_radialBump ε).comp_continuousOn
      ((hz2.continuousOn.mono hSub).sub continuousOn_const)).mul ?_
    refine (continuousOn_const.mul ((hρCont.mono hSub).pow 2)).mul ?_
    exact (((hz2.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const).mono hSub).norm.pow 2
  -- Step A: `∫ p in V, W_wt p = 1` via `integral_image_eq_integral_abs_det_fderiv_smul`!
  have hIntV : (∫ p in V, W_wt p) = 1 := by
    have hCh := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      hVOpen.measurableSet
      (fun p hp => (hΦFDeriv p (hVSubU hp)).hasFDerivWithinAt)
      (e.injOn.mono inter_subset_left)
      (fun q => radialBump ε (Complex.equivRealProdCLM.symm q - z_ch p₀))
    have hLHS : (∫ q in Φ '' V, radialBump ε (Complex.equivRealProdCLM.symm q - z_ch p₀)) = 1 := by
      rw [← integral_radialBump_prod hεPos (z_ch p₀)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
      refine radialBump_eq_zero_of_ge hεPos ?_
      by_contra hLt
      push_neg at hLt
      apply hq
      apply hBallSub
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hRe : (Complex.equivRealProdCLM.symm q - z_ch p₀).re = q.1 - (Φ p₀).1 := rfl
      have hIm : (Complex.equivRealProdCLM.symm q - z_ch p₀).im = q.2 - (Φ p₀).2 := rfl
      have h1 : |q.1 - (Φ p₀).1| < ε := by rw [← hRe]; exact (Complex.abs_re_le_norm _).trans_lt hLt
      have h2 : |q.2 - (Φ p₀).2| < ε := by rw [← hIm]; exact (Complex.abs_im_le_norm _).trans_lt hLt
      exact (max_lt h1 h2).trans hεLt0
    rw [hLHS] at hCh
    rw [hCh]
    refine setIntegral_congr_fun hVOpen.measurableSet fun p hp => ?_
    have hpU : p ∈ U := hVSubU hp
    have hAbsDet : |(Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ z_ch p)).det| =
        Real.pi * (ρ p) ^ 2 * ‖fderiv ℝ z_ch p (0, 1)‖ ^ 2 := by
      have hEq : (Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ z_ch p)) = fderiv ℝ Φ p :=
        (hΦFDeriv p hpU).fderiv.symm
      rw [hEq]
      change |LinearMap.det ((fderiv ℝ Φ p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| = _
      rw [hΦDet p hpU, abs_neg, abs_of_nonneg (by positivity)]
    have hSymm : Complex.equivRealProdCLM.symm (Φ p) = z_ch p := Complex.equivRealProdCLM.symm_apply_apply (z_ch p)
    rw [smul_eq_mul, hAbsDet, hSymm]
    dsimp only [W_wt]; ring
  -- Step B: Convert iterated box integrals to set integrals on `B_open = (t₁, t₂) × (η, Y₀)`!
  have hIntW : IntegrableOn W_wt B_open volume := by
    have hComp : IsCompact (Icc t₁ t₂ ×ˢ Icc η Y₀) := isCompact_Icc.prod isCompact_Icc
    exact (hWCont.integrableOn_compact hComp).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hIntFW : IntegrableOn (fun p => (f_ch p - f_ch p₀) * (W_wt p : ℂ)) B_open volume := by
    have hComp : IsCompact (Icc t₁ t₂ ×ˢ Icc η Y₀) := isCompact_Icc.prod isCompact_Icc
    have hC : ContinuousOn (fun p => (f_ch p - f_ch p₀) * (W_wt p : ℂ)) (Icc t₁ t₂ ×ˢ Icc η Y₀) :=
      ((hfCont.mono hBoxU).sub continuousOn_const).mul (Complex.continuous_ofReal.comp_continuousOn hWCont)
    exact (hC.integrableOn_compact hComp).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hIterToBox {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {g : ℝ × ℝ → E'} (hg : IntegrableOn g B_open volume) :
      (∫ t in t₁..t₂, ∫ y in η..Y₀, g (t, y)) = ∫ p in B_open, g p := by
    dsimp only [B_open] at hg ⊢
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [integral_prod _ hg, intervalIntegral.integral_of_le ht.le,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [intervalIntegral.integral_of_le hη.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hMassBox : (∫ p in B_open, W_wt p) = 1 := by
    rw [← hIterToBox hIntW]; exact hMass1
  -- Step C: `∫_{B_open \ V} W_wt = 0`!
  have hZeroCompl : (∫ p in B_open \ V, W_wt p) = 0 := by
    have hSplit : (∫ p in B_open, W_wt p) = (∫ p in V, W_wt p) + (∫ p in B_open \ V, W_wt p) := by
      have hUn : B_open = V ∪ (B_open \ V) := (union_diff_cancel hVSubBox).symm
      conv_lhs => rw [hUn]
      exact setIntegral_union disjoint_sdiff_self_right
        ((isOpen_Ioo.prod isOpen_Ioo).measurableSet.diff hVOpen.measurableSet)
        (hIntW.mono_set hVSubBox) (hIntW.mono_set diff_subset)
    linarith only [hSplit, hMassBox, hIntV]
  -- Step D: Estimate `‖F_val - f_ch p₀‖ ≤ δ * 1 + (2 * M_f) * 0 = δ`!
  have hSubRep : F_val - f_ch p₀ = ∫ p in B_open, (f_ch p - f_ch p₀) * (W_wt p : ℂ) := by
    rw [← hIterToBox hIntFW, hFRep]
    have hCst : f_ch p₀ = ∫ t in t₁..t₂, ∫ y in η..Y₀, f_ch p₀ * (W_wt (t, y) : ℂ) := by
      have h1 : (∫ t in t₁..t₂, ∫ y in η..Y₀, f_ch p₀ * Complex.ofReal (W_wt (t, y))) =
          f_ch p₀ * Complex.ofReal (∫ t in t₁..t₂, ∫ y in η..Y₀, W_wt (t, y)) := by
        simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      rw [h1, hMass1, Complex.ofReal_one, mul_one]
    conv_lhs => rw [hCst]
    have hInt1 : IntegrableOn (fun p => f_ch p * (W_wt p : ℂ)) B_open volume :=
      (((hfCont.mono hBoxU).mul (Complex.continuous_ofReal.comp_continuousOn hWCont)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hInt2 : IntegrableOn (fun p => f_ch p₀ * (W_wt p : ℂ)) B_open volume :=
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hWCont)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [hIterToBox hInt1, hIterToBox hInt2, hIterToBox hIntFW, ← integral_sub hInt1 hInt2]
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p _ => ?_
    ring
  rw [hSubRep]
  have hNormInt : IntegrableOn (fun p => ‖(f_ch p - f_ch p₀) * (W_wt p : ℂ)‖) B_open volume := hIntFW.norm
  have hSplitN : (∫ p in B_open, ‖(f_ch p - f_ch p₀) * (W_wt p : ℂ)‖) =
      (∫ p in V, ‖(f_ch p - f_ch p₀) * (W_wt p : ℂ)‖) + (∫ p in B_open \ V, ‖(f_ch p - f_ch p₀) * (W_wt p : ℂ)‖) := by
    have hUn : B_open = V ∪ (B_open \ V) := (union_diff_cancel hVSubBox).symm
    conv_lhs => rw [hUn]
    exact setIntegral_union disjoint_sdiff_self_right
      ((isOpen_Ioo.prod isOpen_Ioo).measurableSet.diff hVOpen.measurableSet)
      (hNormInt.mono_set hVSubBox) (hNormInt.mono_set diff_subset)
  have hInV : (∫ p in V, ‖(f_ch p - f_ch p₀) * (W_wt p : ℂ)‖) ≤ δ := by
    calc (∫ p in V, ‖(f_ch p - f_ch p₀) * (W_wt p : ℂ)‖)
        ≤ ∫ p in V, δ * W_wt p := by
          refine setIntegral_mono_on (hNormInt.mono_set hVSubBox)
            ((hIntW.mono_set hVSubBox).const_mul δ) hVOpen.measurableSet fun p hp => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWNN p)]
          exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hr hp.2.1).le) (hWNN p)
      _ = δ * ∫ p in V, W_wt p := integral_const_mul _ _
      _ = δ := by rw [hIntV, mul_one]
  have hOutV : (∫ p in B_open \ V, ‖(f_ch p - f_ch p₀) * (W_wt p : ℂ)‖) ≤ 0 := by
    calc (∫ p in B_open \ V, ‖(f_ch p - f_ch p₀) * (W_wt p : ℂ)‖)
        ≤ ∫ p in B_open \ V, (2 * M_f) * W_wt p := by
          refine setIntegral_mono_on (hNormInt.mono_set diff_subset)
            ((hIntW.mono_set diff_subset).const_mul (2 * M_f))
            ((isOpen_Ioo.prod isOpen_Ioo).measurableSet.diff hVOpen.measurableSet) fun p hp => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWNN p)]
          have hP1 := hBound p ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩
          have hP0 := hBound p₀ ⟨Ioo_subset_Icc_self hp₀.1, Ioo_subset_Icc_self hp₀.2⟩
          have hSub : ‖f_ch p - f_ch p₀‖ ≤ 2 * M_f := (norm_sub_le _ _).trans (by linarith only [hP1, hP0])
          exact mul_le_mul_of_nonneg_right hSub (hWNN p)
      _ = (2 * M_f) * ∫ p in B_open \ V, W_wt p := integral_const_mul _ _
      _ = 0 := by rw [hZeroCompl, mul_zero]
  exact (norm_integral_le_integral_norm _).trans (by linarith only [hSplitN, hInV, hOutV])

/-- **Vertical-Slice MVT Upgrade (Critical Points Included!)**:
If `F` is continuous on the open set `W`, agrees with `f_ch` at all regular interior points
`p ∈ (t₁, t₂) × (0, Y₀)` where `z_ch p ∈ W` and `∂_y z_ch p ≠ 0`, and `G(t, y) = z_ch(t, y) + (t - t₀) f_ch(t, y)`
is strictly decreasing in `y`, then `F (z_ch p) = f_ch p` holds at EVERY interior point
`p ∈ (t₁, t₂) × (0, Y₀)` with `z_ch p ∈ W` — including all critical points where `∂_y z_ch p = 0`! -/
private lemma vertical_slice_mvt_identification {t₀ t₁ t₂ Y₀ : ℝ} {U : Set (ℝ × ℝ)} {W : Set ℂ}
    {G : ℝ × ℝ → ℝ} {f_ch z_ch : ℝ × ℝ → ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hW : IsOpen W)
    (hBoxU : Icc t₁ t₂ ×ˢ Ioc 0 Y₀ ⊆ U)
    (hGCont : ContinuousOn G (Icc t₁ t₂ ×ˢ Icc 0 Y₀))
    (hfCont : ContinuousOn f_ch (Icc t₁ t₂ ×ˢ Icc 0 Y₀))
    (hzCont : ContinuousOn z_ch (Icc t₁ t₂ ×ˢ Icc 0 Y₀))
    (hz2 : ContDiffOn ℝ 2 z_ch U)
    (hFCont : ContinuousOn F W)
    (hGDec : ∀ t ∈ Ioo t₁ t₂, StrictAntiOn (fun y => G (t, y)) (Ioc 0 Y₀))
    (hRel : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc 0 Y₀, (G p : ℂ) = z_ch p + ((p.1 - t₀ : ℝ) : ℂ) * f_ch p)
    (hTopOut : ∀ t ∈ Ioo t₁ t₂, z_ch (t, 0) ∉ W)
    (hBotOut : ∀ t ∈ Ioo t₁ t₂, z_ch (t, Y₀) ∉ W)
    (hRegId : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo 0 Y₀, z_ch p ∈ W → fderiv ℝ z_ch p (0, 1) ≠ 0 → F (z_ch p) = f_ch p) :
    ∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo 0 Y₀, z_ch p ∈ W → F (z_ch p) = f_ch p := by
  intro ⟨t, y₀⟩ hp hw₀
  have htIoo : t ∈ Ioo t₁ t₂ := hp.1
  have hyIoo : y₀ ∈ Ioo 0 Y₀ := hp.2
  have htIcc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self htIoo
  let w₀ : ℂ := z_ch (t, y₀)
  let K : Set ℝ := {y ∈ Icc 0 Y₀ | z_ch (t, y) = w₀}
  have hSliceCont : ContinuousOn (fun y => z_ch (t, y)) (Icc 0 Y₀) :=
    hzCont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htIcc, hy⟩
  have hKClosed : IsClosed K := hSliceCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hKCompact : IsCompact K := isCompact_Icc.of_isClosed_subset hKClosed fun _ h => h.1
  have hKNon : K.Nonempty := ⟨y₀, Ioo_subset_Icc_self hyIoo, rfl⟩
  let y_min : ℝ := sInf K
  let y_max : ℝ := sSup K
  have hyMinMem : y_min ∈ K := hKClosed.csInf_mem hKNon ⟨0, fun _ h => h.1.1⟩
  have hyMaxMem : y_max ∈ K := hKClosed.csSup_mem hKNon ⟨Y₀, fun _ h => h.1.2⟩
  have hyMinPos : 0 < y_min := by
    refine lt_of_le_of_ne hyMinMem.1.1 fun h0 => ?_
    have hEq : z_ch (t, 0) = w₀ := by rw [h0]; exact hyMinMem.2
    exact hTopOut t htIoo (hEq.symm ▸ hw₀)
  have hyMaxLt : y_max < Y₀ := by
    refine lt_of_le_of_ne hyMaxMem.1.2 fun hEqY => ?_
    have hEq : z_ch (t, Y₀) = w₀ := by rw [← hEqY]; exact hyMaxMem.2
    exact hBotOut t htIoo (hEq.symm ▸ hw₀)
  have hyMinLeY0 : y_min ≤ y₀ := csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨Ioo_subset_Icc_self hyIoo, rfl⟩
  have hy0LeMax : y₀ ≤ y_max := le_csSup ⟨Y₀, fun _ h => h.1.2⟩ ⟨Ioo_subset_Icc_self hyIoo, rfl⟩
  have hyMinIoo : y_min ∈ Ioo 0 Y₀ := ⟨hyMinPos, hyMinLeY0.trans_lt hyIoo.2⟩
  have hyMaxIoo : y_max ∈ Ioo 0 Y₀ := ⟨hyIoo.1.trans_le hy0LeMax, hyMaxLt⟩
  -- Helper: if `y_* ∈ (0, Y₀)` has `z_ch(t, y_*) = w₀` and arbitrarily close `y_b ∈ (0, Y₀)` with `z_ch(t, y_b) ≠ w₀`,
  -- then 1D MVT yields a sequence of regular points converging to `(t, y_*)`, so `F w₀ = f_ch(t, y_*)`!
  have hBoundaryId (y_s : ℝ) (hysIoo : y_s ∈ Ioo 0 Y₀) (hysEq : z_ch (t, y_s) = w₀)
      (hEsc : ∀ δ > 0, ∃ y_b ∈ Ioo 0 Y₀, |y_b - y_s| < δ ∧ z_ch (t, y_b) ≠ w₀) :
      F w₀ = f_ch (t, y_s) := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    -- Continuity of `y ↦ F (z_ch (t, y))` and `y ↦ f_ch (t, y)` at `y_s`
    have hzAt : ContinuousAt (fun y => z_ch (t, y)) y_s :=
      hSliceCont.continuousAt (Icc_mem_nhds hysIoo.1 hysIoo.2)
    have hFAt : ContinuousAt (fun y => F (z_ch (t, y))) y_s :=
      (hFCont.continuousAt (hW.mem_nhds (hysEq.symm ▸ hw₀))).comp hzAt
    have hfAt : ContinuousAt (fun y => f_ch (t, y)) y_s :=
      (hfCont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨htIcc, hy⟩).continuousAt (Icc_mem_nhds hysIoo.1 hysIoo.2)
    have hWMem : {y | z_ch (t, y) ∈ W} ∈ 𝓝 y_s := hzAt.preimage_mem_nhds (hW.mem_nhds (hysEq.symm ▸ hw₀))
    obtain ⟨δ₁, hδ₁Pos, hδ₁W⟩ := Metric.mem_nhds_iff.mp hWMem
    obtain ⟨δ₂, hδ₂Pos, hδ₂F⟩ := Metric.continuousAt_iff.mp hFAt (ε / 2) (half_pos hε)
    obtain ⟨δ₃, hδ₃Pos, hδ₃f⟩ := Metric.continuousAt_iff.mp hfAt (ε / 2) (half_pos hε)
    let δ : ℝ := min (min δ₁ (min δ₂ δ₃)) (min y_s (Y₀ - y_s))
    have hδPos : 0 < δ := lt_min (lt_min hδ₁Pos (lt_min hδ₂Pos hδ₃Pos)) (lt_min hysIoo.1 (sub_pos.mpr hysIoo.2))
    obtain ⟨y_b, hybIoo, hybDist, hybNe⟩ := hEsc δ hδPos
    -- Apply 1D MVT to `Re(z_ch(t, ·))` or `Im(z_ch(t, ·))` on the segment between `y_s` and `y_b`!
    have hMVT (a b : ℝ) (hab : a < b) (hSub : Icc a b ⊆ Ioo 0 Y₀) (hNe : z_ch (t, a) ≠ z_ch (t, b)) :
        ∃ y' ∈ Ioo a b, fderiv ℝ z_ch (t, y') (0, 1) ≠ 0 := by
      have hDeriv (y : ℝ) (hy : y ∈ Ioo a b) :
          HasDerivAt (fun s => z_ch (t, s)) (fderiv ℝ z_ch (t, y) (0, 1)) y :=
        ((hz2.contDiffAt (hU.mem_nhds (hBoxU ⟨htIcc, Ioo_subset_Ioc_self (hSub (Ioo_subset_Icc_self hy))⟩))).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
      have hContSeg : ContinuousOn (fun y => z_ch (t, y)) (Icc a b) :=
        hSliceCont.mono (hSub.trans Ioo_subset_Icc_self)
      by_cases hRe : (z_ch (t, a)).re ≠ (z_ch (t, b)).re
      · obtain ⟨y', hy', hEq⟩ := exists_hasDerivAt_eq_slope (fun y => (z_ch (t, y)).re)
          (fun y => (fderiv ℝ z_ch (t, y) (0, 1)).re) hab
          (Complex.continuous_re.comp_continuousOn hContSeg)
          (fun y hy => Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hDeriv y hy))
        refine ⟨y', hy', fun h0 => hRe ?_⟩
        rw [h0, Complex.zero_re] at hEq
        have hSub0 := (div_eq_zero_iff.mp hEq.symm).resolve_right (sub_ne_zero.mpr hab.ne')
        linarith only [hSub0]
      · push_neg at hRe
        have hIm : (z_ch (t, a)).im ≠ (z_ch (t, b)).im := fun hImEq => hNe (Complex.ext hRe hImEq)
        obtain ⟨y', hy', hEq⟩ := exists_hasDerivAt_eq_slope (fun y => (z_ch (t, y)).im)
          (fun y => (fderiv ℝ z_ch (t, y) (0, 1)).im) hab
          (Complex.continuous_im.comp_continuousOn hContSeg)
          (fun y hy => Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hDeriv y hy))
        refine ⟨y', hy', fun h0 => hIm ?_⟩
        rw [h0, Complex.zero_im] at hEq
        have hSub0 := (div_eq_zero_iff.mp hEq.symm).resolve_right (sub_ne_zero.mpr hab.ne')
        linarith only [hSub0]
    have hExReg : ∃ y' ∈ Ioo 0 Y₀, |y' - y_s| < δ ∧ fderiv ℝ z_ch (t, y') (0, 1) ≠ 0 := by
      rcases lt_trichotomy y_s y_b with hLt | hEq | hGt
      · obtain ⟨y', hy', hNz⟩ := hMVT y_s y_b hLt
          (fun y hy => ⟨hysIoo.1.trans_le hy.1, hy.2.trans_lt hybIoo.2⟩) (by rw [hysEq]; exact Ne.symm hybNe)
        refine ⟨y', ⟨hysIoo.1.trans hy'.1, hy'.2.trans hybIoo.2⟩, ?_, hNz⟩
        rw [abs_of_pos (sub_pos.mpr hy'.1)]
        exact (sub_lt_sub_right hy'.2 y_s).trans (by rwa [abs_of_pos (sub_pos.mpr hLt)] at hybDist)
      · exact absurd (hEq ▸ hysEq) hybNe
      · obtain ⟨y', hy', hNz⟩ := hMVT y_b y_s hGt
          (fun y hy => ⟨hybIoo.1.trans_le hy.1, hy.2.trans_lt hysIoo.2⟩) (by rw [hysEq]; exact hybNe)
        refine ⟨y', ⟨hybIoo.1.trans hy'.1, hy'.2.trans hysIoo.2⟩, ?_, hNz⟩
        rw [abs_of_neg (sub_neg.mpr hy'.2)]
        rw [abs_of_neg (sub_neg.mpr hGt)] at hybDist
        linarith only [hy'.1, hybDist]
    obtain ⟨y', hy'Ioo, hy'Dist, hNz⟩ := hExReg
    have hy'1 : y' ∈ Metric.ball y_s δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hy'Dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy'2 : y' ∈ Metric.ball y_s δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hy'Dist.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hy'3 : y' ∈ Metric.ball y_s δ₃ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hy'Dist.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hId' : F (z_ch (t, y')) = f_ch (t, y') := hRegId (t, y') ⟨htIoo, hy'Ioo⟩ (hδ₁W hy'1) hNz
    have hD1 : dist (F (z_ch (t, y'))) (F w₀) < ε / 2 := by rw [← hysEq]; exact hδ₂F hy'2
    have hD2 : dist (f_ch (t, y')) (f_ch (t, y_s)) < ε / 2 := hδ₃f hy'3
    rw [hId'] at hD1
    calc dist (F w₀) (f_ch (t, y_s))
        ≤ dist (F w₀) (f_ch (t, y')) + dist (f_ch (t, y')) (f_ch (t, y_s)) := dist_triangle _ _ _
      _ = dist (f_ch (t, y')) (F w₀) + dist (f_ch (t, y')) (f_ch (t, y_s)) := by rw [dist_comm (F w₀)]
      _ ≤ ε := by linarith only [hD1, hD2]
  -- Apply `hBoundaryId` to BOTH `y_max` (escaping upward) and `y_min` (escaping downward)!
  have hIdMax : F w₀ = f_ch (t, y_max) := hBoundaryId y_max hyMaxIoo hyMaxMem.2 fun δ hδ => by
    let step : ℝ := min (δ / 2) ((Y₀ - y_max) / 2)
    have hStepPos : 0 < step := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hyMaxLt))
    refine ⟨y_max + step, ⟨by linarith only [hyMaxIoo.1, hStepPos], by dsimp only [step]; linarith [min_le_right (δ / 2) ((Y₀ - y_max) / 2)]⟩, ?_, ?_⟩
    · rw [add_sub_cancel_left, abs_of_pos hStepPos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro hEq
      have hMem : y_max + step ∈ K := ⟨⟨by linarith only [hyMaxIoo.1, hStepPos], by dsimp only [step]; linarith [min_le_right (δ / 2) ((Y₀ - y_max) / 2)]⟩, hEq⟩
      have hLe : y_max + step ≤ y_max := le_csSup ⟨Y₀, fun _ h => h.1.2⟩ hMem
      linarith only [hLe, hStepPos]
  have hIdMin : F w₀ = f_ch (t, y_min) := hBoundaryId y_min hyMinIoo hyMinMem.2 fun δ hδ => by
    let step : ℝ := min (δ / 2) (y_min / 2)
    have hStepPos : 0 < step := lt_min (half_pos hδ) (half_pos hyMinPos)
    refine ⟨y_min - step, ⟨by dsimp only [step]; linarith [min_le_right (δ / 2) (y_min / 2)], by linarith only [hyMinIoo.2, hStepPos]⟩, ?_, ?_⟩
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hStepPos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro hEq
      have hMem : y_min - step ∈ K := ⟨⟨by dsimp only [step]; linarith [min_le_right (δ / 2) (y_min / 2)], by linarith only [hyMinIoo.2, hStepPos]⟩, hEq⟩
      have hGe : y_min ≤ y_min - step := csInf_le ⟨0, fun _ h => h.1.1⟩ hMem
      linarith only [hGe, hStepPos]
  -- Deduce `G (t, y_min) = G (t, y_max)`, forcing `y_min = y_max = y₀` by strict decrease!
  have hGEq : G (t, y_min) = G (t, y_max) := by
    have hC1 := hRel (t, y_min) ⟨htIcc, hyMinMem.1⟩
    have hC2 := hRel (t, y_max) ⟨htIcc, hyMaxMem.1⟩
    rw [hyMinMem.2, ← hIdMin] at hC1
    rw [hyMaxMem.2, ← hIdMax] at hC2
    exact Complex.ofReal_injective (hC1.trans hC2.symm)
  have hEqMinMax : y_min = y_max := by
    by_contra hNe
    have hLt : y_min < y_max := lt_of_le_of_ne (hyMinLeY0.trans hy0LeMax) hNe
    have hGt := hGDec t htIoo (Ioo_subset_Ioc_self hyMinIoo) (Ioo_subset_Ioc_self hyMaxIoo) hLt
    linarith only [hGEq, hGt]
  have hy0Eq : y₀ = y_max := le_antisymm hy0LeMax (hEqMinMax ▸ hyMinLeY0)
  rw [hy0Eq, hyMaxMem.2]
  exact hIdMax

/-- Continuity of a parametric interval integral `t ↦ ∫ y in c..d, F (t, y)` for a jointly
continuous function `F` on a compact rectangle `[a, b] × [c, d]`. -/
private lemma continuousOn_parametric_intervalIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hab : a ≤ b) (hcd : c ≤ d) :
    ContinuousOn (fun t : ℝ => ∫ y in c..d, F (t, y)) (Icc a b) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hDenPos : 0 < d - c + 1 := by linarith
  have hUC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδPos, hδ⟩ := hUC (ε / (d - c + 1)) (div_pos hε hDenPos)
  refine ⟨δ, hδPos, fun t ht hDist => ?_⟩
  have hIntT : IntervalIntegrable (fun y => F (t, y)) volume c d := by
    have hC : ContinuousOn (fun y => F (t, y)) (Icc c d) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht, hy⟩
    rw [← uIcc_of_le hcd] at hC; exact hC.intervalIntegrable
  have hIntT0 : IntervalIntegrable (fun y => F (t₀, y)) volume c d := by
    have hC : ContinuousOn (fun y => F (t₀, y)) (Icc c d) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht₀, hy⟩
    rw [← uIcc_of_le hcd] at hC; exact hC.intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hIntT hIntT0]
  have hBound : ‖∫ y in c..d, (F (t, y) - F (t₀, y))‖ ≤ (ε / (d - c + 1)) * |d - c| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le hcd] at hy
    have hPairDist : dist (t, y) (t₀, y) < δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hDist
    exact le_of_lt (by simpa [dist_eq_norm] using hδ (t, y) ⟨ht, Ioc_subset_Icc_self hy⟩ (t₀, y) ⟨ht₀, Ioc_subset_Icc_self hy⟩ hPairDist)
  refine hBound.trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hcd)]
  have hFrac : (d - c) / (d - c + 1) < 1 := (div_lt_one hDenPos).mpr (by linarith)
  calc (ε / (d - c + 1)) * (d - c) = ε * ((d - c) / (d - c + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left hFrac hε
    _ = ε := mul_one _

set_option maxHeartbeats 1400000 in
/-- **Main Section 10.3 Holomorphic Characteristic Coordinate Theorem (Proposition 10.5)**:
For any `C³` solution `G` of the elliptic inverse-height PDE `G_tt + π² G_y⁻⁴ G_yy = 0` (`G_y < 0`)
on an open neighborhood `U` of `[t₁, t₂] × (0, Y₀]` whose slope `(u, ρ) = (G_t, -G_y⁻¹)` extends
continuously to `y = 0` with `ρ(t, 0) = 0`, bounded by `M_f`, strictly increasing edge
characteristic `t ↦ G(t, 0) - (t - t₀) u(t, 0)`, and separating the disk `B(ξ_star, R_disk)` on
the West/East/South edges of `[t₁, t₂] × [0, Y₀]`, there exists a holomorphic function
`F : ℂ → ℂ` on the FULL open disk `B(ξ_star, R_disk)` satisfying:
1. `DifferentiableOn ℂ F (Metric.ball (ξ_star : ℂ) R_disk)`,
2. `∀ w ∈ Metric.ball (ξ_star : ℂ) R_disk, ‖F w‖ ≤ M_f`,
3. `∀ w ∈ Metric.ball (ξ_star : ℂ) R_disk, F (star w) = star (F w)`,
4. `∀ p ∈ Icc t₁ t₂ ×ˢ Icc 0 Y₀, z_ch p ∈ Metric.ball (ξ_star : ℂ) R_disk → F (z_ch p) = f_ch p`
   (including both the real edge `y = 0` and all interior points — regular and critical!). -/
theorem exists_characteristic_holomorphic_slope
    {t₀ t₁ t₂ Y₀ ξ_star R_disk M_f : ℝ} {U : Set (ℝ × ℝ)} {G u ρ : ℝ × ℝ → ℝ}
    (ht : t₁ < t₂) (ht0 : t₀ < t₁) (hY0 : 0 < Y₀) (hR : 0 < R_disk) (hMf : 0 ≤ M_f)
    (hU : IsOpen U) (hBoxU : Icc t₁ t₂ ×ˢ Ioc 0 Y₀ ⊆ U)
    (hG3 : ContDiffOn ℝ 3 G U)
    (hGyNeg : ∀ p ∈ U, fderiv ℝ G p (0, 1) < 0)
    (hPDE : ∀ p ∈ U,
      fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p (1, 0) +
      Real.pi ^ 2 * (fderiv ℝ G p (0, 1))⁻¹ ^ 4 *
        fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (0, 1) = 0)
    (hGCont : ContinuousOn G (Icc t₁ t₂ ×ˢ Icc 0 Y₀))
    (huCont : ContinuousOn u (Icc t₁ t₂ ×ˢ Icc 0 Y₀))
    (hρCont : ContinuousOn ρ (Icc t₁ t₂ ×ˢ Icc 0 Y₀))
    (huEq : ∀ p ∈ U, u p = fderiv ℝ G p (1, 0))
    (hρEq : ∀ p ∈ U, ρ p = -(fderiv ℝ G p (0, 1))⁻¹)
    (hρZero : ∀ t ∈ Icc t₁ t₂, ρ (t, 0) = 0)
    (hBound : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc 0 Y₀, ‖(u p : ℂ) + (Real.pi * ρ p : ℂ) * I‖ ≤ M_f)
    (hEdgeMono : StrictMonoOn (fun t => G (t, 0) - (t - t₀) * u (t, 0)) (Icc t₁ t₂))
    (hWest : ∀ y ∈ Icc 0 Y₀, G (t₁, y) - (t₁ - t₀) * u (t₁, y) ≤ ξ_star - R_disk)
    (hEast : ∀ y ∈ Icc 0 Y₀, ξ_star + R_disk ≤ G (t₂, y) - (t₂ - t₀) * u (t₂, y))
    (hSouth : ∀ t ∈ Icc t₁ t₂, R_disk ≤ Real.pi * (t - t₀) * ρ (t, Y₀)) :
    let f_ch : ℝ × ℝ → ℂ := fun p => (u p : ℂ) + (Real.pi * ρ p : ℂ) * I
    let z_ch : ℝ × ℝ → ℂ := fun p => (G p : ℂ) - ((p.1 - t₀ : ℝ) : ℂ) * f_ch p
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Metric.ball (ξ_star : ℂ) R_disk) ∧
      (∀ w ∈ Metric.ball (ξ_star : ℂ) R_disk, ‖F w‖ ≤ M_f) ∧
      (∀ w ∈ Metric.ball (ξ_star : ℂ) R_disk, F (star w) = star (F w)) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc 0 Y₀, z_ch p ∈ Metric.ball (ξ_star : ℂ) R_disk → F (z_ch p) = f_ch p) := by
  intro f_ch z_ch
  classical
  let R_full : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc 0 Y₀
  let W : Set ℂ := {w ∈ Metric.ball (ξ_star : ℂ) R_disk | w.im < 0}
  let ξ_edge : ℝ → ℝ := fun t => G (t, 0) - (t - t₀) * u (t, 0)
  have hρPosU : ∀ p ∈ U, 0 < ρ p := fun p hp => by
    rw [hρEq p hp]; exact neg_pos.mpr (inv_lt_zero.mpr (hGyNeg p hp))
  have hfContR : ContinuousOn f_ch R_full :=
    (Complex.continuous_ofReal.comp_continuousOn huCont).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hρCont)).mul continuousOn_const)
  have hzContR : ContinuousOn z_ch R_full :=
    (Complex.continuous_ofReal.comp_continuousOn hGCont).sub
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_fst.sub continuousOn_const)).mul hfContR)
  obtain ⟨hf2, hz2, _, _, hWedge, hDetEq⟩ := rank_cauchy_riemann_identities hU hG3 hGyNeg hPDE huEq hρEq
  obtain ⟨hztD, hzyD, hzty1, hzty2, hztC, hzyC, hztyC⟩ := contDiffOn_two_partial_derivs hU hz2
  obtain ⟨hftD, hfyD, _, _, hftC, hfyC, _⟩ := contDiffOn_two_partial_derivs hU hf2
  have hzRe (p : ℝ × ℝ) : (z_ch p).re = G p - (p.1 - t₀) * u p := by
    dsimp only [z_ch, f_ch]; simp
  have hzIm (p : ℝ × ℝ) : (z_ch p).im = -(Real.pi * (p.1 - t₀) * ρ p) := by
    dsimp only [z_ch, f_ch]; simp; ring
  have hzTop (t : ℝ) (htM : t ∈ Icc t₁ t₂) : z_ch (t, 0) = (ξ_edge t : ℂ) := by
    apply Complex.ext
    · rw [hzRe, Complex.ofReal_re]
    · rw [hzIm, hρZero t htM, mul_zero, neg_zero, Complex.ofReal_im]
  -- For any `w ∈ Metric.ball (ξ_star : ℂ) R_disk`, West/East/South edges strictly separate `w`!
  have hBallCoords {w : ℂ} (hw : w ∈ Metric.ball (ξ_star : ℂ) R_disk) :
      ξ_star - R_disk < w.re ∧ w.re < ξ_star + R_disk ∧ -R_disk < w.im ∧ w.im < R_disk := by
    have hDist : ‖w - (ξ_star : ℂ)‖ < R_disk := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hReAbs : |w.re - ξ_star| < R_disk := by
      have h1 : (w - (ξ_star : ℂ)).re = w.re - ξ_star := by simp
      rw [← h1]; exact (Complex.abs_re_le_norm _).trans_lt hDist
    have hImAbs : |w.im| < R_disk := by
      have h1 : (w - (ξ_star : ℂ)).im = w.im := by simp
      rw [← h1]; exact (Complex.abs_im_le_norm _).trans_lt hDist
    exact ⟨by linarith [(abs_lt.mp hReAbs).1], by linarith [(abs_lt.mp hReAbs).2],
      (abs_lt.mp hImAbs).1, (abs_lt.mp hImAbs).2⟩
  -- For every `w ∈ W`, there exists `η₀ ∈ (0, Y₀)` such that `w.im / 2 < (z_ch(t, y)).im` for all `(t, y) ∈ [t₁, t₂] × [0, η₀]`!
  have hExistsEta {w : ℂ} (hw : w ∈ W) :
      ∃ η₀ ∈ Ioo 0 Y₀, ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 η₀, w.im / 2 < (z_ch (t, y)).im := by
    have hImCont : ContinuousOn (fun p => (z_ch p).im) R_full := Complex.continuous_im.comp_continuousOn hzContR
    have hUC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hImCont
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ, hδPos, hδ⟩ := hUC (-w.im / 2) (by linarith [hw.2])
    let η₀ : ℝ := min (Y₀ / 2) (δ / 2)
    have hη₀Ioo : η₀ ∈ Ioo 0 Y₀ := ⟨lt_min (half_pos hY0) (half_pos hδPos),
      (min_le_left _ _).trans_lt (half_lt_self hY0)⟩
    refine ⟨η₀, hη₀Ioo, fun t htM y hyM => ?_⟩
    have hPairDist : dist (t, y) (t, 0) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hyM.1, max_eq_right hyM.1]
      exact hyM.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδPos))
    have hNear := hδ (t, y) ⟨htM, ⟨hyM.1, hyM.2.trans hη₀Ioo.2.le⟩⟩ (t, 0) ⟨htM, ⟨le_rfl, hY0.le⟩⟩ hPairDist
    rw [hzTop t htM, Complex.ofReal_im, Real.dist_eq, sub_zero] at hNear
    linarith [(abs_lt.mp hNear).1]
  -- Core Green–Cauchy + Winding identity on `[t₁, t₂] × [η, Y₀]` for any `w ∈ W` and admissible `η`!
  let W_wt (ε : ℝ) (w : ℂ) (p : ℝ × ℝ) : ℝ :=
    radialBump ε (z_ch p - w) * (Real.pi * (ρ p) ^ 2 * ‖fderiv ℝ z_ch p (0, 1)‖ ^ 2)
  have hGreenRep {w : ℂ} (hw : w ∈ W) {η : ℝ} (hη : η ∈ Ioo 0 Y₀)
      (hNorth : ∀ t ∈ Icc t₁ t₂, w.im < (z_ch (t, η)).im) :
      ∃ ε_max > 0, ∀ ε ∈ Ioo 0 ε_max,
        (∫ t in t₁..t₂, ∫ y in η..Y₀, W_wt ε w (t, y)) = 1 ∧
        rectLoopIntegral z_ch (fun p => fderiv ℝ z_ch p (1, 0)) (fun p => fderiv ℝ z_ch p (0, 1)) f_ch t₁ t₂ η Y₀ w =
          ∫ t in t₁..t₂, ∫ y in η..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ) := by
    have hBC := hBallCoords hw.1
    have hBoxη : Icc t₁ t₂ ×ˢ Icc η Y₀ ⊆ U :=
      (prod_mono Subset.rfl (show Icc η Y₀ ⊆ Ioc 0 Y₀ from fun _ hy => ⟨hη.1.trans_le hy.1, hy.2⟩)).trans hBoxU
    -- Minimum positive gap on the North edge
    obtain ⟨t_N, htN, hMinN⟩ := isCompact_Icc.exists_isMinOn ⟨t₁, le_rfl, ht.le⟩
      ((Complex.continuous_im.comp_continuousOn
        (hzContR.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t htM => ⟨htM, ⟨hη.1.le, hη.2.le⟩⟩)).sub continuousOn_const)
    let dN : ℝ := (z_ch (t_N, η)).im - w.im
    have hdNPos : 0 < dN := sub_pos.mpr (hNorth t_N htN)
    let ε_max : ℝ := min (min dN (w.im + R_disk)) (min (w.re - (ξ_star - R_disk)) (ξ_star + R_disk - w.re))
    have hεmaxPos : 0 < ε_max := lt_min (lt_min hdNPos (by linarith [hBC.2.2.1]))
      (lt_min (by linarith [hBC.1]) (by linarith [hBC.2.1]))
    refine ⟨ε_max, hεmaxPos, fun ε hε => ?_⟩
    have hBdryN : ∀ t ∈ Icc t₁ t₂, ε ≤ ‖z_ch (t, η) - w‖ := fun t htM => by
      have h1 : dN ≤ (z_ch (t, η)).im - w.im := hMinN htM
      have h2 : ε ≤ dN := hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hIm : (z_ch (t, η) - w).im = (z_ch (t, η)).im - w.im := rfl
      exact (h2.trans h1).trans (by rw [← hIm]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hBdryS : ∀ t ∈ Icc t₁ t₂, ε ≤ ‖z_ch (t, Y₀) - w‖ := fun t htM => by
      have h1 : (z_ch (t, Y₀)).im ≤ -R_disk := by rw [hzIm]; linarith [hSouth t htM]
      have h2 : ε ≤ w.im + R_disk := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hIm : (z_ch (t, Y₀) - w).im = (z_ch (t, Y₀)).im - w.im := rfl
      exact (by linarith only [h1, h2, hIm] : ε ≤ -(z_ch (t, Y₀) - w).im).trans
        ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
    have hBdryW : ∀ y ∈ Icc η Y₀, ε ≤ ‖z_ch (t₁, y) - w‖ := fun y hyM => by
      have h1 : (z_ch (t₁, y)).re ≤ ξ_star - R_disk := by rw [hzRe]; exact hWest y ⟨hη.1.le.trans hyM.1, hyM.2⟩
      have h2 : ε ≤ w.re - (ξ_star - R_disk) := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hRe : (z_ch (t₁, y) - w).re = (z_ch (t₁, y)).re - w.re := rfl
      exact (by linarith only [h1, h2, hRe] : ε ≤ -(z_ch (t₁, y) - w).re).trans
        ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have hBdryE : ∀ y ∈ Icc η Y₀, ε ≤ ‖z_ch (t₂, y) - w‖ := fun y hyM => by
      have h1 : ξ_star + R_disk ≤ (z_ch (t₂, y)).re := by rw [hzRe]; exact hEast y ⟨hη.1.le.trans hyM.1, hyM.2⟩
      have h2 : ε ≤ ξ_star + R_disk - w.re := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hRe : (z_ch (t₂, y) - w).re = (z_ch (t₂, y)).re - w.re := rfl
      exact (by linarith only [h1, h2, hRe] : ε ≤ (z_ch (t₂, y) - w).re).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hGreen1 := green_characteristic_identity ht.le hη.2.le hε.1
      (γ := z_ch) (γt := fun p => fderiv ℝ z_ch p (1, 0)) (γy := fun p => fderiv ℝ z_ch p (0, 1))
      (γty := fun p => fderiv ℝ (fun q => fderiv ℝ z_ch q (1, 0)) p (0, 1))
      (h := fun _ => 1) (ht' := fun _ => 0) (hy' := fun _ => 0)
      (fun t htM y hyM => hztD (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun t htM y hyM => hzyD (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun t htM y hyM => hzty1 (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun t htM y hyM => hzty2 (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun _ _ _ _ => hasDerivAt_const _ _) (fun _ _ _ _ => hasDerivAt_const _ _)
      (hz2.continuousOn.mono hBoxη) (hztC.mono hBoxη) (hzyC.mono hBoxη) (hztyC.mono hBoxη)
      continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ => by ring) hBdryN hBdryS hBdryW hBdryE
    have hWind : rectLoopIntegral z_ch (fun p => fderiv ℝ z_ch p (1, 0)) (fun p => fderiv ℝ z_ch p (0, 1))
        (fun _ => 1) t₁ t₂ η Y₀ w = 1 :=
      winding_homotopy_eq_one ht hη.2
        (fun t htM => hztD (t, η) (hBoxη ⟨htM, ⟨le_rfl, hη.2.le⟩⟩))
        (fun t htM => hztD (t, Y₀) (hBoxη ⟨htM, ⟨hη.2.le, le_rfl⟩⟩))
        (fun y hyM => hzyD (t₁, y) (hBoxη ⟨⟨le_rfl, ht.le⟩, hyM⟩))
        (fun y hyM => hzyD (t₂, y) (hBoxη ⟨⟨ht.le, le_rfl⟩, hyM⟩))
        ((hztC.mono hBoxη).comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hη.2.le⟩⟩)
        ((hztC.mono hBoxη).comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨hη.2.le, le_rfl⟩⟩)
        ((hzyC.mono hBoxη).comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨le_rfl, ht.le⟩, hyM⟩)
        ((hzyC.mono hBoxη).comp (continuous_const.prodMk continuous_id).continuousOn fun y hyM => ⟨⟨ht.le, le_rfl⟩, hyM⟩)
        hNorth
        (fun t htM => by rw [hzIm]; linarith [hSouth t htM, hBC.2.2.1])
        (fun y hyM => by rw [hzRe]; exact (hWest y ⟨hη.1.le.trans hyM.1, hyM.2⟩).trans_lt hBC.1)
        (fun y hyM => by rw [hzRe]; exact hBC.2.1.trans_le (hEast y ⟨hη.1.le.trans hyM.1, hyM.2⟩))
        hw.2
    have hGreenF := green_characteristic_identity ht.le hη.2.le hε.1
      (γ := z_ch) (γt := fun p => fderiv ℝ z_ch p (1, 0)) (γy := fun p => fderiv ℝ z_ch p (0, 1))
      (γty := fun p => fderiv ℝ (fun q => fderiv ℝ z_ch q (1, 0)) p (0, 1))
      (h := f_ch) (ht' := fun p => fderiv ℝ f_ch p (1, 0)) (hy' := fun p => fderiv ℝ f_ch p (0, 1))
      (fun t htM y hyM => hztD (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun t htM y hyM => hzyD (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun t htM y hyM => hzty1 (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun t htM y hyM => hzty2 (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun t htM y hyM => hftD (t, y) (hBoxη ⟨htM, hyM⟩))
      (fun t htM y hyM => hfyD (t, y) (hBoxη ⟨htM, hyM⟩))
      (hz2.continuousOn.mono hBoxη) (hztC.mono hBoxη) (hzyC.mono hBoxη) (hztyC.mono hBoxη)
      (hf2.continuousOn.mono hBoxη) (hftC.mono hBoxη) (hfyC.mono hBoxη)
      (fun p hp => hWedge p (hBoxη hp)) hBdryN hBdryS hBdryW hBdryE
    constructor
    · rw [hWind] at hGreen1
      have hSimp : (1 : ℂ) = Complex.ofReal (∫ t in t₁..t₂, ∫ y in η..Y₀, W_wt ε w (t, y)) := by
        rw [hGreen1]
        have hEqInt : (∫ t in t₁..t₂, ∫ y in η..Y₀,
            (1 : ℂ) * (((radialBump ε (z_ch (t, y) - w)) *
              ((fderiv ℝ z_ch (t, y) (1, 0)).re * (fderiv ℝ z_ch (t, y) (0, 1)).im -
               (fderiv ℝ z_ch (t, y) (1, 0)).im * (fderiv ℝ z_ch (t, y) (0, 1)).re) : ℝ) : ℂ)) =
            -(∫ t in t₁..t₂, ∫ y in η..Y₀, Complex.ofReal (W_wt ε w (t, y))) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t htM => ?_
          rw [uIcc_of_le ht.le] at htM
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun y hyM => ?_
          rw [uIcc_of_le hη.2.le] at hyM
          rw [one_mul, hDetEq (t, y) (hBoxη ⟨htM, hyM⟩)]
          dsimp only [W_wt]; simp only [mul_neg, Complex.ofReal_neg]; rfl
        rw [hEqInt, neg_neg]
        simp_rw [intervalIntegral.integral_ofReal]
      exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using hSimp.symm)
    · rw [hGreenF, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t htM => ?_
      rw [uIcc_of_le ht.le] at htM
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y hyM => ?_
      rw [uIcc_of_le hη.2.le] at hyM
      rw [hDetEq (t, y) (hBoxη ⟨htM, hyM⟩)]
      dsimp only [W_wt]; simp only [mul_neg, Complex.ofReal_neg, neg_neg]; rfl
  -- Define `F_lower` on `W` via any admissible `η` (`Classical.choose`) and verify `η`-independence!
  have hEtaIndep {w : ℂ} (hw : w ∈ W) {η₁ η₂ : ℝ} (hη₁ : η₁ ∈ Ioo 0 Y₀) (hη₂ : η₂ ∈ Ioo 0 Y₀)
      (hN1 : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 η₁, w.im / 2 < (z_ch (t, y)).im)
      (hN2 : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 η₂, w.im / 2 < (z_ch (t, y)).im) :
      rectLoopIntegral z_ch (fun p => fderiv ℝ z_ch p (1, 0)) (fun p => fderiv ℝ z_ch p (0, 1)) f_ch t₁ t₂ η₁ Y₀ w =
      rectLoopIntegral z_ch (fun p => fderiv ℝ z_ch p (1, 0)) (fun p => fderiv ℝ z_ch p (0, 1)) f_ch t₁ t₂ η₂ Y₀ w := by
    obtain ⟨ε₁, hε₁Pos, hR1⟩ := hGreenRep hw hη₁ (fun t htM => lt_trans (by linarith [hw.2]) (hN1 t htM η₁ ⟨hη₁.1.le, le_rfl⟩))
    obtain ⟨ε₂, hε₂Pos, hR2⟩ := hGreenRep hw hη₂ (fun t htM => lt_trans (by linarith [hw.2]) (hN2 t htM η₂ ⟨hη₂.1.le, le_rfl⟩))
    let ε : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (-w.im / 4)
    have hεPos : 0 < ε := lt_min (lt_min (half_pos hε₁Pos) (half_pos hε₂Pos)) (by linarith [hw.2])
    have h1 := (hR1 ε ⟨hεPos, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁Pos))⟩).2
    have h2 := (hR2 ε ⟨hεPos, (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₂Pos))⟩).2
    rw [h1, h2]
    refine intervalIntegral.integral_congr fun t htM => ?_
    rw [uIcc_of_le ht.le] at htM
    -- The integrand vanishes identically on `y ∈ [min η₁ η₂, max η₁ η₂]` because `(z_ch(t, y)).im > w.im / 2`!
    have hVanish {a b : ℝ} (ha : a ∈ Ioo 0 Y₀) (hb : b ∈ Ioo 0 Y₀) (hab : a ≤ b)
        (hNb : ∀ y ∈ Icc 0 b, w.im / 2 < (z_ch (t, y)).im) :
        (∫ y in a..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)) =
        ∫ y in b..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ) := by
      have hC : ContinuousOn (fun y => f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)) (Icc a Y₀) := by
        have hSub : Icc a Y₀ ⊆ Ioc 0 Y₀ := fun y hy => ⟨ha.1.trans_le hy.1, hy.2⟩
        have hU' : ∀ y ∈ Icc a Y₀, (t, y) ∈ U := fun y hy => hBoxU ⟨htM, hSub hy⟩
        have hMap : MapsTo (fun y : ℝ => (t,y)) (Icc a Y₀) R_full :=
          fun y hy => ⟨htM, ⟨ha.1.le.trans hy.1, hy.2⟩⟩
        refine (hfContR.comp (continuous_const.prodMk continuous_id).continuousOn hMap).mul (Complex.continuous_ofReal.comp_continuousOn ?_)
        refine ((continuous_radialBump ε).comp_continuousOn
          ((hzContR.comp (continuous_const.prodMk continuous_id).continuousOn hMap).sub continuousOn_const)).mul ?_
        refine (continuousOn_const.mul ((hρCont.comp (continuous_const.prodMk continuous_id).continuousOn
          hMap).pow 2)).mul ?_
        exact ((hzyC.comp (continuous_const.prodMk continuous_id).continuousOn hU').norm).pow 2
      have hI1 : IntervalIntegrable (fun y => f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)) volume a b := by
        have hC' := hC.mono (Icc_subset_Icc le_rfl hb.2.le)
        rw [← uIcc_of_le hab] at hC'; exact hC'.intervalIntegrable
      have hI2 : IntervalIntegrable (fun y => f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)) volume b Y₀ := by
        have hC' := hC.mono (Icc_subset_Icc hab le_rfl)
        rw [← uIcc_of_le hb.2.le] at hC'; exact hC'.intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      have hZ : (∫ y in a..b, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun y hy => ?_, intervalIntegral.integral_zero]
        rw [uIcc_of_le hab] at hy
        have hImGt := hNb y ⟨ha.1.le.trans hy.1, hy.2⟩
        have hDist : ε ≤ ‖z_ch (t, y) - w‖ := by
          have h1 : ε ≤ -w.im / 4 := min_le_right _ _
          have h2 : -w.im / 4 ≤ (z_ch (t, y) - w).im := by
            have hIm : (z_ch (t, y) - w).im = (z_ch (t, y)).im - w.im := rfl
            rw [hIm]; linarith [hw.2]
          exact (h1.trans h2).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        simp [W_wt, radialBump_eq_zero_of_ge hεPos hDist]
      rw [hZ, zero_add]
    rcases le_total η₁ η₂ with hLe | hGe
    · exact hVanish hη₁ hη₂ hLe (hN2 t htM)
    · exact (hVanish hη₂ hη₁ hGe (hN1 t htM)).symm
  let F_lower : ℂ → ℂ := fun w =>
    if hw : w ∈ W then
      rectLoopIntegral z_ch (fun p => fderiv ℝ z_ch p (1, 0)) (fun p => fderiv ℝ z_ch p (0, 1)) f_ch
        t₁ t₂ (Classical.choose (hExistsEta hw)) Y₀ w
    else 0
  have hFLowerEq {w : ℂ} (hw : w ∈ W) {η : ℝ} (hη : η ∈ Ioo 0 Y₀)
      (hN : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 η, w.im / 2 < (z_ch (t, y)).im) :
      F_lower w = rectLoopIntegral z_ch (fun p => fderiv ℝ z_ch p (1, 0)) (fun p => fderiv ℝ z_ch p (0, 1)) f_ch t₁ t₂ η Y₀ w := by
    dsimp only [F_lower]
    rw [dif_pos hw]
    exact hEtaIndep hw (Classical.choose_spec (hExistsEta hw)).1 hη
      (Classical.choose_spec (hExistsEta hw)).2 hN
  -- 1. Holomorphicity of `F_lower` on `W`!
  have hWOpen : IsOpen W := Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hFLowerDiff : DifferentiableOn ℂ F_lower W := by
    intro w₀ hw₀
    obtain ⟨η₀, hη₀Ioo, hη₀N⟩ := hExistsEta hw₀
    have hBC := hBallCoords hw₀.1
    -- For `w` close to `w₀`, `w.im / 2 < (z_ch(t, y)).im` STILL holds on `[t₁, t₂] × [0, η₀]`!
    obtain ⟨p_min, hp_min, hMin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ⟨(t₁, 0), ⟨le_rfl, ht.le⟩, ⟨le_rfl, hη₀Ioo.1.le⟩⟩
      (Complex.continuous_im.comp_continuousOn (hzContR.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hη₀Ioo.2.le))))
    have hGapPos : 0 < (z_ch p_min).im - w₀.im / 2 := sub_pos.mpr (hη₀N p_min.1 hp_min.1 p_min.2 hp_min.2)
    have hNbhd : {w : ℂ | w ∈ W ∧ w.im / 2 < (z_ch p_min).im} ∈ 𝓝 w₀ :=
      (hWOpen.inter (isOpen_lt (Complex.continuous_im.div_const 2) continuous_const)).mem_nhds ⟨hw₀, sub_pos.mp hGapPos⟩
    have hEvEq : F_lower =ᶠ[𝓝 w₀]
        rectLoopIntegral z_ch (fun p => fderiv ℝ z_ch p (1, 0)) (fun p => fderiv ℝ z_ch p (0, 1)) f_ch t₁ t₂ η₀ Y₀ := by
      filter_upwards [hNbhd] with w ⟨hwW, hwGap⟩
      exact hFLowerEq hwW hη₀Ioo fun t htM y hyM => hwGap.trans_le (hMin ⟨htM, hyM⟩)
    have hBoxη : Icc t₁ t₂ ×ˢ Icc η₀ Y₀ ⊆ U :=
      (prod_mono Subset.rfl (show Icc η₀ Y₀ ⊆ Ioc 0 Y₀ from fun _ hy => ⟨hη₀Ioo.1.trans_le hy.1, hy.2⟩)).trans hBoxU
    have hDiffAt : DifferentiableAt ℂ
        (rectLoopIntegral z_ch (fun p => fderiv ℝ z_ch p (1, 0)) (fun p => fderiv ℝ z_ch p (0, 1)) f_ch t₁ t₂ η₀ Y₀) w₀ :=
      rectLoopIntegral_differentiableAt ht.le hη₀Ioo.2.le
        (hz2.continuousOn.mono hBoxη) (hztC.mono hBoxη) (hzyC.mono hBoxη) (hf2.continuousOn.mono hBoxη)
        (fun t htM hEq => by have := hη₀N t htM η₀ ⟨hη₀Ioo.1.le, le_rfl⟩; rw [hEq] at this; linarith [hw₀.2])
        (fun t htM hEq => by have hS := hSouth t htM; have hIm := congrArg Complex.im hEq; rw [hzIm] at hIm; linarith [hBC.2.2.1])
        (fun y hyM hEq => by have hW' := hWest y ⟨hη₀Ioo.1.le.trans hyM.1, hyM.2⟩; have hRe := congrArg Complex.re hEq; rw [hzRe] at hRe; linarith [hBC.1])
        (fun y hyM hEq => by have hE' := hEast y ⟨hη₀Ioo.1.le.trans hyM.1, hyM.2⟩; have hRe := congrArg Complex.re hEq; rw [hzRe] at hRe; linarith [hBC.2.1])
    exact (hDiffAt.congr_of_eventuallyEq hEvEq).differentiableWithinAt
  -- 2. Uniform sup-norm bound `‖F_lower w‖ ≤ M_f` on `W`!
  have hFLowerBound : ∀ w ∈ W, ‖F_lower w‖ ≤ M_f := by
    intro w hw
    obtain ⟨η, hηIoo, hηN⟩ := hExistsEta hw
    rw [hFLowerEq hw hηIoo hηN]
    obtain ⟨ε_max, hεmaxPos, hRep⟩ := hGreenRep hw hηIoo
      (fun t htM => lt_trans (by linarith [hw.2]) (hηN t htM η ⟨hηIoo.1.le, le_rfl⟩))
    let ε : ℝ := ε_max / 2
    have hεPos : 0 < ε := half_pos hεmaxPos
    obtain ⟨hMass1, hFRep⟩ := hRep ε ⟨hεPos, half_lt_self hεmaxPos⟩
    rw [hFRep]
    have hWNN (p : ℝ × ℝ) : 0 ≤ W_wt ε w p := mul_nonneg (radialBump_nonneg hεPos _) (by positivity)
    have hBoxη : Icc t₁ t₂ ×ˢ Icc η Y₀ ⊆ U :=
      (prod_mono Subset.rfl (show Icc η Y₀ ⊆ Ioc 0 Y₀ from fun _ hy => ⟨hηIoo.1.trans_le hy.1, hy.2⟩)).trans hBoxU
    have hWCont : ContinuousOn (W_wt ε w) (Icc t₁ t₂ ×ˢ Icc η Y₀) :=
      ((continuous_radialBump ε).comp_continuousOn ((hz2.continuousOn.mono hBoxη).sub continuousOn_const)).mul
        ((continuousOn_const.mul ((hρCont.mono (prod_mono Subset.rfl (Icc_subset_Icc hηIoo.1.le le_rfl))).pow 2)).mul
          ((hzyC.mono hBoxη).norm.pow 2))
    have hEst1 : ‖∫ t in t₁..t₂, ∫ y in η..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)‖ ≤
        ∫ t in t₁..t₂, ‖∫ y in η..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.le
    refine hEst1.trans ?_
    have hInner (t : ℝ) (htM : t ∈ Icc t₁ t₂) :
        ‖∫ y in η..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)‖ ≤ M_f * ∫ y in η..Y₀, W_wt ε w (t, y) := by
      have hNormY := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := η) (b := Y₀) hηIoo.2.le
        (f := fun y => f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ))
      refine hNormY.trans ?_
      rw [← intervalIntegral.integral_const_mul]
      have hCW : ContinuousOn (fun y => W_wt ε w (t, y)) (Icc η Y₀) :=
        hWCont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htM, hy⟩
      have hMap : MapsTo (fun y : ℝ => (t,y)) (Icc η Y₀) R_full :=
        fun y hy => ⟨htM, ⟨hηIoo.1.le.trans hy.1, hy.2⟩⟩
      have hCF : ContinuousOn (fun y => ‖f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)‖) (Icc η Y₀) :=
        ((hfContR.comp (continuous_const.prodMk continuous_id).continuousOn hMap).mul
          (Complex.continuous_ofReal.comp_continuousOn hCW)).norm
      refine intervalIntegral.integral_mono_on hηIoo.2.le
        (by rw [← uIcc_of_le hηIoo.2.le] at hCF; exact hCF.intervalIntegrable)
        (by rw [← uIcc_of_le hηIoo.2.le] at hCW; exact (continuousOn_const.mul hCW).intervalIntegrable)
        fun y hy => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWNN (t, y))]
      exact mul_le_mul_of_nonneg_right (hBound (t, y) ⟨htM, ⟨hηIoo.1.le.trans hy.1, hy.2⟩⟩) (hWNN (t, y))
    have hContLHS : ContinuousOn (fun t => ‖∫ y in η..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)‖) (Icc t₁ t₂) := by
      have hFC : ContinuousOn (fun p => f_ch p * ((W_wt ε w p : ℝ) : ℂ)) (Icc t₁ t₂ ×ˢ Icc η Y₀) :=
        (hf2.continuousOn.mono hBoxη).mul (Complex.continuous_ofReal.comp_continuousOn hWCont)
      exact (continuousOn_parametric_intervalIntegral hFC ht.le hηIoo.2.le).norm
    have hContRHS : ContinuousOn (fun t => M_f * ∫ y in η..Y₀, W_wt ε w (t, y)) (Icc t₁ t₂) := by
      have hCont := continuousOn_parametric_intervalIntegral hWCont ht.le hηIoo.2.le
      exact (continuousOn_const (c := M_f)).mul hCont
    calc (∫ t in t₁..t₂, ‖∫ y in η..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)‖)
        ≤ ∫ t in t₁..t₂, M_f * ∫ y in η..Y₀, W_wt ε w (t, y) :=
          intervalIntegral.integral_mono_on ht.le
            (by rw [← uIcc_of_le ht.le] at hContLHS; exact hContLHS.intervalIntegrable)
            (by rw [← uIcc_of_le ht.le] at hContRHS; exact hContRHS.intervalIntegrable) hInner
      _ = M_f * ∫ t in t₁..t₂, ∫ y in η..Y₀, W_wt ε w (t, y) := intervalIntegral.integral_const_mul _ _
      _ = M_f := by rw [hMass1, mul_one]
  -- 3. Real boundary values: `ξ_edge` maps `[t₁, t₂]` bijectively onto a range covering `(ξ_star - R_disk, ξ_star + R_disk)`,
  --    and `F_lower w → (u (t_ξ, 0) : ℂ)` as `w ∈ W → (ξ : ℂ)`!
  have hEdgeCont : ContinuousOn ξ_edge (Icc t₁ t₂) :=
    (hGCont.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hY0.le⟩⟩).sub
      ((continuousOn_id.sub continuousOn_const).mul
        (huCont.comp (continuous_id.prodMk continuous_const).continuousOn fun t htM => ⟨htM, ⟨le_rfl, hY0.le⟩⟩))
  have hEdgeSurj : ∀ ξ ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk), ∃ t ∈ Ioo t₁ t₂, ξ_edge t = ξ := by
    intro ξ hξ
    have hLo : ξ_edge t₁ ≤ ξ := (hWest 0 ⟨le_rfl, hY0.le⟩).trans hξ.1.le
    have hHi : ξ ≤ ξ_edge t₂ := hξ.2.le.trans (hEast 0 ⟨le_rfl, hY0.le⟩)
    obtain ⟨t, htM, htEq⟩ := intermediate_value_Icc ht.le hEdgeCont ⟨hLo, hHi⟩
    have hNe1 : t ≠ t₁ := fun h => by
      have := hWest 0 ⟨le_rfl, hY0.le⟩; rw [h] at htEq; linarith [hξ.1]
    have hNe2 : t ≠ t₂ := fun h => by
      have := hEast 0 ⟨le_rfl, hY0.le⟩; rw [h] at htEq; linarith [hξ.2]
    exact ⟨t, ⟨lt_of_le_of_ne htM.1 (Ne.symm hNe1), lt_of_le_of_ne htM.2 hNe2⟩, htEq⟩
  let g_bdry : ℝ → ℝ := fun ξ =>
    if h : ξ ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk) then
      u (Classical.choose (hEdgeSurj ξ h), 0)
    else 0
  have hgBdryEq (t : ℝ) (htM : t ∈ Icc t₁ t₂) (hMem : ξ_edge t ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk)) :
      g_bdry (ξ_edge t) = u (t, 0) := by
    dsimp only [g_bdry]; rw [dif_pos hMem]
    have hSpec := Classical.choose_spec (hEdgeSurj (ξ_edge t) hMem)
    have hEqT : Classical.choose (hEdgeSurj (ξ_edge t) hMem) = t :=
      hEdgeMono.injOn (Ioo_subset_Icc_self hSpec.1) htM hSpec.2
    rw [hEqT]
  -- Define `F_half` on `{w ∈ Metric.ball (ξ_star : ℂ) R_disk | w.im ≤ 0}` and prove continuity!
  let F_half : ℂ → ℂ := fun w => if w.im < 0 then F_lower w else (g_bdry w.re : ℂ)
  have hBdryLimit (ξ : ℝ) (hξ : ξ ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk)) :
      Tendsto F_lower (𝓝[W] (ξ : ℂ)) (𝓝 (g_bdry ξ : ℂ)) := by
    obtain ⟨t_ξ, htξIoo, htξEq⟩ := hEdgeSurj ξ hξ
    have hgbEq : g_bdry ξ = u (t_ξ, 0) := by
      rw [← htξEq]; exact hgBdryEq t_ξ (Ioo_subset_Icc_self htξIoo) (htξEq.symm ▸ hξ)
    have hfVal : f_ch (t_ξ, 0) = (g_bdry ξ : ℂ) := by
      rw [hgbEq]; dsimp only [f_ch]; rw [hρZero t_ξ (Ioo_subset_Icc_self htξIoo)]; simp
    rw [← hfVal, Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    -- Continuity of `f_ch` at `(t_ξ, 0)` within `R_full`
    have hfCAt := hfContR (t_ξ, 0) ⟨Ioo_subset_Icc_self htξIoo, ⟨le_rfl, hY0.le⟩⟩
    rw [Metric.continuousWithinAt_iff] at hfCAt
    obtain ⟨r, hrPos, hr⟩ := hfCAt (δ / 2) (half_pos hδ)
    -- Compact complement `K_out = {p ∈ R_full | r ≤ dist p (t_ξ, 0)}` stays away from `(ξ : ℂ)`!
    let K_out : Set (ℝ × ℝ) := {p ∈ R_full | r ≤ dist p (t_ξ, 0)}
    have hKoutClosed : IsClosed K_out := by
      have hC : Continuous (fun p : ℝ × ℝ => dist p (t_ξ, 0)) := continuous_id.dist continuous_const
      exact (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_const hC)
    have hKoutCompact : IsCompact K_out := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKoutClosed fun _ h => h.1
    have hOutPos : ∃ d > 0, ∀ p ∈ K_out, d ≤ ‖z_ch p - (ξ : ℂ)‖ := by
      by_cases hNon : K_out.Nonempty
      · have hKoutSub : K_out ⊆ R_full := fun _ h => h.1
        obtain ⟨p_m, hp_m, hMin⟩ := hKoutCompact.exists_isMinOn hNon
          ((hzContR.mono hKoutSub).sub continuousOn_const).norm
        refine ⟨‖z_ch p_m - (ξ : ℂ)‖, norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq => ?_), fun p hp => hMin hp⟩
        by_cases hy0 : p_m.2 = 0
        · have hTop : z_ch (p_m.1, 0) = (ξ_edge p_m.1 : ℂ) := hzTop p_m.1 hp_m.1.1
          have hEqR : ξ_edge p_m.1 = ξ_edge t_ξ := by
            have h1 : z_ch (p_m.1, 0) = (ξ : ℂ) := by rwa [← hy0]
            rw [hTop] at h1
            exact (Complex.ofReal_injective h1).trans htξEq.symm
          have htEq : p_m.1 = t_ξ := hEdgeMono.injOn hp_m.1.1 (Ioo_subset_Icc_self htξIoo) hEqR
          have hpEq : p_m = (t_ξ, 0) := Prod.ext htEq hy0
          have := hp_m.2; rw [hpEq, dist_self] at this; linarith
        · have hyPos : 0 < p_m.2 := lt_of_le_of_ne hp_m.1.2.1 (Ne.symm hy0)
          have hIm := congrArg Complex.im hEq
          rw [hzIm, Complex.ofReal_im] at hIm
          have hρP : 0 < ρ p_m := hρPosU p_m (hBoxU ⟨hp_m.1.1, ⟨hyPos, hp_m.1.2.2⟩⟩)
          have htP : 0 < p_m.1 - t₀ := by linarith [hp_m.1.1.1]
          have hProdP : 0 < Real.pi * (p_m.1 - t₀) * ρ p_m := by positivity
          linarith only [hIm, hProdP]
      · exact ⟨1, zero_lt_one, fun p hp => absurd ⟨p, hp⟩ hNon⟩
    obtain ⟨d, hdPos, hdLe⟩ := hOutPos
    refine ⟨d / 2, half_pos hdPos, fun w hwW hwDist => ?_⟩
    rw [dist_eq_norm] at hwDist ⊢
    obtain ⟨η, hηIoo, hηN⟩ := hExistsEta hwW
    rw [hFLowerEq hwW hηIoo hηN]
    obtain ⟨ε_max, hεmaxPos, hRep⟩ := hGreenRep hwW hηIoo
      (fun t htM => lt_trans (by linarith [hwW.2]) (hηN t htM η ⟨hηIoo.1.le, le_rfl⟩))
    let ε : ℝ := min (ε_max / 2) (d / 4)
    have hεPos : 0 < ε := lt_min (half_pos hεmaxPos) (by positivity)
    obtain ⟨hMass1, hFRep⟩ := hRep ε ⟨hεPos, (min_le_left _ _).trans_lt (half_lt_self hεmaxPos)⟩
    rw [hFRep]
    have hWNN (p : ℝ × ℝ) : 0 ≤ W_wt ε w p := mul_nonneg (radialBump_nonneg hεPos _) (by positivity)
    have hBoxη : Icc t₁ t₂ ×ˢ Icc η Y₀ ⊆ U :=
      (prod_mono Subset.rfl (show Icc η Y₀ ⊆ Ioc 0 Y₀ from fun _ hy => ⟨hηIoo.1.trans_le hy.1, hy.2⟩)).trans hBoxU
    have hWCont : ContinuousOn (W_wt ε w) (Icc t₁ t₂ ×ˢ Icc η Y₀) :=
      ((continuous_radialBump ε).comp_continuousOn ((hz2.continuousOn.mono hBoxη).sub continuousOn_const)).mul
        ((continuousOn_const.mul ((hρCont.mono (prod_mono Subset.rfl (Icc_subset_Icc hηIoo.1.le le_rfl))).pow 2)).mul
          ((hzyC.mono hBoxη).norm.pow 2))
    have hSub : (∫ t in t₁..t₂, ∫ y in η..Y₀, f_ch (t, y) * ((W_wt ε w (t, y) : ℝ) : ℂ)) - f_ch (t_ξ, 0) =
        ∫ t in t₁..t₂, ∫ y in η..Y₀, (f_ch (t, y) - f_ch (t_ξ, 0)) * ((W_wt ε w (t, y) : ℝ) : ℂ) := by
      have hCst : f_ch (t_ξ, 0) = ∫ t in t₁..t₂, ∫ y in η..Y₀, f_ch (t_ξ, 0) * ((W_wt ε w (t, y) : ℝ) : ℂ) := by
        have h1 : (∫ t in t₁..t₂, ∫ y in η..Y₀, f_ch (t_ξ, 0) * Complex.ofReal (W_wt ε w (t, y))) =
            f_ch (t_ξ, 0) * Complex.ofReal (∫ t in t₁..t₂, ∫ y in η..Y₀, W_wt ε w (t, y)) := by
          simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
        rw [h1, hMass1, Complex.ofReal_one, mul_one]
      conv_lhs => rw [hCst]
      have hC1 : ContinuousOn (fun p => f_ch p * ((W_wt ε w p : ℝ) : ℂ)) (Icc t₁ t₂ ×ˢ Icc η Y₀) :=
        (hf2.continuousOn.mono hBoxη).mul (Complex.continuous_ofReal.comp_continuousOn hWCont)
      have hC2 : ContinuousOn (fun p => f_ch (t_ξ, 0) * ((W_wt ε w p : ℝ) : ℂ)) (Icc t₁ t₂ ×ˢ Icc η Y₀) :=
        continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hWCont)
      have hI1 := continuousOn_parametric_intervalIntegral hC1 ht.le hηIoo.2.le
      have hI2 := continuousOn_parametric_intervalIntegral hC2 ht.le hηIoo.2.le
      rw [← intervalIntegral.integral_sub (by rw [← uIcc_of_le ht.le] at hI1; exact hI1.intervalIntegrable)
        (by rw [← uIcc_of_le ht.le] at hI2; exact hI2.intervalIntegrable)]
      refine intervalIntegral.integral_congr fun t htM => ?_
      rw [uIcc_of_le ht.le] at htM
      have hS1 := hC1.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htM, hy⟩
      have hS2 := hC2.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htM, hy⟩
      rw [← intervalIntegral.integral_sub (by rw [← uIcc_of_le hηIoo.2.le] at hS1; exact hS1.intervalIntegrable)
        (by rw [← uIcc_of_le hηIoo.2.le] at hS2; exact hS2.intervalIntegrable)]
      refine intervalIntegral.integral_congr fun y _ => by ring
    rw [hSub]
    -- Pointwise bound: wherever `W_wt ε w (t, y) ≠ 0`, `‖z_ch - w‖ < ε ≤ d / 4`, so `(t, y) ∉ K_out`, so `‖f_ch - f_ch(t_ξ, 0)‖ ≤ δ / 2`!
    have hPt (p : ℝ × ℝ) (hp : p ∈ Icc t₁ t₂ ×ˢ Icc η Y₀) :
        ‖(f_ch p - f_ch (t_ξ, 0)) * ((W_wt ε w p : ℝ) : ℂ)‖ ≤ (δ / 2) * W_wt ε w p := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWNN p)]
      by_cases hFar : ε ≤ ‖z_ch p - w‖
      · have hZ : W_wt ε w p = 0 := by dsimp only [W_wt]; rw [radialBump_eq_zero_of_ge hεPos hFar, zero_mul]
        rw [hZ, mul_zero, mul_zero]
      · push_neg at hFar
        have hpR : p ∈ R_full := ⟨hp.1, ⟨hηIoo.1.le.trans hp.2.1, hp.2.2⟩⟩
        have hNotOut : p ∉ K_out := fun hpK => by
          have h1 := hdLe p hpK
          have hTri : ‖z_ch p - (ξ : ℂ)‖ ≤ ‖z_ch p - w‖ + ‖w - (ξ : ℂ)‖ := by
            have hEq : z_ch p - (ξ : ℂ) = (z_ch p - w) + (w - (ξ : ℂ)) := by ring
            rw [hEq]; exact norm_add_le _ _
          have hε4 : ε ≤ d / 4 := min_le_right _ _
          linarith only [h1, hTri, hFar, hwDist, hε4, hdPos]
        have hDistR : dist p (t_ξ, 0) < r := by
          by_contra hGe; push_neg at hGe; exact hNotOut ⟨hpR, hGe⟩
        have hClose := hr hpR hDistR
        rw [dist_eq_norm] at hClose
        exact mul_le_mul_of_nonneg_right hClose.le (hWNN p)
    have hEst : ‖∫ t in t₁..t₂, ∫ y in η..Y₀, (f_ch (t, y) - f_ch (t_ξ, 0)) * ((W_wt ε w (t, y) : ℝ) : ℂ)‖ ≤ δ / 2 := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans ?_
      have hCSub : ContinuousOn (fun p => (f_ch p - f_ch (t_ξ, 0)) * ((W_wt ε w p : ℝ) : ℂ)) (Icc t₁ t₂ ×ˢ Icc η Y₀) :=
        ((hf2.continuousOn.mono hBoxη).sub continuousOn_const).mul (Complex.continuous_ofReal.comp_continuousOn hWCont)
      have hLHS := (continuousOn_parametric_intervalIntegral hCSub ht.le hηIoo.2.le).norm
      have hRHS : ContinuousOn (fun t => (δ / 2) * ∫ y in η..Y₀, W_wt ε w (t, y)) (Icc t₁ t₂) :=
        (continuousOn_const (c := δ / 2)).mul (continuousOn_parametric_intervalIntegral hWCont ht.le hηIoo.2.le)
      calc (∫ t in t₁..t₂, ‖∫ y in η..Y₀, (f_ch (t, y) - f_ch (t_ξ, 0)) * ((W_wt ε w (t, y) : ℝ) : ℂ)‖)
          ≤ ∫ t in t₁..t₂, (δ / 2) * ∫ y in η..Y₀, W_wt ε w (t, y) := by
            refine intervalIntegral.integral_mono_on ht.le
              (by rw [← uIcc_of_le ht.le] at hLHS; exact hLHS.intervalIntegrable)
              (by rw [← uIcc_of_le ht.le] at hRHS; exact hRHS.intervalIntegrable) fun t htM => ?_
            refine (intervalIntegral.norm_integral_le_integral_norm hηIoo.2.le).trans ?_
            rw [← intervalIntegral.integral_const_mul]
            have hMap : MapsTo (fun y : ℝ => (t, y)) (Icc η Y₀) (Icc t₁ t₂ ×ˢ Icc η Y₀) :=
              fun y hy => ⟨htM, hy⟩
            have hProd : ContinuousOn (fun y : ℝ => (t, y)) (Icc η Y₀) :=
              (continuous_const.prodMk continuous_id).continuousOn
            have hS1 := (hCSub.comp hProd hMap).norm
            have hS2 : ContinuousOn (fun y => (δ / 2) * W_wt ε w (t, y)) (Icc η Y₀) :=
              (continuousOn_const (c := δ / 2)).mul (hWCont.comp hProd hMap)
            exact intervalIntegral.integral_mono_on hηIoo.2.le
              (by rw [← uIcc_of_le hηIoo.2.le] at hS1; exact hS1.intervalIntegrable)
              (by rw [← uIcc_of_le hηIoo.2.le] at hS2; exact hS2.intervalIntegrable)
              fun y hy => hPt (t, y) ⟨htM, hy⟩
        _ = (δ / 2) * ∫ t in t₁..t₂, ∫ y in η..Y₀, W_wt ε w (t, y) := intervalIntegral.integral_const_mul _ _
        _ = δ / 2 := by rw [hMass1, mul_one]
    exact hEst.trans_lt (half_lt_self hδ)
  -- Continuity of `g_bdry` on `(ξ_star - R_disk, ξ_star + R_disk)` (since `ξ_edge⁻¹` is continuous!)
  have hgBdryCont : ContinuousOn g_bdry (Ioo (ξ_star - R_disk) (ξ_star + R_disk)) := by
    intro ξ₀ hξ₀
    obtain ⟨t₀', ht₀'Ioo, ht₀'Eq⟩ := hEdgeSurj ξ₀ hξ₀
    have hgb0 : g_bdry ξ₀ = u (t₀', 0) := by
      rw [← ht₀'Eq]; exact hgBdryEq t₀' (Ioo_subset_Icc_self ht₀'Ioo) (ht₀'Eq.symm ▸ hξ₀)
    rw [Metric.continuousWithinAt_iff, hgb0]
    intro δ hδ
    have huAt : ContinuousAt (fun t => u (t, 0)) t₀' :=
      (huCont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t htM => ⟨htM, ⟨le_rfl, hY0.le⟩⟩).continuousAt (Icc_mem_nhds ht₀'Ioo.1 ht₀'Ioo.2)
    obtain ⟨η_t, hηtPos, hηt⟩ := Metric.continuousAt_iff.mp huAt δ hδ
    let a_t : ℝ := max t₁ (t₀' - η_t / 2)
    let b_t : ℝ := min t₂ (t₀' + η_t / 2)
    have haLt : a_t < t₀' := max_lt ht₀'Ioo.1 (by linarith)
    have htLtB : t₀' < b_t := lt_min ht₀'Ioo.2 (by linarith)
    have haIcc : a_t ∈ Icc t₁ t₂ := ⟨le_max_left _ _, haLt.le.trans ht₀'Ioo.2.le⟩
    have hbIcc : b_t ∈ Icc t₁ t₂ := ⟨ht₀'Ioo.1.le.trans htLtB.le, min_le_left _ _⟩
    have hξLo : ξ_edge a_t < ξ₀ := by rw [← ht₀'Eq]; exact hEdgeMono haIcc (Ioo_subset_Icc_self ht₀'Ioo) haLt
    have hξHi : ξ₀ < ξ_edge b_t := by rw [← ht₀'Eq]; exact hEdgeMono (Ioo_subset_Icc_self ht₀'Ioo) hbIcc htLtB
    let r_ξ : ℝ := min (ξ₀ - ξ_edge a_t) (ξ_edge b_t - ξ₀)
    have hrξPos : 0 < r_ξ := lt_min (sub_pos.mpr hξLo) (sub_pos.mpr hξHi)
    refine ⟨r_ξ, hrξPos, fun ξ hξ hDist => ?_⟩
    obtain ⟨t, htIoo, htEq⟩ := hEdgeSurj ξ hξ
    have hgbT : g_bdry ξ = u (t, 0) := by
      rw [← htEq]; exact hgBdryEq t (Ioo_subset_Icc_self htIoo) (htEq.symm ▸ hξ)
    rw [hgbT]
    have hξBounds : ξ_edge a_t < ξ ∧ ξ < ξ_edge b_t := by
      rw [Real.dist_eq, abs_lt] at hDist
      exact ⟨by linarith [hDist.1, min_le_left (ξ₀ - ξ_edge a_t) (ξ_edge b_t - ξ₀)],
        by linarith [hDist.2, min_le_right (ξ₀ - ξ_edge a_t) (ξ_edge b_t - ξ₀)]⟩
    have haLtT : a_t < t := by
      by_contra hGe; push_neg at hGe
      have := hEdgeMono.monotoneOn (Ioo_subset_Icc_self htIoo) haIcc hGe
      linarith only [this, htEq, hξBounds.1]
    have htLtB' : t < b_t := by
      by_contra hGe; push_neg at hGe
      have := hEdgeMono.monotoneOn hbIcc (Ioo_subset_Icc_self htIoo) hGe
      linarith only [this, htEq, hξBounds.2]
    have htDist : dist t t₀' < η_t := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right t₁ (t₀' - η_t / 2), haLtT],
        by linarith [min_le_right t₂ (t₀' + η_t / 2), htLtB']⟩
    exact hηt htDist
  -- 4. Apply `schwarzReflection_disk` to `F_half`!
  let S_half : Set ℂ := {w ∈ Metric.ball (ξ_star : ℂ) R_disk | w.im ≤ 0}
  have hFHalfCont : ContinuousOn F_half S_half := by
    intro w₀ hw₀
    by_cases hNeg : w₀.im < 0
    · have hEv : F_half =ᶠ[𝓝 w₀] F_lower :=
        Filter.eventually_of_mem ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hNeg)
          fun w hw => if_pos hw
      exact ((hFLowerDiff.continuousOn.continuousAt (hWOpen.mem_nhds ⟨hw₀.1, hNeg⟩)).congr_of_eventuallyEq hEv).continuousWithinAt
    · have hIm0 : w₀.im = 0 := le_antisymm hw₀.2 (not_lt.mp hNeg)
      have hw₀Eq : w₀ = (w₀.re : ℂ) := Complex.ext rfl (by simp [hIm0])
      have hReMem : w₀.re ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk) :=
        ⟨(hBallCoords hw₀.1).1, (hBallCoords hw₀.1).2.1⟩
      have hVal0 : F_half w₀ = (g_bdry w₀.re : ℂ) := if_neg hNeg
      rw [ContinuousWithinAt, hVal0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hLimLower := hBdryLimit w₀.re hReMem
      rw [← hw₀Eq, Metric.tendsto_nhdsWithin_nhds] at hLimLower
      obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hLimLower ε hε
      have hgAt := hgBdryCont.continuousAt (Ioo_mem_nhds hReMem.1 hReMem.2)
      obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.continuousAt_iff.mp hgAt ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁Pos hδ₂Pos, fun w hwS hDist => ?_⟩
      by_cases hwNeg : w.im < 0
      · dsimp only [F_half]; rw [if_pos hwNeg]
        exact hδ₁ ⟨hwS.1, hwNeg⟩ (hDist.trans_le (min_le_left _ _))
      · dsimp only [F_half]; rw [if_neg hwNeg]
        have hReDist : dist w.re w₀.re < δ₂ := by
          rw [Real.dist_eq]
          have h1 : (w - w₀).re = w.re - w₀.re := rfl
          rw [← h1]
          exact (Complex.abs_re_le_norm _).trans_lt (by rw [dist_eq_norm] at hDist; exact hDist.trans_le (min_le_right _ _))
        simpa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hδ₂ hReDist
  have hFHalfDiff : DifferentiableOn ℂ F_half W :=
    hFLowerDiff.congr fun w hw => if_pos hw.2
  have hFHalfReal : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (ξ_star : ℂ) R_disk → (F_half (x : ℂ)).im = 0 := by
    intro x _; dsimp only [F_half]; simp
  have hFHalfBound : ∀ w ∈ S_half, ‖F_half w‖ ≤ M_f := by
    intro w hw
    by_cases hNeg : w.im < 0
    · dsimp only [F_half]; rw [if_pos hNeg]; exact hFLowerBound w ⟨hw.1, hNeg⟩
    · dsimp only [F_half]; rw [if_neg hNeg]
      have hReMem : w.re ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk) :=
        ⟨(hBallCoords hw.1).1, (hBallCoords hw.1).2.1⟩
      obtain ⟨t, htIoo, htEq⟩ := hEdgeSurj w.re hReMem
      have hgb : g_bdry w.re = u (t, 0) := by
        rw [← htEq]; exact hgBdryEq t (Ioo_subset_Icc_self htIoo) (htEq.symm ▸ hReMem)
      rw [hgb]
      have hB := hBound (t, 0) ⟨Ioo_subset_Icc_self htIoo, ⟨le_rfl, hY0.le⟩⟩
      rw [hρZero t (Ioo_subset_Icc_self htIoo)] at hB
      simpa using hB
  obtain ⟨F, hFDiff, hFBound, hFAgree, hFSymm⟩ :=
    schwarzReflection_disk hR hFHalfCont hFHalfDiff hFHalfReal hFHalfBound
  -- 5. Identify `F (z_ch p) = f_ch p` on ALL of `z_ch⁻¹(B(ξ_star, R_disk))` (boundary + regular + critical)!
  have hRegId : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo 0 Y₀, z_ch p ∈ W → fderiv ℝ z_ch p (0, 1) ≠ 0 → F (z_ch p) = f_ch p := by
    intro p hp hw hNz
    obtain ⟨η, hηIoo, hηN⟩ := hExistsEta hw
    -- Pick `η' < min η p.2` so `p ∈ (t₁, t₂) × (η', Y₀)`!
    let η' : ℝ := min (η / 2) (p.2 / 2)
    have hη'Ioo : η' ∈ Ioo 0 Y₀ := ⟨lt_min (half_pos hηIoo.1) (half_pos hp.2.1),
      (min_le_left _ _).trans_lt ((half_lt_self hηIoo.1).trans hηIoo.2)⟩
    have hη'Le : η' ≤ η := (min_le_left _ _).trans (half_lt_self hηIoo.1).le
    have hη'N : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 η', (z_ch p).im / 2 < (z_ch (t, y)).im :=
      fun t htM y hyM => hηN t htM y ⟨hyM.1, hyM.2.trans hη'Le⟩
    have hFEqL : F (z_ch p) = rectLoopIntegral z_ch (fun q => fderiv ℝ z_ch q (1, 0)) (fun q => fderiv ℝ z_ch q (0, 1))
        f_ch t₁ t₂ η' Y₀ (z_ch p) := by
      rw [hFAgree (z_ch p) ⟨hw.1, hw.2.le⟩]
      dsimp only [F_half]; rw [if_pos hw.2]
      exact hFLowerEq hw hη'Ioo hη'N
    have hBoxη' : Icc t₁ t₂ ×ˢ Icc η' Y₀ ⊆ U :=
      (prod_mono Subset.rfl (show Icc η' Y₀ ⊆ Ioc 0 Y₀ from fun _ hy => ⟨hη'Ioo.1.trans_le hy.1, hy.2⟩)).trans hBoxU
    refine regular_point_characteristic_id ht hη'Ioo.2 hU hBoxη'
      ⟨hp.1, ⟨(min_le_right _ _).trans_lt (half_lt_self hp.2.1), hp.2.2⟩⟩
      hf2.continuousOn hz2
      (continuousOn_iff_continuous_restrict.mpr (by
        have hρCD : ContDiffOn ℝ 2 ρ U :=
          (((hG3.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const).inv
            fun q hq => (hGyNeg q hq).ne).neg.congr hρEq
        exact continuousOn_iff_continuous_restrict.mp hρCD.continuousOn))
      hρPosU
      (fun q hq => hBound q ⟨hq.1, ⟨hη'Ioo.1.le.trans hq.2.1, hq.2.2⟩⟩)
      hDetEq hNz ?_
    obtain ⟨ε_max, hεmaxPos, hRep⟩ := hGreenRep hw hη'Ioo
      (fun t htM => lt_trans (by linarith [hw.2]) (hη'N t htM η' ⟨hη'Ioo.1.le, le_rfl⟩))
    refine ⟨ε_max, hεmaxPos, fun ε hε => ?_⟩
    obtain ⟨h1, h2⟩ := hRep ε hε
    exact ⟨h1, hFEqL.trans h2⟩
  have hGDec : ∀ t ∈ Ioo t₁ t₂, StrictAntiOn (fun y => G (t, y)) (Ioc 0 Y₀) := by
    intro t htIoo
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Y₀)
      (hGCont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨Ioo_subset_Icc_self htIoo, Ioc_subset_Icc_self hy⟩) fun y hy => ?_
    rw [interior_Ioc] at hy
    have hMem : (t, y) ∈ U := hBoxU ⟨Ioo_subset_Icc_self htIoo, Ioo_subset_Ioc_self hy⟩
    have hD : HasDerivAt (fun s => G (t, s)) (fderiv ℝ G (t, y) (0, 1)) y :=
      ((hG3.contDiffAt (hU.mem_nhds hMem)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
    rw [hD.deriv]
    exact hGyNeg (t, y) hMem
  have hAllInt := vertical_slice_mvt_identification hU hWOpen hBoxU hGCont hfContR hzContR hz2
    (hFDiff.continuousOn.mono fun _ h => h.1) hGDec
    (fun p _ => by dsimp only [z_ch]; ring)
    (fun t htIoo hMem => by have := hMem.2; rw [hzTop t (Ioo_subset_Icc_self htIoo), Complex.ofReal_im] at this; exact lt_irrefl 0 this)
    (fun t htIoo hMem => by have hS := hSouth t (Ioo_subset_Icc_self htIoo); have hIm := (hBallCoords hMem.1).2.2.1; rw [hzIm] at hIm; linarith)
    hRegId
  refine ⟨F, hFDiff, hFBound, hFSymm, fun p hp hzBall => ?_⟩
  have hBC := hBallCoords hzBall
  by_cases hy0 : p.2 = 0
  · have hpEq : p = (p.1, 0) := Prod.ext rfl hy0
    rw [hpEq, hzTop p.1 hp.1, hFAgree _ ⟨by rwa [← hzTop p.1 hp.1, ← hpEq], by simp⟩]
    dsimp only [F_half]; rw [if_neg (by simp)]
    have hReM : ξ_edge p.1 ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk) := by
      have h1 : (z_ch p).re = ξ_edge p.1 := by rw [hpEq, hzTop p.1 hp.1, Complex.ofReal_re]
      exact ⟨h1 ▸ hBC.1, h1 ▸ hBC.2.1⟩
    rw [Complex.ofReal_re, hgBdryEq p.1 hp.1 hReM]
    dsimp only [f_ch]; rw [hρZero p.1 hp.1]; simp
  · have hyPos : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hy0)
    have hyLt : p.2 < Y₀ := lt_of_le_of_ne hp.2.2 fun hEqY => by
      have hS := hSouth p.1 hp.1
      have hIm := hBC.2.2.1
      have hpEq : p = (p.1, Y₀) := Prod.ext rfl hEqY
      rw [hpEq, hzIm] at hIm
      linarith
    have ht1Lt : t₁ < p.1 := lt_of_le_of_ne hp.1.1 fun hEq => by
      have hW' := hWest p.2 hp.2
      have hRe := hBC.1
      have hpEq : p = (t₁, p.2) := Prod.ext hEq.symm rfl
      rw [hpEq, hzRe] at hRe
      linarith
    have ht2Gt : p.1 < t₂ := lt_of_le_of_ne hp.1.2 fun hEq => by
      have hE' := hEast p.2 hp.2
      have hRe := hBC.2.1
      have hpEq : p = (t₂, p.2) := Prod.ext hEq rfl
      rw [hpEq, hzRe] at hRe
      linarith
    have hImNeg : (z_ch p).im < 0 := by
      rw [hzIm]
      have hρP : 0 < ρ p := hρPosU p (hBoxU ⟨hp.1, ⟨hyPos, hp.2.2⟩⟩)
      have htP : 0 < p.1 - t₀ := by linarith
      have hProdP : 0 < Real.pi * (p.1 - t₀) * ρ p := by positivity
      linarith only [hProdP]
    exact hAllInt p ⟨⟨ht1Lt, ht2Gt⟩, ⟨hyPos, hyLt⟩⟩ ⟨hzBall, hImNeg⟩

end

end AggarwalHuang



