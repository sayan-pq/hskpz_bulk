import AggarwalHuang.InverseHeightRegularity
import AggarwalHuang.InverseHeightBoundaryRegularity
import AggarwalHuang.InverseHeightHigherRegularity
import AggarwalHuang.InverseHeightMaximumPrinciple
import AggarwalHuang.InverseHeightLemma825
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pillar 3 Module 1: Perturbed Dirichlet Problem & Boundary Forgetting (Lemma 17.3)

This module supplies the deterministic elliptic PDE engine for the Section 17.3 curvature
iteration:
1. **1D Landau–Kolmogorov Interpolation** (`abs_deriv_le_of_sup_and_secondDeriv`):
   controls `|f'|` and `|f''|` on `[-1, 1]` from `|f| ≤ ε` and higher-derivative bounds.
2. **Smooth Vertical Blending Cutoff** (`curvatureVertCutoff`): `C^∞` cutoff equal to `1`
   on `[-13/16, 13/16]` and `0` on `|y| ≥ 15/16`.
3. **Perturbed Dirichlet Existence, Regularity, & Second-Derivative Stability**
   (`exists_inverseHeight_perturbed_strip`): given a smooth reference solution `G` on an open
   neighborhood of `R = [-1/(2L), 1/(2L)] × [-1, 1]` and perturbed vertical boundary profiles
   `g_L, g_R ∈ C^{39}([-1, 1])` within `θ` of `G` (with `θ * L^20 ≤ θ₀`), constructs the
   unique classical solution `F` on `R` matching `g_L, g_R` on `[-13/16, 13/16]` and `G` on
   `y = ±1`, proves `|F - G| ≤ θ`, proves `C^{36}` regularity up to the vertical sides on
   `[-1/(2L), 1/(2L)] × [-3/4, 3/4]` with `‖D^k F‖ ≤ C_36 * L^{k-1}`, and proves the interior
   second-derivative stability `|F_{tt}(t, 0) - G_{tt}(t, 0)| ≤ C_diff * L^2 * θ` for
   `|t| ≤ 1/(3L)`.
4. **Exponential Boundary Forgetting on the Middle Strip**
   (`inverseHeight_middleStrip_exp_forgetting`): any two solutions on `[-1/(2L), 1/(2L)] × [-3/4, 3/4]`
   agreeing on the vertical sides `t = ±1/(2L)` differ by at most `c⁻¹ * exp(-c * ((3/4) L)^{1/8})`
   on `[-1/(2L), 1/(2L)] × [-1/2, 1/2]` (via `inverseHeightEquation_comparison_lemma825`).
-/

namespace AggarwalHuang

open Set MeasureTheory Filter
open scoped BigOperators Topology Real

noncomputable section

/-! ### Part 1: 1D Landau–Kolmogorov Interpolation on `[a, b]` -/

/-- Unconditional 1D Landau–Kolmogorov derivative bound on a closed interval `[a, b]` (`a < b`):
if `f` is `C²` on an open set containing `[a, b]` with `|f| ≤ ε` and `|f''| ≤ M` on `[a, b]`,
then `|f'(x)| ≤ 4 ε / (b - a) + 3 √(ε (M + 1))` for every `x ∈ [a, b]`. -/
theorem abs_deriv_le_of_sup_and_secondDeriv {a b ε M : ℝ} (hab : a < b) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {U : Set ℝ} (hU : IsOpen U) (hSub : Icc a b ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hf0 : ∀ x ∈ Icc a b, |f x| ≤ ε)
    (hf2 : ∀ x ∈ Icc a b, |deriv (deriv f) x| ≤ M) :
    ∀ x ∈ Icc a b, |deriv f x| ≤ 4 * ε / (b - a) + 3 * Real.sqrt (ε * (M + 1)) := by
  have hDiff1 : ∀ z ∈ Icc a b, HasDerivAt f (deriv f z) z := fun z hz =>
    ((hf.contDiffAt (hU.mem_nhds (hSub hz))).differentiableAt (by norm_num)).hasDerivAt
  have hDiff2 : ∀ z ∈ Icc a b, HasDerivAt (deriv f) (deriv (deriv f) z) z := fun z hz =>
    (((hf.deriv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds (hSub hz))).differentiableAt one_ne_zero).hasDerivAt
  have hLipF' : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, |deriv f x₁ - deriv f x₂| ≤ M * |x₁ - x₂| := by
    intro x₁ hx₁ x₂ hx₂
    have hL := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hDiff2 z hz).differentiableAt)
      (fun z hz => by rw [(hDiff2 z hz).deriv, Real.norm_eq_abs]; exact hf2 z hz) hx₂ hx₁
    simpa only [Real.norm_eq_abs] using hL
  -- Helper: for any `x ∈ [a, b]` and `h > 0` with `h ≤ (b - a) / 2`, `|f'(x)| ≤ 2 ε / h + M * h / 2`!
  have hStep (x : ℝ) (hx : x ∈ Icc a b) (h : ℝ) (hh : 0 < h) (hhLe : h ≤ (b - a) / 2) :
      |deriv f x| ≤ 2 * ε / h + M * h / 2 := by
    by_cases hRight : x + h ≤ b
    · have hSeg : ∀ s ∈ Icc (0 : ℝ) h, x + s ∈ Icc a b := fun s hs =>
        ⟨by linarith [hx.1, hs.1], by linarith [hs.2, hRight]⟩
      have hCont : ContinuousOn (fun s : ℝ => deriv f (x + s) - deriv f x) (Icc 0 h) :=
        (((hf.continuousOn_deriv_of_isOpen hU (by norm_num)).comp
          (continuous_const.add continuous_id).continuousOn fun s hs => hSub (hSeg s hs)).sub continuousOn_const)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
        (f := fun s : ℝ => f (x + s) - f x - s * deriv f x)
        (f' := fun s : ℝ => deriv f (x + s) - deriv f x)
        (fun s hs => by
          rw [Set.uIcc_of_le hh.le] at hs
          have h1 : HasDerivAt (fun r : ℝ => f (x + r)) (deriv f (x + s) * 1) s :=
            (hDiff1 (x + s) (hSeg s hs)).comp s ((hasDerivAt_const s x).add (hasDerivAt_id' s) |>.congr_deriv (by ring))
          have h2 : HasDerivAt (fun r : ℝ => r * deriv f x) (1 * deriv f x) s :=
            (hasDerivAt_id' s).mul_const (deriv f x)
          exact ((h1.sub_const (f x)).sub h2).congr_deriv (by ring))
        (hCont.intervalIntegrable_of_Icc hh.le)
      simp only [add_zero, sub_self, zero_mul, sub_zero] at hFTC
      have hIntBd : |∫ s in (0 : ℝ)..h, (deriv f (x + s) - deriv f x)| ≤ M * h ^ 2 / 2 := by
        rw [← Real.norm_eq_abs]
        have hLe := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hh.le (g := fun s : ℝ => M * s)
          (ae_of_all _ fun s hs => by
            rw [Real.norm_eq_abs]
            have hL := hLipF' (x + s) (hSeg s (Ioc_subset_Icc_self hs)) x hx
            rw [add_sub_cancel_left, abs_of_nonneg hs.1.le] at hL; exact hL)
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        refine hLe.trans_eq ?_
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      have hEq : h * deriv f x = (f (x + h) - f x) - ∫ s in (0 : ℝ)..h, (deriv f (x + s) - deriv f x) := by
        linarith only [hFTC]
      have hAbs : h * |deriv f x| ≤ 2 * ε + M * h ^ 2 / 2 := by
        have hEqAbs : h * |deriv f x| = |h * deriv f x| := by rw [abs_mul, abs_of_pos hh]
        rw [hEqAbs, hEq]
        have h1 := abs_sub (f (x + h) - f x) (∫ s in (0 : ℝ)..h, (deriv f (x + s) - deriv f x))
        have h2 := abs_sub (f (x + h)) (f x)
        have hf1 := hf0 (x + h) ⟨by linarith [hx.1, hh], hRight⟩
        have hf2' := hf0 x hx
        linarith only [h1, h2, hf1, hf2', hIntBd]
      have hDiv := div_le_div_of_nonneg_right hAbs hh.le
      rw [mul_div_cancel_left₀ _ hh.ne'] at hDiv
      refine hDiv.trans_eq ?_; field_simp [hh.ne']
    · have hLeft : a ≤ x - h := by linarith
      have hSeg : ∀ s ∈ Icc (0 : ℝ) h, x - s ∈ Icc a b := fun s hs =>
        ⟨by linarith [hs.2, hLeft], by linarith [hx.2, hs.1]⟩
      have hCont : ContinuousOn (fun s : ℝ => deriv f x - deriv f (x - s)) (Icc 0 h) :=
        continuousOn_const.sub ((hf.continuousOn_deriv_of_isOpen hU (by norm_num)).comp
          (continuous_const.sub continuous_id).continuousOn fun s hs => hSub (hSeg s hs))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
        (f := fun s : ℝ => f (x - s) - f x + s * deriv f x)
        (f' := fun s : ℝ => deriv f x - deriv f (x - s))
        (fun s hs => by
          rw [Set.uIcc_of_le hh.le] at hs
          have h1 : HasDerivAt (fun r : ℝ => f (x - r)) (deriv f (x - s) * (-1)) s :=
            (hDiff1 (x - s) (hSeg s hs)).comp s ((hasDerivAt_const s x).sub (hasDerivAt_id' s) |>.congr_deriv (by ring))
          have h2 : HasDerivAt (fun r : ℝ => r * deriv f x) (1 * deriv f x) s :=
            (hasDerivAt_id' s).mul_const (deriv f x)
          exact ((h1.sub_const (f x)).add h2).congr_deriv (by ring))
        (hCont.intervalIntegrable_of_Icc hh.le)
      simp only [sub_zero, sub_self, zero_mul, add_zero] at hFTC
      have hIntBd : |∫ s in (0 : ℝ)..h, (deriv f x - deriv f (x - s))| ≤ M * h ^ 2 / 2 := by
        rw [← Real.norm_eq_abs]
        have hLe := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hh.le (g := fun s : ℝ => M * s)
          (ae_of_all _ fun s hs => by
            rw [Real.norm_eq_abs]
            have hL := hLipF' x hx (x - s) (hSeg s (Ioc_subset_Icc_self hs))
            rw [sub_sub_cancel, abs_of_nonneg hs.1.le] at hL; exact hL)
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        refine hLe.trans_eq ?_
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      have hEq : h * deriv f x = (f x - f (x - h)) + ∫ s in (0 : ℝ)..h, (deriv f x - deriv f (x - s)) := by
        linarith only [hFTC]
      have hAbs : h * |deriv f x| ≤ 2 * ε + M * h ^ 2 / 2 := by
        have hEqAbs : h * |deriv f x| = |h * deriv f x| := by rw [abs_mul, abs_of_pos hh]
        rw [hEqAbs, hEq]
        have h1 := abs_add_le (f x - f (x - h)) (∫ s in (0 : ℝ)..h, (deriv f x - deriv f (x - s)))
        have h2 := abs_sub (f x) (f (x - h))
        have hf1 := hf0 (x - h) ⟨hLeft, by linarith [hx.2, hh]⟩
        have hf2' := hf0 x hx
        linarith only [h1, h2, hf1, hf2', hIntBd]
      have hDiv := div_le_div_of_nonneg_right hAbs hh.le
      rw [mul_div_cancel_left₀ _ hh.ne'] at hDiv
      refine hDiv.trans_eq ?_; field_simp [hh.ne']
  -- Optimize `h = min ((b - a) / 2) √(ε / (M + 1))`!
  intro x hx
  rcases eq_or_lt_of_le hε with rfl | hεPos
  · -- `ε = 0`: take `h → 0+` in `hStep`!
    simp only [mul_zero, zero_div, zero_mul, Real.sqrt_zero, add_zero]
    by_contra hPos
    push_neg at hPos
    let h := min ((b - a) / 2) (|deriv f x| / (M + 1))
    have hhPos : 0 < h := lt_min (by linarith) (by positivity)
    have h1 := hStep x hx h hhPos (min_le_left _ _)
    simp only [mul_zero, zero_div, zero_add] at h1
    have h2 : h ≤ |deriv f x| / (M + 1) := min_le_right _ _
    have h3 : M * h ≤ |deriv f x| := by
      calc M * h ≤ M * (|deriv f x| / (M + 1)) := mul_le_mul_of_nonneg_left h2 hM
        _ = (M / (M + 1)) * |deriv f x| := by ring
        _ ≤ 1 * |deriv f x| := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (abs_nonneg _)
        _ = |deriv f x| := one_mul _
    linarith only [h1, h3, hPos]
  · let h₀ : ℝ := Real.sqrt (ε / (M + 1))
    have hh₀Pos : 0 < h₀ := Real.sqrt_pos.mpr (div_pos hεPos (by linarith))
    have hSq : h₀ ^ 2 = ε / (M + 1) := Real.sq_sqrt (div_nonneg hεPos.le (by linarith))
    have hProd : h₀ * (M + 1) = Real.sqrt (ε * (M + 1)) := by
      have h1 : Real.sqrt (ε / (M + 1)) * Real.sqrt ((M + 1) ^ 2) = Real.sqrt (ε * (M + 1)) := by
        rw [← Real.sqrt_mul (div_nonneg hεPos.le (by linarith))]; congr 1
        field_simp [(by linarith : M + 1 ≠ 0)]
      rwa [Real.sqrt_sq (by linarith : 0 ≤ M + 1)] at h1
    have hInv : ε / h₀ = Real.sqrt (ε * (M + 1)) := by
      have hMul : Real.sqrt (ε * (M + 1)) * h₀ = ε := by
        rw [← hProd, show h₀ * (M + 1) * h₀ = h₀ ^ 2 * (M + 1) by ring, hSq]
        field_simp [(by linarith : M + 1 ≠ 0)]
      exact (div_eq_iff hh₀Pos.ne').mpr hMul.symm
    by_cases hCmp : h₀ ≤ (b - a) / 2
    · have h1 := hStep x hx h₀ hh₀Pos hCmp
      rw [mul_div_assoc, hInv] at h1
      have h2 : M * h₀ / 2 ≤ Real.sqrt (ε * (M + 1)) / 2 := by
        have hMLe : M * h₀ ≤ (M + 1) * h₀ := mul_le_mul_of_nonneg_right (by linarith) hh₀Pos.le
        rw [mul_comm (M + 1) h₀, hProd] at hMLe; linarith
      have hTerm1 : 0 ≤ 4 * ε / (b - a) := div_nonneg (by positivity) (by linarith)
      linarith only [h1, h2, hTerm1, Real.sqrt_nonneg (ε * (M + 1))]
    · push_neg at hCmp
      have h1 := hStep x hx ((b - a) / 2) (by linarith) le_rfl
      have hEq1 : 2 * ε / ((b - a) / 2) = 4 * ε / (b - a) := by field_simp [(by linarith : b - a ≠ 0)]; ring
      have h2 : M * ((b - a) / 2) / 2 ≤ Real.sqrt (ε * (M + 1)) := by
        have h3 : M * ((b - a) / 2) ≤ (M + 1) * h₀ :=
          mul_le_mul (by linarith) hCmp.le (by linarith) (by linarith)
        rw [mul_comm (M + 1) h₀, hProd] at h3
        linarith only [h3, Real.sqrt_nonneg (ε * (M + 1))]
      rw [hEq1] at h1
      linarith only [h1, h2, Real.sqrt_nonneg (ε * (M + 1))]

/-! ### Part 2: Smooth Vertical Blending Cutoff on `[-1, 1]` -/

/-- Smooth `C^∞` cutoff on `ℝ` equal to `1` on `[-13/16, 13/16]` and `0` outside `(-15/16, 15/16)`. -/
def curvatureVertCutoff (y : ℝ) : ℝ :=
  Real.smoothTransition (8 * (y + 15 / 16)) * Real.smoothTransition (8 * (15 / 16 - y))

lemma curvatureVertCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) curvatureVertCutoff := by
  unfold curvatureVertCutoff
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma curvatureVertCutoff_mem_Icc (y : ℝ) : curvatureVertCutoff y ∈ Icc (0 : ℝ) 1 := by
  unfold curvatureVertCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

lemma curvatureVertCutoff_eq_one {y : ℝ} (hy : y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16)) :
    curvatureVertCutoff y = 1 := by
  unfold curvatureVertCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith [hy.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hy.2]), mul_one]

lemma curvatureVertCutoff_eq_zero {y : ℝ} (hy : 15 / 16 ≤ |y|) :
    curvatureVertCutoff y = 0 := by
  unfold curvatureVertCutoff
  rcases le_or_gt 0 y with hPos | hNeg
  · rw [abs_of_nonneg hPos] at hy
    rw [Real.smoothTransition.zero_of_nonpos (show 8 * (15 / 16 - y) ≤ 0 by linarith), mul_zero]
  · rw [abs_of_neg hNeg] at hy
    rw [Real.smoothTransition.zero_of_nonpos (show 8 * (y + 15 / 16) ≤ 0 by linarith), zero_mul]

private lemma iteratedDeriv_zero_fun (k : ℕ) (y : ℝ) :
    iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) y = 0 := by
  induction k generalizing y with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]

lemma exists_curvatureVertCutoff_deriv_bounds (K : ℕ) :
    ∃ C_χ : ℝ, 1 ≤ C_χ ∧ ∀ j ≤ K, ∀ y : ℝ, |iteratedDeriv j curvatureVertCutoff y| ≤ C_χ := by
  have hBoundJ (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv j curvatureVertCutoff y| ≤ M := by
    have hCont : Continuous (fun y => |iteratedDeriv j curvatureVertCutoff y|) :=
      ((curvatureVertCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedDeriv j le_rfl).abs
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hCont.continuousOn
    refine ⟨max 0 M, le_max_left _ _, fun y => ?_⟩
    by_cases hy : |y| ≤ 1
    · have h1 := hM y (abs_le.mp hy)
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_right _ _)
    · push_neg at hy
      have hEv : curvatureVertCutoff =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        have hOpen : IsOpen {z : ℝ | (15 / 16 : ℝ) < |z|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hOpen.mem_nhds (by linarith : (15 / 16 : ℝ) < |y|)] with z hz
        exact curvatureVertCutoff_eq_zero hz.le
      rw [hEv.iteratedDeriv_eq j, iteratedDeriv_zero_fun, abs_zero]
      exact le_max_left _ _
  choose M_j hM_jNN hM_j using hBoundJ
  let C_χ : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ M_j + 1
  refine ⟨C_χ, ?_, fun j hj y => ?_⟩
  · have h0 : M_j 0 ≤ (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ M_j :=
      Finset.le_sup' M_j (Finset.mem_range.mpr (Nat.succ_pos K))
    dsimp only [C_χ]; linarith [hM_jNN 0, h0]
  · have hLe : M_j j ≤ (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ M_j :=
      Finset.le_sup' M_j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (hM_j j y).trans (by dsimp only [C_χ]; linarith)

/-! ### Part 3: Perturbed Dirichlet Existence, Vertical-Strip `C^{36}` Regularity, & `C²` Stability -/

/-- General Leibniz formula for `iteratedDeriv n (f * g)` on an open interval `U`. -/
private lemma iteratedDeriv_mul_of_open {U : Set ℝ} (hU : IsOpen U) :
    ∀ (n : ℕ) {f g : ℝ → ℝ}, ContDiffOn ℝ n f U → ContDiffOn ℝ n g U →
      ∀ y ∈ U, iteratedDeriv n (fun z => f z * g z) y =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y := by
  intro n
  induction n with
  | zero =>
    intro f g _ _ y _
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro f g hf hg y hy
    have hEqEv : iteratedDeriv n (fun z => f z * g z) =ᶠ[𝓝 y]
        fun z => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f z * iteratedDeriv (n - i) g z := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact ih (hf.of_le (by norm_cast; omega)) (hg.of_le (by norm_cast; omega)) z hz
    rw [iteratedDeriv_succ, hEqEv.deriv_eq]
    have hDiffIter (h : ℝ → ℝ) (hh : ContDiffOn ℝ (n + 1 : ℕ) h U) (k : ℕ) (hk : k ≤ n) :
        HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h y) y := by
      have hIterCD : ∀ m ≤ k, ContDiffOn ℝ ((n + 1 - m : ℕ) : WithTop ℕ∞) (iteratedDeriv m h) U := by
        intro m
        induction m with
        | zero =>
          intro _
          simpa only [iteratedDeriv_zero, Nat.sub_zero] using hh
        | succ m ihm =>
          intro hm
          rw [iteratedDeriv_succ]
          exact (ihm (by omega)).deriv_of_isOpen hU (by norm_cast; omega)
      have hC : ContDiffOn ℝ 1 (iteratedDeriv k h) U :=
        (hIterCD k le_rfl).of_le (by norm_cast; omega)
      rw [iteratedDeriv_succ]
      exact ((hC.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero).hasDerivAt
    have hTermD (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
        HasDerivAt (fun z => (n.choose i : ℝ) * iteratedDeriv i f z * iteratedDeriv (n - i) g z)
          ((n.choose i : ℝ) * iteratedDeriv (i + 1) f y * iteratedDeriv (n - i) g y +
           (n.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (n - i + 1) g y) y := by
      have hiLe : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := ((hDiffIter f hf i hiLe).const_mul (n.choose i : ℝ)).mul (hDiffIter g hg (n - i) (by omega))
      convert h1 using 1
    have hSumD := HasDerivAt.sum (u := Finset.range (n + 1)) hTermD
    have hSumEq : (∑ i ∈ Finset.range (n + 1), fun z => (n.choose i : ℝ) * iteratedDeriv i f z * iteratedDeriv (n - i) g z) =
        fun z => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f z * iteratedDeriv (n - i) g z := by
      funext z; simp only [Finset.sum_apply]
    rw [hSumEq] at hSumD
    rw [hSumD.deriv, Finset.sum_add_distrib]
    -- Re-index via Pascal's identity `∑_{i=0}^n C(n, i) f^{(i+1)} g^{(n-i)} + ∑_{i=0}^n C(n, i) f^{(i)} g^{(n+1-i)} = ∑_{i=0}^{n+1} C(n+1, i) f^{(i)} g^{(n+1-i)}`!
    have hS1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv (i + 1) f y * iteratedDeriv (n - i) g y =
        ∑ i ∈ Finset.range (n + 2), (if h0 : i = 0 then 0 else (n.choose (i - 1) : ℝ) * iteratedDeriv i f y * iteratedDeriv (n + 1 - i) g y) := by
      symm
      rw [Finset.sum_range_succ', dif_pos rfl, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiLe : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [dif_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, show n + 1 - (i + 1) = n - i by omega]
    have hS2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (n - i + 1) g y =
        ∑ i ∈ Finset.range (n + 2), (if hN : i = n + 1 then 0 else (n.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (n + 1 - i) g y) := by
      symm
      rw [Finset.sum_range_succ, dif_pos rfl, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiLe : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [dif_neg (by omega), show n + 1 - i = n - i + 1 by omega]
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiLe : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hN : i = n + 1
      · subst hN; simp
      · rw [dif_neg h0, dif_neg hN]
        have hPasc : ((n + 1).choose i : ℝ) = (n.choose (i - 1) : ℝ) + (n.choose i : ℝ) := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [Nat.choose_succ_succ, Nat.succ_sub_one]; push_cast; ring
        rw [hPasc]; ring

/-- Helper: Leibniz bound for `iteratedDeriv j (f * g)` on an open interval `U`. -/
private lemma abs_iteratedDeriv_mul_le {U : Set ℝ} (hU : IsOpen U) {K : ℕ}
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ K f U) (hg : ContDiffOn ℝ K g U)
    {M_f M_g : ℝ} (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_g)
    {L : ℝ} (hL : 1 ≤ L)
    (hfBd : ∀ j ≤ K, ∀ y ∈ U, |iteratedDeriv j f y| ≤ M_f)
    (hg0 : ∀ y ∈ U, |g y| ≤ 1)
    (hgBd : ∀ j : ℕ, 1 ≤ j → j ≤ K → ∀ y ∈ U, |iteratedDeriv j g y| ≤ M_g * L ^ (j - 1)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ K → ∀ y ∈ U,
      |iteratedDeriv j (fun z => f z * g z) y| ≤ (2 : ℝ) ^ j * M_f * (M_g + 1) * L ^ (j - 1) := by
  intro j hj1 hjK y hy
  have hLeib : iteratedDeriv j (fun z => f z * g z) y =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (j - i) g y :=
    iteratedDeriv_mul_of_open hU j (hf.of_le (by exact_mod_cast hjK)) (hg.of_le (by exact_mod_cast hjK)) y hy
  rw [hLeib]
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      |(j.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (j - i) g y| ≤
        (j.choose i : ℝ) * M_f * (M_g + 1) * L ^ (j - 1) := by
    have hiLe : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hF : |iteratedDeriv i f y| ≤ M_f := hfBd i (hiLe.trans hjK) y hy
    have hG : |iteratedDeriv (j - i) g y| ≤ (M_g + 1) * L ^ (j - 1) := by
      by_cases hij : j - i = 0
      · rw [hij, iteratedDeriv_zero]
        have h1 : 1 ≤ L ^ (j - 1) := one_le_pow₀ hL
        exact (hg0 y hy).trans (by nlinarith [hMg, h1])
      · have hPos : 1 ≤ j - i := by omega
        have hPow : L ^ (j - i - 1) ≤ L ^ (j - 1) := pow_le_pow_right₀ hL (by omega)
        calc |iteratedDeriv (j - i) g y| ≤ M_g * L ^ (j - i - 1) := hgBd (j - i) hPos (by omega) y hy
          _ ≤ (M_g + 1) * L ^ (j - 1) := mul_le_mul (by linarith) hPow (by positivity) (by linarith)
    calc (j.choose i : ℝ) * |iteratedDeriv i f y| * |iteratedDeriv (j - i) g y|
        ≤ (j.choose i : ℝ) * M_f * ((M_g + 1) * L ^ (j - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)) hG (abs_nonneg _) (by positivity)
      _ = (j.choose i : ℝ) * M_f * (M_g + 1) * L ^ (j - 1) := by ring
  calc |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (j - i) g y|
      ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (j - i) g y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M_f * (M_g + 1) * L ^ (j - 1) :=
        Finset.sum_le_sum hTerm
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * M_f * (M_g + 1) * L ^ (j - 1) := by
        simp only [← Finset.sum_mul]
    _ = (2 : ℝ) ^ j * M_f * (M_g + 1) * L ^ (j - 1) := by
        have hBin : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hBin]

set_option maxHeartbeats 2400000 in
/-- **Lemma 17.3 (Perturbed Dirichlet Problem on `[-1/(2L), 1/(2L)] × [-1, 1]`):**
For any ellipticity bounds `0 < c_lo ≤ c_hi` and derivative bounds `M_t, M_G, B_g ≥ 1`, there
exist universal constants `θ₀ > 0`, `C_36 > 0`, and `C_diff > 0` (depending ONLY on
`(c_lo, c_hi, M_t, M_G, B_g)`) such that for ANY aspect ratio `L ≥ 1` and perturbation `0 < θ`
with `θ * L ^ 8 ≤ θ₀`, any `C^{40}` inverse-height PDE solution `G` on an open set
`Ω_G ⊇ [-1/(2L), 1/(2L)] × [-1, 1]` with `-G_y ∈ [c_lo, c_hi]`, `|G_t| ≤ M_t`, and
`‖D^k G‖ ≤ M_G * L^(k - 1)` (`1 ≤ k ≤ 40`), and any `C^{40}` boundary profiles `g_L, g_R` on
an open interval `U_y ⊇ [-1, 1]` within `θ` of `G(±1/(2L), ·)` with `|g_{L/R}^{(k)}| ≤ B_g * L^(k - 1)`
(`1 ≤ k ≤ 40`), there exists a classical solution `F` on `R = [-1/(2L), 1/(2L)] × [-1, 1]` with:
1. `ContinuousOn F R`, `ContDiffOn ℝ 2 F (Ioo (-w_t) w_t ×ˢ Ioo (-1) 1)`,
   `SatisfiesInverseHeightEquation F` on `Ioo (-w_t) w_t ×ˢ Ioo (-1) 1`.
2. Boundary values: `F(-w_t, y) = g_L y`, `F(w_t, y) = g_R y` for all `y ∈ [-13/16, 13/16]`,
   and `F(t, ±1) = G(t, ±1)` for all `t ∈ [-w_t, w_t]`.
3. Uniform perturbation bound: `|F p - G p| ≤ θ` for all `p ∈ R`.
4. Ellipticity & time-slope bounds: `c_lo / 2 ≤ -F_y p ≤ 2 * c_hi` and `|F_t p| ≤ M_t + 4`
   on `Ioo (-w_t) w_t ×ˢ Ioo (-1) 1`.
5. **Closed vertical-strip `C^{36}` regularity:** on `S := [-w_t, w_t] × [-3/4, 3/4]`,
   `ContDiffOn ℝ 36 F S` and `‖iteratedFDerivWithin ℝ k F S p‖ ≤ C_36 * L ^ (k - 1)` (`1 ≤ k ≤ 36`).
6. **Interior second-derivative stability:** for all `t ∈ [-1/(3L), 1/(3L)]`,
   `|inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0)| ≤ C_diff * L ^ 2 * θ`. -/
theorem exists_inverseHeight_perturbed_strip
    {c_lo c_hi M_t M_G B_g : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    (hMt : 1 ≤ M_t) (hMG : 1 ≤ M_G) (hBg : 1 ≤ B_g) :
    ∃ (θ₀ C_36 C_diff : ℝ), 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 < C_36 ∧ 0 < C_diff ∧
      ∀ {L θ : ℝ}, 1 ≤ L → 0 < θ → θ * L ^ (8 : ℕ) ≤ θ₀ →
        let w_t : ℝ := 1 / (2 * L)
        let R : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-1) 1
        let R_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-1) 1
        let S : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(3 / 4 : ℝ)) (3 / 4)
        ∀ {Ω_G : Set (ℝ × ℝ)} {U_y : Set ℝ} {G : ℝ × ℝ → ℝ} {g_L g_R : ℝ → ℝ},
          IsOpen Ω_G → R ⊆ Ω_G → IsOpen U_y → Icc (-1 : ℝ) 1 ⊆ U_y →
          ContDiffOn ℝ 40 G Ω_G →
          (∀ p ∈ Ω_G, SatisfiesInverseHeightEquation G p) →
          (∀ p ∈ Ω_G, c_lo ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ c_hi) →
          (∀ p ∈ R, |fderiv ℝ G p (1, 0)| ≤ M_t) →
          (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ R, ‖iteratedFDeriv ℝ k G p‖ ≤ M_G * L ^ (k - 1)) →
          ContDiffOn ℝ 40 g_L U_y → ContDiffOn ℝ 40 g_R U_y →
          (∀ y ∈ Icc (-1 : ℝ) 1, |g_L y - G (-w_t, y)| ≤ θ ∧ |g_R y - G (w_t, y)| ≤ θ) →
          (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-1 : ℝ) 1,
            |iteratedDeriv k g_L y| ≤ B_g * L ^ (k - 1) ∧ |iteratedDeriv k g_R y| ≤ B_g * L ^ (k - 1)) →
          ∃ F : ℝ × ℝ → ℝ,
            ContinuousOn F R ∧
            ContDiffOn ℝ 2 F R_open ∧
            (∀ p ∈ R_open, SatisfiesInverseHeightEquation F p) ∧
            (∀ y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), F (-w_t, y) = g_L y ∧ F (w_t, y) = g_R y) ∧
            (∀ t ∈ Icc (-w_t) w_t, F (t, -1) = G (t, -1) ∧ F (t, 1) = G (t, 1)) ∧
            (∀ p ∈ R, |F p - G p| ≤ θ) ∧
            (∀ p ∈ R_open, c_lo / 2 ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ 2 * c_hi ∧
              |fderiv ℝ F p (1, 0)| ≤ M_t + 4) ∧
            ContDiffOn ℝ 36 F S ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k F S p‖ ≤ C_36 * L ^ (k - 1)) ∧
            (∀ t ∈ Icc (-(1 / (3 * L))) (1 / (3 * L)),
              |inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0)| ≤ C_diff * L ^ 2 * θ) := by
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  obtain ⟨C_χ, hCχ1, hCχBd⟩ := exists_curvatureVertCutoff_deriv_bounds 39
  -- Universal strip-regularity constant `C_strip` at `K = 36`, `(c_lo/2, 2 c_hi, M_t + 4, B_strip)`!
  let B_strip : ℝ := M_G + (2 : ℝ) ^ (39 : ℕ) * C_χ * (B_g + M_G + 1)
  have hBstripNN : 0 ≤ B_strip := by dsimp only [B_strip]; positivity
  obtain ⟨C_strip, hCstripPos, hStripReg⟩ :=
    inverseHeight_vertical_strip_regularity (c_lo := c_lo / 2) (c_hi := 2 * c_hi) (M_t := M_t + 4)
      (B := B_strip) (by positivity) (by linarith) (by positivity) hBstripNN 36 (by omega)
  -- Universal interior `C²`-difference constant `C_d0` at `(c_lo / 2, 2 * c_hi)`!
  obtain ⟨C_d0, hCd0Pos, hDiffReg⟩ :=
    inverseHeight_difference_secondDeriv_bound (c_lo := c_lo / 2) (c_hi := 2 * c_hi)
      (by positivity) (by linarith)
  -- Explicit algebraic constants for the smallness threshold `θ₀`:
  let M_d : ℝ := B_g + M_G + 1
  have hMd1 : 1 ≤ M_d := by dsimp only [M_d]; linarith
  let K_1 : ℝ := 5 * Real.sqrt M_d
  let K_2 : ℝ := 2 * K_1 + 3 * Real.sqrt (K_1 * M_d + M_d)
  let K_ψ1 : ℝ := C_χ * (1 + K_1)
  let K_ψ2 : ℝ := C_χ * (1 + 2 * K_1 + K_2)
  let K_res : ℝ := Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * M_G * K_ψ1 + 16 * c_lo⁻¹ ^ 4 * K_ψ2) + 1
  let K_lam : ℝ := 64 + 4096 * c_hi ^ 4 * c_lo⁻¹ ^ 5 * (M_G + 1)
  let D_req : ℝ := max (max (16 * K_ψ1 / c_lo + 1) (4 * K_res + 1)) (max (32 * K_lam / c_lo + 1) 4)
  have hDreqPos : 0 < D_req := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) ((le_max_right _ _).trans (le_max_right _ _))
  let θ₀ : ℝ := (D_req ^ 4)⁻¹
  have hθ₀Pos : 0 < θ₀ := by dsimp only [θ₀]; positivity
  have hθ₀Le1 : θ₀ ≤ 1 := by
    dsimp only [θ₀]
    have hD1 : 1 ≤ D_req := le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
  let C_36 : ℝ := C_strip * (4 : ℝ) ^ (35 : ℕ)
  let C_diff : ℝ := 64 * C_d0
  refine ⟨θ₀, C_36, C_diff, hθ₀Pos, hθ₀Le1, by positivity, by positivity, ?_⟩
  intro L θ hL hθPos hθSmall w_t R R_open S Ω_G U_y G g_L g_R hΩG hRΩG hUy hIccUy
    hGCD hGPDE hGSlope hGMt hGDeriv hgLCD hgRCD hgClose hgDeriv
  have hLPos : 0 < L := by linarith
  have hwtPos : 0 < w_t := by dsimp only [w_t]; positivity
  have hθLe1 : θ ≤ 1 := by
    have hL8 : 1 ≤ L ^ (8 : ℕ) := one_le_pow₀ hL
    have h1 : θ ≤ θ * L ^ (8 : ℕ) := le_mul_of_one_le_right hθPos.le hL8
    exact h1.trans (hθSmall.trans hθ₀Le1)
  -- Key power inequalities from `θ * L ^ 8 ≤ D_req⁻⁴`:
  have hRoot4 (k : ℕ) (hk : k ≤ 2) : θ ^ ((1 : ℝ) / 4) * L ^ k ≤ D_req⁻¹ := by
    have hPow : (θ ^ ((1 : ℝ) / 4) * L ^ k) ^ (4 : ℕ) ≤ (D_req⁻¹) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hθPos.le, show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num,
        Real.rpow_one, ← pow_mul, inv_pow]
      have hL4 : L ^ (k * 4) ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL (by omega)
      exact (mul_le_mul_of_nonneg_left hL4 hθPos.le).trans hθSmall
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp hPow
  have hRoot2 (k : ℕ) (hk : k ≤ 4) : Real.sqrt θ * L ^ k ≤ D_req⁻¹ := by
    have hPow : (Real.sqrt θ * L ^ k) ^ (2 : ℕ) ≤ (D_req⁻¹) ^ (2 : ℕ) := by
      rw [mul_pow, Real.sq_sqrt hθPos.le, ← pow_mul, inv_pow]
      have hL2 : L ^ (k * 2) ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL (by omega)
      have hD42 : D_req ^ (2 : ℕ) ≤ D_req ^ (4 : ℕ) :=
        pow_le_pow_right₀ (le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))) (by omega)
      exact (mul_le_mul_of_nonneg_left hL2 hθPos.le).trans (hθSmall.trans (inv_anti₀ (by positivity) hD42))
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hPow
  have hPow1 (k : ℕ) (hk : k ≤ 8) : θ * L ^ k ≤ D_req⁻¹ := by
    have hLk : L ^ k ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL hk
    have hD1 : D_req ≤ D_req ^ (4 : ℕ) := by
      have hGe1 : 1 ≤ D_req := le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
      simpa only [pow_one] using pow_le_pow_right₀ hGe1 (by omega : 1 ≤ 4)
    exact (mul_le_mul_of_nonneg_left hLk hθPos.le).trans (hθSmall.trans (inv_anti₀ hDreqPos hD1))
  -- Step 1: Bound `|iteratedDeriv j (fun y => G (t, y)) y| ≤ M_G * L ^ (j - 1)` for `t ∈ [-w_t, w_t]`, `y ∈ [-1, 1]`!
  have hGSliceDeriv (t : ℝ) (ht : t ∈ Icc (-w_t) w_t) (j : ℕ) (hj1 : 1 ≤ j) (hj40 : j ≤ 40)
      (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      |iteratedDeriv j (fun z : ℝ => G (t, z)) y| ≤ M_G * L ^ (j - 1) := by
    let ι : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ ℝ
    let s : Set (ℝ × ℝ) := {w : ℝ × ℝ | (t, (0 : ℝ)) + w ∈ Ω_G}
    have hsOpen : IsOpen s := hΩG.preimage (continuous_const.add continuous_id)
    have hPreOpen : IsOpen (ι ⁻¹' s) := hsOpen.preimage ι.continuous
    have hInS : ι y ∈ s := by
      show (t, (0 : ℝ)) + ι y ∈ Ω_G
      simpa [ι] using hRΩG ⟨ht, hy⟩
    have hEqFun : (fun z : ℝ => G (t, z)) = (fun w : ℝ × ℝ => G ((t, (0 : ℝ)) + w)) ∘ ι := by
      funext z; simp [ι]
    have hfCD : ContDiffOn ℝ j (fun w : ℝ × ℝ => G ((t, (0 : ℝ)) + w)) s :=
      (hGCD.of_le (by exact_mod_cast hj40)).comp (contDiffOn_const.add contDiffOn_id) fun _ hw => hw
    rw [hEqFun, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)]
    have hCompW := ι.iteratedFDerivWithin_comp_right hfCD hsOpen.uniqueDiffOn hPreOpen.uniqueDiffOn hInS le_rfl
    rw [iteratedFDerivWithin_of_isOpen j hPreOpen hInS,
        iteratedFDerivWithin_of_isOpen j hsOpen hInS] at hCompW
    have hTrans : iteratedFDeriv ℝ j (fun w : ℝ × ℝ => G ((t, (0 : ℝ)) + w)) (ι y) =
        iteratedFDeriv ℝ j G ((t, (0 : ℝ)) + ι y) := iteratedFDeriv_comp_add_left j (t, (0 : ℝ)) (ι y)
    rw [hCompW, hTrans, show (t, (0 : ℝ)) + ι y = (t, y) by simp [ι]]
    refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_).trans
      (hGDeriv j hj1 hj40 (t, y) ⟨ht, hy⟩)
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hNormι (r : ℝ) : ‖ι r‖ = ‖r‖ := by simp [ι, Prod.norm_def]
    simp_rw [hNormι]; exact le_rfl
  -- Step 2: Apply 1D Landau–Kolmogorov to `d_L(y) = g_L y - G(-w_t, y)` and `d_R(y) = g_R y - G(w_t, y)`!
  let d_side (s_t : ℝ) (g_s : ℝ → ℝ) (y : ℝ) : ℝ := g_s y - G (s_t, y)
  have hdSideBounds (s_t : ℝ) (hs_t : s_t ∈ Icc (-w_t) w_t) (g_s : ℝ → ℝ)
      (hgCD : ContDiffOn ℝ 40 g_s U_y)
      (hg0 : ∀ y ∈ Icc (-1 : ℝ) 1, |g_s y - G (s_t, y)| ≤ θ)
      (hgD : ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k g_s y| ≤ B_g * L ^ (k - 1)) :
      let V : Set ℝ := U_y ∩ {y : ℝ | (s_t, y) ∈ Ω_G}
      IsOpen V ∧ Icc (-1 : ℝ) 1 ⊆ V ∧ ContDiffOn ℝ 40 (d_side s_t g_s) V ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, |d_side s_t g_s y| ≤ θ) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, |deriv (d_side s_t g_s) y| ≤ K_1 * Real.sqrt θ * L) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, |deriv (deriv (d_side s_t g_s)) y| ≤ K_2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-1 : ℝ) 1,
        |iteratedDeriv k (d_side s_t g_s) y| ≤ (B_g + M_G) * L ^ (k - 1)) := by
    let V : Set ℝ := U_y ∩ {y : ℝ | (s_t, y) ∈ Ω_G}
    have hVOpen : IsOpen V := hUy.inter (hΩG.preimage (continuous_const.prodMk continuous_id))
    have hVSub : Icc (-1 : ℝ) 1 ⊆ V := fun y hy => ⟨hIccUy hy, hRΩG ⟨hs_t, hy⟩⟩
    have hGSliceCD : ContDiffOn ℝ 40 (fun y : ℝ => G (s_t, y)) V := fun y hy =>
      ((hGCD.contDiffAt (hΩG.mem_nhds hy.2)).comp y (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    have hdCD : ContDiffOn ℝ 40 (d_side s_t g_s) V := (hgCD.mono Set.inter_subset_left).sub hGSliceCD
    have hdK (k : ℕ) (hk1 : 1 ≤ k) (hk40 : k ≤ 40) (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
        |iteratedDeriv k (d_side s_t g_s) y| ≤ (B_g + M_G) * L ^ (k - 1) := by
      have hSubIter : iteratedDeriv k (d_side s_t g_s) y =
          iteratedDeriv k g_s y - iteratedDeriv k (fun z : ℝ => G (s_t, z)) y := by
        have hAt1 : ContDiffAt ℝ k g_s y := (hgCD.of_le (by exact_mod_cast hk40)).contDiffAt (hUy.mem_nhds (hIccUy hy))
        have hAt2 : ContDiffAt ℝ k (fun z : ℝ => G (s_t, z)) y :=
          (hGSliceCD.of_le (by exact_mod_cast hk40)).contDiffAt (hVOpen.mem_nhds (hVSub hy))
        have hSubA := iteratedDeriv_sub (𝕜 := ℝ) (n := k) (x := y) hAt1 hAt2
        exact hSubA
      rw [hSubIter]
      exact (abs_sub _ _).trans ((add_le_add (hgD k hk1 hk40 y hy) (hGSliceDeriv s_t hs_t k hk1 hk40 y hy)).trans_eq (by ring))
    -- 1st derivative via Landau–Kolmogorov:
    have hd1 (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : |deriv (d_side s_t g_s) y| ≤ K_1 * Real.sqrt θ * L := by
      have hLK := abs_deriv_le_of_sup_and_secondDeriv (a := -1) (b := 1) (ε := θ) (M := (B_g + M_G) * L)
        (by norm_num) hθPos.le (by positivity) hVOpen hVSub (hdCD.of_le (by norm_num)) hg0
        (fun z hz => by
          have h2 := hdK 2 (by omega) (by omega) z hz
          simpa only [iteratedDeriv_succ, iteratedDeriv_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one] using h2)
        y hy
      have hMLe : (B_g + M_G) * L + 1 ≤ M_d * L ^ 2 := by
        have hL2 : L ≤ L ^ 2 := by nlinarith [hL]
        have h1L : 1 ≤ L ^ 2 := one_le_pow₀ hL
        dsimp only [M_d]; nlinarith [hL2, h1L, hBg, hMG]
      have hSq : Real.sqrt (θ * ((B_g + M_G) * L + 1)) ≤ Real.sqrt M_d * Real.sqrt θ * L := by
        calc Real.sqrt (θ * ((B_g + M_G) * L + 1))
            ≤ Real.sqrt (θ * (M_d * L ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMLe hθPos.le)
          _ = Real.sqrt M_d * Real.sqrt θ * L := by
              rw [show θ * (M_d * L ^ 2) = M_d * θ * L ^ 2 by ring, Real.sqrt_mul (by positivity),
                Real.sqrt_mul (by positivity), Real.sqrt_sq hLPos.le]
      have hθSq : θ ≤ Real.sqrt θ := by
        have h1 : θ ^ 2 ≤ θ := by nlinarith [hθPos, hθLe1]
        have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hθPos.le] at h2
      have hMdGe1 : 1 ≤ Real.sqrt M_d := Real.one_le_sqrt.mpr hMd1
      have hθ3 : θ ≤ Real.sqrt M_d * Real.sqrt θ * L :=
        calc θ ≤ Real.sqrt θ := hθSq
          _ ≤ Real.sqrt M_d * Real.sqrt θ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hMdGe1
          _ ≤ Real.sqrt M_d * Real.sqrt θ * L := le_mul_of_one_le_right (by positivity) hL
      have hEq4 : 4 * θ / ((1 : ℝ) - -1) = 2 * θ := by ring
      rw [hEq4] at hLK
      dsimp only [K_1]
      linarith only [hLK, hSq, hθ3]
    -- 2nd derivative via Landau–Kolmogorov applied to `deriv (d_side s_t g_s)`:
    have hd2 (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
        |deriv (deriv (d_side s_t g_s)) y| ≤ K_2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
      have hD'CD : ContDiffOn ℝ 2 (deriv (d_side s_t g_s)) V :=
        (hdCD.of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ 40)).deriv_of_isOpen hVOpen (by norm_num)
      have hLK := abs_deriv_le_of_sup_and_secondDeriv (a := -1) (b := 1)
        (ε := K_1 * Real.sqrt θ * L) (M := (B_g + M_G) * L ^ 2)
        (by norm_num) (by positivity) (by positivity) hVOpen hVSub hD'CD hd1
        (fun z hz => by
          have h3 := hdK 3 (by omega) (by omega) z hz
          simpa only [iteratedDeriv_succ, iteratedDeriv_zero, show (3 : ℕ) - 1 = 2 by rfl] using h3)
        y hy
      have hEq4 : 4 * (K_1 * Real.sqrt θ * L) / ((1 : ℝ) - -1) = 2 * K_1 * Real.sqrt θ * L := by ring
      rw [hEq4] at hLK
      have hSq4 : Real.sqrt (Real.sqrt θ) = θ ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hθPos.le]; norm_num
      have hSqLe4 : Real.sqrt θ ≤ θ ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hθPos hθLe1 (by norm_num)
      have hMLe : (B_g + M_G) * L ^ 2 + 1 ≤ M_d * L ^ 2 := by
        have h1L : 1 ≤ L ^ 2 := one_le_pow₀ hL
        dsimp only [M_d]; nlinarith [h1L]
      have hTerm2 : Real.sqrt ((K_1 * Real.sqrt θ * L) * ((B_g + M_G) * L ^ 2 + 1)) ≤
          Real.sqrt (K_1 * M_d + M_d) * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
        have hL34 : L * L ^ 2 ≤ L ^ 4 := by
          have hL1 : 1 ≤ L := hL
          have : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by omega)
          linarith [show L * L ^ 2 = L ^ 3 by ring]
        calc Real.sqrt ((K_1 * Real.sqrt θ * L) * ((B_g + M_G) * L ^ 2 + 1))
            ≤ Real.sqrt ((K_1 * Real.sqrt θ * L) * (M_d * L ^ 2)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMLe (by positivity))
          _ ≤ Real.sqrt ((K_1 * M_d + M_d) * Real.sqrt θ * (L ^ 2) ^ 2) := by
              apply Real.sqrt_le_sqrt
              have h1 : (K_1 * Real.sqrt θ * L) * (M_d * L ^ 2) = (K_1 * M_d) * Real.sqrt θ * (L * L ^ 2) := by ring
              rw [h1]
              have h2 : (K_1 * M_d) * Real.sqrt θ * (L * L ^ 2) ≤ (K_1 * M_d + M_d) * Real.sqrt θ * L ^ 4 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hMd1]) (Real.sqrt_nonneg _)) hL34 (by positivity) (by positivity)
              simpa only [show (L ^ 2) ^ 2 = L ^ 4 by ring] using h2
          _ = Real.sqrt (K_1 * M_d + M_d) * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hSq4, Real.sqrt_sq (by positivity)]
      have hTerm1 : 2 * K_1 * Real.sqrt θ * L ≤ 2 * K_1 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
        have hL12 : L ≤ L ^ (2 : ℕ) := by nlinarith [hL]
        calc 2 * K_1 * Real.sqrt θ * L ≤ 2 * K_1 * θ ^ ((1 : ℝ) / 4) * L :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqLe4 (by positivity)) hLPos.le
          _ ≤ 2 * K_1 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_left hL12 (by positivity)
      dsimp only [K_2]
      linarith only [hLK, hTerm1, hTerm2]
    exact ⟨hVOpen, hVSub, hdCD, hg0, hd1, hd2, hdK⟩
  obtain ⟨hVLOpen, hVLSub, hdLCD, hdL0, hdL1, hdL2, hdLK⟩ :=
    hdSideBounds (-w_t) ⟨le_rfl, by linarith⟩ g_L hgLCD (fun y hy => (hgClose y hy).1)
      (fun k hk1 hk40 y hy => (hgDeriv k hk1 hk40 y hy).1)
  obtain ⟨hVROpen, hVRSub, hdRCD, hdR0, hdR1, hdR2, hdRK⟩ :=
    hdSideBounds w_t ⟨by linarith, le_rfl⟩ g_R hgRCD (fun y hy => (hgClose y hy).2)
      (fun k hk1 hk40 y hy => (hgDeriv k hk1 hk40 y hy).2)
  -- Step 3: Global `C^{40}` blended perturbations `ψ_L, ψ_R : ℝ → ℝ` supported in `(-15/16, 15/16)`!
  let ψ_L (y : ℝ) : ℝ := if y ∈ Ioo (-1 : ℝ) 1 then curvatureVertCutoff y * d_side (-w_t) g_L y else 0
  let ψ_R (y : ℝ) : ℝ := if y ∈ Ioo (-1 : ℝ) 1 then curvatureVertCutoff y * d_side w_t g_R y else 0
  have hψProps (s_t : ℝ) (g_s : ℝ → ℝ) (V : Set ℝ) (hVOpen : IsOpen V) (hVSub : Icc (-1 : ℝ) 1 ⊆ V)
      (hdCD : ContDiffOn ℝ 40 (d_side s_t g_s) V)
      (hd0 : ∀ y ∈ Icc (-1 : ℝ) 1, |d_side s_t g_s y| ≤ θ)
      (hd1 : ∀ y ∈ Icc (-1 : ℝ) 1, |deriv (d_side s_t g_s) y| ≤ K_1 * Real.sqrt θ * L)
      (hd2 : ∀ y ∈ Icc (-1 : ℝ) 1, |deriv (deriv (d_side s_t g_s)) y| ≤ K_2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ))
      (hdK : ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-1 : ℝ) 1,
        |iteratedDeriv k (d_side s_t g_s) y| ≤ (B_g + M_G) * L ^ (k - 1)) :
      let ψ (y : ℝ) : ℝ := if y ∈ Ioo (-1 : ℝ) 1 then curvatureVertCutoff y * d_side s_t g_s y else 0
      ContDiff ℝ 40 ψ ∧
      (∀ y, |ψ y| ≤ θ) ∧
      (∀ y, 15 / 16 ≤ |y| → ψ y = 0) ∧
      (∀ y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), ψ y = d_side s_t g_s y) ∧
      (∀ y, |deriv ψ y| ≤ K_ψ1 * Real.sqrt θ * L) ∧
      (∀ y, |deriv (deriv ψ) y| ≤ K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 39 → ∀ y ∈ Ioo (-1 : ℝ) 1,
        |iteratedDeriv k ψ y| ≤ (2 : ℝ) ^ (39 : ℕ) * C_χ * (B_g + M_G + 1) * L ^ (k - 1)) := by
    intro ψ
    have hZeroOut (y : ℝ) (hy : 15 / 16 ≤ |y|) : ψ y = 0 := by
      dsimp only [ψ]; split_ifs with h
      · rw [curvatureVertCutoff_eq_zero hy, zero_mul]
      · rfl
    have hψCD : ContDiff ℝ 40 ψ := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : |y| < 1
      · have hyIoo : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy
        have hEv : ψ =ᶠ[𝓝 y] fun z => curvatureVertCutoff z * d_side s_t g_s z := by
          filter_upwards [isOpen_Ioo.mem_nhds hyIoo] with z hz; dsimp only [ψ]; rw [if_pos hz]
        exact (((curvatureVertCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).mul
          (hdCD.contDiffAt (hVOpen.mem_nhds (hVSub (Ioo_subset_Icc_self hyIoo))))).congr_of_eventuallyEq hEv
      · push_neg at hy
        have hEv : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          have hOpen : IsOpen {z : ℝ | (15 / 16 : ℝ) < |z|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hOpen.mem_nhds (by linarith : (15 / 16 : ℝ) < |y|)] with z hz
          exact hZeroOut z hz.le
        exact contDiffAt_const.congr_of_eventuallyEq hEv
    have hψ0 (y : ℝ) : |ψ y| ≤ θ := by
      dsimp only [ψ]; split_ifs with h
      · rw [abs_mul, abs_of_nonneg (curvatureVertCutoff_mem_Icc y).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (curvatureVertCutoff_mem_Icc y).2).trans
          (hd0 y (Ioo_subset_Icc_self h))
      · rw [abs_zero]; exact hθPos.le
    have hψ13 (y : ℝ) (hy : y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16)) : ψ y = d_side s_t g_s y := by
      have hyIoo : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp only [ψ]; rw [if_pos hyIoo, curvatureVertCutoff_eq_one hy, one_mul]
    have hψ1 (y : ℝ) : |deriv ψ y| ≤ K_ψ1 * Real.sqrt θ * L := by
      by_cases hy : |y| < 1
      · have hyIoo : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy
        have hEv : ψ =ᶠ[𝓝 y] fun z => curvatureVertCutoff z * d_side s_t g_s z := by
          filter_upwards [isOpen_Ioo.mem_nhds hyIoo] with z hz; dsimp only [ψ]; rw [if_pos hz]
        rw [hEv.deriv_eq]
        have hD1 : HasDerivAt (fun z => curvatureVertCutoff z * d_side s_t g_s z)
            (deriv curvatureVertCutoff y * d_side s_t g_s y + curvatureVertCutoff y * deriv (d_side s_t g_s) y) y :=
          ((curvatureVertCutoff_contDiff.differentiable (by simp) y).hasDerivAt).mul
            (((hdCD.contDiffAt (hVOpen.mem_nhds (hVSub (Ioo_subset_Icc_self hyIoo)))).differentiableAt (by simp)).hasDerivAt)
        rw [hD1.deriv]
        have hχ0 := hCχBd 0 (by omega) y; rw [iteratedDeriv_zero] at hχ0
        have hχ1 := hCχBd 1 (by omega) y; rw [iteratedDeriv_one] at hχ1
        have hθSq : θ ≤ Real.sqrt θ := by
          have h1 : θ ^ 2 ≤ θ := by nlinarith [hθPos, hθLe1]
          have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hθPos.le] at h2
        have hA := mul_le_mul hχ1 (hd0 y (Ioo_subset_Icc_self hyIoo)) (abs_nonneg _) (by positivity)
        have hB := mul_le_mul hχ0 (hd1 y (Ioo_subset_Icc_self hyIoo)) (abs_nonneg _) (by positivity)
        have hTri := abs_add_le (deriv curvatureVertCutoff y * d_side s_t g_s y)
          (curvatureVertCutoff y * deriv (d_side s_t g_s) y)
        rw [abs_mul, abs_mul] at hTri
        dsimp only [K_ψ1]
        have h1 : C_χ * θ ≤ C_χ * Real.sqrt θ * L := by
          calc C_χ * θ ≤ C_χ * Real.sqrt θ := mul_le_mul_of_nonneg_left hθSq (by positivity)
            _ ≤ C_χ * Real.sqrt θ * L := le_mul_of_one_le_right (by positivity) hL
        linarith only [hTri, hA, hB, h1]
      · push_neg at hy
        have hEv : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          have hOpen : IsOpen {z : ℝ | (15 / 16 : ℝ) < |z|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hOpen.mem_nhds (by linarith : (15 / 16 : ℝ) < |y|)] with z hz
          exact hZeroOut z hz.le
        rw [hEv.deriv_eq, deriv_const, abs_zero]; positivity
    have hψ2 (y : ℝ) : |deriv (deriv ψ) y| ≤ K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
      by_cases hy : |y| < 1
      · have hyIoo : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy
        have hEv : ψ =ᶠ[𝓝 y] fun z => curvatureVertCutoff z * d_side s_t g_s z := by
          filter_upwards [isOpen_Ioo.mem_nhds hyIoo] with z hz; dsimp only [ψ]; rw [if_pos hz]
        rw [hEv.deriv.deriv_eq]
        have hLeib := iteratedDeriv_mul_of_open isOpen_Ioo 2
          ((curvatureVertCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
          ((hdCD.of_le (by norm_num)).mono (Ioo_subset_Icc_self.trans hVSub)) y hyIoo
        simp only [iteratedDeriv_succ, iteratedDeriv_zero, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self,
          show (2 : ℕ).choose 1 = 2 by rfl, Nat.cast_one, Nat.cast_ofNat, one_mul] at hLeib
        rw [hLeib]
        have hχ0 := hCχBd 0 (by omega) y; rw [iteratedDeriv_zero] at hχ0
        have hχ1 := hCχBd 1 (by omega) y; rw [iteratedDeriv_one] at hχ1
        have hχ2 := hCχBd 2 (by omega) y; simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hχ2
        have hθ4 : θ ≤ θ ^ ((1 : ℝ) / 4) := Real.self_le_rpow_of_le_one hθPos.le hθLe1 (by norm_num)
        have hSq4 : Real.sqrt θ ≤ θ ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hθPos hθLe1 (by norm_num)
        have hL12 : L ≤ L ^ (2 : ℕ) := by nlinarith [hL]
        have h1L2 : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
        have hA := mul_le_mul hχ0 (hd2 y (Ioo_subset_Icc_self hyIoo)) (abs_nonneg _) (by positivity)
        have hB := mul_le_mul hχ1 (hd1 y (Ioo_subset_Icc_self hyIoo)) (abs_nonneg _) (by positivity)
        have hC := mul_le_mul hχ2 (hd0 y (Ioo_subset_Icc_self hyIoo)) (abs_nonneg _) (by positivity)
        have hT1 := abs_add_le (curvatureVertCutoff y * deriv (deriv (d_side s_t g_s)) y +
          2 * deriv curvatureVertCutoff y * deriv (d_side s_t g_s) y)
          (deriv (deriv curvatureVertCutoff) y * d_side s_t g_s y)
        have hT2 := abs_add_le (curvatureVertCutoff y * deriv (deriv (d_side s_t g_s)) y)
          (2 * deriv curvatureVertCutoff y * deriv (d_side s_t g_s) y)
        simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_assoc] at hT1 hT2
        have hB' : C_χ * (K_1 * Real.sqrt θ * L) ≤ C_χ * K_1 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
          calc C_χ * (K_1 * Real.sqrt θ * L)
              ≤ C_χ * (K_1 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hSq4 (by positivity)) hL12 hLPos.le (by positivity)) (by positivity)
            _ = C_χ * K_1 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by ring
        have hC' : C_χ * θ ≤ C_χ * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
          calc C_χ * θ ≤ C_χ * θ ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hθ4 (by positivity)
            _ ≤ C_χ * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := le_mul_of_one_le_right (by positivity) h1L2
        have hSum : |curvatureVertCutoff y * deriv (deriv (d_side s_t g_s)) y +
            2 * deriv curvatureVertCutoff y * deriv (d_side s_t g_s) y +
            deriv (deriv curvatureVertCutoff) y * d_side s_t g_s y| ≤
            C_χ * (K_2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) +
            2 * (C_χ * K_1 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) +
            C_χ * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
          rw [mul_assoc (2 : ℝ)]
          linarith only [hT1, hT2, hA, hB, hC, hB', hC']
        exact hSum.trans_eq (by dsimp only [K_ψ2]; ring)
      · push_neg at hy
        have hEv : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          have hOpen : IsOpen {z : ℝ | (15 / 16 : ℝ) < |z|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hOpen.mem_nhds (by linarith : (15 / 16 : ℝ) < |y|)] with z hz
          exact hZeroOut z hz.le
        rw [hEv.deriv.deriv_eq, deriv_const', deriv_const, abs_zero]; positivity
    have hψK (k : ℕ) (hk1 : 1 ≤ k) (hk39 : k ≤ 39) (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
        |iteratedDeriv k ψ y| ≤ (2 : ℝ) ^ (39 : ℕ) * C_χ * (B_g + M_G + 1) * L ^ (k - 1) := by
      have hEv : ψ =ᶠ[𝓝 y] fun z => curvatureVertCutoff z * d_side s_t g_s z := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz; dsimp only [ψ]; rw [if_pos hz]
      rw [hEv.iteratedDeriv_eq k]
      have hL1 := abs_iteratedDeriv_mul_le isOpen_Ioo (K := 39)
        ((curvatureVertCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
        ((hdCD.of_le (by norm_num)).mono (Ioo_subset_Icc_self.trans hVSub))
        (by positivity) (by positivity) hL
        (fun j hj z _ => hCχBd j hj z)
        (fun z hz => (hd0 z (Ioo_subset_Icc_self hz)).trans hθLe1)
        (fun j hj1 hj39 z hz => hdK j hj1 (by omega) z (Ioo_subset_Icc_self hz))
        k hk1 hk39 y hy
      refine hL1.trans ?_
      have hPow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (39 : ℕ) := pow_le_pow_right₀ (by norm_num) hk39
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity)) (by positivity)
    exact ⟨hψCD, hψ0, hZeroOut, hψ13, hψ1, hψ2, hψK⟩
  obtain ⟨hψLCD, hψL0, hψLOut, hψL13, hψL1, hψL2, hψLK⟩ :
      ContDiff ℝ 40 ψ_L ∧ (∀ y : ℝ, |ψ_L y| ≤ θ) ∧ (∀ y : ℝ, 15 / 16 ≤ |y| → ψ_L y = 0) ∧
      (∀ y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), ψ_L y = d_side (-w_t) g_L y) ∧
      (∀ y : ℝ, |deriv ψ_L y| ≤ K_ψ1 * Real.sqrt θ * L) ∧
      (∀ y : ℝ, |deriv (deriv ψ_L) y| ≤ K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 39 → ∀ y ∈ Ioo (-1 : ℝ) 1,
        |iteratedDeriv k ψ_L y| ≤ (2 : ℝ) ^ (39 : ℕ) * C_χ * (B_g + M_G + 1) * L ^ (k - 1)) :=
    hψProps (-w_t) g_L _ hVLOpen hVLSub hdLCD hdL0 hdL1 hdL2 hdLK
  obtain ⟨hψRCD, hψR0, hψROut, hψR13, hψR1, hψR2, hψRK⟩ :
      ContDiff ℝ 40 ψ_R ∧ (∀ y : ℝ, |ψ_R y| ≤ θ) ∧ (∀ y : ℝ, 15 / 16 ≤ |y| → ψ_R y = 0) ∧
      (∀ y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), ψ_R y = d_side w_t g_R y) ∧
      (∀ y : ℝ, |deriv ψ_R y| ≤ K_ψ1 * Real.sqrt θ * L) ∧
      (∀ y : ℝ, |deriv (deriv ψ_R) y| ≤ K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 39 → ∀ y ∈ Ioo (-1 : ℝ) 1,
        |iteratedDeriv k ψ_R y| ≤ (2 : ℝ) ^ (39 : ℕ) * C_χ * (B_g + M_G + 1) * L ^ (k - 1)) :=
    hψProps w_t g_R _ hVROpen hVRSub hdRCD hdR0 hdR1 hdR2 hdRK
  -- Step 4: Blended boundary extension `φ(t, y) := G(t, y) + ((w_t - t)/(2 w_t)) ψ_L(y) + ((t + w_t)/(2 w_t)) ψ_R(y)`!
  let α_L (t : ℝ) : ℝ := (w_t - t) / (2 * w_t)
  let α_R (t : ℝ) : ℝ := (t + w_t) / (2 * w_t)
  let φ (p : ℝ × ℝ) : ℝ := G p + α_L p.1 * ψ_L p.2 + α_R p.1 * ψ_R p.2
  have hαSum (t : ℝ) : α_L t + α_R t = 1 := by dsimp only [α_L, α_R]; field_simp [hwtPos.ne']; ring
  have hαNN (t : ℝ) (ht : t ∈ Icc (-w_t) w_t) : 0 ≤ α_L t ∧ 0 ≤ α_R t :=
    ⟨div_nonneg (by linarith [ht.2]) (by positivity), div_nonneg (by linarith [ht.1]) (by positivity)⟩
  have hφCD : ContDiffOn ℝ 2 φ Ω_G := by
    have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => α_L p.1 * ψ_L p.2 + α_R p.1 * ψ_R p.2) := by
      have haL : ContDiff ℝ 2 (fun p : ℝ × ℝ => α_L p.1) :=
        ((contDiff_const.sub contDiff_fst).div_const (2 * w_t))
      have haR : ContDiff ℝ 2 (fun p : ℝ × ℝ => α_R p.1) :=
        ((contDiff_fst.add contDiff_const).div_const (2 * w_t))
      exact (haL.mul ((hψLCD.of_le (by norm_num)).comp contDiff_snd)).add
        (haR.mul ((hψRCD.of_le (by norm_num)).comp contDiff_snd))
    have hEq : φ = fun p => G p + (α_L p.1 * ψ_L p.2 + α_R p.1 * ψ_R p.2) := by funext p; dsimp only [φ]; ring
    rw [hEq]; exact (hGCD.of_le (by norm_num)).add h1.contDiffOn
  have hφClose (p : ℝ × ℝ) (hp : p ∈ R) : |φ p - G p| ≤ θ := by
    have h1 : φ p - G p = α_L p.1 * ψ_L p.2 + α_R p.1 * ψ_R p.2 := by dsimp only [φ]; ring
    rw [h1]
    have ⟨haL, haR⟩ := hαNN p.1 hp.1
    calc |α_L p.1 * ψ_L p.2 + α_R p.1 * ψ_R p.2|
        ≤ α_L p.1 * |ψ_L p.2| + α_R p.1 * |ψ_R p.2| := by
          have hT := abs_add_le (α_L p.1 * ψ_L p.2) (α_R p.1 * ψ_R p.2)
          rw [abs_mul, abs_mul, abs_of_nonneg haL, abs_of_nonneg haR] at hT; exact hT
      _ ≤ α_L p.1 * θ + α_R p.1 * θ := add_le_add (mul_le_mul_of_nonneg_left (hψL0 _) haL) (mul_le_mul_of_nonneg_left (hψR0 _) haR)
      _ = θ := by rw [← add_mul, hαSum p.1, one_mul]
  -- Derivatives & PDE residual of `φ` on `R`!
  have hφDerivs (p : ℝ × ℝ) (hp : p ∈ R) :
      inverseHeightPartialY φ p = inverseHeightPartialY G p + α_L p.1 * deriv ψ_L p.2 + α_R p.1 * deriv ψ_R p.2 ∧
      inverseHeightSecondY φ p = inverseHeightSecondY G p + α_L p.1 * deriv (deriv ψ_L) p.2 + α_R p.1 * deriv (deriv ψ_R) p.2 ∧
      inverseHeightSecondT φ p = inverseHeightSecondT G p ∧
      fderiv ℝ φ p (1, 0) = fderiv ℝ G p (1, 0) + L * (ψ_R p.2 - ψ_L p.2) := by
    have hpΩ : p ∈ Ω_G := hRΩG hp
    have hGyD : HasDerivAt (fun y => G (p.1, y)) (inverseHeightPartialY G p) p.2 :=
      (((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds hpΩ)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt one_ne_zero).hasDerivAt
    have hψLD := (hψLCD.differentiable (by norm_num) p.2).hasDerivAt
    have hψRD := (hψRCD.differentiable (by norm_num) p.2).hasDerivAt
    have hφy : inverseHeightPartialY φ p = inverseHeightPartialY G p + α_L p.1 * deriv ψ_L p.2 + α_R p.1 * deriv ψ_R p.2 := by
      unfold inverseHeightPartialY
      exact ((hGyD.add (hψLD.const_mul (α_L p.1))).add (hψRD.const_mul (α_R p.1))).deriv
    have hφyy : inverseHeightSecondY φ p = inverseHeightSecondY G p + α_L p.1 * deriv (deriv ψ_L) p.2 + α_R p.1 * deriv (deriv ψ_R) p.2 := by
      unfold inverseHeightSecondY
      have hOpenY : IsOpen {y : ℝ | (p.1, y) ∈ Ω_G} := hΩG.preimage (continuous_const.prodMk continuous_id)
      have hEv : deriv (fun y => φ (p.1, y)) =ᶠ[𝓝 p.2]
          fun y => inverseHeightPartialY G (p.1, y) + α_L p.1 * deriv ψ_L y + α_R p.1 * deriv ψ_R y := by
        filter_upwards [hOpenY.mem_nhds hpΩ] with y hy
        have h1 : HasDerivAt (fun z => G (p.1, z)) (inverseHeightPartialY G (p.1, y)) y :=
          (((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds hy)).comp y (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt one_ne_zero).hasDerivAt
        exact ((h1.add ((hψLCD.differentiable (by norm_num) y).hasDerivAt.const_mul (α_L p.1))).add
          ((hψRCD.differentiable (by norm_num) y).hasDerivAt.const_mul (α_R p.1))).deriv
      rw [hEv.deriv_eq]
      have hGSlice2 : ContDiffOn ℝ 2 (fun y => G (p.1, y)) {y : ℝ | (p.1, y) ∈ Ω_G} :=
        (hGCD.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => hy
      have hG2 : HasDerivAt (fun y => inverseHeightPartialY G (p.1, y)) (inverseHeightSecondY G p) p.2 :=
        (((hGSlice2.deriv_of_isOpen hOpenY (by norm_num)).contDiffAt (hOpenY.mem_nhds hpΩ)).differentiableAt one_ne_zero).hasDerivAt
      have hψL2D := ((hψLCD.of_le (by norm_num)).differentiable_deriv_two p.2).hasDerivAt
      have hψR2D := ((hψRCD.of_le (by norm_num)).differentiable_deriv_two p.2).hasDerivAt
      exact ((hG2.add (hψL2D.const_mul (α_L p.1))).add (hψR2D.const_mul (α_R p.1))).deriv
    have hGtD (t : ℝ) (ht : (t, p.2) ∈ Ω_G) :
        HasDerivAt (fun s => φ (s, p.2)) (deriv (fun s => G (s, p.2)) t + L * (ψ_R p.2 - ψ_L p.2)) t := by
      have h1 : HasDerivAt (fun s => G (s, p.2)) (deriv (fun s => G (s, p.2)) t) t :=
        (((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds ht)).comp t (contDiffAt_id.prodMk contDiffAt_const) |>.differentiableAt one_ne_zero).hasDerivAt
      have h2 : HasDerivAt (fun s => α_L s * ψ_L p.2) (-(1 / (2 * w_t)) * ψ_L p.2) t := by
        have ha : HasDerivAt α_L (-(1 / (2 * w_t))) t := by
          unfold α_L
          have hb := ((hasDerivAt_const t w_t).sub (hasDerivAt_id' t)).div_const (2 * w_t)
          convert hb using 1; ring
        exact ha.mul_const (ψ_L p.2)
      have h3 : HasDerivAt (fun s => α_R s * ψ_R p.2) ((1 / (2 * w_t)) * ψ_R p.2) t := by
        have ha : HasDerivAt α_R (1 / (2 * w_t)) t := by
          unfold α_R
          have hb := ((hasDerivAt_id' t).add_const w_t).div_const (2 * w_t)
          convert hb using 1
        exact ha.mul_const (ψ_R p.2)
      refine ((h1.add h2).add h3).congr_deriv ?_
      have hInvWt : 1 / (2 * w_t) = L := by dsimp only [w_t]; field_simp [hLPos.ne']
      rw [hInvWt]; ring
    have hφtt : inverseHeightSecondT φ p = inverseHeightSecondT G p := by
      unfold inverseHeightSecondT
      have hOpenT : IsOpen {t : ℝ | (t, p.2) ∈ Ω_G} := hΩG.preimage (continuous_id.prodMk continuous_const)
      have hEv : deriv (fun t => φ (t, p.2)) =ᶠ[𝓝 p.1]
          fun t => deriv (fun s => G (s, p.2)) t + L * (ψ_R p.2 - ψ_L p.2) := by
        filter_upwards [hOpenT.mem_nhds hpΩ] with t ht; exact (hGtD t ht).deriv
      rw [hEv.deriv_eq, deriv_add_const]
    have hφt : fderiv ℝ φ p (1, 0) = fderiv ℝ G p (1, 0) + L * (ψ_R p.2 - ψ_L p.2) := by
      have hLine : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hDφ := (((hφCD.contDiffAt (hΩG.mem_nhds hpΩ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 hLine).deriv
      have hDG := (((hGCD.of_le (show (2 : WithTop ℕ∞) ≤ 40 by norm_num)).contDiffAt (hΩG.mem_nhds hpΩ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 hLine |>.deriv
      change fderiv ℝ φ p (1, 0) = fderiv ℝ G p (1, 0) + L * (ψ_R p.2 - ψ_L p.2)
      rw [← hDφ, ← hDG]; exact (hGtD p.1 hpΩ).deriv
    exact ⟨hφy, hφyy, hφtt, hφt⟩
  -- Check `|φ_y - G_y| ≤ c_lo / 16`, `|φ_t - G_t| ≤ 1`, and `|φ_tt + π² φ_y⁻⁴ φ_yy| ≤ 1 / 2` on `R`!
  have hφSlopeErr (p : ℝ × ℝ) (hp : p ∈ R) : |inverseHeightPartialY φ p - inverseHeightPartialY G p| ≤ c_lo / 16 := by
    have ⟨hφy, _, _, _⟩ := hφDerivs p hp
    have ⟨haL, haR⟩ := hαNN p.1 hp.1
    rw [hφy, show inverseHeightPartialY G p + α_L p.1 * deriv ψ_L p.2 + α_R p.1 * deriv ψ_R p.2 - inverseHeightPartialY G p =
      α_L p.1 * deriv ψ_L p.2 + α_R p.1 * deriv ψ_R p.2 by ring]
    have h1 : |α_L p.1 * deriv ψ_L p.2 + α_R p.1 * deriv ψ_R p.2| ≤ K_ψ1 * Real.sqrt θ * L := by
      have hT := abs_add_le (α_L p.1 * deriv ψ_L p.2) (α_R p.1 * deriv ψ_R p.2)
      rw [abs_mul, abs_mul, abs_of_nonneg haL, abs_of_nonneg haR] at hT
      calc _ ≤ α_L p.1 * (K_ψ1 * Real.sqrt θ * L) + α_R p.1 * (K_ψ1 * Real.sqrt θ * L) :=
            hT.trans (add_le_add (mul_le_mul_of_nonneg_left (hψL1 _) haL) (mul_le_mul_of_nonneg_left (hψR1 _) haR))
        _ = K_ψ1 * Real.sqrt θ * L := by rw [← add_mul, hαSum p.1, one_mul]
    have h2 : K_ψ1 * (Real.sqrt θ * L) ≤ K_ψ1 * D_req⁻¹ :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hRoot2 1 (by omega)) (by positivity)
    have h3 : 16 * K_ψ1 / c_lo ≤ D_req := le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
    have h4 : K_ψ1 * D_req⁻¹ ≤ c_lo / 16 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hDreqPos (by norm_num)]
      have h5 := (div_le_iff₀ hclo).mp h3
      linarith
    linarith only [h1, h2, h4]
  have hφSlope (p : ℝ × ℝ) (hp : p ∈ R) :
      (3 / 4 : ℝ) * c_lo ≤ -inverseHeightPartialY φ p ∧ -inverseHeightPartialY φ p ≤ (3 / 2 : ℝ) * c_hi := by
    have ⟨hLo, hHi⟩ := hGSlope p (hRΩG hp)
    have hE := abs_le.mp (hφSlopeErr p hp)
    exact ⟨by linarith, by linarith⟩
  have hφMt (p : ℝ × ℝ) (hp : p ∈ R) : |fderiv ℝ φ p (1, 0)| ≤ M_t + 1 := by
    have ⟨_, _, _, hφt⟩ := hφDerivs p hp
    rw [hφt]
    have h1 : |L * (ψ_R p.2 - ψ_L p.2)| ≤ 2 * (θ * L) := by
      rw [abs_mul, abs_of_pos hLPos]
      have h2 := (abs_sub (ψ_R p.2) (ψ_L p.2)).trans (add_le_add (hψR0 _) (hψL0 _))
      nlinarith
    have h2 : θ * L ≤ 1 / 4 := by
      have hA : θ * L ≤ D_req⁻¹ := by simpa only [pow_one] using hPow1 1 (by omega)
      have hB : 4 ≤ D_req := (le_max_right _ _).trans (le_max_right _ _)
      exact hA.trans (by simpa only [one_div] using inv_anti₀ (by norm_num) hB)
    exact (abs_add_le _ _).trans (by linarith [hGMt p hp, h1, h2])
  have hφRes (p : ℝ × ℝ) (hp : p ∈ R) :
      |inverseHeightSecondT φ p + Real.pi ^ 2 * (inverseHeightPartialY φ p)⁻¹ ^ 4 * inverseHeightSecondY φ p| ≤ 1 / 2 := by
    have ⟨hφy, hφyy, hφtt, _⟩ := hφDerivs p hp
    have hGP := hGPDE p (hRΩG hp); dsimp only [SatisfiesInverseHeightEquation] at hGP
    have hSplit : inverseHeightSecondT φ p + Real.pi ^ 2 * (inverseHeightPartialY φ p)⁻¹ ^ 4 * inverseHeightSecondY φ p =
        Real.pi ^ 2 * ((inverseHeightPartialY φ p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4) * inverseHeightSecondY G p +
        Real.pi ^ 2 * (inverseHeightPartialY φ p)⁻¹ ^ 4 * (inverseHeightSecondY φ p - inverseHeightSecondY G p) := by
      rw [hφtt]; linear_combination hGP
    rw [hSplit]
    -- MVT on `s ↦ s⁻¹ ^ 4` for `s ∈ [-(2 c_hi), -(c_lo / 2)]`: `|a⁻⁴ - b⁻⁴| ≤ 128 * c_lo⁻⁵ * |a - b|`!
    have hInv4Diff : |(inverseHeightPartialY φ p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4| ≤
        128 * c_lo⁻¹ ^ 5 * |inverseHeightPartialY φ p - inverseHeightPartialY G p| := by
      let a := -inverseHeightPartialY φ p
      let b := -inverseHeightPartialY G p
      have haLo : c_lo / 2 ≤ a := by linarith [(hφSlope p hp).1]
      have hbLo : c_lo / 2 ≤ b := by linarith [(hGSlope p (hRΩG hp)).1]
      have haPos : 0 < a := lt_of_lt_of_le (half_pos hclo) haLo
      have hbPos : 0 < b := lt_of_lt_of_le (half_pos hclo) hbLo
      have hNeg4 (z : ℝ) : (-z)⁻¹ ^ 4 = z⁻¹ ^ 4 := by rw [inv_neg, neg_pow]; norm_num
      have hEq1 : (inverseHeightPartialY φ p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4 = a⁻¹ ^ 4 - b⁻¹ ^ 4 := by
        dsimp only [a, b]; rw [hNeg4, hNeg4]
      have hEq2 : |inverseHeightPartialY φ p - inverseHeightPartialY G p| = |a - b| := by
        dsimp only [a, b]; rw [show -inverseHeightPartialY φ p - -inverseHeightPartialY G p =
          -(inverseHeightPartialY φ p - inverseHeightPartialY G p) by ring, abs_neg]
      rw [hEq1, hEq2]
      have hAlg : a⁻¹ ^ 4 - b⁻¹ ^ 4 = (b - a) * (a⁻¹ ^ 4 * b⁻¹ + a⁻¹ ^ 3 * b⁻¹ ^ 2 + a⁻¹ ^ 2 * b⁻¹ ^ 3 + a⁻¹ * b⁻¹ ^ 4) := by
        field_simp [haPos.ne', hbPos.ne']; ring
      rw [hAlg, abs_mul, abs_sub_comm]
      have haInv : a⁻¹ ≤ 2 * c_lo⁻¹ := by
        have := inv_anti₀ (half_pos hclo) haLo; rwa [inv_div, div_eq_mul_inv] at this
      have hbInv : b⁻¹ ≤ 2 * c_lo⁻¹ := by
        have := inv_anti₀ (half_pos hclo) hbLo; rwa [inv_div, div_eq_mul_inv] at this
      have hTermPos : 0 ≤ a⁻¹ ^ 4 * b⁻¹ + a⁻¹ ^ 3 * b⁻¹ ^ 2 + a⁻¹ ^ 2 * b⁻¹ ^ 3 + a⁻¹ * b⁻¹ ^ 4 := by positivity
      rw [abs_of_nonneg hTermPos]
      have hSumLe : a⁻¹ ^ 4 * b⁻¹ + a⁻¹ ^ 3 * b⁻¹ ^ 2 + a⁻¹ ^ 2 * b⁻¹ ^ 3 + a⁻¹ * b⁻¹ ^ 4 ≤ 128 * c_lo⁻¹ ^ 5 := by
        have hP (i j : ℕ) (hij : i + j = 5) : a⁻¹ ^ i * b⁻¹ ^ j ≤ (2 * c_lo⁻¹) ^ 5 := by
          calc a⁻¹ ^ i * b⁻¹ ^ j ≤ (2 * c_lo⁻¹) ^ i * (2 * c_lo⁻¹) ^ j :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) haInv i) (pow_le_pow_left₀ (by positivity) hbInv j) (by positivity) (by positivity)
            _ = (2 * c_lo⁻¹) ^ 5 := by rw [← pow_add, hij]
        have h1 := hP 4 1 rfl; have h2 := hP 3 2 rfl; have h3 := hP 2 3 rfl; have h4 := hP 1 4 rfl
        have h25 : (2 * c_lo⁻¹) ^ 5 = 32 * c_lo⁻¹ ^ 5 := by ring
        linarith
      exact (mul_le_mul_of_nonneg_left hSumLe (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hGyyBd : |inverseHeightSecondY G p| ≤ M_G * L := by
      have h2 := hGSliceDeriv p.1 hp.1 2 (by omega) (by omega) p.2 hp.2
      simpa only [inverseHeightSecondY, iteratedDeriv_succ, iteratedDeriv_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one] using h2
    have hφyInv4 : |(inverseHeightPartialY φ p)⁻¹ ^ 4| ≤ 16 * c_lo⁻¹ ^ 4 := by
      have haLo : c_lo / 2 ≤ -inverseHeightPartialY φ p := by linarith [(hφSlope p hp).1]
      have hNeg4 : (inverseHeightPartialY φ p)⁻¹ ^ 4 = (-inverseHeightPartialY φ p)⁻¹ ^ 4 := by
        rw [inv_neg, neg_pow]; norm_num
      rw [hNeg4, abs_of_nonneg (by positivity)]
      have haInv : (-inverseHeightPartialY φ p)⁻¹ ≤ 2 * c_lo⁻¹ := by
        have := inv_anti₀ (half_pos hclo) haLo; rwa [inv_div, div_eq_mul_inv] at this
      calc (-inverseHeightPartialY φ p)⁻¹ ^ 4 ≤ (2 * c_lo⁻¹) ^ 4 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [haLo, hclo])) haInv 4
        _ = 16 * c_lo⁻¹ ^ 4 := by ring
    have ⟨haL, haR⟩ := hαNN p.1 hp.1
    have hDiffY : |inverseHeightPartialY φ p - inverseHeightPartialY G p| ≤ K_ψ1 * Real.sqrt θ * L := by
      rw [hφy, show inverseHeightPartialY G p + α_L p.1 * deriv ψ_L p.2 + α_R p.1 * deriv ψ_R p.2 - inverseHeightPartialY G p =
        α_L p.1 * deriv ψ_L p.2 + α_R p.1 * deriv ψ_R p.2 by ring]
      have hT := abs_add_le (α_L p.1 * deriv ψ_L p.2) (α_R p.1 * deriv ψ_R p.2)
      rw [abs_mul, abs_mul, abs_of_nonneg haL, abs_of_nonneg haR] at hT
      calc _ ≤ α_L p.1 * (K_ψ1 * Real.sqrt θ * L) + α_R p.1 * (K_ψ1 * Real.sqrt θ * L) :=
            hT.trans (add_le_add (mul_le_mul_of_nonneg_left (hψL1 _) haL) (mul_le_mul_of_nonneg_left (hψR1 _) haR))
        _ = K_ψ1 * Real.sqrt θ * L := by rw [← add_mul, hαSum p.1, one_mul]
    have hDiffYY : |inverseHeightSecondY φ p - inverseHeightSecondY G p| ≤ K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
      rw [hφyy, show inverseHeightSecondY G p + α_L p.1 * deriv (deriv ψ_L) p.2 + α_R p.1 * deriv (deriv ψ_R) p.2 -
        inverseHeightSecondY G p = α_L p.1 * deriv (deriv ψ_L) p.2 + α_R p.1 * deriv (deriv ψ_R) p.2 by ring]
      have hT := abs_add_le (α_L p.1 * deriv (deriv ψ_L) p.2) (α_R p.1 * deriv (deriv ψ_R) p.2)
      rw [abs_mul, abs_mul, abs_of_nonneg haL, abs_of_nonneg haR] at hT
      calc _ ≤ α_L p.1 * (K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) + α_R p.1 * (K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) :=
            hT.trans (add_le_add (mul_le_mul_of_nonneg_left (hψL2 _) haL) (mul_le_mul_of_nonneg_left (hψR2 _) haR))
        _ = K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by rw [← add_mul, hαSum p.1, one_mul]
    have hT1 : |Real.pi ^ 2 * ((inverseHeightPartialY φ p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4) * inverseHeightSecondY G p| ≤
        Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * M_G * K_ψ1) * D_req⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
      have hSqL : Real.sqrt θ * L ^ (2 : ℕ) ≤ D_req⁻¹ := hRoot2 2 (by omega)
      calc Real.pi ^ 2 * |(inverseHeightPartialY φ p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4| * |inverseHeightSecondY G p|
          ≤ Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * (K_ψ1 * Real.sqrt θ * L)) * (M_G * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hInv4Diff.trans (mul_le_mul_of_nonneg_left hDiffY (by positivity))) (by positivity))
              hGyyBd (abs_nonneg _) (by positivity)
        _ = Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * M_G * K_ψ1) * (Real.sqrt θ * L ^ (2 : ℕ)) := by ring
        _ ≤ Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * M_G * K_ψ1) * D_req⁻¹ :=
            mul_le_mul_of_nonneg_left hSqL (by positivity)
    have hT2 : |Real.pi ^ 2 * (inverseHeightPartialY φ p)⁻¹ ^ 4 * (inverseHeightSecondY φ p - inverseHeightSecondY G p)| ≤
        Real.pi ^ 2 * (16 * c_lo⁻¹ ^ 4 * K_ψ2) * D_req⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
      have hR4L : θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) ≤ D_req⁻¹ := hRoot4 2 (by omega)
      calc Real.pi ^ 2 * |(inverseHeightPartialY φ p)⁻¹ ^ 4| * |inverseHeightSecondY φ p - inverseHeightSecondY G p|
          ≤ Real.pi ^ 2 * (16 * c_lo⁻¹ ^ 4) * (K_ψ2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hφyInv4 (by positivity)) hDiffYY (abs_nonneg _) (by positivity)
        _ = Real.pi ^ 2 * (16 * c_lo⁻¹ ^ 4 * K_ψ2) * (θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) := by ring
        _ ≤ Real.pi ^ 2 * (16 * c_lo⁻¹ ^ 4 * K_ψ2) * D_req⁻¹ :=
            mul_le_mul_of_nonneg_left hR4L (by positivity)
    have hKresD : K_res * D_req⁻¹ ≤ 1 / 4 := by
      have h1 : 4 * K_res ≤ D_req := le_trans (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
      rw [← div_eq_mul_inv, div_le_iff₀ hDreqPos]; linarith
    have hSum : Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * M_G * K_ψ1) * D_req⁻¹ +
        Real.pi ^ 2 * (16 * c_lo⁻¹ ^ 4 * K_ψ2) * D_req⁻¹ ≤ K_res * D_req⁻¹ := by
      dsimp only [K_res]; nlinarith [inv_pos.mpr hDreqPos]
    exact (abs_add_le _ _).trans (by linarith only [hT1, hT2, hSum, hKresD])
  -- Step 5: Construct the 8 explicit strict `C²` classical barriers touching `φ` on all 4 edges!
  -- Left/Right: `φ ± Q_L(t)` (`Q_L(t) = (t + w_t)(3 w_t - t)`) and `φ ± Q_R(t)` (`Q_R(t) = (w_t - t)(3 w_t + t)`)!
  let Q_L (t : ℝ) : ℝ := (t + w_t) * (3 * w_t - t)
  let Q_R (t : ℝ) : ℝ := (w_t - t) * (3 * w_t + t)
  let W_left_sup (p : ℝ × ℝ) : ℝ := φ p + Q_L p.1
  let W_left_sub (p : ℝ × ℝ) : ℝ := φ p - Q_L p.1
  let W_right_sup (p : ℝ × ℝ) : ℝ := φ p + Q_R p.1
  let W_right_sub (p : ℝ × ℝ) : ℝ := φ p - Q_R p.1
  -- Bottom/Top: `G ± 2 θ (1 - exp(-λ (1 ± y)))` with `λ = K_lam * L`!
  let lam_b : ℝ := K_lam * L
  have hlamGe64 : 64 ≤ lam_b := by
    have h1 : 64 ≤ K_lam := by dsimp only [K_lam]; linarith [show (0 : ℝ) ≤ 4096 * c_hi ^ 4 * c_lo⁻¹ ^ 5 * (M_G + 1) by positivity]
    dsimp only [lam_b]; nlinarith [h1, hL]
  have hlamPos : 0 < lam_b := by linarith
  have h2θlam : 2 * θ * lam_b ≤ c_lo / 16 := by
    dsimp only [lam_b]
    have h1 : θ * L ≤ D_req⁻¹ := by simpa only [pow_one] using hPow1 1 (by omega)
    have h2 : 32 * K_lam / c_lo ≤ D_req := le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    have h3 : 2 * K_lam * D_req⁻¹ ≤ c_lo / 16 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hDreqPos (by norm_num)]
      have h4 := (div_le_iff₀ hclo).mp h2; linarith
    calc 2 * θ * (K_lam * L) = 2 * K_lam * (θ * L) := by ring
      _ ≤ 2 * K_lam * D_req⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ c_lo / 16 := h3
  let h_bot (y : ℝ) : ℝ := 2 * θ * (1 - Real.exp (-lam_b * (y + 1)))
  let h_top (y : ℝ) : ℝ := 2 * θ * (1 - Real.exp (-lam_b * (1 - y)))
  let W_bot_sup (p : ℝ × ℝ) : ℝ := G p + h_bot p.2
  let W_bot_sub (p : ℝ × ℝ) : ℝ := G p - h_bot p.2
  let W_top_sup (p : ℝ × ℝ) : ℝ := G p + h_top p.2
  let W_top_sub (p : ℝ × ℝ) : ℝ := G p - h_top p.2
  let δ_bar : ℝ := min 1 ((Real.pi ^ 2 / 32) * c_hi⁻¹ ^ 4 * lam_b * (2 * θ * lam_b * Real.exp (-2 * lam_b)))
  have hδBarPos : 0 < δ_bar := lt_min zero_lt_one (by positivity)
  -- Helper: check the exponential barrier PDE & boundary inequalities for `s_sign ∈ {-1, 1}` and `e_sign ∈ {-1, 1}`!
  have hExpBarrier (s_sign e_sign : ℝ) (hs : s_sign = 1 ∨ s_sign = -1) (he : e_sign = 1 ∨ e_sign = -1) :
      let hb (y : ℝ) : ℝ := 2 * θ * (1 - Real.exp (-lam_b * (1 + e_sign * y)))
      let W (p : ℝ × ℝ) : ℝ := G p + s_sign * hb p.2
      ContDiffOn ℝ 2 W Ω_G ∧
      (∀ p ∈ R, c_lo / 2 ≤ -inverseHeightPartialY W p ∧ -inverseHeightPartialY W p ≤ 2 * c_hi) ∧
      (∀ p ∈ R, s_sign * (inverseHeightSecondT W p + Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 *
        inverseHeightSecondY W p) ≤ -δ_bar) ∧
      (∀ p ∈ R, s_sign * (φ p - W p) ≤ 0) := by
    intro hb W
    have hsSq : s_sign ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have heSq : e_sign ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hsAbs : |s_sign| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have heAbs : |e_sign| = 1 := by rcases he with rfl | rfl <;> norm_num
    have hhbCD : ContDiff ℝ 2 hb := by
      unfold hb
      exact contDiff_const.mul (contDiff_const.sub
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id)))))
    have hWCD : ContDiffOn ℝ 2 W Ω_G := (hGCD.of_le (by norm_num)).add (contDiffOn_const.mul (hhbCD.comp contDiff_snd).contDiffOn)
    have hhbD1 (y : ℝ) : HasDerivAt hb (2 * θ * lam_b * e_sign * Real.exp (-lam_b * (1 + e_sign * y))) y := by
      unfold hb
      have hArg : HasDerivAt (fun z : ℝ => -lam_b * (1 + e_sign * z)) (-lam_b * e_sign) y := by
        have h1 := ((hasDerivAt_id' y).const_mul e_sign).const_add 1 |>.const_mul (-lam_b)
        convert h1 using 1; ring
      have hE := (Real.hasDerivAt_exp _).comp y hArg
      have hAll := ((hasDerivAt_const y (1 : ℝ)).sub hE).const_mul (2 * θ)
      rw [show 2 * θ * lam_b * e_sign * Real.exp (-lam_b * (1 + e_sign * y)) =
        2 * θ * (0 - Real.exp (-lam_b * (1 + e_sign * y)) * (-lam_b * e_sign)) by ring]
      exact hAll
    have hhbD2 (y : ℝ) : HasDerivAt (deriv hb) (-(lam_b * (2 * θ * lam_b * Real.exp (-lam_b * (1 + e_sign * y))))) y := by
      have hEq : deriv hb = fun z => 2 * θ * lam_b * e_sign * Real.exp (-lam_b * (1 + e_sign * z)) :=
        funext fun z => (hhbD1 z).deriv
      rw [hEq]
      have hArg : HasDerivAt (fun z : ℝ => -lam_b * (1 + e_sign * z)) (-lam_b * e_sign) y := by
        have h1 := ((hasDerivAt_id' y).const_mul e_sign).const_add 1 |>.const_mul (-lam_b)
        convert h1 using 1; ring
      have hE := ((Real.hasDerivAt_exp _).comp y hArg).const_mul (2 * θ * lam_b * e_sign)
      rw [show -(lam_b * (2 * θ * lam_b * Real.exp (-lam_b * (1 + e_sign * y)))) =
          2 * θ * lam_b * e_sign * (Real.exp (-lam_b * (1 + e_sign * y)) * (-lam_b * e_sign)) by
        calc -(lam_b * (2 * θ * lam_b * Real.exp (-lam_b * (1 + e_sign * y))))
            = -(lam_b * (2 * θ * lam_b * Real.exp (-lam_b * (1 + e_sign * y)))) * e_sign ^ 2 := by rw [heSq, mul_one]
          _ = _ := by ring]
      exact hE
    have hWy (p : ℝ × ℝ) (hp : p ∈ R) :
        inverseHeightPartialY W p = inverseHeightPartialY G p + s_sign * (2 * θ * lam_b * e_sign * Real.exp (-lam_b * (1 + e_sign * p.2))) := by
      unfold inverseHeightPartialY W
      have hG1 : HasDerivAt (fun y => G (p.1, y)) (inverseHeightPartialY G p) p.2 :=
        (((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds (hRΩG hp))).comp p.2 (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt one_ne_zero).hasDerivAt
      exact (hG1.add ((hhbD1 p.2).const_mul s_sign)).deriv
    have hWSlope (p : ℝ × ℝ) (hp : p ∈ R) :
        c_lo / 2 ≤ -inverseHeightPartialY W p ∧ -inverseHeightPartialY W p ≤ 2 * c_hi := by
      rw [hWy p hp]
      have hExp1 : Real.exp (-lam_b * (1 + e_sign * p.2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ 1 + e_sign * p.2 := by
          rcases he with rfl | rfl <;> linarith [hp.2.1, hp.2.2]
        nlinarith [hlamPos, h1]
      have hErr : |s_sign * (2 * θ * lam_b * e_sign * Real.exp (-lam_b * (1 + e_sign * p.2)))| ≤ c_lo / 16 := by
        rw [abs_mul, hsAbs, one_mul, abs_mul, abs_mul, heAbs, mul_one,
          abs_of_pos (by positivity : 0 < 2 * θ * lam_b), abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (by positivity) hExp1).trans h2θlam
      have ⟨hLo, hHi⟩ := hGSlope p (hRΩG hp)
      have hE := abs_le.mp hErr
      exact ⟨by linarith, by linarith⟩
    refine ⟨hWCD, hWSlope, fun p hp => ?_, fun p hp => ?_⟩
    · -- PDE strict sub/supersolution bound!
      have hWtt : inverseHeightSecondT W p = inverseHeightSecondT G p := by
        unfold inverseHeightSecondT W
        have h1 : deriv (fun t => G (t, p.2) + s_sign * hb p.2) = deriv (fun t => G (t, p.2)) := by
          ext t; exact deriv_add_const _
        rw [h1]
      have hWyy : inverseHeightSecondY W p = inverseHeightSecondY G p -
          s_sign * (lam_b * (2 * θ * lam_b * Real.exp (-lam_b * (1 + e_sign * p.2)))) := by
        change deriv (deriv (fun y => W (p.1, y))) p.2 = _
        have hOpenY : IsOpen {y : ℝ | (p.1, y) ∈ Ω_G} := hΩG.preimage (continuous_const.prodMk continuous_id)
        have hEv : deriv (fun y => W (p.1, y)) =ᶠ[𝓝 p.2] fun y => inverseHeightPartialY G (p.1, y) + s_sign * deriv hb y := by
          filter_upwards [hOpenY.mem_nhds (hRΩG hp)] with y hy
          have h1 : HasDerivAt (fun z => G (p.1, z)) (inverseHeightPartialY G (p.1, y)) y :=
            (((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds hy)).comp y (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt one_ne_zero).hasDerivAt
          have h2 : HasDerivAt (fun z => s_sign * hb z) (s_sign * deriv hb y) y := by
            simpa only [(hhbD1 y).deriv] using (hhbD1 y).const_mul s_sign
          exact (h1.add h2).deriv
        rw [hEv.deriv_eq]
        have hGSlice2 : ContDiffOn ℝ 2 (fun y => G (p.1, y)) {y : ℝ | (p.1, y) ∈ Ω_G} :=
          (hGCD.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => hy
        have hG2 : HasDerivAt (fun y => inverseHeightPartialY G (p.1, y)) (inverseHeightSecondY G p) p.2 :=
          (((hGSlice2.deriv_of_isOpen hOpenY (by norm_num)).contDiffAt (hOpenY.mem_nhds (hRΩG hp))).differentiableAt one_ne_zero).hasDerivAt
        have hComb := hG2.add ((hhbD2 p.2).const_mul s_sign)
        have hCombEq : deriv (fun y => inverseHeightPartialY G (p.1, y) + s_sign * deriv hb y) p.2 =
            inverseHeightSecondY G p + s_sign * -(lam_b * (2 * θ * lam_b * Real.exp (-lam_b * (1 + e_sign * p.2)))) :=
          hComb.deriv
        rw [hCombEq]; ring
      let η_y : ℝ := 2 * θ * lam_b * Real.exp (-lam_b * (1 + e_sign * p.2))
      have hηPos : 0 < η_y := by dsimp only [η_y]; positivity
      have hηLo : 2 * θ * lam_b * Real.exp (-2 * lam_b) ≤ η_y := by
        dsimp only [η_y]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have h1 : 1 + e_sign * p.2 ≤ 2 := by rcases he with rfl | rfl <;> linarith [hp.2.1, hp.2.2]
        nlinarith [hlamPos, h1]
      have hGP := hGPDE p (hRΩG hp); dsimp only [SatisfiesInverseHeightEquation] at hGP
      have hSplit : s_sign * (inverseHeightSecondT W p + Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p) =
          s_sign * (Real.pi ^ 2 * ((inverseHeightPartialY W p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4) * inverseHeightSecondY G p) -
          Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * lam_b * η_y := by
        rw [hWtt, hWyy]
        have h1 : s_sign ^ 2 = 1 := hsSq
        linear_combination s_sign * hGP - Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * lam_b * η_y * h1
      rw [hSplit]
      -- Bound the drift error term by `≤ (Real.pi^2 / 32) * c_hi⁻⁴ * lam_b * η_y`!
      have hInv4Diff : |(inverseHeightPartialY W p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4| ≤
          128 * c_lo⁻¹ ^ 5 * η_y := by
        let a := -inverseHeightPartialY W p
        let b := -inverseHeightPartialY G p
        have haLo : c_lo / 2 ≤ a := (hWSlope p hp).1
        have hbLo : c_lo / 2 ≤ b := by linarith [(hGSlope p (hRΩG hp)).1]
        have haPos : 0 < a := lt_of_lt_of_le (half_pos hclo) haLo
        have hbPos : 0 < b := lt_of_lt_of_le (half_pos hclo) hbLo
        have hNeg4 (z : ℝ) : (-z)⁻¹ ^ 4 = z⁻¹ ^ 4 := by rw [inv_neg, neg_pow]; norm_num
        have hEq1 : (inverseHeightPartialY W p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4 = a⁻¹ ^ 4 - b⁻¹ ^ 4 := by
          dsimp only [a, b]; rw [hNeg4, hNeg4]
        have hEq2 : |a - b| = η_y := by
          dsimp only [a, b]; rw [hWy p hp, show -(inverseHeightPartialY G p + s_sign * (2 * θ * lam_b * e_sign *
            Real.exp (-lam_b * (1 + e_sign * p.2)))) - -inverseHeightPartialY G p =
            -(s_sign * e_sign * η_y) by dsimp only [η_y]; ring, abs_neg, abs_mul, abs_mul, hsAbs, heAbs, one_mul, one_mul, abs_of_pos hηPos]
        rw [hEq1]
        have hAlg : a⁻¹ ^ 4 - b⁻¹ ^ 4 = (b - a) * (a⁻¹ ^ 4 * b⁻¹ + a⁻¹ ^ 3 * b⁻¹ ^ 2 + a⁻¹ ^ 2 * b⁻¹ ^ 3 + a⁻¹ * b⁻¹ ^ 4) := by
          field_simp [haPos.ne', hbPos.ne']; ring
        rw [hAlg, abs_mul, abs_sub_comm, hEq2]
        have haInv : a⁻¹ ≤ 2 * c_lo⁻¹ := by have := inv_anti₀ (half_pos hclo) haLo; rwa [inv_div, div_eq_mul_inv] at this
        have hbInv : b⁻¹ ≤ 2 * c_lo⁻¹ := by have := inv_anti₀ (half_pos hclo) hbLo; rwa [inv_div, div_eq_mul_inv] at this
        rw [abs_of_nonneg (by positivity)]
        have hSumLe : a⁻¹ ^ 4 * b⁻¹ + a⁻¹ ^ 3 * b⁻¹ ^ 2 + a⁻¹ ^ 2 * b⁻¹ ^ 3 + a⁻¹ * b⁻¹ ^ 4 ≤ 128 * c_lo⁻¹ ^ 5 := by
          have hP (i j : ℕ) (hij : i + j = 5) : a⁻¹ ^ i * b⁻¹ ^ j ≤ (2 * c_lo⁻¹) ^ 5 := by
            calc a⁻¹ ^ i * b⁻¹ ^ j ≤ (2 * c_lo⁻¹) ^ i * (2 * c_lo⁻¹) ^ j :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) haInv i) (pow_le_pow_left₀ (by positivity) hbInv j) (by positivity) (by positivity)
              _ = (2 * c_lo⁻¹) ^ 5 := by rw [← pow_add, hij]
          have h1 := hP 4 1 rfl; have h2 := hP 3 2 rfl; have h3 := hP 2 3 rfl; have h4 := hP 1 4 rfl
          have h25 : (2 * c_lo⁻¹) ^ 5 = 32 * c_lo⁻¹ ^ 5 := by ring
          linarith
        exact (mul_le_mul_of_nonneg_left hSumLe hηPos.le).trans_eq (mul_comm _ _)
      have hGyyBd : |inverseHeightSecondY G p| ≤ M_G * L := by
        have h2 := hGSliceDeriv p.1 hp.1 2 (by omega) (by omega) p.2 hp.2
        simpa only [inverseHeightSecondY, iteratedDeriv_succ, iteratedDeriv_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one] using h2
      have hMainTerm : (Real.pi ^ 2 / 16) * c_hi⁻¹ ^ 4 * lam_b * η_y ≤
          Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * lam_b * η_y := by
        have hNeg4 : (inverseHeightPartialY W p)⁻¹ ^ 4 = (-inverseHeightPartialY W p)⁻¹ ^ 4 := by
          rw [inv_neg, neg_pow]; norm_num
        rw [hNeg4]
        have hInvLo : (2 * c_hi)⁻¹ ≤ (-inverseHeightPartialY W p)⁻¹ :=
          inv_anti₀ (lt_of_lt_of_le (half_pos hclo) (hWSlope p hp).1) (hWSlope p hp).2
        have hPow4 : (1 / 16 : ℝ) * c_hi⁻¹ ^ 4 ≤ (-inverseHeightPartialY W p)⁻¹ ^ 4 := by
          calc (1 / 16 : ℝ) * c_hi⁻¹ ^ 4 = (2 * c_hi)⁻¹ ^ 4 := by field_simp [hchiPos.ne']; ring
            _ ≤ (-inverseHeightPartialY W p)⁻¹ ^ 4 := pow_le_pow_left₀ (by positivity) hInvLo 4
        have hMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow4 (sq_nonneg Real.pi)) (mul_nonneg hlamPos.le hηPos.le)
        convert hMul using 1 <;> ring
      have hErrTerm : s_sign * (Real.pi ^ 2 * ((inverseHeightPartialY W p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4) * inverseHeightSecondY G p) ≤
          (Real.pi ^ 2 / 32) * c_hi⁻¹ ^ 4 * lam_b * η_y := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hsAbs, one_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
        have h1 : Real.pi ^ 2 * |(inverseHeightPartialY W p)⁻¹ ^ 4 - (inverseHeightPartialY G p)⁻¹ ^ 4| * |inverseHeightSecondY G p| ≤
            Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * M_G * L) * η_y := by
          calc _ ≤ Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * η_y) * (M_G * L) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hInv4Diff (sq_nonneg _)) hGyyBd (abs_nonneg _) (by positivity)
            _ = _ := by ring
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hηPos.le)
        have hLamGe : 4096 * c_hi ^ 4 * c_lo⁻¹ ^ 5 * M_G * L ≤ lam_b := by
          dsimp only [lam_b, K_lam]; nlinarith [hL, show (0 : ℝ) ≤ 4096 * c_hi ^ 4 * c_lo⁻¹ ^ 5 by positivity]
        have hMul := mul_le_mul_of_nonneg_left hLamGe (by positivity : (0 : ℝ) ≤ (Real.pi ^ 2 / 32) * c_hi⁻¹ ^ 4)
        refine le_trans ?_ hMul
        have hCancel : (Real.pi ^ 2 / 32) * c_hi⁻¹ ^ 4 * (4096 * c_hi ^ 4 * c_lo⁻¹ ^ 5 * M_G * L) =
            Real.pi ^ 2 * (128 * c_lo⁻¹ ^ 5 * M_G * L) := by field_simp [hchiPos.ne']; ring
        exact hCancel.ge
      have hδLe : δ_bar ≤ (Real.pi ^ 2 / 32) * c_hi⁻¹ ^ 4 * lam_b * η_y :=
        (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hηLo (by positivity))
      linarith only [hMainTerm, hErrTerm, hδLe]
    · -- Boundary domination `s_sign * (φ p - W p) ≤ 0` everywhere on `R`!
      have hDiff : s_sign * (φ p - W p) = s_sign * (φ p - G p) - hb p.2 := by
        dsimp only [W]; linear_combination -hb p.2 * hsSq
      rw [hDiff]
      by_cases hNear : 15 / 16 ≤ |p.2|
      · -- Near `y = ±1`, `φ p = G p`, and `hb p.2 ≥ 0`!
        have hφEqG : φ p = G p := by dsimp only [φ]; rw [hψLOut p.2 hNear, hψROut p.2 hNear]; ring
        rw [hφEqG, sub_self, mul_zero, zero_sub, neg_nonpos]
        dsimp only [hb]
        have h1 : 0 ≤ 1 + e_sign * p.2 := by rcases he with rfl | rfl <;> linarith [hp.2.1, hp.2.2]
        have hExp1 : Real.exp (-lam_b * (1 + e_sign * p.2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlamPos, h1])
        nlinarith [hθPos, hExp1]
      · -- Inside `|p.2| < 15 / 16`, `1 + e_sign * p.2 ≥ 1 / 16`, so `exp(-lam_b * ...) ≤ exp(-4) < 1 / 2`, hence `hb p.2 ≥ θ ≥ |φ p - G p|`!
        push_neg at hNear
        have h1 : 1 / 16 ≤ 1 + e_sign * p.2 := by
          have ha := abs_lt.mp hNear
          rcases he with rfl | rfl <;> linarith
        have hExpHalf : Real.exp (-lam_b * (1 + e_sign * p.2)) ≤ 1 / 2 := by
          have hArg : -lam_b * (1 + e_sign * p.2) ≤ -4 := by nlinarith [hlamGe64, h1]
          have hE1 : Real.exp (-4 : ℝ) ≤ 1 / 2 := by
            have h2 : (2 : ℝ) ≤ Real.exp 4 := by
              have hA := Real.add_one_le_exp (4 : ℝ); linarith
            rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
          exact (Real.exp_le_exp.mpr hArg).trans hE1
        have hhbGe : θ ≤ hb p.2 := by dsimp only [hb]; nlinarith [hθPos, hExpHalf]
        have hφG : s_sign * (φ p - G p) ≤ θ := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, hsAbs, one_mul]; exact hφClose p hp
        linarith only [hhbGe, hφG]
  -- Helper: check left/right polynomial barriers `φ ± Q_L` and `φ ± Q_R`!
  have hHorizBarrier (s_sign e_sign : ℝ) (hs : s_sign = 1 ∨ s_sign = -1) (he : e_sign = 1 ∨ e_sign = -1) :
      let Q (t : ℝ) : ℝ := (w_t + e_sign * t) * (3 * w_t - e_sign * t)
      let W (p : ℝ × ℝ) : ℝ := φ p + s_sign * Q p.1
      ContDiffOn ℝ 2 W Ω_G ∧
      (∀ p ∈ R, c_lo / 2 ≤ -inverseHeightPartialY W p ∧ -inverseHeightPartialY W p ≤ 2 * c_hi) ∧
      (∀ p ∈ R, s_sign * (inverseHeightSecondT W p + Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 *
        inverseHeightSecondY W p) ≤ -δ_bar) ∧
      (∀ p ∈ R, s_sign * (φ p - W p) ≤ 0) ∧
      (∀ p ∈ R, |fderiv ℝ W p (1, 0)| ≤ M_t + 4) := by
    intro Q W
    have hsSq : s_sign ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have heSq : e_sign ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hsAbs : |s_sign| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have heAbs : |e_sign| = 1 := by rcases he with rfl | rfl <;> norm_num
    have hQCD : ContDiff ℝ 2 Q :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))
    have hWCD : ContDiffOn ℝ 2 W Ω_G := hφCD.add (contDiffOn_const.mul (hQCD.comp contDiff_fst).contDiffOn)
    have hQD1 (t : ℝ) : HasDerivAt Q (2 * w_t * e_sign - 2 * t) t := by
      unfold Q
      have h1 := ((hasDerivAt_id' t).const_mul e_sign).const_add w_t |>.mul
        ((hasDerivAt_const t (3 * w_t)).sub ((hasDerivAt_id' t).const_mul e_sign))
      convert h1 using 1
      simp only [Pi.sub_apply]
      linear_combination 2 * t * heSq
    have hQD2 (t : ℝ) : HasDerivAt (deriv Q) (-2) t := by
      have hEq : deriv Q = fun s => 2 * w_t * e_sign - 2 * s := funext fun s => (hQD1 s).deriv
      rw [hEq]
      have h1 := (hasDerivAt_const t (2 * w_t * e_sign)).sub ((hasDerivAt_id' t).const_mul 2)
      convert h1 using 1; ring
    have hWy (p : ℝ × ℝ) : inverseHeightPartialY W p = inverseHeightPartialY φ p := by
      change deriv (fun y => φ (p.1, y) + s_sign * Q p.1) p.2 = deriv (fun y => φ (p.1, y)) p.2
      exact deriv_add_const _
    have hWyy (p : ℝ × ℝ) : inverseHeightSecondY W p = inverseHeightSecondY φ p := by
      unfold inverseHeightSecondY
      have h1 : deriv (fun y => W (p.1, y)) = deriv (fun y => φ (p.1, y)) := by
        ext y; change deriv (fun z => φ (p.1, z) + s_sign * Q p.1) y = deriv (fun z => φ (p.1, z)) y
        exact deriv_add_const _
      rw [h1]
    have hWtt (p : ℝ × ℝ) (hp : p ∈ R) : inverseHeightSecondT W p = inverseHeightSecondT φ p - 2 * s_sign := by
      change deriv (deriv (fun t => W (t, p.2))) p.1 = _
      have hOpenT : IsOpen {t : ℝ | (t, p.2) ∈ Ω_G} := hΩG.preimage (continuous_id.prodMk continuous_const)
      have hEv : deriv (fun t => W (t, p.2)) =ᶠ[𝓝 p.1] fun t => deriv (fun s => φ (s, p.2)) t + s_sign * deriv Q t := by
        filter_upwards [hOpenT.mem_nhds (hRΩG hp)] with t ht
        have htΩ : ((t, p.2) : ℝ × ℝ) ∈ Ω_G := ht
        have hφAt : ContDiffAt ℝ 2 φ (t, p.2) := hφCD.contDiffAt (hΩG.mem_nhds htΩ)
        have hEmb : ContDiffAt ℝ 2 (fun s : ℝ => (s, p.2)) t :=
          contDiffAt_id.prodMk contDiffAt_const
        have h1CD : ContDiffAt ℝ 2 (fun s : ℝ => φ (s, p.2)) t :=
          ContDiffAt.comp (f := fun s : ℝ => (s, p.2)) (g := φ) t hφAt hEmb
        have h1 : HasDerivAt (fun s => φ (s, p.2)) (deriv (fun s => φ (s, p.2)) t) t :=
          (h1CD.differentiableAt (by norm_num)).hasDerivAt
        have h2 : HasDerivAt (fun s => s_sign * Q s) (s_sign * deriv Q t) t := by
          simpa only [(hQD1 t).deriv] using (hQD1 t).const_mul s_sign
        exact (h1.add h2).deriv
      rw [hEv.deriv_eq]
      have hφSlice : ContDiffOn ℝ 2 (fun t => φ (t, p.2)) {t : ℝ | (t, p.2) ∈ Ω_G} :=
        hφCD.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ ht => ht
      have hφ2 : HasDerivAt (fun t => deriv (fun s => φ (s, p.2)) t) (inverseHeightSecondT φ p) p.1 :=
        (((hφSlice.deriv_of_isOpen hOpenT (by norm_num)).contDiffAt (hOpenT.mem_nhds (hRΩG hp))).differentiableAt one_ne_zero).hasDerivAt
      have hCombEq : deriv (fun t => deriv (fun s => φ (s, p.2)) t + s_sign * deriv Q t) p.1 =
          inverseHeightSecondT φ p + s_sign * (-2) :=
        (hφ2.add ((hQD2 p.1).const_mul s_sign)).deriv
      rw [hCombEq]; ring
    refine ⟨hWCD, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hWy p]; have ⟨hLo, hHi⟩ := hφSlope p hp; exact ⟨by linarith, by linarith⟩
    · rw [hWtt p hp, hWy p, hWyy p]
      have h1 : s_sign * (inverseHeightSecondT φ p - 2 * s_sign + Real.pi ^ 2 * (inverseHeightPartialY φ p)⁻¹ ^ 4 * inverseHeightSecondY φ p) =
          s_sign * (inverseHeightSecondT φ p + Real.pi ^ 2 * (inverseHeightPartialY φ p)⁻¹ ^ 4 * inverseHeightSecondY φ p) - 2 := by
        linear_combination -2 * hsSq
      rw [h1]
      have hR := hφRes p hp
      have hS : s_sign * (inverseHeightSecondT φ p + Real.pi ^ 2 * (inverseHeightPartialY φ p)⁻¹ ^ 4 * inverseHeightSecondY φ p) ≤ 1 / 2 :=
        (le_abs_self _).trans (by rw [abs_mul, hsAbs, one_mul]; exact hR)
      have hδ1 : δ_bar ≤ 1 := min_le_left _ _
      linarith only [hS, hδ1]
    · have hDiff : s_sign * (φ p - W p) = -Q p.1 := by dsimp only [W]; linear_combination -Q p.1 * hsSq
      rw [hDiff, neg_nonpos]
      have hQNN : 0 ≤ Q p.1 := by
        dsimp only [Q]
        rcases he with rfl | rfl <;> exact mul_nonneg (by linarith [hp.1.1, hp.1.2]) (by linarith [hp.1.1, hp.1.2, hwtPos])
      exact hQNN
    · have hLine : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hDW := ((hWCD.contDiffAt (hΩG.mem_nhds (hRΩG hp))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 hLine
      change HasDerivAt (fun s : ℝ => W (s, p.2)) (fderiv ℝ W p (1, 0)) p.1 at hDW
      have hDφ := ((hφCD.contDiffAt (hΩG.mem_nhds (hRΩG hp))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 hLine
      change HasDerivAt (fun s : ℝ => φ (s, p.2)) (fderiv ℝ φ p (1, 0)) p.1 at hDφ
      have hSum := hDφ.add ((hQD1 p.1).const_mul s_sign)
      have hEqF : fderiv ℝ W p (1, 0) = fderiv ℝ φ p (1, 0) + s_sign * (2 * w_t * e_sign - 2 * p.1) := by
        rw [← hDW.deriv]
        exact hSum.deriv
      rw [hEqF]
      have hQBd : |s_sign * (2 * w_t * e_sign - 2 * p.1)| ≤ 2 := by
        rw [abs_mul, hsAbs, one_mul]
        have hwtLe : w_t ≤ 1 / 2 := by dsimp only [w_t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rcases he with rfl | rfl <;> (rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hwtLe])
      exact (abs_add_le _ _).trans (by linarith [hφMt p hp, hQBd])
  -- Instantiate all 8 barriers and identify them cleanly with `W_*`!
  obtain ⟨hBSupCD, hBSupS, hBSupP, hBSupB⟩ := hExpBarrier 1 1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hBSubCD, hBSubS, hBSubP, hBSubB⟩ := hExpBarrier (-1) 1 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨hTSupCD, hTSupS, hTSupP, hTSupB⟩ := hExpBarrier 1 (-1) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨hTSubCD, hTSubS, hTSubP, hTSubB⟩ := hExpBarrier (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨hLSupCD, hLSupS, hLSupP, hLSupB, hLSupM⟩ := hHorizBarrier 1 1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hLSubCD, hLSubS, hLSubP, hLSubB, hLSubM⟩ := hHorizBarrier (-1) 1 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨hRSupCD, hRSupS, hRSupP, hRSupB, hRSupM⟩ := hHorizBarrier 1 (-1) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨hRSubCD, hRSubS, hRSubP, hRSubB, hRSubM⟩ := hHorizBarrier (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hEqBSup : (fun p : ℝ × ℝ => G p + 1 * (fun y => 2 * θ * (1 - Real.exp (-lam_b * (1 + 1 * y)))) p.2) = W_bot_sup := by
    funext p; dsimp only [W_bot_sup, h_bot]; rw [show -lam_b * (1 + 1 * p.2) = -lam_b * (p.2 + 1) by ring]; ring
  have hEqBSub : (fun p : ℝ × ℝ => G p + -1 * (fun y => 2 * θ * (1 - Real.exp (-lam_b * (1 + 1 * y)))) p.2) = W_bot_sub := by
    funext p; dsimp only [W_bot_sub, h_bot]; rw [show -lam_b * (1 + 1 * p.2) = -lam_b * (p.2 + 1) by ring]; ring
  have hEqTSup : (fun p : ℝ × ℝ => G p + 1 * (fun y => 2 * θ * (1 - Real.exp (-lam_b * (1 + -1 * y)))) p.2) = W_top_sup := by
    funext p; dsimp only [W_top_sup, h_top]; rw [show -lam_b * (1 + -1 * p.2) = -lam_b * (1 - p.2) by ring]; ring
  have hEqTSub : (fun p : ℝ × ℝ => G p + -1 * (fun y => 2 * θ * (1 - Real.exp (-lam_b * (1 + -1 * y)))) p.2) = W_top_sub := by
    funext p; dsimp only [W_top_sub, h_top]; rw [show -lam_b * (1 + -1 * p.2) = -lam_b * (1 - p.2) by ring]; ring
  have hEqLSup : (fun p : ℝ × ℝ => φ p + 1 * (fun t => (w_t + 1 * t) * (3 * w_t - 1 * t)) p.1) = W_left_sup := by
    funext p; dsimp only [W_left_sup, Q_L]; ring
  have hEqLSub : (fun p : ℝ × ℝ => φ p + -1 * (fun t => (w_t + 1 * t) * (3 * w_t - 1 * t)) p.1) = W_left_sub := by
    funext p; dsimp only [W_left_sub, Q_L]; ring
  have hEqRSup : (fun p : ℝ × ℝ => φ p + 1 * (fun t => (w_t + -1 * t) * (3 * w_t - -1 * t)) p.1) = W_right_sup := by
    funext p; dsimp only [W_right_sup, Q_R]; ring
  have hEqRSub : (fun p : ℝ × ℝ => φ p + -1 * (fun t => (w_t + -1 * t) * (3 * w_t - -1 * t)) p.1) = W_right_sub := by
    funext p; dsimp only [W_right_sub, Q_R]; ring
  rw [hEqBSup] at hBSupCD hBSupS hBSupP hBSupB
  rw [hEqBSub] at hBSubCD hBSubS hBSubP hBSubB
  rw [hEqTSup] at hTSupCD hTSupS hTSupP hTSupB
  rw [hEqTSub] at hTSubCD hTSubS hTSubP hTSubB
  rw [hEqLSup] at hLSupCD hLSupS hLSupP hLSupB hLSupM
  rw [hEqLSub] at hLSubCD hLSubS hLSubP hLSubB hLSubM
  rw [hEqRSup] at hRSupCD hRSupS hRSupP hRSupB hRSupM
  rw [hEqRSub] at hRSubCD hRSubS hRSubP hRSubB hRSubM
  -- Step 6: Invoke `existsUnique_inverseHeight_dirichlet_of_C2_barriers`!
  have hφVert (t : ℝ) (ht : t ∈ ({-w_t, w_t} : Set ℝ)) (y₁ : ℝ) (hy₁ : y₁ ∈ Icc (-1 : ℝ) 1)
      (y₂ : ℝ) (hy₂ : y₂ ∈ Icc (-1 : ℝ) 1) (hy12 : y₁ < y₂) :
      (c_lo / 2) * (y₂ - y₁) ≤ φ (t, y₁) - φ (t, y₂) ∧ φ (t, y₁) - φ (t, y₂) ≤ (2 * c_hi) * (y₂ - y₁) := by
    have htR : t ∈ Icc (-w_t) w_t := by rcases ht with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hDiff (z : ℝ) (hz : z ∈ Icc y₁ y₂) : HasDerivAt (fun y => φ (t, y)) (inverseHeightPartialY φ (t, z)) z :=
      ((hφCD.contDiffAt (hΩG.mem_nhds (hRΩG ⟨htR, ⟨hy₁.1.trans hz.1, hz.2.trans hy₂.2⟩⟩))).comp z
        (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt (by norm_num)).hasDerivAt
    obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope (fun y => φ (t, y)) (fun z => inverseHeightPartialY φ (t, z)) hy12
      (fun z hz => (hDiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => hDiff z (Ioo_subset_Icc_self hz))
    have hSl := hφSlope (t, ξ) ⟨htR, ⟨hy₁.1.trans hξ.1.le, hξ.2.le.trans hy₂.2⟩⟩
    have hEq : φ (t, y₁) - φ (t, y₂) = (-inverseHeightPartialY φ (t, ξ)) * (y₂ - y₁) := by
      have h1 := (eq_div_iff (sub_pos.mpr hy12).ne').mp hMVT; linarith
    rw [hEq]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [hSl.1]) (sub_pos.mpr hy12).le,
           mul_le_mul_of_nonneg_right (by linarith [hSl.2]) (sub_pos.mpr hy12).le⟩
  have hφAnti (t : ℝ) (ht : t ∈ Icc (-w_t) w_t) (y₁ : ℝ) (hy₁ : y₁ ∈ Icc (-1 : ℝ) 1)
      (y₂ : ℝ) (hy₂ : y₂ ∈ Icc (-1 : ℝ) 1) (hy12 : y₁ < y₂) : φ (t, y₂) < φ (t, y₁) := by
    have hDiff (z : ℝ) (hz : z ∈ Icc y₁ y₂) : HasDerivAt (fun y => φ (t, y)) (inverseHeightPartialY φ (t, z)) z :=
      ((hφCD.contDiffAt (hΩG.mem_nhds (hRΩG ⟨ht, ⟨hy₁.1.trans hz.1, hz.2.trans hy₂.2⟩⟩))).comp z
        (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt (by simp)).hasDerivAt
    obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope (fun y => φ (t, y)) (fun z => inverseHeightPartialY φ (t, z)) hy12
      (fun z hz => (hDiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => hDiff z (Ioo_subset_Icc_self hz))
    have hSl := hφSlope (t, ξ) ⟨ht, ⟨hy₁.1.trans hξ.1.le, hξ.2.le.trans hy₂.2⟩⟩
    have hNeg : inverseHeightPartialY φ (t, ξ) < 0 := by linarith [hSl.1, hclo]
    have h1 := (eq_div_iff (sub_pos.mpr hy12).ne').mp hMVT
    nlinarith [sub_pos.mpr hy12, hNeg, h1]
  have hφHoriz (y : ℝ) (hy : y ∈ ({(-1 : ℝ), 1} : Set ℝ)) (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (-w_t) w_t)
      (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (-w_t) w_t) (ht12 : t₁ < t₂) :
      |φ (t₂, y) - φ (t₁, y)| ≤ (M_t + 4) * (t₂ - t₁) := by
    have hyR : y ∈ Icc (-1 : ℝ) 1 := by rcases hy with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    have hLip := (convex_Icc (-w_t) w_t).norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ => φ (t, y)) (C := M_t + 4)
      (fun t ht => ((hφCD.contDiffAt (hΩG.mem_nhds (hRΩG ⟨ht, hyR⟩))).comp t (contDiffAt_id.prodMk contDiffAt_const) |>.differentiableAt (by norm_num)))
      (fun t ht => by
        have hLine : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
        have hD := ((hφCD.contDiffAt (hΩG.mem_nhds (hRΩG ⟨ht, hyR⟩))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hLine
        change HasDerivAt (fun s : ℝ => φ (s, y)) (fderiv ℝ φ (t, y) (1, 0)) t at hD
        rw [hD.deriv, Real.norm_eq_abs]; linarith [hφMt (t, y) ⟨ht, hyR⟩]) ht₁ ht₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht12)] at hLip
    exact hLip
  obtain ⟨F, hFCont, hFBdry, hFCD2, hFPDE, hFGrad, _⟩ :=
    existsUnique_inverseHeight_dirichlet_of_C2_barriers
      (t₁ := -w_t) (t₂ := w_t) (y₁ := -1) (y₂ := 1) (c_lo := c_lo / 2) (c_hi := 2 * c_hi) (M_t := M_t + 4) (δ := δ_bar)
      (by linarith) (by norm_num) (by positivity) (by linarith) (by positivity) hδBarPos
      hΩG hRΩG (hφCD.continuousOn.mono hRΩG) hφAnti hφVert hφHoriz
      (W_bot_sub := W_bot_sub) (W_bot_sup := W_bot_sup) (W_top_sub := W_top_sub) (W_top_sup := W_top_sup)
      (W_left_sub := W_left_sub) (W_left_sup := W_left_sup) (W_right_sub := W_right_sub) (W_right_sup := W_right_sup)
      (by
        rintro W (rfl | rfl | rfl | rfl)
        · exact ⟨hBSubCD, hBSubS, fun p hp => by linarith [hBSubP p hp], fun p hp _ => by linarith [hBSubB p hp]⟩
        · exact ⟨hTSubCD, hTSubS, fun p hp => by linarith [hTSubP p hp], fun p hp _ => by linarith [hTSubB p hp]⟩
        · exact ⟨hLSubCD, hLSubS, fun p hp => by linarith [hLSubP p hp], fun p hp _ => by linarith [hLSubB p hp]⟩
        · exact ⟨hRSubCD, hRSubS, fun p hp => by linarith [hRSubP p hp], fun p hp _ => by linarith [hRSubB p hp]⟩)
      (by
        rintro W (rfl | rfl | rfl | rfl)
        · exact ⟨hBSupCD, hBSupS, fun p hp => by linarith [hBSupP p hp], fun p hp _ => by linarith [hBSupB p hp]⟩
        · exact ⟨hTSupCD, hTSupS, fun p hp => by linarith [hTSupP p hp], fun p hp _ => by linarith [hTSupB p hp]⟩
        · exact ⟨hLSupCD, hLSupS, fun p hp => by linarith [hLSupP p hp], fun p hp _ => by linarith [hLSupB p hp]⟩
        · exact ⟨hRSupCD, hRSupS, fun p hp => by linarith [hRSupP p hp], fun p hp _ => by linarith [hRSupB p hp]⟩)
      (fun t _ => by simp [W_bot_sub, W_bot_sup, h_bot, φ, hψLOut (-1) (by norm_num), hψROut (-1) (by norm_num)])
      (fun t _ => by simp [W_top_sub, W_top_sup, h_top, φ, hψLOut 1 (by norm_num), hψROut 1 (by norm_num)])
      (fun y _ => by simp [W_left_sub, W_left_sup, Q_L])
      (fun y _ => by simp [W_right_sub, W_right_sup, Q_R])
      (fun p hp => ⟨hLSubM p hp, hLSupM p hp⟩)
      (fun p hp => ⟨hRSubM p hp, hRSupM p hp⟩)
  -- Step 7: Global `|F - G| ≤ θ` via `inverseHeightEquation_comparison`!
  have hFGClose (p : ℝ × ℝ) (hp : p ∈ R) : |F p - G p| ≤ θ := by
    have hClosEq : closure R_open = R := by
      dsimp only [R_open, R]; rw [closure_prod_eq, closure_Ioo (by linarith : -w_t ≠ w_t), closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    have hFrontSub : ∀ q ∈ frontier R_open, q ∈ R ∧ (q.1 = -w_t ∨ q.1 = w_t ∨ q.2 = -1 ∨ q.2 = 1) := by
      intro q hq
      have hqR : q ∈ R := hClosEq ▸ hq.1
      refine ⟨hqR, ?_⟩
      by_contra hNot
      push_neg at hNot
      rw [frontier, Set.mem_diff, (isOpen_Ioo.prod isOpen_Ioo).interior_eq] at hq
      exact hq.2 ⟨⟨lt_of_le_of_ne hqR.1.1 (Ne.symm hNot.1), lt_of_le_of_ne hqR.1.2 hNot.2.1⟩,
                  ⟨lt_of_le_of_ne hqR.2.1 (Ne.symm hNot.2.2.1), lt_of_le_of_ne hqR.2.2 hNot.2.2.2⟩⟩
    have hGShiftPDE (c : ℝ) (q : ℝ × ℝ) (hq : q ∈ R_open) : SatisfiesInverseHeightEquation (fun z => G z + c) q := by
      unfold SatisfiesInverseHeightEquation inverseHeightPartialY inverseHeightSecondT inverseHeightSecondY
      have h1 : deriv (fun y => G (q.1, y) + c) = deriv (fun y => G (q.1, y)) := by ext y; exact deriv_add_const c
      have h2 : deriv (fun t => G (t, q.2) + c) = deriv (fun t => G (t, q.2)) := by ext t; exact deriv_add_const c
      rw [h1, h2]; exact hGPDE q (hRΩG (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq))
    have hBdd : Bornology.IsBounded R_open := (Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioo _ _)
    have hUp := inverseHeightEquation_comparison (isOpen_Ioo.prod isOpen_Ioo) hBdd (hClosEq ▸ hFCont)
      (hClosEq ▸ ((hGCD.continuousOn.mono hRΩG).add continuousOn_const)) hFCD2
      (((hGCD.of_le (by norm_num)).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self |>.trans hRΩG)).add contDiffOn_const)
      hFPDE (hGShiftPDE θ) (fun q hq => by
        obtain ⟨hqR, hEdge⟩ := hFrontSub q hq
        rw [hFBdry q hqR hEdge]; linarith [(abs_le.mp (hφClose q hqR)).2]) p (hClosEq ▸ hp)
    have hLo := inverseHeightEquation_comparison (isOpen_Ioo.prod isOpen_Ioo) hBdd
      (hClosEq ▸ ((hGCD.continuousOn.mono hRΩG).add continuousOn_const)) (hClosEq ▸ hFCont)
      (((hGCD.of_le (by norm_num)).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self |>.trans hRΩG)).add contDiffOn_const)
      hFCD2 (hGShiftPDE (-θ)) hFPDE (fun q hq => by
        obtain ⟨hqR, hEdge⟩ := hFrontSub q hq
        rw [hFBdry q hqR hEdge]; linarith [(abs_le.mp (hφClose q hqR)).1]) p (hClosEq ▸ hp)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 8: Closed-strip `C^{36}` regularity via `inverseHeight_vertical_strip_regularity`!
  let φ_L (y : ℝ) : ℝ := G (-w_t, y) + ψ_L y
  let φ_R (y : ℝ) : ℝ := G (w_t, y) + ψ_R y
  have hφL_eq (y : ℝ) : φ (-w_t, y) = φ_L y := by
    dsimp only [φ, φ_L, α_L, α_R]; field_simp [hwtPos.ne']; ring
  have hφR_eq (y : ℝ) : φ (w_t, y) = φ_R y := by
    dsimp only [φ, φ_R, α_L, α_R]; field_simp [hwtPos.ne']; ring
  let r_strip : ℝ := min (w_t - (-w_t)) (1 / 4 : ℝ)
  have hrStripEq : r_strip = min L⁻¹ (1 / 4 : ℝ) := by
    dsimp only [r_strip, w_t]; congr 1; field_simp [hLPos.ne']; ring
  have hrStripLe : r_strip ≤ L⁻¹ := hrStripEq ▸ min_le_left _ _
  have hrStripGe : (4 * L)⁻¹ ≤ r_strip := by
    rw [hrStripEq]
    refine le_min (inv_anti₀ hLPos (by linarith)) ?_
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hrStripPos : 0 < r_strip := lt_of_lt_of_le (by positivity) hrStripGe
  have hStripBdryDeriv (j : ℕ) (hj1 : 1 ≤ j) (hj39 : j ≤ 39) (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      |iteratedDeriv j φ_L y| ≤ B_strip * r_strip ^ (1 - (j : ℤ)) ∧
      |iteratedDeriv j φ_R y| ≤ B_strip * r_strip ^ (1 - (j : ℤ)) := by
    have hPowGe : L ^ (j - 1) ≤ r_strip ^ (1 - (j : ℤ)) := by
      have h1 : (1 - (j : ℤ)) = -((j - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_natCast, ← inv_pow]
      have hLInv : L ≤ r_strip⁻¹ := by
        simpa only [inv_inv] using inv_anti₀ hrStripPos hrStripLe
      exact pow_le_pow_left₀ hLPos.le hLInv (j - 1)
    have hCheck (s_t : ℝ) (hs_t : s_t ∈ Icc (-w_t) w_t) (ψ_s : ℝ → ℝ) (hψCD : ContDiff ℝ 40 ψ_s)
        (hψK : ∀ k : ℕ, 1 ≤ k → k ≤ 39 → ∀ z ∈ Ioo (-1 : ℝ) 1,
          |iteratedDeriv k ψ_s z| ≤ (2 : ℝ) ^ (39 : ℕ) * C_χ * (B_g + M_G + 1) * L ^ (k - 1)) :
        |iteratedDeriv j (fun z => G (s_t, z) + ψ_s z) y| ≤ B_strip * r_strip ^ (1 - (j : ℤ)) := by
      have hAtG : ContDiffAt ℝ j (fun z : ℝ => G (s_t, z)) y :=
        ((hGCD.of_le (by exact_mod_cast (show j ≤ 40 by omega))).contDiffAt (hΩG.mem_nhds (hRΩG ⟨hs_t, Ioo_subset_Icc_self hy⟩))).comp y
          (contDiffAt_const.prodMk contDiffAt_id)
      have hAtψ : ContDiffAt ℝ j ψ_s y := (hψCD.of_le (by exact_mod_cast (show j ≤ 40 by omega))).contDiffAt
      rw [show (fun z => G (s_t, z) + ψ_s z) = (fun z => G (s_t, z)) + ψ_s from rfl,
        iteratedDeriv_add hAtG hAtψ]
      have h1 := hGSliceDeriv s_t hs_t j hj1 (by omega) y (Ioo_subset_Icc_self hy)
      have h2 := hψK j hj1 hj39 y hy
      calc |iteratedDeriv j (fun z => G (s_t, z)) y + iteratedDeriv j ψ_s y|
          ≤ M_G * L ^ (j - 1) + (2 : ℝ) ^ (39 : ℕ) * C_χ * (B_g + M_G + 1) * L ^ (j - 1) :=
            (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = B_strip * L ^ (j - 1) := by dsimp only [B_strip]; ring
        _ ≤ B_strip * r_strip ^ (1 - (j : ℤ)) := mul_le_mul_of_nonneg_left hPowGe hBstripNN
    exact ⟨hCheck (-w_t) ⟨le_rfl, by linarith⟩ ψ_L hψLCD hψLK,
           hCheck w_t ⟨by linarith, le_rfl⟩ ψ_R hψRCD hψRK⟩
  have hφLCD : ContDiffOn ℝ (36 + 3 : ℕ) φ_L (Ioo (-1 : ℝ) 1) := fun y hy =>
    ((((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds (hRΩG ⟨⟨le_rfl, by linarith⟩, Ioo_subset_Icc_self hy⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).add ((hψLCD.of_le (by norm_num)).contDiffAt)).contDiffWithinAt
  have hφRCD : ContDiffOn ℝ (36 + 3 : ℕ) φ_R (Ioo (-1 : ℝ) 1) := fun y hy =>
    ((((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds (hRΩG ⟨⟨by linarith, le_rfl⟩, Ioo_subset_Icc_self hy⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).add ((hψRCD.of_le (by norm_num)).contDiffAt)).contDiffWithinAt
  obtain ⟨hFCD36, hFStripNorm⟩ := hStripReg (t₁ := -w_t) (t₂ := w_t) (y₁ := -1) (y₂ := 1) (δ := 1 / 4)
    (by linarith) (by norm_num) (by norm_num)
    (hFCont.mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
    (fun y hy => ⟨by rw [hFBdry (-w_t, y) ⟨⟨le_rfl, by linarith⟩, Ioo_subset_Icc_self hy⟩ (Or.inl rfl), hφL_eq],
                  by rw [hFBdry (w_t, y) ⟨⟨by linarith, le_rfl⟩, Ioo_subset_Icc_self hy⟩ (Or.inr (Or.inl rfl)), hφR_eq]⟩)
    hFCD2 hFPDE (fun p hp => ⟨(hFGrad p hp).1, (hFGrad p hp).2.1⟩) (fun p hp => (hFGrad p hp).2.2)
    hφLCD hφRCD hStripBdryDeriv
  have hSEq : Icc (-w_t) w_t ×ˢ Icc ((-1 : ℝ) + 1 / 4) (1 - 1 / 4) = S := by
    dsimp only [S]; congr 1; norm_num
  rw [hSEq] at hFCD36 hFStripNorm
  -- Step 9: Interior `C²` second-derivative difference bound on `t ∈ [-1/(3L), 1/(3L)]`!
  have hSecondDiff (t : ℝ) (ht : t ∈ Icc (-(1 / (3 * L))) (1 / (3 * L))) :
      |inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0)| ≤ C_diff * L ^ 2 * θ := by
    let r_b : ℝ := 1 / (8 * L)
    have hrbPos : 0 < r_b := by dsimp only [r_b]; positivity
    have hClosIn : Metric.closedBall (t, (0 : ℝ)) r_b ⊆ R_open := fun q hq => by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_le_iff, abs_le, abs_le] at hq
      have h1 : 1 / (3 * L) + 1 / (8 * L) < w_t := by
        dsimp only [w_t]
        rw [show 1 / (3 * L) + 1 / (8 * L) = 11 / (24 * L) by field_simp [hLPos.ne']; ring,
            show 1 / (2 * L) = 12 / (24 * L) by field_simp [hLPos.ne']; ring]
        exact div_lt_div_of_pos_right (by norm_num) (by positivity)
      have h2 : r_b < 1 := by dsimp only [r_b]; rw [div_lt_one (by positivity)]; linarith
      exact ⟨⟨by linarith [ht.1, hq.1.1, h1], by linarith [ht.2, hq.1.2, h1]⟩,
             ⟨by linarith [hq.2.1, h2], by linarith [hq.2.2, h2]⟩⟩
    have hD2 := (hDiffReg (isOpen_Ioo.prod isOpen_Ioo) hrbPos hθPos.le hClosIn hFCD2
      ((hGCD.of_le (by norm_num)).mono ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hRΩG))
      hFPDE (fun p hp => hGPDE p (hRΩG (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)))
      (fun p hp => ⟨(hFGrad p hp).1, (hFGrad p hp).2.1⟩)
      (fun p hp => let h := hGSlope p (hRΩG (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)); ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun p hp => hFGClose p (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hClosIn (Metric.ball_subset_closedBall hp))))
      (t, 0) (Metric.mem_ball_self (half_pos hrbPos))).1
    have hSubTT : inverseHeightSecondT (fun q => F q - G q) (t, 0) =
        inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0) := by
      unfold inverseHeightSecondT
      have hpIn : (t, (0 : ℝ)) ∈ R_open := hClosIn (Metric.mem_closedBall_self hrbPos.le)
      have hFt : ContDiffAt ℝ 2 (fun s => F (s, 0)) t :=
        (hFCD2.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpIn)).comp t (contDiffAt_id.prodMk contDiffAt_const)
      have hGt : ContDiffAt ℝ 2 (fun s => G (s, 0)) t :=
        ((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds (hRΩG (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hpIn)))).comp t
          (contDiffAt_id.prodMk contDiffAt_const)
      have h1 := iteratedDeriv_sub (𝕜 := ℝ) (n := 2) (x := t) hFt hGt
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Pi.sub_def] using! h1
    rw [hSubTT] at hD2
    refine hD2.trans_eq ?_
    dsimp only [C_diff, r_b]; field_simp [hLPos.ne']; ring
  -- Assemble all 10 conclusions!
  refine ⟨F, hFCont, hFCD2, hFPDE, ?_, ?_, hFGClose, hFGrad, hFCD36, ?_, hSecondDiff⟩
  · intro y hy
    have hyIcc : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    constructor
    · rw [hFBdry (-w_t, y) ⟨⟨le_rfl, by linarith⟩, hyIcc⟩ (Or.inl rfl), hφL_eq]
      dsimp only [φ_L]; rw [hψL13 y hy]; dsimp only [d_side]; ring
    · rw [hFBdry (w_t, y) ⟨⟨by linarith, le_rfl⟩, hyIcc⟩ (Or.inr (Or.inl rfl)), hφR_eq]
      dsimp only [φ_R]; rw [hψR13 y hy]; dsimp only [d_side]; ring
  · intro t ht
    constructor
    · rw [hFBdry (t, -1) ⟨ht, ⟨le_rfl, by norm_num⟩⟩ (Or.inr (Or.inr (Or.inl rfl)))]
      dsimp only [φ]; rw [hψLOut (-1) (by norm_num), hψROut (-1) (by norm_num)]; ring
    · rw [hFBdry (t, 1) ⟨ht, ⟨by norm_num, le_rfl⟩⟩ (Or.inr (Or.inr (Or.inr rfl)))]
      dsimp only [φ]; rw [hψLOut 1 (by norm_num), hψROut 1 (by norm_num)]; ring
  · intro k hk1 hk36 p hp
    refine (hFStripNorm k hk1 hk36 p hp).trans ?_
    have h1 : (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) := by omega
    rw [h1, zpow_neg, zpow_natCast, ← inv_pow]
    have hInvLe : r_strip⁻¹ ≤ 4 * L := by
      simpa only [inv_inv] using inv_anti₀ (by positivity : (0 : ℝ) < (4 * L)⁻¹) hrStripGe
    have hPow4 : (4 : ℝ) ^ (k - 1) ≤ (4 : ℝ) ^ (35 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc C_strip * (r_strip⁻¹) ^ (k - 1) ≤ C_strip * (4 * L) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInvLe (k - 1)) hCstripPos.le
      _ = C_strip * (4 : ℝ) ^ (k - 1) * L ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ C_36 * L ^ (k - 1) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow4 hCstripPos.le) (by positivity)

/-! ### Part 4: Exponential Boundary Forgetting on the Middle Strip (Lemma 8.25 Rescaled) -/

set_option maxHeartbeats 1500000 in
/-- **Exponential Boundary Forgetting on `[-1/(2L), 1/(2L)] × [-3/4, 3/4]`:**
Any two classical inverse-height PDE solutions `F, G` on `[-1/(2L), 1/(2L)] × [-3/4, 3/4]`
(`L ≥ 1`) with `-F_y, -G_y > ε`, `|G_yy| ≤ B`, `|F|, |G| ≤ B`, agreeing on the vertical edges
`t = ±1/(2L)`, differ by at most `c⁻¹ * exp(-c * ((3 / 4) * L) ^ (1 / 8))` everywhere on the
middle strip `[-1/(2L), 1/(2L)] × [-1/2, 1/2]`. -/
theorem inverseHeight_middleStrip_exp_forgetting {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L : ℝ}, 1 ≤ L →
      let w_t : ℝ := 1 / (2 * L)
      let S : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(3 / 4 : ℝ)) (3 / 4)
      let S_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4)
      ∀ {F G : ℝ × ℝ → ℝ},
        ContinuousOn F S → ContinuousOn G S →
        ContDiffOn ℝ 2 F S_open → ContDiffOn ℝ 2 G S_open →
        (∀ p ∈ S_open, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ S_open, SatisfiesInverseHeightEquation G p) →
        (∀ p ∈ S_open, ε < -inverseHeightPartialY F p) →
        (∀ p ∈ S_open, ε < -inverseHeightPartialY G p) →
        (∀ p ∈ S_open, |inverseHeightSecondY G p| ≤ B) →
        (∀ p ∈ S, |F p| ≤ B) →
        (∀ p ∈ S, |G p| ≤ B) →
        (∀ p ∈ S, p.1 = -w_t ∨ p.1 = w_t → F p = G p) →
        ∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
          |F p - G p| ≤ c⁻¹ * Real.exp (-c * ((3 / 4 : ℝ) * L) ^ ((1 : ℝ) / 8)) := by
  obtain ⟨c₀, hc₀, hLem825⟩ := inverseHeightEquation_comparison_lemma825 (ε := ε) (B := 2 * B) (r := 1 / 3)
    hε (by positivity) (by norm_num)
  refine ⟨min c₀ (c₀ / 2), lt_min hc₀ (half_pos hc₀), ?_⟩
  intro L hL w_t S S_open F G hFCont hGCont hFCD hGCD hFPDE hGPDE hFy hGy hGyy hFB hGB hSides p hp
  have hLPos : 0 < L := by linarith
  have hwtPos : 0 < w_t := by dsimp only [w_t]; positivity
  -- Rescale `S = [-w_t, w_t] × [-3/4, 3/4]` onto `closedThinRectangle L' = [0, L'⁻¹] × [-1, 1]`
  -- with `L' := (3 / 4) * L`, via `Φ(t', y') = (-w_t + (3 / 4) * t', (3 / 4) * y')` and `F'(q) = (4 / 3) * F (Φ q)`!
  let L' : ℝ := (3 / 4 : ℝ) * L
  have hL'Pos : 0 < L' := by dsimp only [L']; positivity
  let Φ (q : ℝ × ℝ) : ℝ × ℝ := (-w_t + (3 / 4 : ℝ) * q.1, (3 / 4 : ℝ) * q.2)
  let F' (q : ℝ × ℝ) : ℝ := (4 / 3 : ℝ) * F (Φ q)
  let G' (q : ℝ × ℝ) : ℝ := (4 / 3 : ℝ) * G (Φ q)
  have hΦMapsCl : MapsTo Φ (closedThinRectangle L') S := fun q hq => by
    dsimp only [closedThinRectangle] at hq
    dsimp only [Φ, S]
    have h1 : (3 / 4 : ℝ) * L'⁻¹ = 2 * w_t := by dsimp only [L', w_t]; field_simp [hLPos.ne']
    exact ⟨⟨by linarith [hq.1.1], by nlinarith [hq.1.2, h1]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hΦMapsOp : MapsTo Φ (thinRectangle L') S_open := fun q hq => by
    dsimp only [thinRectangle] at hq
    dsimp only [Φ, S_open]
    have h1 : (3 / 4 : ℝ) * L'⁻¹ = 2 * w_t := by dsimp only [L', w_t]; field_simp [hLPos.ne']
    exact ⟨⟨by linarith [hq.1.1], by nlinarith [hq.1.2, h1]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hΦCD : ContDiff ℝ 2 Φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.mul contDiff_snd)
  have hScaleDerivs (H : ℝ × ℝ → ℝ) (hHCD : ContDiffOn ℝ 2 H S_open) (q : ℝ × ℝ) (hq : q ∈ thinRectangle L') :
      let H' := fun r => (4 / 3 : ℝ) * H (Φ r)
      inverseHeightPartialY H' q = inverseHeightPartialY H (Φ q) ∧
      inverseHeightSecondT H' q = (3 / 4 : ℝ) * inverseHeightSecondT H (Φ q) ∧
      inverseHeightSecondY H' q = (3 / 4 : ℝ) * inverseHeightSecondY H (Φ q) := by
    intro H'
    have hSOpen : IsOpen S_open := isOpen_Ioo.prod isOpen_Ioo
    have hHy : inverseHeightPartialY H' q = inverseHeightPartialY H (Φ q) := by
      change deriv (fun y => 4 / 3 * H (-w_t + 3 / 4 * q.1, 3 / 4 * y)) q.2 = _
      have hD1CD : ContDiffAt ℝ 2 (fun y : ℝ => H (-w_t + (3 / 4 : ℝ) * q.1, y)) ((3 / 4 : ℝ) * q.2) :=
        (hHCD.contDiffAt (hSOpen.mem_nhds (hΦMapsOp hq))).comp ((3 / 4 : ℝ) * q.2) (contDiffAt_const.prodMk contDiffAt_id)
      have hD1 : HasDerivAt (fun y => H (-w_t + (3 / 4 : ℝ) * q.1, y)) (inverseHeightPartialY H (Φ q)) ((3 / 4 : ℝ) * q.2) :=
        (hD1CD.differentiableAt (by norm_num)).hasDerivAt
      have hComp := (hD1.comp q.2 ((hasDerivAt_id' q.2).const_mul (3 / 4 : ℝ))).const_mul (4 / 3 : ℝ)
      change HasDerivAt (fun y : ℝ => 4 / 3 * H (-w_t + 3 / 4 * q.1, 3 / 4 * y)) _ q.2 at hComp
      rw [hComp.deriv]; ring
    have hHyy : inverseHeightSecondY H' q = (3 / 4 : ℝ) * inverseHeightSecondY H (Φ q) := by
      change deriv (deriv (fun y => H' (q.1, y))) q.2 = _
      have hOpenY : IsOpen {y : ℝ | (q.1, y) ∈ thinRectangle L'} :=
        (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_const.prodMk continuous_id)
      have hEv : deriv (fun y => H' (q.1, y)) =ᶠ[𝓝 q.2] fun y => inverseHeightPartialY H (-w_t + (3 / 4 : ℝ) * q.1, (3 / 4 : ℝ) * y) := by
        filter_upwards [hOpenY.mem_nhds hq] with y hy
        have hD1CD : ContDiffAt ℝ 2 (fun z : ℝ => H (-w_t + (3 / 4 : ℝ) * q.1, z)) ((3 / 4 : ℝ) * y) :=
          (hHCD.contDiffAt (hSOpen.mem_nhds (hΦMapsOp hy))).comp ((3 / 4 : ℝ) * y) (contDiffAt_const.prodMk contDiffAt_id)
        have hD1 : HasDerivAt (fun z => H (-w_t + (3 / 4 : ℝ) * q.1, z))
            (inverseHeightPartialY H (Φ (q.1, y))) ((3 / 4 : ℝ) * y) :=
          (hD1CD.differentiableAt (by norm_num)).hasDerivAt
        have hComp := (hD1.comp y ((hasDerivAt_id' y).const_mul (3 / 4 : ℝ))).const_mul (4 / 3 : ℝ)
        change HasDerivAt (fun z : ℝ => H' (q.1, z)) _ y at hComp
        rw [hComp.deriv]; ring
      rw [hEv.deriv_eq]
      have hOpenHY : IsOpen {y : ℝ | (-w_t + (3 / 4 : ℝ) * q.1, y) ∈ S_open} :=
        hSOpen.preimage (continuous_const.prodMk continuous_id)
      have hHSliceY : ContDiffOn ℝ 2 (fun y => H (-w_t + (3 / 4 : ℝ) * q.1, y)) {y : ℝ | (-w_t + (3 / 4 : ℝ) * q.1, y) ∈ S_open} :=
        hHCD.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => hy
      have hD2 : HasDerivAt (fun y => inverseHeightPartialY H (-w_t + (3 / 4 : ℝ) * q.1, y))
          (inverseHeightSecondY H (Φ q)) ((3 / 4 : ℝ) * q.2) :=
        (((hHSliceY.deriv_of_isOpen hOpenHY (by norm_num)).contDiffAt (hOpenHY.mem_nhds (hΦMapsOp hq))).differentiableAt one_ne_zero).hasDerivAt
      have hComp2 := hD2.comp q.2 ((hasDerivAt_id' q.2).const_mul (3 / 4 : ℝ))
      change HasDerivAt (fun y : ℝ => inverseHeightPartialY H (-w_t + 3 / 4 * q.1, 3 / 4 * y)) _ q.2 at hComp2
      rw [hComp2.deriv]; ring
    have hHtt : inverseHeightSecondT H' q = (3 / 4 : ℝ) * inverseHeightSecondT H (Φ q) := by
      change deriv (deriv (fun t => H' (t, q.2))) q.1 = _
      have hOpenT : IsOpen {t : ℝ | (t, q.2) ∈ thinRectangle L'} :=
        (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_id.prodMk continuous_const)
      have hEv : deriv (fun t => H' (t, q.2)) =ᶠ[𝓝 q.1]
          fun t => deriv (fun s => H (s, (3 / 4 : ℝ) * q.2)) (-w_t + (3 / 4 : ℝ) * t) := by
        filter_upwards [hOpenT.mem_nhds hq] with t ht
        have hD1CD : ContDiffAt ℝ 2 (fun s : ℝ => H (s, (3 / 4 : ℝ) * q.2)) (-w_t + (3 / 4 : ℝ) * t) :=
          (hHCD.contDiffAt (hSOpen.mem_nhds (hΦMapsOp ht))).comp (-w_t + (3 / 4 : ℝ) * t) (contDiffAt_id.prodMk contDiffAt_const)
        have hD1 : HasDerivAt (fun s => H (s, (3 / 4 : ℝ) * q.2))
            (deriv (fun s => H (s, (3 / 4 : ℝ) * q.2)) (-w_t + (3 / 4 : ℝ) * t)) (-w_t + (3 / 4 : ℝ) * t) :=
          (hD1CD.differentiableAt (by norm_num)).hasDerivAt
        have hComp := (hD1.comp t (((hasDerivAt_id' t).const_mul (3 / 4 : ℝ)).const_add (-w_t))).const_mul (4 / 3 : ℝ)
        change HasDerivAt (fun s : ℝ => H' (s, q.2)) _ t at hComp
        rw [hComp.deriv]; ring
      rw [hEv.deriv_eq]
      have hOpenHT : IsOpen {s : ℝ | (s, (3 / 4 : ℝ) * q.2) ∈ S_open} :=
        hSOpen.preimage (continuous_id.prodMk continuous_const)
      have hHSliceT : ContDiffOn ℝ 2 (fun s => H (s, (3 / 4 : ℝ) * q.2)) {s : ℝ | (s, (3 / 4 : ℝ) * q.2) ∈ S_open} :=
        hHCD.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => hs
      have hD2 : HasDerivAt (fun s => deriv (fun r => H (r, (3 / 4 : ℝ) * q.2)) s)
          (inverseHeightSecondT H (Φ q)) (-w_t + (3 / 4 : ℝ) * q.1) :=
        (((hHSliceT.deriv_of_isOpen hOpenHT (by norm_num)).contDiffAt (hOpenHT.mem_nhds (hΦMapsOp hq))).differentiableAt one_ne_zero).hasDerivAt
      have hComp2 := hD2.comp q.1 (((hasDerivAt_id' q.1).const_mul (3 / 4 : ℝ)).const_add (-w_t))
      change HasDerivAt (fun t : ℝ => deriv (fun s => H (s, 3 / 4 * q.2)) (-w_t + 3 / 4 * t)) _ q.1 at hComp2
      rw [hComp2.deriv]; ring
    exact ⟨hHy, hHtt, hHyy⟩
  -- Invoke `hLem825` at `q₀ := ((4 / 3) * (p.1 + w_t), (4 / 3) * p.2)`!
  let q₀ : ℝ × ℝ := ((4 / 3 : ℝ) * (p.1 + w_t), (4 / 3 : ℝ) * p.2)
  have hΦq₀ : Φ q₀ = p := by dsimp only [Φ, q₀]; ext <;> ring
  have hq₀Cl : q₀ ∈ closedThinRectangle L' := by
    have h1 : (4 / 3 : ℝ) * (2 * w_t) = L'⁻¹ := by dsimp only [L', w_t]; field_simp [hLPos.ne']
    dsimp only [closedThinRectangle, q₀]
    exact ⟨⟨by linarith [hp.1.1], by nlinarith [hp.1.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hBound := hLem825 hL'Pos (F := F') (G := G')
    (continuousOn_const.mul (hFCont.comp hΦCD.continuous.continuousOn hΦMapsCl))
    (continuousOn_const.mul (hGCont.comp hΦCD.continuous.continuousOn hΦMapsCl))
    (contDiffOn_const.mul (hFCD.comp hΦCD.contDiffOn hΦMapsOp))
    (contDiffOn_const.mul (hGCD.comp hΦCD.contDiffOn hΦMapsOp))
    (fun q hq => by
      have ⟨h1, h2, h3⟩ := hScaleDerivs F hFCD q hq
      dsimp only [SatisfiesInverseHeightEquation] at *; rw [h1, h2, h3]
      linear_combination (3 / 4 : ℝ) * hFPDE (Φ q) (hΦMapsOp hq))
    (fun q hq => by
      have ⟨h1, h2, h3⟩ := hScaleDerivs G hGCD q hq
      dsimp only [SatisfiesInverseHeightEquation] at *; rw [h1, h2, h3]
      linear_combination (3 / 4 : ℝ) * hGPDE (Φ q) (hΦMapsOp hq))
    ((ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet).mono fun q hq => by
      rw [(hScaleDerivs F hFCD q hq).1]; exact hFy (Φ q) (hΦMapsOp hq))
    ((ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet).mono fun q hq => by
      rw [(hScaleDerivs G hGCD q hq).1]; exact hGy (Φ q) (hΦMapsOp hq))
    (fun q hq => by
      rw [(hScaleDerivs G hGCD q hq).2.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith [hGyy (Φ q) (hΦMapsOp hq), hB])
    (fun q hq => by
      dsimp only [F']; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      linarith [hFB (Φ q) (hΦMapsCl hq), hB])
    (fun q hq => by
      dsimp only [G']; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      linarith [hGB (Φ q) (hΦMapsCl hq), hB])
    (fun q hq hSide => by
      dsimp only [F', G']; congr 1
      apply hSides (Φ q) (hΦMapsCl hq)
      rcases hSide with h0 | h1
      · left; dsimp only [Φ]; rw [h0]; ring
      · right; dsimp only [Φ]; rw [h1]; dsimp only [L', w_t]; field_simp [hLPos.ne']; ring)
    q₀ hq₀Cl (by dsimp only [q₀]; linarith [hp.2.1]) (by dsimp only [q₀]; linarith [hp.2.2])
  have hDiffEq : |F' q₀ - G' q₀| = (4 / 3 : ℝ) * |F p - G p| := by
    dsimp only [F', G']; rw [hΦq₀, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  rw [hDiffEq] at hBound
  have hLe : |F p - G p| ≤ c₀⁻¹ * Real.exp (-c₀ * L' ^ ((1 : ℝ) / 8)) := by
    linarith [hBound, abs_nonneg (F p - G p)]
  have hMinLe : min c₀ (c₀ / 2) ≤ c₀ := min_le_left _ _
  have hInvGe : c₀⁻¹ ≤ (min c₀ (c₀ / 2))⁻¹ := inv_anti₀ (lt_min hc₀ (half_pos hc₀)) hMinLe
  have hExpGe : Real.exp (-c₀ * L' ^ ((1 : ℝ) / 8)) ≤ Real.exp (-(min c₀ (c₀ / 2)) * L' ^ ((1 : ℝ) / 8)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hMinLe) (Real.rpow_nonneg hL'Pos.le _))
  exact hLe.trans (mul_le_mul hInvGe hExpGe (Real.exp_pos _).le (by positivity))

end

end AggarwalHuang
