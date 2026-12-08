import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import AggarwalHuang.GUEPasturOneStep

/-!
# Continuum Hilbert Transform, Stieltjes Transform, Pushforward, and One-Step Pastur Accuracy

Provides the deterministic continuum analysis for `DysonDiscreteLDPLower`:
1. `SmoothHydroFlow M R₀`: smooth compactly supported solutions of `∂_t ρ + ∂_x (ρ u) = 0`.
2. Proper-integral Hilbert transform `hilbertTransform f x = ∫_{y > 0} (f(x-y) - f(x+y))/y dy`,
   its uniform `C^0` bound, and exact commutation `HasDerivAt (hilbertTransform f) (hilbertTransform (deriv f) x) x`.
3. Stieltjes transform `stieltjesOfDensity f z = ∫ t, f(t)/(z - t) dt` on `Im(z) > 0`:
   uniform `C^2` bounds independent of `Im(z)`, exact complex derivative via IBP,
   and uniform `O(b)` boundary asymptotics for both `Re` and `Im` at `z = a + i b`.
4. Continuum Pastur fixed point `m_Δ(z) = stieltjesOfDensity f (z - Δ m_Δ(z))` on `{w | w.im ≤ 0}`,
   its `2`-Lipschitz stability, and `O(Δ² + b)` 1-step Burgers/free-convolution accuracy.
5. Pushforward density under `T(x) = x + Δ v(x)` and combined 1-step accuracy to `flow.ρ (t + Δ)`.
6. Exact quantile sampling `q : Fin n → ℝ` of `ρ` with `O(1 / k)` Riemann–Stieltjes error for
   any Lipschitz observable and `TallTailApprox (1 / k)` tail agreement.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-! ### Part 1: Compactly supported `C^∞` densities and Hilbert transform -/

/-- A smooth compactly supported solution `(ρ, u)` of the continuity equation
`∂_t ρ + ∂_x (ρ u) = 0` on `[0, 1] × ℝ` with constant total mass `M > 0`. -/
structure SmoothHydroFlow (M R₀ : ℝ) where
  ρ : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  hM : 0 < M
  hR₀ : 1 ≤ R₀
  hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ρ)
  hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u)
  hρ_nonneg : ∀ t x, 0 ≤ ρ t x
  hρ_supp : ∀ t x, R₀ < |x| → ρ t x = 0
  hu_supp : ∀ t x, R₀ < |x| → u t x = 0
  hρ_mass : ∀ t ∈ Icc (0 : ℝ) 1, (∫ x, ρ t x) = M
  hContEq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
    deriv (fun s => ρ s x) t + deriv (fun y => ρ t y * u t y) x = 0

/-- Proper-integral Hilbert transform (Cauchy principal value):
`H f (x) = ∫_{y > 0} (f (x - y) - f (x + y)) / y dy`. -/
def hilbertTransform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), (f (x - y) - f (x + y)) / y

/-- Helper: `f` compactly supported in `[-R, R]` implies `deriv f` vanishes outside `[-R, R]`. -/
theorem deriv_eq_zero_of_supp {f : ℝ → ℝ} {R : ℝ} (hSupp : ∀ x, R < |x| → f x = 0)
    {x : ℝ} (hx : R < |x|) : deriv f x = 0 := by
  have hEv : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    have hOpen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact hSupp y hy
  rw [hEv.deriv_eq, deriv_const]

/-- Helper: derivative of a `ContDiff ℝ m` function on `ℝ` is `ContDiff ℝ n` whenever `n + 1 ≤ m`. -/
private theorem contDiff_deriv_of_le {f : ℝ → ℝ} {m n : WithTop ℕ∞}
    (hCD : ContDiff ℝ m f) (hmn : n + 1 ≤ m) : ContDiff ℝ n (deriv f) :=
  contDiffOn_univ.mp (hCD.contDiffOn.deriv_of_isOpen isOpen_univ hmn)

/-- Helper: `C^1` function supported in `[-R, R]` has `∫ |f| ≤ 2 R * B₀` and global `L¹` bound. -/
theorem integrable_of_continuous_supp {f : ℝ → ℝ} {R : ℝ} (_hR : 0 ≤ R)
    (hCont : Continuous f) (hSupp : ∀ x, R < |x| → f x = 0) :
    Integrable f volume := by
  have hEq : f = (Icc (-R) R).indicator f := by
    funext x
    by_cases hx : x ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      refine hSupp x ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rw [lt_abs]
      rcases hx with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
  rw [hEq]
  exact hCont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc

theorem integral_abs_le_of_supp {f : ℝ → ℝ} {R B₀ : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀)
    (hCont : Continuous f) (hSupp : ∀ x, R < |x| → f x = 0) (hBd : ∀ x, |f x| ≤ B₀) :
    (∫ x, |f x|) ≤ 2 * R * B₀ := by
  have hInt : Integrable (fun x => |f x|) volume :=
    (integrable_of_continuous_supp hR hCont hSupp).abs
  have hEq : (∫ x, |f x|) = ∫ x in Icc (-R) R, |f x| := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; funext x
    by_cases hx : x ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have h0 : f x = 0 := hSupp x (by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rw [lt_abs]; rcases hx with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl h)
      rw [h0, abs_zero]
  rw [hEq, ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  calc (∫ x in (-R)..R, |f x|)
      ≤ ∫ _ in (-R)..R, B₀ :=
        intervalIntegral.integral_mono_on (by linarith : -R ≤ R)
          (hCont.abs.intervalIntegrable (-R) R) intervalIntegrable_const (fun x _ => hBd x)
    _ = 2 * R * B₀ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Elementary mean-value bound for a `C¹` function with `|deriv f| ≤ B₁`. -/
theorem abs_sub_le_of_deriv_le {f : ℝ → ℝ} {B₁ : ℝ}
    (hDiff : Differentiable ℝ f) (hB₁ : ∀ x, |deriv f x| ≤ B₁) (a b : ℝ) :
    |f a - f b| ≤ B₁ * |a - b| := by
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun x _ => hDiff x)
    (fun x _ => by simpa [Real.norm_eq_abs] using hB₁ x) convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using h1

/-- Symmetric second-order Taylor bound for a `C²` function with `|deriv (deriv f)| ≤ B₂`:
`|f(a - y) + f(a + y) - 2 f(a)| ≤ B₂ * y²`. -/
theorem abs_symm_second_diff_le {f : ℝ → ℝ} {B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hCD : ContDiff ℝ 2 f) (hBd2 : ∀ x, |deriv (deriv f) x| ≤ B₂) (a y : ℝ) :
    |f (a - y) + f (a + y) - 2 * f a| ≤ B₂ * y ^ 2 := by
  wlog hy : 0 ≤ y generalizing y
  · have hEq : f (a - (-y)) + f (a + (-y)) - 2 * f a = f (a - y) + f (a + y) - 2 * f a := by
      rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [← hEq, ← neg_sq]
    exact this (-y) (by linarith)
  have hDiff1 : Differentiable ℝ f := hCD.differentiable (by simp)
  have hDiff2 : Differentiable ℝ (deriv f) := (contDiff_deriv_of_le (n := 1) hCD (by norm_num)).differentiable one_ne_zero
  let h (t : ℝ) : ℝ := f (a + t) + f (a - t) - 2 * f a
  have hDeriv (t : ℝ) : HasDerivAt h (deriv f (a + t) - deriv f (a - t)) t := by
    have h1 : HasDerivAt (fun s => f (a + s)) (deriv f (a + t) * 1) t :=
      (hDiff1 (a + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add a)
    have h2 : HasDerivAt (fun s => f (a - s)) (deriv f (a - t) * (-1)) t :=
      (hDiff1 (a - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub a)
    simpa only [h, Pi.add_def, mul_one, mul_neg, sub_neg_eq_add, sub_eq_add_neg] using!
      (h1.add h2).sub_const (2 * f a)
  have hContD : Continuous (fun t => deriv f (a + t) - deriv f (a - t)) :=
    (hDiff2.continuous.comp (continuous_const.add continuous_id)).sub
      (hDiff2.continuous.comp (continuous_const.sub continuous_id))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
    (fun t _ => hDeriv t) (hContD.intervalIntegrable 0 y)
  have h0 : h 0 = 0 := by dsimp only [h]; simp; ring
  have hHy : h y = f (a - y) + f (a + y) - 2 * f a := by dsimp only [h]; ring
  rw [h0, sub_zero, hHy] at hFTC
  rw [← hFTC]
  calc |∫ t in (0 : ℝ)..y, (deriv f (a + t) - deriv f (a - t))|
      ≤ ∫ t in (0 : ℝ)..y, |deriv f (a + t) - deriv f (a - t)| :=
        intervalIntegral.abs_integral_le_integral_abs hy
    _ ≤ ∫ t in (0 : ℝ)..y, (2 * B₂) * t := by
        refine intervalIntegral.integral_mono_on hy (hContD.abs.intervalIntegrable 0 y)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 y) fun t ht => ?_
        have hMV := abs_sub_le_of_deriv_le hDiff2 hBd2 (a + t) (a - t)
        rw [show (a + t) - (a - t) = 2 * t by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg ht.1] at hMV
        linarith only [hMV]
    _ = B₂ * y ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring

/-- Integrability of the Hilbert integrand `y ↦ (f (x - y) - f (x + y)) / y` on `Ioi 0`
for any `C¹` compactly supported function `f`. -/
theorem integrableOn_hilbert_integrand {f : ℝ → ℝ} {R B₀ B₁ : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hDiff : Differentiable ℝ f) (hContD : Continuous (deriv f))
    (hSupp : ∀ t, R < |t| → f t = 0)
    (hBd0 : ∀ t, |f t| ≤ B₀) (hBd1 : ∀ t, |deriv f t| ≤ B₁) (x : ℝ) :
    IntegrableOn (fun y : ℝ => (f (x - y) - f (x + y)) / y) (Ioi 0) volume := by
  have hCont : ContinuousOn (fun y : ℝ => (f (x - y) - f (x + y)) / y) (Ioi 0) :=
    ((hDiff.continuous.comp (continuous_const.sub continuous_id)).sub
      (hDiff.continuous.comp (continuous_const.add continuous_id))).continuousOn.div
      continuousOn_id (fun y hy => ne_of_gt hy)
  have hSplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hSplit]
  refine IntegrableOn.union ?_ ?_
  · -- On `Ioc 0 1`, bounded by `2 * B₁`
    refine (integrableOn_const (C := 2 * B₁) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hCont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hy.1]
    have hMV := abs_sub_le_of_deriv_le hDiff hBd1 (x - y) (x + y)
    rw [show (x - y) - (x + y) = -(2 * y) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hy.1] at hMV
    rw [div_le_iff₀ hy.1]; linarith only [hMV]
  · -- On `Ioi 1`, compactly supported in `Ioc 1 (|x| + R + 1)` and bounded by `2 * B₀`
    let M_y : ℝ := |x| + R + 1
    have h1My : 1 ≤ M_y := by dsimp only [M_y]; linarith [abs_nonneg x]
    have hSub : ∀ y ∈ Ioi (1 : ℝ), M_y < y → (f (x - y) - f (x + y)) / y = 0 := fun y _ hy => by
      have h1 : R < |x - y| := by
        have := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm y x, abs_of_pos (by dsimp only [M_y] at hy; linarith [abs_nonneg x])] at this
        dsimp only [M_y] at hy; linarith
      have h2 : R < |x + y| := by
        have := abs_sub_abs_le_abs_sub y (-x)
        rw [sub_neg_eq_add, add_comm y x, abs_neg,
          abs_of_pos (by dsimp only [M_y] at hy; linarith [abs_nonneg x])] at this
        dsimp only [M_y] at hy; linarith
      rw [hSupp _ h1, hSupp _ h2, sub_self, zero_div]
    have hU : Ioi (1 : ℝ) = Ioc 1 M_y ∪ Ioi M_y := (Ioc_union_Ioi_eq_Ioi h1My).symm
    rw [hU]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := 2 * B₀) (hs := measure_Ioc_lt_top.ne)).mono'
        ((hCont.mono (fun y (hy : y ∈ Ioc 1 M_y) => lt_trans zero_lt_one hy.1)).aestronglyMeasurable measurableSet_Ioc) ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans zero_lt_one hy.1)]
      calc |f (x - y) - f (x + y)| / y
          ≤ (|f (x - y)| + |f (x + y)|) / 1 := by
            refine div_le_div₀ (by positivity) (abs_sub _ _) zero_lt_one hy.1.le
        _ ≤ 2 * B₀ := by rw [div_one]; linarith [hBd0 (x - y), hBd0 (x + y)]
    · rw [IntegrableOn]
      have hAE : (fun y : ℝ => (f (x - y) - f (x + y)) / y) =ᵐ[volume.restrict (Ioi M_y)] 0 :=
        (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
          hSub y (lt_of_le_of_lt h1My hy) hy
      exact (integrable_zero _ _ _).congr hAE.symm

/-- Global uniform bound on `hilbertTransform f` for any `C¹` compactly supported function:
`|hilbertTransform f x| ≤ 2 * B₁ + 4 * R * B₀`. -/
theorem abs_hilbertTransform_le {f : ℝ → ℝ} {R B₀ B₁ : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hDiff : Differentiable ℝ f) (hContD : Continuous (deriv f))
    (hSupp : ∀ t, R < |t| → f t = 0)
    (hBd0 : ∀ t, |f t| ≤ B₀) (hBd1 : ∀ t, |deriv f t| ≤ B₁) (x : ℝ) :
    |hilbertTransform f x| ≤ 2 * B₁ + 4 * R * B₀ := by
  unfold hilbertTransform
  have hInt := integrableOn_hilbert_integrand hR hB₀ hB₁ hDiff hContD hSupp hBd0 hBd1 x
  have hSplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hDisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2
  rw [hSplit, setIntegral_union hDisj measurableSet_Ioi
    (hInt.mono_set Ioc_subset_Ioi_self) (hInt.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h1 : |∫ y in Ioc (0 : ℝ) 1, (f (x - y) - f (x + y)) / y| ≤ 2 * B₁ := by
    calc |∫ y in Ioc (0 : ℝ) 1, (f (x - y) - f (x + y)) / y|
        ≤ ∫ y in Ioc (0 : ℝ) 1, |(f (x - y) - f (x + y)) / y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 * B₁) := by
          refine setIntegral_mono_on (hInt.mono_set Ioc_subset_Ioi_self).abs
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y hy => ?_
          rw [abs_div, abs_of_pos hy.1, div_le_iff₀ hy.1]
          have hMV := abs_sub_le_of_deriv_le hDiff hBd1 (x - y) (x + y)
          rw [show (x - y) - (x + y) = -(2 * y) by ring, abs_neg, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hy.1] at hMV
          linarith only [hMV]
      _ = 2 * B₁ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul]; ring
  have hIntAbs : Integrable (fun t => |f t|) volume :=
    (integrable_of_continuous_supp hR hDiff.continuous hSupp).abs
  have h2 : |∫ y in Ioi (1 : ℝ), (f (x - y) - f (x + y)) / y| ≤ 4 * R * B₀ := by
    have hDom : IntegrableOn (fun y : ℝ => |f (x - y)| + |f (x + y)|) (Ioi 1) volume :=
      ((hIntAbs.comp_sub_left x).add (hIntAbs.comp_add_left x)).integrableOn
    calc |∫ y in Ioi (1 : ℝ), (f (x - y) - f (x + y)) / y|
        ≤ ∫ y in Ioi (1 : ℝ), |(f (x - y) - f (x + y)) / y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in Ioi (1 : ℝ), (|f (x - y)| + |f (x + y)|) := by
          refine setIntegral_mono_on (hInt.mono_set (Ioi_subset_Ioi zero_le_one)).abs hDom
            measurableSet_Ioi fun y hy => ?_
          have hy1 : 1 < y := hy
          rw [abs_div, abs_of_pos (lt_trans zero_lt_one hy1)]
          calc |f (x - y) - f (x + y)| / y
              ≤ (|f (x - y)| + |f (x + y)|) / 1 :=
                div_le_div₀ (by positivity) (abs_sub _ _) zero_lt_one hy1.le
            _ = |f (x - y)| + |f (x + y)| := div_one _
      _ ≤ ∫ y, (|f (x - y)| + |f (x + y)|) :=
          setIntegral_le_integral ((hIntAbs.comp_sub_left x).add (hIntAbs.comp_add_left x))
            (ae_of_all _ fun y => by positivity)
      _ = (∫ y, |f (x - y)|) + (∫ y, |f (x + y)|) :=
          integral_add (hIntAbs.comp_sub_left x) (hIntAbs.comp_add_left x)
      _ = (∫ t, |f t|) + (∫ t, |f t|) := by
          rw [integral_sub_left_eq_self (fun t => |f t|) volume x,
            integral_add_left_eq_self (fun t => |f t|) x]
      _ ≤ 2 * R * B₀ + 2 * R * B₀ :=
          add_le_add (integral_abs_le_of_supp hR hB₀ hDiff.continuous hSupp hBd0)
            (integral_abs_le_of_supp hR hB₀ hDiff.continuous hSupp hBd0)
      _ = 4 * R * B₀ := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Exact commutation of `hilbertTransform` and `deriv` for any `C²` compactly supported function:
`HasDerivAt (hilbertTransform f) (hilbertTransform (deriv f) x₀) x₀`. -/
theorem hasDerivAt_hilbertTransform {f : ℝ → ℝ} {R B₀ B₁ B₂ : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hCD : ContDiff ℝ 2 f) (hSupp : ∀ t, R < |t| → f t = 0)
    (hBd0 : ∀ t, |f t| ≤ B₀) (hBd1 : ∀ t, |deriv f t| ≤ B₁)
    (hBd2 : ∀ t, |deriv (deriv f) t| ≤ B₂) (x₀ : ℝ) :
    HasDerivAt (hilbertTransform f) (hilbertTransform (deriv f) x₀) x₀ := by
  have hDiff1 : Differentiable ℝ f := hCD.differentiable (by simp)
  have hCD1 : ContDiff ℝ 1 (deriv f) := contDiff_deriv_of_le hCD (by norm_num)
  have hDiff2 : Differentiable ℝ (deriv f) := hCD1.differentiable (by simp)
  have hSuppD : ∀ t, R < |t| → deriv f t = 0 := fun t ht => deriv_eq_zero_of_supp hSupp ht
  let F (x y : ℝ) : ℝ := (f (x - y) - f (x + y)) / y
  let F' (x y : ℝ) : ℝ := (deriv f (x - y) - deriv f (x + y)) / y
  let M_y : ℝ := |x₀| + R + 2
  let bound (y : ℝ) : ℝ := if y ≤ 1 then 2 * B₂ else if y ≤ M_y then 2 * B₁ else 0
  have hBoundInt : IntegrableOn bound (Ioi 0) volume := by
    have hU : Ioi (0 : ℝ) = (Ioc 0 1 ∪ Ioc 1 M_y) ∪ Ioi M_y := by
      rw [Ioc_union_Ioc_eq_Ioc zero_le_one (by dsimp only [M_y]; linarith [abs_nonneg x₀]),
        Ioc_union_Ioi_eq_Ioi (by dsimp only [M_y]; linarith [abs_nonneg x₀])]
    rw [hU]
    refine IntegrableOn.union (IntegrableOn.union ?_ ?_) ?_
    · exact (integrableOn_const (C := 2 * B₂) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun y hy => by simp [bound, hy.2]) measurableSet_Ioc
    · exact (integrableOn_const (C := 2 * B₁) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun y hy => by simp [bound, not_le.mpr hy.1, hy.2]) measurableSet_Ioc
    · exact (integrableOn_zero (μ := volume) (s := Ioi M_y)).congr_fun
        (fun y hy => by
          have hy' : M_y < y := hy
          have hM : (1 : ℝ) ≤ M_y := by dsimp only [M_y]; linarith [abs_nonneg x₀]
          have h1 : ¬ y ≤ 1 := not_le.mpr (hM.trans_lt hy')
          have h2 : ¬ y ≤ M_y := not_le.mpr hy'
          simp [bound, h1, h2]) measurableSet_Ioi
  have hDiffF : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun t => F t y) (F' x y) x := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy x _ => ?_
    have h1 : HasDerivAt (fun t => f (t - y)) (deriv f (x - y) * 1) x :=
      (hDiff1 (x - y)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const y)
    have h2 : HasDerivAt (fun t => f (t + y)) (deriv f (x + y) * 1) x :=
      (hDiff1 (x + y)).hasDerivAt.comp x ((hasDerivAt_id x).add_const y)
    simpa only [F, F', Pi.sub_def, mul_one] using! (h1.sub h2).div_const y
  have hBndF' : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ Metric.ball x₀ 1,
      ‖F' x y‖ ≤ bound y := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy x hx => ?_
    have hy0 : 0 < y := hy
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rw [Real.norm_eq_abs]; dsimp only [F', bound]
    split_ifs with hy1 hyM
    · rw [abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
      have hMV := abs_sub_le_of_deriv_le hDiff2 hBd2 (x - y) (x + y)
      rw [show (x - y) - (x + y) = -(2 * y) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hy0] at hMV
      linarith only [hMV]
    · rw [abs_div, abs_of_pos hy0]
      calc |deriv f (x - y) - deriv f (x + y)| / y
          ≤ (|deriv f (x - y)| + |deriv f (x + y)|) / 1 :=
            div_le_div₀ (by positivity) (abs_sub _ _) zero_lt_one (not_le.mp hy1).le
        _ ≤ 2 * B₁ := by rw [div_one]; linarith [hBd1 (x - y), hBd1 (x + y)]
    · have hMy : M_y < y := not_le.mp hyM
      have hxB : |x| ≤ |x₀| + 1 := by
        calc |x| = |(x - x₀) + x₀| := by ring_nf
          _ ≤ |x - x₀| + |x₀| := abs_add_le _ _
          _ ≤ 1 + |x₀| := by linarith
          _ = |x₀| + 1 := by ring
      have h1 : R < |x - y| := by
        have := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm y x, abs_of_pos hy0] at this
        dsimp only [M_y] at hMy; linarith
      have h2 : R < |x + y| := by
        have := abs_sub_abs_le_abs_sub y (-x)
        rw [sub_neg_eq_add, add_comm y x, abs_neg, abs_of_pos hy0] at this
        dsimp only [M_y] at hMy; linarith
      rw [hSuppD _ h1, hSuppD _ h2, sub_self, zero_div, abs_zero]
  have hMeasF (x : ℝ) : AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    (integrableOn_hilbert_integrand hR hB₀ hB₁ hDiff1 hDiff2.continuous hSupp hBd0 hBd1 x).aestronglyMeasurable
  have hIntF0 : Integrable (F x₀) (volume.restrict (Ioi 0)) :=
    integrableOn_hilbert_integrand hR hB₀ hB₁ hDiff1 hDiff2.continuous hSupp hBd0 hBd1 x₀
  have hMeasF'0 : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioi 0)) :=
    (integrableOn_hilbert_integrand hR hB₁ hB₂ hDiff2 (contDiff_deriv_of_le (n := 0) hCD1 le_rfl).continuous
      hSuppD hBd1 hBd2 x₀).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds x₀ zero_lt_one) (Eventually.of_forall hMeasF) hIntF0 hMeasF'0 hBndF' hBoundInt hDiffF).2

/-! ### Part 2: Stieltjes transform on `Im(z) > 0`, uniform `C^2` bounds, and `O(b)` boundary limits -/

/-- Stieltjes transform of a real density `f : ℝ → ℝ` at `z ∈ ℂ`:
`stieltjesOfDensity f z = ∫ t : ℝ, (f t : ℂ) / (z - (t : ℂ))`. -/
def stieltjesOfDensity (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (f t : ℂ) / (z - (t : ℂ))

theorem integrable_stieltjesOfDensity {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hCont : Continuous f) (hSupp : ∀ t, R < |t| → f t = 0) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ => (f t : ℂ) / (z - (t : ℂ))) volume := by
  have hInt : Integrable (fun t => |f t|) volume := (integrable_of_continuous_supp hR hCont hSupp).abs
  have hContG : Continuous (fun t : ℝ => (f t : ℂ) / (z - (t : ℂ))) :=
    (Complex.continuous_ofReal.comp hCont).div (continuous_const.sub Complex.continuous_ofReal)
      fun t h => by have := congrArg Complex.im h; simp at this; linarith
  refine (hInt.div_const z.im).mono' hContG.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hDen : z.im ≤ ‖z - (t : ℂ)‖ := by
    have hIm : (z - (t : ℂ)).im = z.im := by simp
    calc z.im = |(z - (t : ℂ)).im| := by rw [hIm, abs_of_pos hz]
      _ ≤ ‖z - (t : ℂ)‖ := Complex.abs_im_le_norm _
  exact div_le_div_of_nonneg_left (abs_nonneg _) hz hDen

private theorem continuous_div_sq_add_sq {b : ℝ} (hb : 0 < b)
    {g : ℝ → ℝ} (hg : Continuous g) : Continuous (fun y => g y / (y ^ 2 + b ^ 2)) :=
  hg.div (((continuous_id : Continuous (id : ℝ → ℝ)).pow 2).add_const (b ^ 2))
    (fun y => (add_pos_of_nonneg_of_pos (sq_nonneg y) (sq_pos_of_pos hb)).ne')

/-- Imaginary part of `stieltjesOfDensity f (a + i b)` equals `-∫ f(a - y) * b / (y² + b²)`. -/
theorem stieltjesOfDensity_im_eq {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hCont : Continuous f) (hSupp : ∀ t, R < |t| → f t = 0) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (stieltjesOfDensity f ((a : ℂ) + (b : ℂ) * Complex.I)).im =
      -∫ y : ℝ, f (a - y) * (b / (y ^ 2 + b ^ 2)) := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hz : 0 < z.im := by simp [z, hb]
  have hInt := integrable_stieltjesOfDensity hR hCont hSupp hz
  unfold stieltjesOfDensity
  change Complex.imCLM (∫ t : ℝ, (f t : ℂ) / (z - (t : ℂ))) = _
  rw [← Complex.imCLM.integral_comp_comm hInt]
  have hPt (t : ℝ) : Complex.imCLM ((f t : ℂ) / (z - (t : ℂ))) = -(f t * (b / ((a - t) ^ 2 + b ^ 2))) := by
    change ((f t : ℂ) * (z - (t : ℂ))⁻¹).im = _
    rw [Complex.im_ofReal_mul, Complex.inv_im]
    have hRe : (z - (t : ℂ)).re = a - t := by simp [z]
    have hIm : (z - (t : ℂ)).im = b := by simp [z]
    rw [Complex.normSq_apply, hRe, hIm]; ring
  simp_rw [hPt]
  rw [integral_neg, ← integral_sub_left_eq_self (fun y => f y * (b / ((a - y) ^ 2 + b ^ 2))) volume a]
  congr 1; apply integral_congr_ae (ae_of_all _ fun y => by ring_nf)

/-- Real part of `stieltjesOfDensity f (a + i b)` equals `∫_{y > 0} (f(a - y) - f(a + y)) * y / (y² + b²)`. -/
theorem stieltjesOfDensity_re_eq {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hCont : Continuous f) (hSupp : ∀ t, R < |t| → f t = 0) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (stieltjesOfDensity f ((a : ℂ) + (b : ℂ) * Complex.I)).re =
      ∫ y in Ioi (0 : ℝ), (f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2)) := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hz : 0 < z.im := by simp [z, hb]
  have hInt := integrable_stieltjesOfDensity hR hCont hSupp hz
  unfold stieltjesOfDensity
  change Complex.reCLM (∫ t : ℝ, (f t : ℂ) / (z - (t : ℂ))) = _
  rw [← Complex.reCLM.integral_comp_comm hInt]
  have hPt (t : ℝ) : Complex.reCLM ((f t : ℂ) / (z - (t : ℂ))) = f t * ((a - t) / ((a - t) ^ 2 + b ^ 2)) := by
    change ((f t : ℂ) * (z - (t : ℂ))⁻¹).re = _
    rw [Complex.re_ofReal_mul, Complex.inv_re]
    have hRe : (z - (t : ℂ)).re = a - t := by simp [z]
    have hIm : (z - (t : ℂ)).im = b := by simp [z]
    rw [Complex.normSq_apply, hRe, hIm]; ring
  simp_rw [hPt]
  rw [← integral_sub_left_eq_self (fun y => f y * ((a - y) / ((a - y) ^ 2 + b ^ 2))) volume a]
  have hEqY : (fun y : ℝ => f (a - y) * ((a - (a - y)) / ((a - (a - y)) ^ 2 + b ^ 2))) =
      fun y : ℝ => f (a - y) * (y / (y ^ 2 + b ^ 2)) := by
    funext y; ring_nf
  rw [hEqY]
  have hIntY : Integrable (fun y : ℝ => f (a - y) * (y / (y ^ 2 + b ^ 2))) volume := by
    have h1 : Integrable (fun t => |f t|) volume := (integrable_of_continuous_supp hR hCont hSupp).abs
    refine ((h1.comp_sub_left a).div_const b).mono'
      ((hCont.comp (continuous_const.sub continuous_id)).mul
        (continuous_div_sq_add_sq hb continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < y ^ 2 + b ^ 2)]
    have hYb : |y| / (y ^ 2 + b ^ 2) ≤ 1 / b := by
      rw [div_le_div_iff₀ (by positivity) hb, one_mul]
      nlinarith [sq_nonneg (|y| - b), sq_abs y]
    calc |f (a - y)| * (|y| / (y ^ 2 + b ^ 2))
        ≤ |f (a - y)| * (1 / b) := mul_le_mul_of_nonneg_left hYb (abs_nonneg _)
      _ = |f (a - y)| / b := by ring
  have hSplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hIntY
  have hNegPart : (∫ y in (Ioi (0 : ℝ))ᶜ, f (a - y) * (y / (y ^ 2 + b ^ 2))) =
      -∫ y in Ioi (0 : ℝ), f (a + y) * (y / (y ^ 2 + b ^ 2)) := by
    have hCompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := compl_Ioi
    rw [hCompl]; conv_lhs => rw [← neg_zero]
    rw [← integral_comp_neg_Ioi, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _; simp only [sub_neg_eq_add, neg_sq]; ring
  rw [← hSplit, hNegPart, ← sub_eq_add_neg]
  have hIntP : IntegrableOn (fun y : ℝ => f (a + y) * (y / (y ^ 2 + b ^ 2))) (Ioi 0) volume := by
    have h1 : Integrable (fun y : ℝ => -(f (a - (-y)) * ((-y) / ((-y) ^ 2 + b ^ 2)))) volume :=
      hIntY.comp_neg.neg
    refine h1.integrableOn.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [sub_neg_eq_add, neg_sq]; ring
  rw [← integral_sub hIntY.integrableOn hIntP]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _; ring

/-- Exact Poisson kernel total integral `∫ y : ℝ, b / (y² + b²) = π` for `b > 0`. -/
theorem integral_poisson_all {b : ℝ} (hb : 0 < b) :
    (∫ y : ℝ, b / (y ^ 2 + b ^ 2)) = Real.pi := by
  have hDeriv (y : ℝ) : HasDerivAt (fun t : ℝ => Real.arctan (t / b)) (b / (y ^ 2 + b ^ 2)) y := by
    have h1 := (Real.hasDerivAt_arctan (y / b)).comp y ((hasDerivAt_id y).div_const b)
    have hValue : b / (y ^ 2 + b ^ 2) = 1 / (1 + (y / b) ^ 2) * (1 / b) := by
      have hDen : y ^ 2 + b ^ 2 ≠ 0 := by positivity
      have hDen2 : 1 + (y / b) ^ 2 ≠ 0 := by positivity
      field_simp [hb.ne', hDen, hDen2] <;> ring
    rw [hValue]
    simpa only [Function.comp_def, id_eq] using! h1
  have hInt : Integrable (fun y : ℝ => b / (y ^ 2 + b ^ 2)) volume := by
    have hEq : (fun y : ℝ => b / (y ^ 2 + b ^ 2)) = fun y => b⁻¹ * (1 + (b⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have h1 : y ^ 2 + b ^ 2 ≠ 0 := by positivity
      have h2 : 1 + (b⁻¹ * y) ^ 2 ≠ 0 := by positivity
      field_simp [hb.ne', h1, h2]; ring
    rw [hEq]
    exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hb.ne')).const_mul b⁻¹
  have hTop : Tendsto (fun t : ℝ => Real.arctan (t / b)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.atTop_div_const hb tendsto_id)
  have hBot : Tendsto (fun t : ℝ => Real.arctan (t / b)) atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.atBot_div_const hb tendsto_id)
  have hEval := integral_of_hasDerivAt_of_tendsto hDeriv hInt hBot hTop
  linarith only [hEval]

/-- Half-line Poisson kernel integral `∫_{y > 0} b / (y² + b²) = π / 2` for `b > 0`. -/
theorem integral_poisson_Ioi {b : ℝ} (hb : 0 < b) :
    (∫ y in Ioi (0 : ℝ), b / (y ^ 2 + b ^ 2)) = Real.pi / 2 := by
  have hInt : Integrable (fun y : ℝ => b / (y ^ 2 + b ^ 2)) volume := by
    have hEq : (fun y : ℝ => b / (y ^ 2 + b ^ 2)) = fun y => b⁻¹ * (1 + (b⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have h1 : y ^ 2 + b ^ 2 ≠ 0 := by positivity
      have h2 : 1 + (b⁻¹ * y) ^ 2 ≠ 0 := by positivity
      field_simp [hb.ne', h1, h2]; ring
    rw [hEq]
    exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hb.ne')).const_mul b⁻¹
  have hSplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hInt
  have hNeg : (∫ y in (Ioi (0 : ℝ))ᶜ, b / (y ^ 2 + b ^ 2)) = ∫ y in Ioi (0 : ℝ), b / (y ^ 2 + b ^ 2) := by
    rw [compl_Ioi]; conv_lhs => rw [← neg_zero]
    rw [← integral_comp_neg_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi; intro y _; simp [neg_sq]
  rw [hNeg, integral_poisson_all hb] at hSplit
  linarith only [hSplit]

/-- Nonpositivity of the imaginary part of `stieltjesOfDensity f z` for `f ≥ 0` and `z.im > 0`. -/
theorem stieltjesOfDensity_im_nonpos {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hCont : Continuous f) (hNN : ∀ t, 0 ≤ f t) (hSupp : ∀ t, R < |t| → f t = 0)
    {z : ℂ} (hz : 0 < z.im) :
    (stieltjesOfDensity f z).im ≤ 0 := by
  have hzEq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hzEq, stieltjesOfDensity_im_eq hR hCont hSupp z.re hz]
  refine neg_nonpos.mpr (integral_nonneg fun y => mul_nonneg (hNN _) (by positivity))

/-- Uniform upper-half-plane bound on `stieltjesOfDensity f z` independent of `z.im > 0`:
`‖stieltjesOfDensity f z‖ ≤ π B₀ + 2 B₁ + 4 R B₀`. -/
theorem norm_stieltjesOfDensity_le {f : ℝ → ℝ} {R B₀ B₁ : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hDiff : Differentiable ℝ f) (hSupp : ∀ t, R < |t| → f t = 0)
    (hBd0 : ∀ t, |f t| ≤ B₀) (hBd1 : ∀ t, |deriv f t| ≤ B₁)
    {z : ℂ} (hz : 0 < z.im) :
    ‖stieltjesOfDensity f z‖ ≤ Real.pi * B₀ + 2 * B₁ + 4 * R * B₀ := by
  let a := z.re; let b := z.im
  have hb : 0 < b := hz
  have hzEq : z = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hCont : Continuous f := hDiff.continuous
  have hIntP : Integrable (fun y : ℝ => b / (y ^ 2 + b ^ 2)) volume := by
    have hEq : (fun y : ℝ => b / (y ^ 2 + b ^ 2)) = fun y => b⁻¹ * (1 + (b⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have h1 : y ^ 2 + b ^ 2 ≠ 0 := by positivity
      have h2 : 1 + (b⁻¹ * y) ^ 2 ≠ 0 := by positivity
      field_simp [hb.ne', h1, h2]; ring
    rw [hEq]
    exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hb.ne')).const_mul b⁻¹
  have hImLe : |(stieltjesOfDensity f z).im| ≤ Real.pi * B₀ := by
    rw [hzEq, stieltjesOfDensity_im_eq hR hCont hSupp a hb, abs_neg]
    have hInt1 : Integrable (fun y : ℝ => f (a - y) * (b / (y ^ 2 + b ^ 2))) volume :=
      (hIntP.const_mul B₀).mono'
        ((hCont.comp (continuous_const.sub continuous_id)).mul
          (continuous_div_sq_add_sq hb (show Continuous (fun _ : ℝ => b) from continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < b / (y ^ 2 + b ^ 2))]
          exact mul_le_mul_of_nonneg_right (hBd0 _) (by positivity))
    calc |∫ y : ℝ, f (a - y) * (b / (y ^ 2 + b ^ 2))|
        ≤ ∫ y : ℝ, |f (a - y) * (b / (y ^ 2 + b ^ 2))| := abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, B₀ * (b / (y ^ 2 + b ^ 2)) :=
          integral_mono hInt1.abs (hIntP.const_mul B₀) fun y => by
            rw [abs_mul, abs_of_pos (by positivity : 0 < b / (y ^ 2 + b ^ 2))]
            exact mul_le_mul_of_nonneg_right (hBd0 _) (by positivity)
      _ = B₀ * Real.pi := by rw [integral_const_mul, integral_poisson_all hb]
      _ = Real.pi * B₀ := mul_comm _ _
  have hReLe : |(stieltjesOfDensity f z).re| ≤ 2 * B₁ + 4 * R * B₀ := by
    rw [hzEq, stieltjesOfDensity_re_eq hR hCont hSupp a hb]
    have hIntAbs : Integrable (fun t => |f t|) volume :=
      (integrable_of_continuous_supp hR hCont hSupp).abs
    have hIntRe : IntegrableOn (fun y : ℝ => (f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2))) (Ioi 0) volume := by
      have hDom : Integrable (fun y : ℝ => (|f (a - y)| + |f (a + y)|) / b) volume :=
        ((hIntAbs.comp_sub_left a).add (hIntAbs.comp_add_left a)).div_const b
      refine hDom.integrableOn.mono'
        (((hCont.comp (continuous_const.sub continuous_id)).sub
          (hCont.comp (continuous_const.add continuous_id))).mul
          (continuous_div_sq_add_sq hb continuous_id)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
      have hy0 : 0 < y := hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < y / (y ^ 2 + b ^ 2))]
      have hYb : y / (y ^ 2 + b ^ 2) ≤ 1 / b := by
        rw [div_le_div_iff₀ (by positivity) hb, one_mul]; nlinarith [sq_nonneg (y - b)]
      calc |f (a - y) - f (a + y)| * (y / (y ^ 2 + b ^ 2))
          ≤ (|f (a - y)| + |f (a + y)|) * (1 / b) :=
            mul_le_mul (abs_sub _ _) hYb (by positivity) (by positivity)
        _ = (|f (a - y)| + |f (a + y)|) / b := by ring
    have hSplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hDisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2
    rw [hSplit, setIntegral_union hDisj measurableSet_Ioi
      (hIntRe.mono_set Ioc_subset_Ioi_self) (hIntRe.mono_set (Ioi_subset_Ioi zero_le_one))]
    have h1 : |∫ y in Ioc (0 : ℝ) 1, (f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2))| ≤ 2 * B₁ := by
      calc _ ≤ ∫ y in Ioc (0 : ℝ) 1, |(f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 * B₁) := by
            refine setIntegral_mono_on (hIntRe.mono_set Ioc_subset_Ioi_self).abs
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y hy => ?_
            have hy0 : 0 < y := hy.1
            rw [abs_mul, abs_of_pos (by positivity : 0 < y / (y ^ 2 + b ^ 2))]
            have hMV := abs_sub_le_of_deriv_le hDiff hBd1 (a - y) (a + y)
            rw [show (a - y) - (a + y) = -(2 * y) by ring, abs_neg, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hy0] at hMV
            have hY2 : y ^ 2 / (y ^ 2 + b ^ 2) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg b])
            calc |f (a - y) - f (a + y)| * (y / (y ^ 2 + b ^ 2))
                ≤ (B₁ * (2 * y)) * (y / (y ^ 2 + b ^ 2)) :=
                  mul_le_mul_of_nonneg_right hMV (by positivity)
              _ = (2 * B₁) * (y ^ 2 / (y ^ 2 + b ^ 2)) := by ring
              _ ≤ (2 * B₁) * 1 := mul_le_mul_of_nonneg_left hY2 (by positivity)
              _ = 2 * B₁ := mul_one _
        _ = 2 * B₁ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul]; ring
    have h2 : |∫ y in Ioi (1 : ℝ), (f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2))| ≤ 4 * R * B₀ := by
      have hDom : IntegrableOn (fun y : ℝ => |f (a - y)| + |f (a + y)|) (Ioi 1) volume :=
        ((hIntAbs.comp_sub_left a).add (hIntAbs.comp_add_left a)).integrableOn
      calc _ ≤ ∫ y in Ioi (1 : ℝ), |(f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y in Ioi (1 : ℝ), (|f (a - y)| + |f (a + y)|) := by
            refine setIntegral_mono_on (hIntRe.mono_set (Ioi_subset_Ioi zero_le_one)).abs hDom
              measurableSet_Ioi fun y hy => ?_
            have hy1 : 1 < y := hy
            have hy0 : 0 < y := lt_trans zero_lt_one hy1
            rw [abs_mul, abs_of_pos (by positivity : 0 < y / (y ^ 2 + b ^ 2))]
            have hY1 : y / (y ^ 2 + b ^ 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith [sq_nonneg b, hy1]
            calc |f (a - y) - f (a + y)| * (y / (y ^ 2 + b ^ 2))
                ≤ (|f (a - y)| + |f (a + y)|) * 1 :=
                  mul_le_mul (abs_sub _ _) hY1 (by positivity) (by positivity)
              _ = |f (a - y)| + |f (a + y)| := mul_one _
        _ ≤ ∫ y, (|f (a - y)| + |f (a + y)|) :=
            setIntegral_le_integral ((hIntAbs.comp_sub_left a).add (hIntAbs.comp_add_left a))
              (ae_of_all _ fun _ => by positivity)
        _ = (∫ t, |f t|) + (∫ t, |f t|) := by
            rw [integral_add (hIntAbs.comp_sub_left a) (hIntAbs.comp_add_left a),
              integral_sub_left_eq_self (fun t => |f t|) volume a,
              integral_add_left_eq_self (fun t => |f t|) a]
        _ ≤ 2 * R * B₀ + 2 * R * B₀ :=
            add_le_add (integral_abs_le_of_supp hR hB₀ hCont hSupp hBd0)
              (integral_abs_le_of_supp hR hB₀ hCont hSupp hBd0)
        _ = 4 * R * B₀ := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hTri : ‖stieltjesOfDensity f z‖ ≤ |(stieltjesOfDensity f z).re| + |(stieltjesOfDensity f z).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  linarith only [hTri, hImLe, hReLe]

/-- Uniform `O(b)` imaginary-part boundary asymptotics for `C²` compactly supported densities:
`|-(1 / π) * Im (stieltjesOfDensity f (a + i b)) - f a| ≤ (B₂ + 4 * B₀) * b / π`. -/
theorem abs_neg_div_pi_stieltjes_im_sub_le {f : ℝ → ℝ} {R B₀ B₂ : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₂ : 0 ≤ B₂)
    (hCD : ContDiff ℝ 2 f) (hSupp : ∀ t, R < |t| → f t = 0)
    (hBd0 : ∀ t, |f t| ≤ B₀) (hBd2 : ∀ t, |deriv (deriv f) t| ≤ B₂)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    |-(1 / Real.pi) * (stieltjesOfDensity f ((a : ℂ) + (b : ℂ) * Complex.I)).im - f a| ≤
      (B₂ + 4 * B₀) * b / Real.pi := by
  have hCont : Continuous f := hCD.continuous
  have hIntP : Integrable (fun y : ℝ => b / (y ^ 2 + b ^ 2)) volume := by
    have hEq : (fun y : ℝ => b / (y ^ 2 + b ^ 2)) = fun y => b⁻¹ * (1 + (b⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have h1 : y ^ 2 + b ^ 2 ≠ 0 := by positivity
      have h2 : 1 + (b⁻¹ * y) ^ 2 ≠ 0 := by positivity
      field_simp [hb.ne', h1, h2]; ring
    rw [hEq]
    exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hb.ne')).const_mul b⁻¹
  have hInt1 : Integrable (fun y : ℝ => (f (a - y) - f a) * (b / (y ^ 2 + b ^ 2))) volume :=
    (hIntP.const_mul (2 * B₀)).mono'
      (((hCont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
        (continuous_div_sq_add_sq hb (show Continuous (fun _ : ℝ => b) from continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < b / (y ^ 2 + b ^ 2))]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hBd0 (a - y), hBd0 a])) (by positivity))
  have hEqDiff : -(1 / Real.pi) * (stieltjesOfDensity f ((a : ℂ) + (b : ℂ) * Complex.I)).im - f a =
      (1 / Real.pi) * ∫ y in Ioi (0 : ℝ), (f (a - y) + f (a + y) - 2 * f a) * (b / (y ^ 2 + b ^ 2)) := by
    rw [stieltjesOfDensity_im_eq hR hCont hSupp a hb]
    have hFa : f a = (1 / Real.pi) * ∫ y : ℝ, f a * (b / (y ^ 2 + b ^ 2)) := by
      rw [integral_const_mul, integral_poisson_all hb]; field_simp [Real.pi_pos.ne']
    have hIntF : Integrable (fun y : ℝ => f (a - y) * (b / (y ^ 2 + b ^ 2))) volume :=
      (hIntP.const_mul B₀).mono'
        ((hCont.comp (continuous_const.sub continuous_id)).mul
          (continuous_div_sq_add_sq hb (show Continuous (fun _ : ℝ => b) from continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < b / (y ^ 2 + b ^ 2))]
          exact mul_le_mul_of_nonneg_right (hBd0 _) (by positivity))
    have hFull : -(1 / Real.pi) * (-∫ y : ℝ, f (a - y) * (b / (y ^ 2 + b ^ 2))) - f a =
        (1 / Real.pi) * ∫ y : ℝ, (f (a - y) - f a) * (b / (y ^ 2 + b ^ 2)) := by
      conv_lhs => rw [neg_mul_neg, hFa]
      rw [← mul_sub, ← integral_sub hIntF (hIntP.const_mul (f a))]
      congr 1; apply integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [hFull]; congr 1
    have hSplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hInt1
    have hNegPart : (∫ y in (Ioi (0 : ℝ))ᶜ, (f (a - y) - f a) * (b / (y ^ 2 + b ^ 2))) =
        ∫ y in Ioi (0 : ℝ), (f (a + y) - f a) * (b / (y ^ 2 + b ^ 2)) := by
      rw [compl_Ioi]; conv_lhs => rw [← neg_zero]
      rw [← integral_comp_neg_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi; intro y _; simp [sub_neg_eq_add, neg_sq]
    have hIntPos2 : IntegrableOn (fun y : ℝ => (f (a + y) - f a) * (b / (y ^ 2 + b ^ 2))) (Ioi 0) volume :=
      hInt1.comp_neg.integrableOn.congr_fun (fun y _ => by simp [sub_neg_eq_add]) measurableSet_Ioi
    rw [← hSplit, hNegPart, ← integral_add hInt1.integrableOn hIntPos2]
    apply setIntegral_congr_fun measurableSet_Ioi; intro y _; ring
  rw [hEqDiff, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hIntSym : IntegrableOn (fun y : ℝ => (f (a - y) + f (a + y) - 2 * f a) * (b / (y ^ 2 + b ^ 2))) (Ioi 0) volume := by
    have hIntPos2 : IntegrableOn (fun y : ℝ => (f (a + y) - f a) * (b / (y ^ 2 + b ^ 2))) (Ioi 0) volume :=
      hInt1.comp_neg.integrableOn.congr_fun (fun y _ => by simp [sub_neg_eq_add]) measurableSet_Ioi
    exact IntegrableOn.congr_fun (hInt1.integrableOn.add hIntPos2) (fun y _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hSplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hDisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2
  have hBound : |∫ y in Ioi (0 : ℝ), (f (a - y) + f (a + y) - 2 * f a) * (b / (y ^ 2 + b ^ 2))| ≤
      (B₂ + 4 * B₀) * b := by
    rw [hSplit, setIntegral_union hDisj measurableSet_Ioi
      (hIntSym.mono_set Ioc_subset_Ioi_self) (hIntSym.mono_set (Ioi_subset_Ioi zero_le_one))]
    have h1 : |∫ y in Ioc (0 : ℝ) 1, (f (a - y) + f (a + y) - 2 * f a) * (b / (y ^ 2 + b ^ 2))| ≤ B₂ * b := by
      calc _ ≤ ∫ y in Ioc (0 : ℝ) 1, |(f (a - y) + f (a + y) - 2 * f a) * (b / (y ^ 2 + b ^ 2))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (B₂ * b) := by
            refine setIntegral_mono_on (hIntSym.mono_set Ioc_subset_Ioi_self).abs
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y _ => ?_
            rw [abs_mul, abs_of_pos (by positivity : 0 < b / (y ^ 2 + b ^ 2))]
            have hT := abs_symm_second_diff_le hB₂ hCD hBd2 a y
            have hY2 : y ^ 2 / (y ^ 2 + b ^ 2) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg b])
            calc |f (a - y) + f (a + y) - 2 * f a| * (b / (y ^ 2 + b ^ 2))
                ≤ (B₂ * y ^ 2) * (b / (y ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_right hT (by positivity)
              _ = (B₂ * b) * (y ^ 2 / (y ^ 2 + b ^ 2)) := by ring
              _ ≤ (B₂ * b) * 1 := mul_le_mul_of_nonneg_left hY2 (by positivity)
              _ = B₂ * b := mul_one _
        _ = B₂ * b := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul]; ring
    have hInvSq : (∫ y in Ioi (1 : ℝ), (y ^ 2)⁻¹) = 1 := by
      have hIntInv : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
      have hEq : ∀ y ∈ Ioi (1 : ℝ), (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := fun y hy => by
        rw [Real.rpow_neg (lt_trans zero_lt_one hy).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_Ioi_rpow_of_lt (by simp) zero_lt_one]
      norm_num
    have hIntInvSq : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi 1) volume := by
      have hIntInv : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
      exact hIntInv.congr_fun (fun y hy => by
        change y ^ (-2 : ℝ) = (y ^ 2)⁻¹
        rw [Real.rpow_neg (lt_trans zero_lt_one hy).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
        measurableSet_Ioi
    have h2 : |∫ y in Ioi (1 : ℝ), (f (a - y) + f (a + y) - 2 * f a) * (b / (y ^ 2 + b ^ 2))| ≤ 4 * B₀ * b := by
      calc _ ≤ ∫ y in Ioi (1 : ℝ), |(f (a - y) + f (a + y) - 2 * f a) * (b / (y ^ 2 + b ^ 2))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y in Ioi (1 : ℝ), (4 * B₀ * b) * (y ^ 2)⁻¹ := by
            refine setIntegral_mono_on (hIntSym.mono_set (Ioi_subset_Ioi zero_le_one)).abs
              (hIntInvSq.const_mul _) measurableSet_Ioi fun y hy => ?_
            rw [abs_mul, abs_of_pos (by positivity : 0 < b / (y ^ 2 + b ^ 2))]
            have hF4 : |f (a - y) + f (a + y) - 2 * f a| ≤ 4 * B₀ := by
              have h1 := hBd0 (a - y); have h2 := hBd0 (a + y); have h3 := hBd0 a
              rw [abs_le] at h1 h2 h3 ⊢; exact ⟨by linarith, by linarith⟩
            have hDen : b / (y ^ 2 + b ^ 2) ≤ b * (y ^ 2)⁻¹ := by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos (lt_trans zero_lt_one hy))
                (by nlinarith [sq_nonneg b])) hb.le
            calc |f (a - y) + f (a + y) - 2 * f a| * (b / (y ^ 2 + b ^ 2))
                ≤ (4 * B₀) * (b * (y ^ 2)⁻¹) := mul_le_mul hF4 hDen (by positivity) (by positivity)
              _ = (4 * B₀ * b) * (y ^ 2)⁻¹ := by ring
        _ = 4 * B₀ * b := by rw [integral_const_mul, hInvSq, mul_one]
    calc _ ≤ B₂ * b + 4 * B₀ * b := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (B₂ + 4 * B₀) * b := by ring
  calc (1 / Real.pi) * |∫ y in Ioi (0 : ℝ), (f (a - y) + f (a + y) - 2 * f a) * (b / (y ^ 2 + b ^ 2))|
      ≤ (1 / Real.pi) * ((B₂ + 4 * B₀) * b) := mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = (B₂ + 4 * B₀) * b / Real.pi := by ring

/-- Uniform `O(b)` real-part boundary asymptotics for `C¹` compactly supported densities:
`|Re (stieltjesOfDensity f (a + i b)) - hilbertTransform f a| ≤ π * B₁ * b`. -/
theorem abs_stieltjes_re_sub_hilbert_le {f : ℝ → ℝ} {R B₀ B₁ : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hDiff : Differentiable ℝ f) (hContD : Continuous (deriv f))
    (hSupp : ∀ t, R < |t| → f t = 0)
    (hBd0 : ∀ t, |f t| ≤ B₀) (hBd1 : ∀ t, |deriv f t| ≤ B₁)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    |(stieltjesOfDensity f ((a : ℂ) + (b : ℂ) * Complex.I)).re - hilbertTransform f a| ≤
      Real.pi * B₁ * b := by
  have hCont : Continuous f := hDiff.continuous
  rw [stieltjesOfDensity_re_eq hR hCont hSupp a hb, hilbertTransform]
  have hIntH := integrableOn_hilbert_integrand hR hB₀ hB₁ hDiff hContD hSupp hBd0 hBd1 a
  have hIntAbs : Integrable (fun t => |f t|) volume := (integrable_of_continuous_supp hR hCont hSupp).abs
  have hIntRe : IntegrableOn (fun y : ℝ => (f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2))) (Ioi 0) volume := by
    have hDom : Integrable (fun y : ℝ => (|f (a - y)| + |f (a + y)|) / b) volume :=
      ((hIntAbs.comp_sub_left a).add (hIntAbs.comp_add_left a)).div_const b
    refine hDom.integrableOn.mono'
      (((hCont.comp (continuous_const.sub continuous_id)).sub
        (hCont.comp (continuous_const.add continuous_id))).mul
        (continuous_div_sq_add_sq hb continuous_id)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
    have hy0 : 0 < y := hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < y / (y ^ 2 + b ^ 2))]
    have hYb : y / (y ^ 2 + b ^ 2) ≤ 1 / b := by
      rw [div_le_div_iff₀ (by positivity) hb, one_mul]; nlinarith [sq_nonneg (y - b)]
    calc |f (a - y) - f (a + y)| * (y / (y ^ 2 + b ^ 2))
        ≤ (|f (a - y)| + |f (a + y)|) * (1 / b) :=
          mul_le_mul (abs_sub _ _) hYb (by positivity) (by positivity)
      _ = (|f (a - y)| + |f (a + y)|) / b := by ring
  have hIntP : IntegrableOn (fun y : ℝ => b / (y ^ 2 + b ^ 2)) (Ioi 0) volume := by
    have hEq : (fun y : ℝ => b / (y ^ 2 + b ^ 2)) = fun y => b⁻¹ * (1 + (b⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have h1 : y ^ 2 + b ^ 2 ≠ 0 := by positivity
      have h2 : 1 + (b⁻¹ * y) ^ 2 ≠ 0 := by positivity
      field_simp [hb.ne', h1, h2]; ring
    rw [hEq]
    exact ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hb.ne')).const_mul b⁻¹).integrableOn
  rw [← integral_sub hIntRe hIntH]
  calc |∫ y in Ioi (0 : ℝ), ((f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2)) - (f (a - y) - f (a + y)) / y)|
      ≤ ∫ y in Ioi (0 : ℝ), |(f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2)) - (f (a - y) - f (a + y)) / y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in Ioi (0 : ℝ), (2 * B₁ * b) * (b / (y ^ 2 + b ^ 2)) := by
        refine setIntegral_mono_on (hIntRe.sub hIntH).abs (hIntP.const_mul _) measurableSet_Ioi fun y hy => ?_
        have hy0 : 0 < y := hy
        have hAlg : (f (a - y) - f (a + y)) * (y / (y ^ 2 + b ^ 2)) - (f (a - y) - f (a + y)) / y =
            -((f (a - y) - f (a + y)) / y) * (b ^ 2 / (y ^ 2 + b ^ 2)) := by
          have hDen : y ^ 2 + b ^ 2 ≠ 0 := by positivity
          field_simp [hy0.ne', hDen]; ring
        rw [hAlg, abs_mul, abs_neg, abs_div, abs_of_pos hy0, abs_of_pos (by positivity : 0 < b ^ 2 / (y ^ 2 + b ^ 2))]
        have hMV := abs_sub_le_of_deriv_le hDiff hBd1 (a - y) (a + y)
        rw [show (a - y) - (a + y) = -(2 * y) by ring, abs_neg, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hy0] at hMV
        have hDiv : |f (a - y) - f (a + y)| / y ≤ 2 * B₁ := by
          rw [div_le_iff₀ hy0]; linarith only [hMV]
        calc |f (a - y) - f (a + y)| / y * (b ^ 2 / (y ^ 2 + b ^ 2))
            ≤ (2 * B₁) * (b ^ 2 / (y ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_right hDiv (by positivity)
          _ = (2 * B₁ * b) * (b / (y ^ 2 + b ^ 2)) := by ring
    _ = (2 * B₁ * b) * (Real.pi / 2) := by rw [integral_const_mul, integral_poisson_Ioi hb]
    _ = Real.pi * B₁ * b := by ring

/-- Exact complex derivative of `stieltjesOfDensity f` on `Im(z) > 0` via IBP:
`HasDerivAt (stieltjesOfDensity f) (stieltjesOfDensity (deriv f) z) z`. -/
theorem hasDerivAt_stieltjesOfDensity {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hCD : ContDiff ℝ 1 f) (hSupp : ∀ t, R < |t| → f t = 0)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (stieltjesOfDensity f) (stieltjesOfDensity (deriv f) z) z := by
  have hDiff : Differentiable ℝ f := hCD.differentiable one_ne_zero
  have hContD : Continuous (deriv f) := (contDiff_deriv_of_le (n := 0) hCD le_rfl).continuous
  have hSuppD : ∀ t, R < |t| → deriv f t = 0 := fun t ht => deriv_eq_zero_of_supp hSupp ht
  -- Step 1: Differentiate under the integral sign on `ball z (z.im / 2)`
  let F (w : ℂ) (t : ℝ) : ℂ := (f t : ℂ) / (w - (t : ℂ))
  let F' (w : ℂ) (t : ℝ) : ℂ := -((f t : ℂ) / (w - (t : ℂ)) ^ 2)
  have hBallIm : ∀ w ∈ Metric.ball z (z.im / 2), z.im / 2 < w.im := fun w hw => by
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    linarith [(abs_lt.mp (h1.trans_lt hw)).1]
  have hMeasF : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) volume := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hz)] with w hw
    exact (integrable_stieltjesOfDensity hR hDiff.continuous hSupp (lt_trans (half_pos hz) (hBallIm w hw))).aestronglyMeasurable
  have hIntF0 : Integrable (F z) volume := integrable_stieltjesOfDensity hR hDiff.continuous hSupp hz
  have hMeasF'0 : AEStronglyMeasurable (F' z) volume := by
    refine ((Complex.continuous_ofReal.comp hDiff.continuous).div
      ((continuous_const.sub Complex.continuous_ofReal).pow 2) fun t h => ?_).neg.aestronglyMeasurable
    have h0 : z - (t : ℂ) = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h
    have := congrArg Complex.im h0; simp at this; linarith
  have hBoundInt : Integrable (fun t : ℝ => |f t| / (z.im / 2) ^ 2) volume :=
    (integrable_of_continuous_supp hR hDiff.continuous hSupp).abs.div_const _
  have hBndF' : ∀ᵐ t ∂volume, ∀ w ∈ Metric.ball z (z.im / 2), ‖F' w t‖ ≤ |f t| / (z.im / 2) ^ 2 := by
    refine ae_of_all _ fun t w hw => ?_
    have hwIm := hBallIm w hw
    have hDen : z.im / 2 ≤ ‖w - (t : ℂ)‖ := by
      have hIm : (w - (t : ℂ)).im = w.im := by simp
      calc z.im / 2 ≤ w.im := hwIm.le
        _ = |(w - (t : ℂ)).im| := by rw [hIm, abs_of_pos (lt_trans (half_pos hz) hwIm)]
        _ ≤ ‖w - (t : ℂ)‖ := Complex.abs_im_le_norm _
    rw [norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos (half_pos hz))
      (pow_le_pow_left₀ (half_pos hz).le hDen 2)
  have hDiffF : ∀ᵐ t ∂volume, ∀ w ∈ Metric.ball z (z.im / 2), HasDerivAt (fun u => F u t) (F' w t) w := by
    refine ae_of_all _ fun t w hw => ?_
    have hwIm := lt_trans (half_pos hz) (hBallIm w hw)
    have hNe : w - (t : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have h1 := ((hasDerivAt_id w).sub_const (t : ℂ)).inv hNe
    have h2 := h1.const_mul (f t : ℂ)
    have hFnEq : (fun u => F u t) = fun u => (f t : ℂ) * (id u - (t : ℂ))⁻¹ := by
      funext u; simp [F, div_eq_mul_inv]
    rw [hFnEq]
    convert h2 using 1
    simp only [F', id_eq]; field_simp [hNe]
  have hDerivRaw : HasDerivAt (stieltjesOfDensity f) (∫ t : ℝ, F' z t) z :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Metric.ball_mem_nhds z (half_pos hz)) hMeasF hIntF0 hMeasF'0 hBndF' hBoundInt hDiffF).2
  -- Step 2: Integration by parts on `[-(R + 1), R + 1]`
  have hIBP : (∫ t : ℝ, F' z t) = stieltjesOfDensity (deriv f) z := by
    let A : ℝ := R + 1
    have hA : -A ≤ A := by dsimp only [A]; linarith
    have hZeroOut1 : ∀ t, t ∉ Icc (-A) A → F' z t = 0 := fun t ht => by
      have hGt : R < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rw [lt_abs]; rcases ht with h | h
        · exact Or.inr (by dsimp only [A] at h; linarith)
        · exact Or.inl (by dsimp only [A] at h; linarith)
      simp [F', hSupp t hGt]
    have hZeroOut2 : ∀ t, t ∉ Icc (-A) A → ((deriv f t : ℝ) : ℂ) / (z - (t : ℂ)) = 0 := fun t ht => by
      have hGt : R < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rw [lt_abs]; rcases ht with h | h
        · exact Or.inr (by dsimp only [A] at h; linarith)
        · exact Or.inl (by dsimp only [A] at h; linarith)
      simp [hSuppD t hGt]
    have hEq1 : (∫ t : ℝ, F' z t) = ∫ t in (-A)..A, F' z t := by
      rw [intervalIntegral.integral_of_le hA, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      congr 1; funext t
      by_cases ht : t ∈ Icc (-A) A
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hZeroOut1 t ht]
    have hEq2 : stieltjesOfDensity (deriv f) z = ∫ t in (-A)..A, ((deriv f t : ℝ) : ℂ) / (z - (t : ℂ)) := by
      unfold stieltjesOfDensity
      rw [intervalIntegral.integral_of_le hA, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      congr 1; funext t
      by_cases ht : t ∈ Icc (-A) A
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hZeroOut2 t ht]
    have hDerivProd (t : ℝ) :
        HasDerivAt (fun s : ℝ => (f s : ℂ) / (z - (s : ℂ)))
          (((deriv f t : ℝ) : ℂ) / (z - (t : ℂ)) - F' z t) t := by
      have hNe : z - (t : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hfC : HasDerivAt (fun s : ℝ => (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
        (hDiff t).hasDerivAt.ofReal_comp
      have hgC : HasDerivAt (fun s : ℝ => z - (s : ℂ)) (-1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_sub z
      have hQ := hfC.div hgC hNe
      convert hQ using 1
      dsimp only [F']; field_simp [hNe]
    have hCont1 : Continuous (fun t : ℝ => ((deriv f t : ℝ) : ℂ) / (z - (t : ℂ))) :=
      (Complex.continuous_ofReal.comp hContD).div (continuous_const.sub Complex.continuous_ofReal)
        fun t h => by have := congrArg Complex.im h; simp at this; linarith
    have hCont2 : Continuous (F' z) :=
      ((Complex.continuous_ofReal.comp hDiff.continuous).div
        ((continuous_const.sub Complex.continuous_ofReal).pow 2) fun t h => by
          have h0 : z - (t : ℂ) = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h
          have := congrArg Complex.im h0; simp at this; linarith).neg
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -A) (b := A)
      (fun t _ => hDerivProd t) ((hCont1.sub hCont2).intervalIntegrable (-A) A)
    have hEnd1 : f A = 0 := hSupp A (by dsimp only [A]; rw [abs_of_pos (by linarith)]; linarith)
    have hEnd2 : f (-A) = 0 := hSupp (-A) (by dsimp only [A]; rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    simp only [hEnd1, hEnd2, Complex.ofReal_zero, zero_div, sub_self] at hFTC
    rw [intervalIntegral.integral_sub (hCont1.intervalIntegrable (-A) A) (hCont2.intervalIntegrable (-A) A)] at hFTC
    rw [hEq1, hEq2]
    exact (sub_eq_zero.mp hFTC).symm
  rwa [hIBP] at hDerivRaw

/-- Global upper-half-plane Lipschitz bound for `stieltjesOfDensity f` (independent of `Im(z) > 0`). -/
theorem norm_stieltjesOfDensity_sub_le {f : ℝ → ℝ} {R L₁ : ℝ} (hR : 0 ≤ R) (hL₁ : 0 ≤ L₁)
    (hCD : ContDiff ℝ 1 f) (hSupp : ∀ t, R < |t| → f t = 0)
    (hBndD : ∀ w : ℂ, 0 < w.im → ‖stieltjesOfDensity (deriv f) w‖ ≤ L₁)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖stieltjesOfDensity f z - stieltjesOfDensity f w‖ ≤ L₁ * ‖z - w‖ := by
  have hConv : Convex ℝ {u : ℂ | 0 < u.im} := by
    intro u hu v hv a b ha hb hab
    change 0 < (a • u + b • v).im
    simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    rcases eq_or_lt_of_le ha with rfl | ha0
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp; exact hv
    · have : 0 ≤ b * v.im := mul_nonneg hb hv.le
      have : 0 < a * u.im := mul_pos ha0 hu
      linarith
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hasDerivAt_stieltjesOfDensity hR hCD hSupp hu).differentiableAt)
    (fun u hu => by
      rw [(hasDerivAt_stieltjesOfDensity hR hCD hSupp hu).deriv]
      exact hBndD u hu)
    hConv hw hz

/-- Global upper-half-plane quadratic Taylor bound for `stieltjesOfDensity f` (independent of `Im(z) > 0`):
`‖S f z - S f w - (z - w) * S (deriv f) w‖ ≤ (1 / 2) * L₂ * ‖z - w‖²`. -/
theorem norm_stieltjesOfDensity_taylor_le {f : ℝ → ℝ} {R L₂ : ℝ} (hR : 0 ≤ R) (hL₂ : 0 ≤ L₂)
    (hCD : ContDiff ℝ 2 f) (hSupp : ∀ t, R < |t| → f t = 0)
    (hBndD2 : ∀ u : ℂ, 0 < u.im → ‖stieltjesOfDensity (deriv (deriv f)) u‖ ≤ L₂)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖stieltjesOfDensity f z - stieltjesOfDensity f w - (z - w) * stieltjesOfDensity (deriv f) w‖ ≤
      (1 / 2 : ℝ) * L₂ * ‖z - w‖ ^ 2 := by
  have hCD1 : ContDiff ℝ 1 f := hCD.of_le (by simp)
  have hCD_d1 : ContDiff ℝ 1 (deriv f) := contDiff_deriv_of_le hCD (by norm_num)
  have hSuppD : ∀ t, R < |t| → deriv f t = 0 := fun t ht => deriv_eq_zero_of_supp hSupp ht
  let γ (t : ℝ) : ℂ := w + (t : ℂ) * (z - w)
  have hγIm : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).im := fun t ht => by
    have hEq : (γ t).im = (1 - t) * w.im + t * z.im := by
      simp only [γ, Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]; ring
    rw [hEq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · have : 0 ≤ (1 - t) * w.im := mul_nonneg (sub_nonneg.mpr ht.2) hw.le
      have : 0 < t * z.im := mul_pos ht0 hz
      linarith
  let g (t : ℝ) : ℂ := stieltjesOfDensity f (γ t) - stieltjesOfDensity f w - (t : ℂ) * (z - w) * stieltjesOfDensity (deriv f) w
  have hDerivG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((stieltjesOfDensity (deriv f) (γ t) - stieltjesOfDensity (deriv f) w) * (z - w)) t := by
    have hγD : HasDerivAt γ (z - w) t := by
      simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - w)).const_add w
    have hOuter := (hasDerivAt_stieltjesOfDensity hR hCD1 hSupp (hγIm t ht)).hasFDerivAt.restrictScalars ℝ
    have hComp : HasDerivAt (fun s : ℝ => stieltjesOfDensity f (γ s))
        (stieltjesOfDensity (deriv f) (γ t) * (z - w)) t := by
      have h1 := hOuter.comp_hasDerivAt t hγD
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm (z - w)] using! h1
    have hLin : HasDerivAt (fun s : ℝ => (s : ℂ) * (z - w) * stieltjesOfDensity (deriv f) w)
        ((z - w) * stieltjesOfDensity (deriv f) w) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - w)).mul_const
        (stieltjesOfDensity (deriv f) w))
    convert (hComp.sub_const (stieltjesOfDensity f w)).sub hLin using 1; ring
  have hContG' : ContinuousOn (fun t : ℝ => (stieltjesOfDensity (deriv f) (γ t) - stieltjesOfDensity (deriv f) w) * (z - w)) (Icc 0 1) := by
    refine ContinuousOn.mul (ContinuousOn.sub ?_ continuousOn_const) continuousOn_const
    intro t ht
    -- `stieltjesOfDensity (deriv f)` is differentiable (hence continuous) on `{Im > 0}`
    have hContAt : ContinuousAt (stieltjesOfDensity (deriv f)) (γ t) :=
      (hasDerivAt_stieltjesOfDensity hR hCD_d1 hSuppD (hγIm t ht)).continuousAt
    have hγCont : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hContAt.comp hγCont.continuousAt).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t ht => hDerivG t (by rwa [uIcc_of_le zero_le_one] at ht))
    (hContG'.intervalIntegrable_of_Icc zero_le_one)
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = stieltjesOfDensity f z - stieltjesOfDensity f w - (z - w) * stieltjesOfDensity (deriv f) w := by
    simp [g, γ]
  rw [hg1, hg0, sub_zero] at hFTC
  rw [← hFTC]
  calc ‖∫ t in (0 : ℝ)..1, (stieltjesOfDensity (deriv f) (γ t) - stieltjesOfDensity (deriv f) w) * (z - w)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖(stieltjesOfDensity (deriv f) (γ t) - stieltjesOfDensity (deriv f) w) * (z - w)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (L₂ * ‖z - w‖ ^ 2) * t := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hContG'.norm.intervalIntegrable_of_Icc zero_le_one)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht => ?_
        rw [norm_mul]
        have hLip := norm_stieltjesOfDensity_sub_le hR hL₂ hCD_d1 hSuppD hBndD2 (hγIm t ht) hw
        have hDiffγ : γ t - w = (t : ℂ) * (z - w) := by simp [γ]
        rw [hDiffγ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at hLip
        calc ‖stieltjesOfDensity (deriv f) (γ t) - stieltjesOfDensity (deriv f) w‖ * ‖z - w‖
            ≤ (L₂ * (t * ‖z - w‖)) * ‖z - w‖ := mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
          _ = (L₂ * ‖z - w‖ ^ 2) * t := by ring
    _ = (1 / 2 : ℝ) * L₂ * ‖z - w‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-! ### Part 3: Continuum Pastur Fixed Point and One-Step Burgers Accuracy -/

/-- Existence, uniqueness, and `2`-Lipschitz stability of the continuum Pastur fixed point
`m_Δ(z) = stieltjesOfDensity f (z - Δ * m_Δ(z))` on `{w : ℂ | w.im ≤ 0}` for `0 < Δ` with
`Δ * L₁ ≤ 1 / 2`. -/
theorem exists_unique_pasturFixedPoint {f : ℝ → ℝ} {R L₁ dt : ℝ}
    (hR : 0 ≤ R) (hL₁ : 0 ≤ L₁) (hdt : 0 < dt) (hSmall : dt * L₁ ≤ 1 / 2)
    (hCD : ContDiff ℝ 1 f) (hNN : ∀ t, 0 ≤ f t) (hSupp : ∀ t, R < |t| → f t = 0)
    (hBndD : ∀ u : ℂ, 0 < u.im → ‖stieltjesOfDensity (deriv f) u‖ ≤ L₁)
    {z : ℂ} (hz : 0 < z.im) :
    ∃ wStar : ℂ, wStar.im ≤ 0 ∧
      wStar = stieltjesOfDensity f (z - (dt : ℂ) * wStar) ∧
      ∀ w : ℂ, w.im ≤ 0 →
        ‖w - wStar‖ ≤ 2 * ‖w - stieltjesOfDensity f (z - (dt : ℂ) * w)‖ := by
  let Φ (w : ℂ) : ℂ := stieltjesOfDensity f (z - (dt : ℂ) * w)
  have hImPos (w : ℂ) (hw : w.im ≤ 0) : 0 < (z - (dt : ℂ) * w).im := by
    simp only [Complex.sub_im, Complex.im_ofReal_mul]; nlinarith
  have hMaps (w : ℂ) (hw : w.im ≤ 0) : (Φ w).im ≤ 0 :=
    stieltjesOfDensity_im_nonpos hR hCD.continuous hNN hSupp (hImPos w hw)
  have hContr (u v : ℂ) (hu : u.im ≤ 0) (hv : v.im ≤ 0) :
      ‖Φ u - Φ v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    have hLip := norm_stieltjesOfDensity_sub_le hR hL₁ hCD hSupp hBndD (hImPos u hu) (hImPos v hv)
    have hDiff : (z - (dt : ℂ) * u) - (z - (dt : ℂ) * v) = -((dt : ℂ) * (u - v)) := by ring
    rw [hDiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdt] at hLip
    calc ‖Φ u - Φ v‖ ≤ L₁ * (dt * ‖u - v‖) := hLip
      _ = (dt * L₁) * ‖u - v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  -- Picard iteration starting from `0`
  let seq : ℕ → ℂ := Nat.rec 0 (fun _ prev => Φ prev)
  have hSeqIm : ∀ m : ℕ, (seq m).im ≤ 0 := fun m => by
    induction m with
    | zero => simp [seq]
    | succ m ih => exact hMaps (seq m) ih
  have hSeqStep : ∀ m : ℕ, ‖seq (m + 1) - seq m‖ ≤ (1 / 2 : ℝ) ^ m * ‖Φ 0‖ := fun m => by
    induction m with
    | zero => simp [seq]
    | succ m ih =>
      calc ‖seq (m + 2) - seq (m + 1)‖
          = ‖Φ (seq (m + 1)) - Φ (seq m)‖ := rfl
        _ ≤ (1 / 2 : ℝ) * ‖seq (m + 1) - seq m‖ := hContr _ _ (hSeqIm (m + 1)) (hSeqIm m)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * ‖Φ 0‖) := mul_le_mul_of_nonneg_left ih (by simp)
        _ = (1 / 2 : ℝ) ^ (m + 1) * ‖Φ 0‖ := by ring
  have hCauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 2) ‖Φ 0‖ (by norm_num) fun m => by
      rw [dist_eq_norm, norm_sub_rev, mul_comm]; exact hSeqStep m
  obtain ⟨wStar, hwLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hwStarIm : wStar.im ≤ 0 :=
    le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hwLim) (Eventually.of_forall hSeqIm)
  have hFix : wStar = Φ wStar := by
    have hShift : Tendsto (fun m => seq (m + 1)) atTop (𝓝 wStar) :=
      hwLim.comp (tendsto_add_atTop_nat 1)
    have hPhiLim : Tendsto (fun m => Φ (seq m)) atTop (𝓝 (Φ wStar)) := by
      rw [Metric.tendsto_atTop] at hwLim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hwLim (2 * ε) (by positivity)
      refine ⟨N, fun m hm => ?_⟩
      have hNm := hN m hm
      rw [dist_eq_norm] at hNm ⊢
      calc ‖Φ (seq m) - Φ wStar‖ ≤ (1 / 2 : ℝ) * ‖seq m - wStar‖ := hContr _ _ (hSeqIm m) hwStarIm
        _ < (1 / 2 : ℝ) * (2 * ε) := mul_lt_mul_of_pos_left hNm (by simp)
        _ = ε := by ring
    exact tendsto_nhds_unique hShift hPhiLim
  refine ⟨wStar, hwStarIm, hFix, fun w hw => ?_⟩
  have hTri : ‖w - wStar‖ ≤ ‖w - Φ w‖ + ‖Φ w - Φ wStar‖ := by
    conv_lhs => rw [hFix, show w - Φ wStar = (w - Φ w) + (Φ w - Φ wStar) by ring]
    exact norm_add_le _ _
  have hC := hContr w wStar hw hwStarIm
  linarith only [hTri, hC]

/-- **One-step Continuum Pastur Burgers Accuracy**:
if `f ≥ 0` is `C³` compactly supported in `[-R, R]` with global derivative bounds `B₀, B₁, B₂, B₃`,
and `wStar` solves `wStar = stieltjesOfDensity f (a + i b - dt * wStar)` with `wStar.im ≤ 0`,
then `|-(1 / π) * wStar.im - (f a - dt * deriv (fun x => f x * hilbertTransform f x) a)| ≤ C * (dt² + b)`
with an explicit constant depending ONLY on `R, B₀, B₁, B₂, B₃`! -/
theorem abs_neg_div_pi_pastur_im_sub_le {f : ℝ → ℝ} {R B₀ B₁ B₂ B₃ dt : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hdt : 0 < dt) (hdt1 : dt ≤ 1)
    (hCD : ContDiff ℝ 3 f) (hNN : ∀ t, 0 ≤ f t) (hSupp : ∀ t, R < |t| → f t = 0)
    (hBd0 : ∀ t, |f t| ≤ B₀) (hBd1 : ∀ t, |deriv f t| ≤ B₁)
    (hBd2 : ∀ t, |deriv (deriv f) t| ≤ B₂) (hBd3 : ∀ t, |deriv (deriv (deriv f)) t| ≤ B₃)
    (a : ℝ) {b : ℝ} (hb : 0 < b) {wStar : ℂ} (hwIm : wStar.im ≤ 0)
    (hFix : wStar = stieltjesOfDensity f (((a : ℂ) + (b : ℂ) * Complex.I) - (dt : ℂ) * wStar)) :
    let S₀ : ℝ := Real.pi * B₀ + 2 * B₁ + 4 * R * B₀
    let S₁ : ℝ := Real.pi * B₁ + 2 * B₂ + 4 * R * B₁
    let S₂ : ℝ := Real.pi * B₂ + 2 * B₃ + 4 * R * B₂
    let C_dt2 : ℝ := (S₁ ^ 2 * S₀ + (1 / 2 : ℝ) * S₂ * S₀ ^ 2) / Real.pi
    let C_b : ℝ := (B₂ + 4 * B₀) / Real.pi +
      (S₀ * (Real.pi * B₂ + B₃ + 4 * B₁) + (Real.pi * B₁ + B₂ + 4 * B₀) * S₁) / Real.pi
    |-(1 / Real.pi) * wStar.im - (f a - dt * deriv (fun x => f x * hilbertTransform f x) a)| ≤
      C_dt2 * dt ^ 2 + C_b * b := by
  intro S₀ S₁ S₂ C_dt2 C_b
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hz : 0 < z.im := by simp [z, hb]
  let zShift : ℂ := z - (dt : ℂ) * wStar
  have hzShift : 0 < zShift.im := by
    simp only [zShift, Complex.sub_im, Complex.im_ofReal_mul]; nlinarith [hz, hdt, hwIm]
  have hCD1 : ContDiff ℝ 1 f := hCD.of_le (by simp)
  have hCD2 : ContDiff ℝ 2 f := hCD.of_le (by norm_num)
  have hCD_d1 : ContDiff ℝ 2 (deriv f) := contDiff_deriv_of_le hCD (by norm_num)
  have hCD_d2 : ContDiff ℝ 1 (deriv (deriv f)) := contDiff_deriv_of_le hCD_d1 (by norm_num)
  have hDiff0 : Differentiable ℝ f := hCD1.differentiable one_ne_zero
  have hDiff1 : Differentiable ℝ (deriv f) := hCD_d1.differentiable (by simp)
  have hDiff2 : Differentiable ℝ (deriv (deriv f)) := hCD_d2.differentiable one_ne_zero
  have hSupp1 : ∀ t, R < |t| → deriv f t = 0 := fun t ht => deriv_eq_zero_of_supp hSupp ht
  have hSupp2 : ∀ t, R < |t| → deriv (deriv f) t = 0 := fun t ht => deriv_eq_zero_of_supp hSupp1 ht
  have hS₀ : ∀ u : ℂ, 0 < u.im → ‖stieltjesOfDensity f u‖ ≤ S₀ :=
    fun u hu => norm_stieltjesOfDensity_le hR hB₀ hB₁ hDiff0 hSupp hBd0 hBd1 hu
  have hS₁ : ∀ u : ℂ, 0 < u.im → ‖stieltjesOfDensity (deriv f) u‖ ≤ S₁ :=
    fun u hu => norm_stieltjesOfDensity_le hR hB₁ hB₂ hDiff1 hSupp1 hBd1 hBd2 hu
  have hS₂ : ∀ u : ℂ, 0 < u.im → ‖stieltjesOfDensity (deriv (deriv f)) u‖ ≤ S₂ :=
    fun u hu => norm_stieltjesOfDensity_le hR hB₂ hB₃ hDiff2 hSupp2 hBd2 hBd3 hu
  have hS₀_nn : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hS₁_nn : 0 ≤ S₁ := by dsimp only [S₁]; positivity
  have hS₂_nn : 0 ≤ S₂ := by dsimp only [S₂]; positivity
  have hwStarNorm : ‖wStar‖ ≤ S₀ := by rw [hFix]; exact hS₀ zShift hzShift
  let w₀ : ℂ := stieltjesOfDensity f z
  let w₀' : ℂ := stieltjesOfDensity (deriv f) z
  -- Step 1: `‖wStar - (w₀ - dt * w₀ * w₀')‖ ≤ (S₁² * S₀ + (1/2) * S₂ * S₀²) * dt²`
  have hStep1 : ‖wStar - (w₀ - (dt : ℂ) * w₀ * w₀')‖ ≤ (S₁ ^ 2 * S₀ + (1 / 2 : ℝ) * S₂ * S₀ ^ 2) * dt ^ 2 := by
    have hDiff01 : ‖wStar - w₀‖ ≤ S₁ * S₀ * dt := by
      rw [hFix]
      have hL := norm_stieltjesOfDensity_sub_le hR hS₁_nn hCD1 hSupp hS₁ hzShift hz
      have hSub : zShift - z = -((dt : ℂ) * wStar) := by dsimp only [zShift]; ring
      rw [hSub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdt] at hL
      calc ‖stieltjesOfDensity f zShift - w₀‖ ≤ S₁ * (dt * ‖wStar‖) := hL
        _ ≤ S₁ * (dt * S₀) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwStarNorm hdt.le) hS₁_nn
        _ = S₁ * S₀ * dt := by ring
    have hTay := norm_stieltjesOfDensity_taylor_le hR hS₂_nn hCD2 hSupp hS₂ hzShift hz
    have hSub : zShift - z = -((dt : ℂ) * wStar) := by dsimp only [zShift]; ring
    rw [hSub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdt, mul_pow] at hTay
    have hSplit : wStar - (w₀ - (dt : ℂ) * w₀ * w₀') =
        (stieltjesOfDensity f zShift - w₀ - (-((dt : ℂ) * wStar)) * w₀') -
        (dt : ℂ) * (wStar - w₀) * w₀' := by
      conv_lhs => rw [hFix]; dsimp only [zShift]
      ring
    rw [hSplit]
    have hT1 : ‖stieltjesOfDensity f zShift - w₀ - (-((dt : ℂ) * wStar)) * w₀'‖ ≤
        (1 / 2 : ℝ) * S₂ * S₀ ^ 2 * dt ^ 2 := by
      refine hTay.trans ?_
      have hSq : ‖wStar‖ ^ 2 ≤ S₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwStarNorm 2
      calc (1 / 2 : ℝ) * S₂ * (dt ^ 2 * ‖wStar‖ ^ 2)
          ≤ (1 / 2 : ℝ) * S₂ * (dt ^ 2 * S₀ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq (sq_nonneg dt)) (by positivity)
        _ = (1 / 2 : ℝ) * S₂ * S₀ ^ 2 * dt ^ 2 := by ring
    have hT2 : ‖(dt : ℂ) * (wStar - w₀) * w₀'‖ ≤ S₁ ^ 2 * S₀ * dt ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdt]
      calc dt * ‖wStar - w₀‖ * ‖w₀'‖
          ≤ dt * (S₁ * S₀ * dt) * S₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hDiff01 hdt.le) (hS₁ z hz) (norm_nonneg _) (by positivity)
        _ = S₁ ^ 2 * S₀ * dt ^ 2 := by ring
    calc ‖_ - _‖ ≤ ‖stieltjesOfDensity f zShift - w₀ - (-((dt : ℂ) * wStar)) * w₀'‖ +
            ‖(dt : ℂ) * (wStar - w₀) * w₀'‖ := norm_sub_le _ _
      _ ≤ (1 / 2 : ℝ) * S₂ * S₀ ^ 2 * dt ^ 2 + S₁ ^ 2 * S₀ * dt ^ 2 := add_le_add hT1 hT2
      _ = (S₁ ^ 2 * S₀ + (1 / 2 : ℝ) * S₂ * S₀ ^ 2) * dt ^ 2 := by ring
  -- Step 2: Boundary limit of `-(1/π) Im (w₀ - dt * w₀ * w₀')`
  let wLim : ℂ := (hilbertTransform f a : ℂ) - ((Real.pi * f a : ℝ) : ℂ) * Complex.I
  let wLim' : ℂ := (hilbertTransform (deriv f) a : ℂ) - ((Real.pi * deriv f a : ℝ) : ℂ) * Complex.I
  have hDiffLim : ‖w₀ - wLim‖ ≤ (Real.pi * B₁ + B₂ + 4 * B₀) * b := by
    have hRe := abs_stieltjes_re_sub_hilbert_le hR hB₀ hB₁ hDiff0 hDiff1.continuous hSupp hBd0 hBd1 a hb
    have hIm := abs_neg_div_pi_stieltjes_im_sub_le hR hB₀ hB₂ hCD2 hSupp hBd0 hBd2 a hb
    have hIm' : |w₀.im + Real.pi * f a| ≤ (B₂ + 4 * B₀) * b := by
      have hEq : w₀.im + Real.pi * f a = -(Real.pi * (-(1 / Real.pi) * w₀.im - f a)) := by
        field_simp [Real.pi_pos.ne']; ring
      calc |w₀.im + Real.pi * f a|
          = Real.pi * |-(1 / Real.pi) * w₀.im - f a| := by
            rw [hEq, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ Real.pi * ((B₂ + 4 * B₀) * b / Real.pi) := mul_le_mul_of_nonneg_left hIm Real.pi_pos.le
        _ = (B₂ + 4 * B₀) * b := mul_div_cancel₀ _ Real.pi_pos.ne'
    have hTri := Complex.norm_le_abs_re_add_abs_im (w₀ - wLim)
    have h1 : (w₀ - wLim).re = w₀.re - hilbertTransform f a := by simp [wLim]
    have h2 : (w₀ - wLim).im = w₀.im + Real.pi * f a := by simp [wLim]
    rw [h1, h2] at hTri; linarith only [hTri, hRe, hIm']
  have hDiffLim' : ‖w₀' - wLim'‖ ≤ (Real.pi * B₂ + B₃ + 4 * B₁) * b := by
    have hRe := abs_stieltjes_re_sub_hilbert_le hR hB₁ hB₂ hDiff1 hDiff2.continuous hSupp1 hBd1 hBd2 a hb
    have hIm := abs_neg_div_pi_stieltjes_im_sub_le hR hB₁ hB₃ hCD_d1 hSupp1 hBd1 hBd3 a hb
    have hIm' : |w₀'.im + Real.pi * deriv f a| ≤ (B₃ + 4 * B₁) * b := by
      have hEq : w₀'.im + Real.pi * deriv f a = -(Real.pi * (-(1 / Real.pi) * w₀'.im - deriv f a)) := by
        field_simp [Real.pi_pos.ne']; ring
      calc |w₀'.im + Real.pi * deriv f a|
          = Real.pi * |-(1 / Real.pi) * w₀'.im - deriv f a| := by
            rw [hEq, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ Real.pi * ((B₃ + 4 * B₁) * b / Real.pi) := mul_le_mul_of_nonneg_left hIm Real.pi_pos.le
        _ = (B₃ + 4 * B₁) * b := mul_div_cancel₀ _ Real.pi_pos.ne'
    have hTri := Complex.norm_le_abs_re_add_abs_im (w₀' - wLim')
    have h1 : (w₀' - wLim').re = w₀'.re - hilbertTransform (deriv f) a := by simp [wLim']
    have h2 : (w₀' - wLim').im = w₀'.im + Real.pi * deriv f a := by simp [wLim']
    rw [h1, h2] at hTri; linarith only [hTri, hRe, hIm']
  have hwLim'Norm : ‖wLim'‖ ≤ S₁ := by
    have hTri := Complex.norm_le_abs_re_add_abs_im wLim'
    have h1 : wLim'.re = hilbertTransform (deriv f) a := by simp [wLim']
    have h2 : wLim'.im = -(Real.pi * deriv f a) := by simp [wLim']
    rw [h1, h2, abs_neg, abs_mul, abs_of_pos Real.pi_pos] at hTri
    have hH := abs_hilbertTransform_le hR hB₁ hB₂ hDiff1 hDiff2.continuous hSupp1 hBd1 hBd2 a
    have hF := mul_le_mul_of_nonneg_left (hBd1 a) Real.pi_pos.le
    dsimp only [S₁]; linarith only [hTri, hH, hF]
  have hProdDiff : ‖w₀ * w₀' - wLim * wLim'‖ ≤
      (S₀ * (Real.pi * B₂ + B₃ + 4 * B₁) + (Real.pi * B₁ + B₂ + 4 * B₀) * S₁) * b := by
    have hEq : w₀ * w₀' - wLim * wLim' = w₀ * (w₀' - wLim') + (w₀ - wLim) * wLim' := by ring
    rw [hEq]
    calc ‖w₀ * (w₀' - wLim') + (w₀ - wLim) * wLim'‖
        ≤ ‖w₀ * (w₀' - wLim')‖ + ‖(w₀ - wLim) * wLim'‖ := norm_add_le _ _
      _ = ‖w₀‖ * ‖w₀' - wLim'‖ + ‖w₀ - wLim‖ * ‖wLim'‖ := by rw [norm_mul, norm_mul]
      _ ≤ S₀ * ((Real.pi * B₂ + B₃ + 4 * B₁) * b) + ((Real.pi * B₁ + B₂ + 4 * B₀) * b) * S₁ :=
          add_le_add (mul_le_mul (hS₀ z hz) hDiffLim' (norm_nonneg _) hS₀_nn)
            (mul_le_mul hDiffLim hwLim'Norm (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hDerivProd : deriv (fun x => f x * hilbertTransform f x) a =
      deriv f a * hilbertTransform f a + f a * hilbertTransform (deriv f) a := by
    have hD1 := (hDiff0 a).hasDerivAt
    have hD2 := hasDerivAt_hilbertTransform hR hB₀ hB₁ hB₂ hCD2 hSupp hBd0 hBd1 hBd2 a
    exact (hD1.mul hD2).deriv
  have hLimIm : -(1 / Real.pi) * (wLim * wLim').im = deriv (fun x => f x * hilbertTransform f x) a := by
    rw [hDerivProd]
    have hIm : (wLim * wLim').im =
        -(Real.pi * (deriv f a * hilbertTransform f a + f a * hilbertTransform (deriv f) a)) := by
      simp only [wLim, wLim', Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_sub]; ring
    rw [hIm]; field_simp [Real.pi_pos.ne']
  -- Step 3: Combine all three terms
  have hSplitAll :
      -(1 / Real.pi) * wStar.im - (f a - dt * deriv (fun x => f x * hilbertTransform f x) a) =
      (-(1 / Real.pi) * (wStar - (w₀ - (dt : ℂ) * w₀ * w₀')).im) +
      (-(1 / Real.pi) * w₀.im - f a) +
      dt * ((1 / Real.pi) * (w₀ * w₀' - wLim * wLim').im) := by
    rw [← hLimIm]
    simp only [Complex.sub_im, Complex.im_ofReal_mul, mul_assoc]
    ring
  rw [hSplitAll]
  have hA1 : |-(1 / Real.pi) * (wStar - (w₀ - (dt : ℂ) * w₀ * w₀')).im| ≤ C_dt2 * dt ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    calc (1 / Real.pi) * |(wStar - (w₀ - (dt : ℂ) * w₀ * w₀')).im|
        ≤ (1 / Real.pi) * ‖wStar - (w₀ - (dt : ℂ) * w₀ * w₀')‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
      _ ≤ (1 / Real.pi) * ((S₁ ^ 2 * S₀ + (1 / 2 : ℝ) * S₂ * S₀ ^ 2) * dt ^ 2) :=
          mul_le_mul_of_nonneg_left hStep1 (by positivity)
      _ = C_dt2 * dt ^ 2 := by dsimp only [C_dt2]; ring
  have hA2 : |-(1 / Real.pi) * w₀.im - f a| ≤ ((B₂ + 4 * B₀) / Real.pi) * b := by
    simpa [mul_div_assoc, div_mul_eq_mul_div] using
      abs_neg_div_pi_stieltjes_im_sub_le hR hB₀ hB₂ hCD2 hSupp hBd0 hBd2 a hb
  have hA3 : |dt * ((1 / Real.pi) * (w₀ * w₀' - wLim * wLim').im)| ≤
      ((S₀ * (Real.pi * B₂ + B₃ + 4 * B₁) + (Real.pi * B₁ + B₂ + 4 * B₀) * S₁) / Real.pi) * b := by
    rw [abs_mul, abs_of_pos hdt, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    calc dt * ((1 / Real.pi) * |(w₀ * w₀' - wLim * wLim').im|)
        ≤ 1 * ((1 / Real.pi) * ‖w₀ * w₀' - wLim * wLim'‖) :=
          mul_le_mul hdt1 (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity))
            (by positivity) zero_le_one
      _ ≤ (1 / Real.pi) * ((S₀ * (Real.pi * B₂ + B₃ + 4 * B₁) + (Real.pi * B₁ + B₂ + 4 * B₀) * S₁) * b) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hProdDiff (by positivity)
      _ = _ := by ring
  calc |(_ + _) + _| ≤ |(-(1 / Real.pi) * (wStar - (w₀ - (dt : ℂ) * w₀ * w₀')).im) + (-(1 / Real.pi) * w₀.im - f a)| +
          |dt * ((1 / Real.pi) * (w₀ * w₀' - wLim * wLim').im)| := abs_add_le _ _
    _ ≤ |-(1 / Real.pi) * (wStar - (w₀ - (dt : ℂ) * w₀ * w₀')).im| + |-(1 / Real.pi) * w₀.im - f a| +
          |dt * ((1 / Real.pi) * (w₀ * w₀' - wLim * wLim').im)| := add_le_add_left (abs_add_le _ _) _
    _ ≤ C_dt2 * dt ^ 2 + ((B₂ + 4 * B₀) / Real.pi) * b +
          ((S₀ * (Real.pi * B₂ + B₃ + 4 * B₁) + (Real.pi * B₁ + B₂ + 4 * B₀) * S₁) / Real.pi) * b :=
          add_le_add (add_le_add hA1 hA2) hA3
    _ = C_dt2 * dt ^ 2 + C_b * b := by dsimp only [C_b]; ring

/-! ### Part 4: Smooth Diffeomorphism Pushforward Density -/

/-- Inverse of the global diffeomorphism `T(x) = x + dt * v(x)` when `0 < dt` and `dt * L₁ ≤ 1/2`. -/
def transportMap (dt : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ := x + dt * v x

/-- Inverse map of `transportMap dt v` (defined via `Function.invFun`). -/
def transportInv (dt : ℝ) (v : ℝ → ℝ) : ℝ → ℝ := Function.invFun (transportMap dt v)

/-- Pushforward density of `ρ₀` under `T(x) = x + dt * v(x)`:
`ρ'(y) = ρ₀(T⁻¹(y)) / (1 + dt * v'(T⁻¹(y)))`. -/
def pushforwardDensity (dt : ℝ) (ρ₀ v : ℝ → ℝ) (y : ℝ) : ℝ :=
  ρ₀ (transportInv dt v y) / (1 + dt * deriv v (transportInv dt v y))

theorem transportMap_bijective {v : ℝ → ℝ} {L₀ L₁ dt : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hdt : 0 < dt) (hSmall : dt * L₁ ≤ 1 / 2)
    (hDiff : Differentiable ℝ v) (hBd0 : ∀ x, |v x| ≤ L₀) (hBd1 : ∀ x, |deriv v x| ≤ L₁) :
    Function.Bijective (transportMap dt v) ∧
    (∀ x y, (1 / 2 : ℝ) * |x - y| ≤ |transportMap dt v x - transportMap dt v y|) ∧
    (∀ x y, |transportMap dt v x - transportMap dt v y| ≤ (3 / 2 : ℝ) * |x - y|) := by
  have hLip : ∀ x y, (1 / 2 : ℝ) * |x - y| ≤ |transportMap dt v x - transportMap dt v y| ∧
      |transportMap dt v x - transportMap dt v y| ≤ (3 / 2 : ℝ) * |x - y| := fun x y => by
    have hV := abs_sub_le_of_deriv_le hDiff hBd1 x y
    have hEq : transportMap dt v x - transportMap dt v y = (x - y) + dt * (v x - v y) := by
      dsimp only [transportMap]; ring
    have hDtV : |dt * (v x - v y)| ≤ (1 / 2 : ℝ) * |x - y| := by
      rw [abs_mul, abs_of_pos hdt]
      calc dt * |v x - v y| ≤ dt * (L₁ * |x - y|) := mul_le_mul_of_nonneg_left hV hdt.le
        _ = (dt * L₁) * |x - y| := by ring
        _ ≤ (1 / 2 : ℝ) * |x - y| := mul_le_mul_of_nonneg_right hSmall (abs_nonneg _)
    rw [hEq]
    constructor
    · have hTri := abs_sub_abs_le_abs_sub (x - y) (-(dt * (v x - v y)))
      rw [sub_neg_eq_add, abs_neg] at hTri; linarith only [hTri, hDtV]
    · have hTri := abs_add_le (x - y) (dt * (v x - v y))
      linarith only [hTri, hDtV]
  have hInj : Function.Injective (transportMap dt v) := fun x y hxy => by
    have h := (hLip x y).1
    rw [hxy, sub_self, abs_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  have hSurj : Function.Surjective (transportMap dt v) := fun y => by
    have hCont : Continuous (transportMap dt v) :=
      continuous_id.add (continuous_const.mul hDiff.continuous)
    let a : ℝ := y - dt * L₀ - 1
    let b : ℝ := y + dt * L₀ + 1
    have hab : a ≤ b := by dsimp only [a, b]; nlinarith [hdt, hL₀]
    have hFa : transportMap dt v a ≤ y := by
      have h1 := (abs_le.mp (hBd0 a)).2
      dsimp only [transportMap, a]; nlinarith [hdt, h1]
    have hFb : y ≤ transportMap dt v b := by
      have h1 := (abs_le.mp (hBd0 b)).1
      dsimp only [transportMap, b]; nlinarith [hdt, h1]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hCont.continuousOn ⟨hFa, hFb⟩
    exact ⟨x, hx⟩
  exact ⟨⟨hInj, hSurj⟩, fun x y => (hLip x y).1, fun x y => (hLip x y).2⟩

theorem transportInv_hasDerivAt {v : ℝ → ℝ} {L₀ L₁ dt : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hdt : 0 < dt) (hSmall : dt * L₁ ≤ 1 / 2)
    (hCD : ContDiff ℝ 1 v) (hBd0 : ∀ x, |v x| ≤ L₀) (hBd1 : ∀ x, |deriv v x| ≤ L₁) :
    (∀ y, transportMap dt v (transportInv dt v y) = y) ∧
    (∀ x, transportInv dt v (transportMap dt v x) = x) ∧
    (∀ y, HasDerivAt (transportInv dt v) ((1 + dt * deriv v (transportInv dt v y))⁻¹) y) := by
  have hDiff : Differentiable ℝ v := hCD.differentiable one_ne_zero
  obtain ⟨hBij, hLow, _⟩ := transportMap_bijective hL₀ hL₁ hdt hSmall hDiff hBd0 hBd1
  have hRight : ∀ y, transportMap dt v (transportInv dt v y) = y :=
    fun y => Function.rightInverse_invFun hBij.2 y
  have hLeft : ∀ x, transportInv dt v (transportMap dt v x) = x :=
    fun x => Function.leftInverse_invFun hBij.1 x
  have hLipS : ∀ y₁ y₂, |transportInv dt v y₁ - transportInv dt v y₂| ≤ 2 * |y₁ - y₂| := fun y₁ y₂ => by
    have h := hLow (transportInv dt v y₁) (transportInv dt v y₂)
    rw [hRight y₁, hRight y₂] at h; linarith only [h]
  have hContS : Continuous (transportInv dt v) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / 2, half_pos hε, fun z hz => ?_⟩
    rw [Real.dist_eq] at hz ⊢
    linarith [hLipS z y]
  refine ⟨hRight, hLeft, fun y₀ => ?_⟩
  let x₀ := transportInv dt v y₀
  have hTDeriv : HasDerivAt (transportMap dt v) (1 + dt * deriv v x₀) x₀ := by
    simpa only [transportMap, Pi.add_def, id_eq] using! (hasDerivAt_id x₀).add ((hDiff x₀).hasDerivAt.const_mul dt)
  have hT'Pos : (1 / 2 : ℝ) ≤ 1 + dt * deriv v x₀ := by
    have h1 := (abs_le.mp (hBd1 x₀)).1; nlinarith [hdt, hSmall, h1]
  have hT'Ne : 1 + dt * deriv v x₀ ≠ 0 := by linarith
  rw [hasDerivAt_iff_tendsto_slope]
  have hSlopeT : Tendsto (slope (transportMap dt v) x₀) (𝓝[≠] x₀) (𝓝 (1 + dt * deriv v x₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hTDeriv
  have hSTend : Tendsto (transportInv dt v) (𝓝[≠] y₀) (𝓝[≠] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hContS.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    intro hEq
    have h1 := congrArg (transportMap dt v) hEq
    rw [hRight y, hRight y₀] at h1
    exact hy h1
  have hComp := (hSlopeT.comp hSTend).inv₀ hT'Ne
  refine hComp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hSNe : transportInv dt v y ≠ x₀ := fun h => by
    have h1 := congrArg (transportMap dt v) h
    rw [hRight y, hRight y₀] at h1; exact hy h1
  simp only [Function.comp_apply, slope_def_field, x₀, hRight y, hRight y₀, inv_div]

set_option maxHeartbeats 1200000 in
/-- Regularity, support, Stieltjes pushforward identity, and `O(dt²)` 1-step Taylor accuracy of
`pushforwardDensity dt ρ₀ v`. -/
theorem pushforwardDensity_props {ρ₀ v : ℝ → ℝ} {R₀ B₀ B₁ B₂ B₃ L₀ L₁ L₂ L₃ L₄ dt : ℝ}
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hL₄ : 0 ≤ L₄)
    (hdt : 0 < dt) (hdt1 : dt ≤ 1) (hSmall : dt * L₁ ≤ 1 / 2)
    (hρCD : ContDiff ℝ 3 ρ₀) (hρNN : ∀ x, 0 ≤ ρ₀ x) (hρSupp : ∀ x, R₀ < |x| → ρ₀ x = 0)
    (hρB0 : ∀ x, |ρ₀ x| ≤ B₀) (hρB1 : ∀ x, |deriv ρ₀ x| ≤ B₁)
    (hρB2 : ∀ x, |deriv (deriv ρ₀) x| ≤ B₂) (hρB3 : ∀ x, |deriv (deriv (deriv ρ₀)) x| ≤ B₃)
    (hvCD : ContDiff ℝ 4 v)
    (hvB0 : ∀ x, |v x| ≤ L₀) (hvB1 : ∀ x, |deriv v x| ≤ L₁)
    (hvB2 : ∀ x, |deriv (deriv v) x| ≤ L₂) (hvB3 : ∀ x, |deriv (deriv (deriv v)) x| ≤ L₃)
    (hvB4 : ∀ x, |deriv (deriv (deriv (deriv v))) x| ≤ L₄) :
    let ρ' := pushforwardDensity dt ρ₀ v
    let R' := R₀ + L₀
    let M2 : ℝ := 8 * L₂
    let M3 : ℝ := 16 * L₃ + 96 * L₂ ^ 2
    let M4 : ℝ := 32 * L₄ + 640 * L₃ * L₂ + 1920 * L₂ ^ 3
    let D₀ : ℝ := 2 * B₀
    let D₁ : ℝ := 4 * B₁ + B₀ * M2
    let D₂ : ℝ := 8 * B₂ + 6 * B₁ * M2 + B₀ * M3
    let D₃ : ℝ := 16 * B₃ + 24 * B₂ * M2 + 3 * B₁ * M2 ^ 2 + 8 * B₁ * M3 + B₀ * M4
    let C_d : ℝ := max (B₁ * L₀ + 2 * B₀ * L₁)
      (max (B₂ * L₀ + 6 * B₁ * L₁ + B₀ * M2) (B₃ * L₀ + 14 * B₂ * L₁ + 6 * B₁ * M2 + B₀ * M3))
    let C_t : ℝ := (B₂ * L₀ ^ 2 + B₁ * L₁ * L₀) + (B₀ * (L₂ * L₀ + 2 * L₁ ^ 2)) +
      (B₁ * L₀ * L₁ + B₂ * L₀ ^ 2 * L₁ + B₁ * L₁ ^ 2 * L₀) * 2
    -- 1. Smoothness, nonnegativity, support
    ContDiff ℝ 3 ρ' ∧
    (∀ y, 0 ≤ ρ' y) ∧
    (∀ y, R' < |y| → ρ' y = 0) ∧
    -- 2. Stieltjes transform pushforward identity on `Im(z) > 0`
    (∀ z : ℂ, 0 < z.im →
      stieltjesOfDensity ρ' z = ∫ x : ℝ, (ρ₀ x : ℂ) / (z - (transportMap dt v x : ℂ))) ∧
    -- 3. Explicit uniform `C³` bounds (independent of `dt`), `O(dt)` `C²` closeness to `ρ₀`,
    --    and `O(dt²)` pointwise accuracy to `ρ₀ - dt * (ρ₀ v)'`
    (∀ y, |ρ' y| ≤ D₀) ∧
    (∀ y, |deriv ρ' y| ≤ D₁) ∧
    (∀ y, |deriv (deriv ρ') y| ≤ D₂) ∧
    (∀ y, |deriv (deriv (deriv ρ')) y| ≤ D₃) ∧
    (∀ y, |ρ' y - ρ₀ y| ≤ C_d * dt) ∧
    (∀ y, |deriv ρ' y - deriv ρ₀ y| ≤ C_d * dt) ∧
    (∀ y, |deriv (deriv ρ') y - deriv (deriv ρ₀) y| ≤ C_d * dt) ∧
    (∀ y, |ρ' y - (ρ₀ y - dt * deriv (fun x => ρ₀ x * v x) y)| ≤ C_t * dt ^ 2) := by
  intro ρ' R' M2 M3 M4 D₀ D₁ D₂ D₃ C_d C_t
  let S := transportInv dt v
  let T := transportMap dt v
  let T' (x : ℝ) : ℝ := 1 + dt * deriv v x
  let T'' (x : ℝ) : ℝ := dt * deriv (deriv v) x
  let T''' (x : ℝ) : ℝ := dt * deriv (deriv (deriv v)) x
  let T'''' (x : ℝ) : ℝ := dt * deriv (deriv (deriv (deriv v))) x
  have hvCD1 : ContDiff ℝ 1 v := hvCD.of_le (by simp)
  have hvCD_d1 : ContDiff ℝ 3 (deriv v) := contDiff_deriv_of_le hvCD (by norm_num)
  have hvCD_d2 : ContDiff ℝ 2 (deriv (deriv v)) := contDiff_deriv_of_le hvCD_d1 (by norm_num)
  have hvCD_d3 : ContDiff ℝ 1 (deriv (deriv (deriv v))) := contDiff_deriv_of_le hvCD_d2 (by norm_num)
  have hT'CD : ContDiff ℝ 3 T' := contDiff_const.add (contDiff_const.mul hvCD_d1)
  have hT'Lo (x : ℝ) : (1 / 2 : ℝ) ≤ T' x := by
    have h1 := (abs_le.mp (hvB1 x)).1; dsimp only [T']; nlinarith [hdt, hSmall, h1]
  have hT'Ne (x : ℝ) : T' x ≠ 0 := by linarith [hT'Lo x]
  have hT'InvLe (x : ℝ) : |(T' x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith [hT'Lo x]))]
    rw [inv_le_comm₀ (by linarith [hT'Lo x]) (by norm_num : (0 : ℝ) < 2)]
    linarith [hT'Lo x]
  obtain ⟨hRight, hLeft, hSDeriv⟩ := transportInv_hasDerivAt hL₀ hL₁ hdt hSmall hvCD1 hvB0 hvB1
  have hS_deriv_eq : deriv S = fun y => (T' (S y))⁻¹ := by
    funext y; exact (hSDeriv y).deriv
  have hS_diff : Differentiable ℝ S := fun y => (hSDeriv y).differentiableAt
  have hS_CD1 : ContDiff ℝ 1 S := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hS_diff, ?_⟩
    rw [hS_deriv_eq]
    exact ((hT'CD.continuous.comp hS_diff.continuous).inv₀ fun y => hT'Ne (S y))
  have hS_CD2 : ContDiff ℝ 2 S := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨hS_diff, by simp, ?_⟩
    rw [hS_deriv_eq]
    exact ((hT'CD.of_le (by simp)).comp hS_CD1).inv fun y => hT'Ne (S y)
  have hS_CD3 : ContDiff ℝ 3 S := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨hS_diff, by simp, ?_⟩
    rw [hS_deriv_eq]
    exact ((hT'CD.of_le (by norm_num)).comp hS_CD2).inv fun y => hT'Ne (S y)
  have hS'CD3 : ContDiff ℝ 3 (fun y => (T' (S y))⁻¹) :=
    (hT'CD.comp hS_CD3).inv fun y => hT'Ne (S y)
  have hρ'Eq : ρ' = fun y => ρ₀ (S y) * (T' (S y))⁻¹ := by
    funext y; simp [ρ', pushforwardDensity, S, T', div_eq_mul_inv]
  have hρ'CD3 : ContDiff ℝ 3 ρ' := by
    rw [hρ'Eq]; exact (hρCD.comp hS_CD3).mul hS'CD3
  have hρ'NN (y : ℝ) : 0 ≤ ρ' y :=
    div_nonneg (hρNN _) (by linarith [hT'Lo (S y)])
  have hSDisp (y : ℝ) : |S y - y| ≤ L₀ * dt := by
    have h1 : y = S y + dt * v (S y) := (hRight y).symm
    have h2 : S y - y = -(dt * v (S y)) := by linarith only [h1]
    rw [h2, abs_neg, abs_mul, abs_of_pos hdt]
    calc dt * |v (S y)| ≤ dt * L₀ := mul_le_mul_of_nonneg_left (hvB0 _) hdt.le
      _ = L₀ * dt := mul_comm _ _
  have hρ'Supp (y : ℝ) (hy : R' < |y|) : ρ' y = 0 := by
    have hSx : R₀ < |S y| := by
      have h1 := abs_sub_abs_le_abs_sub y (S y)
      rw [abs_sub_comm y (S y)] at h1
      have h2 := hSDisp y
      dsimp only [R'] at hy
      nlinarith [hdt1, hL₀, h1, h2, hy]
    simp [ρ', pushforwardDensity, S, hρSupp (S y) hSx]
  -- Stieltjes pushforward identity via change of variables `y = T x` on `[-(R₀ + 1), R₀ + 1]`
  have hStieltjes (z : ℂ) (hz : 0 < z.im) :
      stieltjesOfDensity ρ' z = ∫ x : ℝ, (ρ₀ x : ℂ) / (z - (T x : ℂ)) := by
    let A : ℝ := R₀ + 2 * L₀ + 1
    let TA : ℝ := T A
    let TmA : ℝ := T (-A)
    have hTMono : Monotone T := fun x₁ x₂ hx => by
      have hV := abs_sub_le_of_deriv_le (hvCD1.differentiable one_ne_zero) hvB1 x₂ x₁
      rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hV
      have h1 := (abs_le.mp hV).1
      dsimp only [T, transportMap]; nlinarith [hdt, hSmall, h1, hx]
    have hA_le : -A ≤ A := by dsimp only [A]; linarith
    have hTA_ge : R' < TA := by
      have h1 := (abs_le.mp (hvB0 A)).1
      dsimp only [TA, T, transportMap, A, R']; nlinarith [hdt, hdt1, hL₀, h1]
    have hTmA_le : TmA < -R' := by
      have h1 := (abs_le.mp (hvB0 (-A))).2
      dsimp only [TmA, T, transportMap, A, R']; nlinarith [hdt, hdt1, hL₀, h1]
    have hLHS : stieltjesOfDensity ρ' z = ∫ y in TmA..TA, (ρ' y : ℂ) / (z - (y : ℂ)) := by
      unfold stieltjesOfDensity
      rw [intervalIntegral.integral_of_le (hTMono hA_le), setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      congr 1; funext y
      by_cases hy : y ∈ Icc TmA TA
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have hGt : R' < |y| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hy
          rw [lt_abs]; rcases hy with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        simp [hρ'Supp y hGt]
    have hRHS : (∫ x : ℝ, (ρ₀ x : ℂ) / (z - (T x : ℂ))) = ∫ x in (-A)..A, (ρ₀ x : ℂ) / (z - (T x : ℂ)) := by
      rw [intervalIntegral.integral_of_le hA_le, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      congr 1; funext x
      by_cases hx : x ∈ Icc (-A) A
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hGt : R₀ < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rw [lt_abs]; rcases hx with h | h
          · exact Or.inr (by dsimp only [A] at h; linarith)
          · exact Or.inl (by dsimp only [A] at h; linarith)
        simp [hρSupp x hGt]
    rw [hLHS, hRHS]
    have hTD (x : ℝ) : HasDerivAt T (T' x) x := by
      simpa only [T, transportMap, T', Pi.add_def, id_eq] using! (hasDerivAt_id x).add ((hvCD1.differentiable one_ne_zero x).hasDerivAt.const_mul dt)
    have hContG : Continuous (fun y : ℝ => (ρ' y : ℂ) / (z - (y : ℂ))) :=
      (Complex.continuous_ofReal.comp hρ'CD3.continuous).div (continuous_const.sub Complex.continuous_ofReal)
        fun y h => by have := congrArg Complex.im h; simp at this; linarith
    have hChg := intervalIntegral.integral_deriv_smul_comp' (a := -A) (b := A) (f := T) (f' := T')
      (g := fun y : ℝ => (ρ' y : ℂ) / (z - (y : ℂ)))
      (fun x _ => hTD x) hT'CD.continuous.continuousOn hContG.continuousOn
    rw [← hChg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Complex.real_smul, Function.comp_apply, ρ', pushforwardDensity]
    rw [show transportInv dt v (T x) = x from hLeft x]
    have hTneC : ((1 + dt * deriv v x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hT'Ne x)
    dsimp only [T']
    push_cast at hTneC ⊢
    field_simp [hTneC]
  -- Now prove explicit `C³` bounds for `ρ'`, `O(dt)` `C²` closeness to `ρ₀`, and `O(dt²)` accuracy!
  -- First compute explicit derivative formulas for `S`, `S'`, `S''`, `S'''`
  have hDerivT' (x : ℝ) : HasDerivAt T' (T'' x) x := by
    simpa only [T', T''] using ((hvCD_d1.differentiable (by simp) x).hasDerivAt.const_mul dt).const_add 1
  have hDerivT'' (x : ℝ) : HasDerivAt T'' (T''' x) x := by
    simpa only [T'', T'''] using (hvCD_d2.differentiable (by simp) x).hasDerivAt.const_mul dt
  have hDerivT''' (x : ℝ) : HasDerivAt T''' (T'''' x) x := by
    simpa only [T''', T''''] using (hvCD_d3.differentiable one_ne_zero x).hasDerivAt.const_mul dt
  have hDerivS1 (y : ℝ) : HasDerivAt (fun t => (T' (S t))⁻¹) (-T'' (S y) * (T' (S y))⁻¹ ^ 3) y := by
    have hComp : HasDerivAt (fun t => T' (S t)) (T'' (S y) * (T' (S y))⁻¹) y :=
      (hDerivT' (S y)).comp y (hSDeriv y)
    have hInv := hComp.inv (hT'Ne (S y))
    convert hInv using 1
    field_simp [hT'Ne (S y)]
  have hDerivS2 (y : ℝ) : HasDerivAt (fun t => -T'' (S t) * (T' (S t))⁻¹ ^ 3)
      (-T''' (S y) * (T' (S y))⁻¹ ^ 4 + 3 * (T'' (S y)) ^ 2 * (T' (S y))⁻¹ ^ 5) y := by
    have h1 : HasDerivAt (fun t => -T'' (S t)) (-(T''' (S y) * (T' (S y))⁻¹)) y :=
      ((hDerivT'' (S y)).comp y (hSDeriv y)).neg
    have h2 : HasDerivAt (fun t => (T' (S t))⁻¹ ^ 3)
        (3 * (T' (S y))⁻¹ ^ 2 * (-T'' (S y) * (T' (S y))⁻¹ ^ 3)) y := by
      convert (hDerivS1 y).pow 3 using 1
    convert h1.mul h2 using 1; ring
  have hDerivS3 (y : ℝ) : HasDerivAt (fun t => -T''' (S t) * (T' (S t))⁻¹ ^ 4 + 3 * (T'' (S t)) ^ 2 * (T' (S t))⁻¹ ^ 5)
      ((-T'''' (S y) * (T' (S y))⁻¹ ^ 5 + 4 * T''' (S y) * T'' (S y) * (T' (S y))⁻¹ ^ 6) +
        (6 * T'' (S y) * T''' (S y) * (T' (S y))⁻¹ ^ 6 - 15 * (T'' (S y)) ^ 3 * (T' (S y))⁻¹ ^ 7)) y := by
    have h1 : HasDerivAt (fun t => -T''' (S t)) (-(T'''' (S y) * (T' (S y))⁻¹)) y :=
      ((hDerivT''' (S y)).comp y (hSDeriv y)).neg
    have h2 : HasDerivAt (fun t => (T' (S t))⁻¹ ^ 4)
        (4 * (T' (S y))⁻¹ ^ 3 * (-T'' (S y) * (T' (S y))⁻¹ ^ 3)) y := by
      convert (hDerivS1 y).pow 4 using 1
    have h3 : HasDerivAt (fun t => 3 * (T'' (S t)) ^ 2)
        (3 * (2 * T'' (S y) * (T''' (S y) * (T' (S y))⁻¹))) y := by
      have hBase : HasDerivAt (fun t => T'' (S t)) (T''' (S y) * (T' (S y))⁻¹) y :=
        (hDerivT'' (S y)).comp y (hSDeriv y)
      simpa using! (hBase.pow 2).const_mul (3 : ℝ)
    have h4 : HasDerivAt (fun t => (T' (S t))⁻¹ ^ 5)
        (5 * (T' (S y))⁻¹ ^ 4 * (-T'' (S y) * (T' (S y))⁻¹ ^ 3)) y := by
      convert (hDerivS1 y).pow 5 using 1
    convert (h1.mul h2).add (h3.mul h4) using 1; ring
  -- Shorthands for derivatives of `S` and `ρ₀`
  let s1 (y : ℝ) : ℝ := (T' (S y))⁻¹
  let s2 (y : ℝ) : ℝ := -T'' (S y) * (T' (S y))⁻¹ ^ 3
  let s3 (y : ℝ) : ℝ := -T''' (S y) * (T' (S y))⁻¹ ^ 4 + 3 * (T'' (S y)) ^ 2 * (T' (S y))⁻¹ ^ 5
  let s4 (y : ℝ) : ℝ :=
    (-T'''' (S y) * (T' (S y))⁻¹ ^ 5 + 4 * T''' (S y) * T'' (S y) * (T' (S y))⁻¹ ^ 6) +
    (6 * T'' (S y) * T''' (S y) * (T' (S y))⁻¹ ^ 6 - 15 * (T'' (S y)) ^ 3 * (T' (S y))⁻¹ ^ 7)
  have hs1B (y : ℝ) : |s1 y| ≤ 2 := hT'InvLe (S y)
  have hs1Sub (y : ℝ) : |s1 y - 1| ≤ 2 * L₁ * dt := by
    have hNe : 1 + dt * deriv v (S y) ≠ 0 := hT'Ne (S y)
    have hEq : s1 y - 1 = -(dt * deriv v (S y)) * (T' (S y))⁻¹ := by
      dsimp only [s1, T']; field_simp [hNe]; ring
    rw [hEq, abs_mul, abs_neg, abs_mul, abs_of_pos hdt]
    calc dt * |deriv v (S y)| * |(T' (S y))⁻¹|
        ≤ dt * L₁ * 2 := mul_le_mul (mul_le_mul_of_nonneg_left (hvB1 _) hdt.le) (hT'InvLe _) (abs_nonneg _) (by positivity)
      _ = 2 * L₁ * dt := by ring
  have hs2B (y : ℝ) : |s2 y| ≤ 8 * L₂ * dt := by
    dsimp only [s2, T'']
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hdt, abs_pow]
    calc dt * |deriv (deriv v) (S y)| * |(T' (S y))⁻¹| ^ 3
        ≤ dt * L₂ * 2 ^ 3 := mul_le_mul (mul_le_mul_of_nonneg_left (hvB2 _) hdt.le)
          (pow_le_pow_left₀ (abs_nonneg _) (hT'InvLe _) 3) (by positivity) (by positivity)
      _ = 8 * L₂ * dt := by ring
  have hs3B (y : ℝ) : |s3 y| ≤ (16 * L₃ + 96 * L₂ ^ 2) * dt := by
    dsimp only [s3, T'', T''']
    have hA : |-(dt * deriv (deriv (deriv v)) (S y)) * (T' (S y))⁻¹ ^ 4| ≤ 16 * L₃ * dt := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos hdt, abs_pow]
      calc dt * |deriv (deriv (deriv v)) (S y)| * |(T' (S y))⁻¹| ^ 4
          ≤ dt * L₃ * 2 ^ 4 := mul_le_mul (mul_le_mul_of_nonneg_left (hvB3 _) hdt.le)
            (pow_le_pow_left₀ (abs_nonneg _) (hT'InvLe _) 4) (by positivity) (by positivity)
        _ = 16 * L₃ * dt := by ring
    have hB : |3 * (dt * deriv (deriv v) (S y)) ^ 2 * (T' (S y))⁻¹ ^ 5| ≤ 96 * L₂ ^ 2 * dt := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_mul, abs_of_pos hdt, abs_pow]
      have hDt2 : dt ^ 2 ≤ dt := by nlinarith [hdt, hdt1]
      calc 3 * (dt * |deriv (deriv v) (S y)|) ^ 2 * |(T' (S y))⁻¹| ^ 5
          = 3 * dt ^ 2 * |deriv (deriv v) (S y)| ^ 2 * |(T' (S y))⁻¹| ^ 5 := by ring
        _ ≤ 3 * dt * L₂ ^ 2 * 2 ^ 5 := by
            have h1 : 3 * dt ^ 2 * |deriv (deriv v) (S y)| ^ 2 ≤ 3 * dt * L₂ ^ 2 :=
              mul_le_mul (by nlinarith [hDt2]) (pow_le_pow_left₀ (abs_nonneg _) (hvB2 _) 2) (sq_nonneg _) (by positivity)
            exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hT'InvLe _) 5) (by positivity) (by positivity)
        _ = 96 * L₂ ^ 2 * dt := by ring
    exact (abs_add_le _ _).trans (by linarith only [hA, hB])
  have hs4B (y : ℝ) : |s4 y| ≤ 32 * L₄ + 640 * L₃ * L₂ + 1920 * L₂ ^ 3 := by
    dsimp only [s4, T'', T''', T'''']
    have hInv (m : ℕ) : |(T' (S y))⁻¹| ^ m ≤ 2 ^ m := pow_le_pow_left₀ (abs_nonneg _) (hT'InvLe _) m
    have hDt2 : dt ^ 2 ≤ 1 := by nlinarith [hdt, hdt1]
    have hDt3 : dt ^ 3 ≤ 1 := by nlinarith [hdt, hdt1, hDt2]
    have h1 : |-(dt * deriv (deriv (deriv (deriv v))) (S y)) * (T' (S y))⁻¹ ^ 5| ≤ 32 * L₄ := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos hdt, abs_pow]
      have := mul_le_mul (mul_le_mul hdt1 (hvB4 (S y)) (abs_nonneg _) zero_le_one) (hInv 5) (by positivity) (by positivity)
      linarith only [this]
    have h2 : |4 * (dt * deriv (deriv (deriv v)) (S y)) * (dt * deriv (deriv v) (S y)) * (T' (S y))⁻¹ ^ 6| ≤ 256 * L₃ * L₂ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_mul,
        abs_of_pos hdt, abs_pow]
      have hA : dt * |deriv (deriv (deriv v)) (S y)| ≤ L₃ := by
        calc dt * |deriv (deriv (deriv v)) (S y)| ≤ 1 * L₃ := mul_le_mul hdt1 (hvB3 _) (abs_nonneg _) zero_le_one
          _ = L₃ := one_mul _
      have hB : dt * |deriv (deriv v) (S y)| ≤ L₂ := by
        calc dt * |deriv (deriv v) (S y)| ≤ 1 * L₂ := mul_le_mul hdt1 (hvB2 _) (abs_nonneg _) zero_le_one
          _ = L₂ := one_mul _
      have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 4)) hB (by positivity) (by positivity))
        (hInv 6) (by positivity) (by positivity)
      linarith only [this]
    have h3 : |6 * (dt * deriv (deriv v) (S y)) * (dt * deriv (deriv (deriv v)) (S y)) * (T' (S y))⁻¹ ^ 6| ≤ 384 * L₃ * L₂ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_mul, abs_mul,
        abs_of_pos hdt, abs_pow]
      have hA : dt * |deriv (deriv (deriv v)) (S y)| ≤ L₃ := by
        calc dt * |deriv (deriv (deriv v)) (S y)| ≤ 1 * L₃ := mul_le_mul hdt1 (hvB3 _) (abs_nonneg _) zero_le_one
          _ = L₃ := one_mul _
      have hB : dt * |deriv (deriv v) (S y)| ≤ L₂ := by
        calc dt * |deriv (deriv v) (S y)| ≤ 1 * L₂ := mul_le_mul hdt1 (hvB2 _) (abs_nonneg _) zero_le_one
          _ = L₂ := one_mul _
      have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 6)) hA (by positivity) (by positivity))
        (hInv 6) (by positivity) (by positivity)
      linarith only [this]
    have h4 : |15 * (dt * deriv (deriv v) (S y)) ^ 3 * (T' (S y))⁻¹ ^ 7| ≤ 1920 * L₂ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_pow, abs_mul, abs_of_pos hdt, abs_pow]
      have hB : dt * |deriv (deriv v) (S y)| ≤ L₂ := by
        calc dt * |deriv (deriv v) (S y)| ≤ 1 * L₂ := mul_le_mul hdt1 (hvB2 _) (abs_nonneg _) zero_le_one
          _ = L₂ := one_mul _
      have := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB 3) (by norm_num : (0 : ℝ) ≤ 15))
        (hInv 7) (by positivity) (by positivity)
      linarith only [this]
    have hTri1 := abs_add_le (-(dt * deriv (deriv (deriv (deriv v))) (S y)) * (T' (S y))⁻¹ ^ 5)
      (4 * (dt * deriv (deriv (deriv v)) (S y)) * (dt * deriv (deriv v) (S y)) * (T' (S y))⁻¹ ^ 6)
    have hTri2 := abs_sub (6 * (dt * deriv (deriv v) (S y)) * (dt * deriv (deriv (deriv v)) (S y)) * (T' (S y))⁻¹ ^ 6)
      (15 * (dt * deriv (deriv v) (S y)) ^ 3 * (T' (S y))⁻¹ ^ 7)
    exact (abs_add_le _ _).trans (by linarith only [hTri1, hTri2, h1, h2, h3, h4])
  -- Explicit formulas for `deriv ρ'`, `deriv² ρ'`, `deriv³ ρ'`
  have hρDiff0 : Differentiable ℝ ρ₀ := hρCD.differentiable (by simp)
  have hρDiff1 : Differentiable ℝ (deriv ρ₀) := (contDiff_deriv_of_le (n := 2) hρCD (by norm_num)).differentiable (by norm_num)
  have hρDiff2 : Differentiable ℝ (deriv (deriv ρ₀)) :=
    (contDiff_deriv_of_le (n := 1) (contDiff_deriv_of_le (n := 2) hρCD (by norm_num)) (by norm_num)).differentiable one_ne_zero
  have hρ'D1 (y : ℝ) : HasDerivAt ρ' (deriv ρ₀ (S y) * s1 y ^ 2 + ρ₀ (S y) * s2 y) y := by
    rw [hρ'Eq]
    have hBase : HasDerivAt (fun t => ρ₀ (S t)) (deriv ρ₀ (S y) * s1 y) y :=
      (hρDiff0 (S y)).hasDerivAt.comp y (hSDeriv y)
    simpa only [Pi.mul_def, s1, s2, pow_two, mul_assoc] using! hBase.mul (hDerivS1 y)
  have hρ'D1_eq : deriv ρ' = fun y => deriv ρ₀ (S y) * s1 y ^ 2 + ρ₀ (S y) * s2 y :=
    funext fun y => (hρ'D1 y).deriv
  have hρ'D2 (y : ℝ) : HasDerivAt (deriv ρ')
      (deriv (deriv ρ₀) (S y) * s1 y ^ 3 + 3 * deriv ρ₀ (S y) * s1 y * s2 y + ρ₀ (S y) * s3 y) y := by
    rw [hρ'D1_eq]
    have hA : HasDerivAt (fun t => deriv ρ₀ (S t) * s1 t ^ 2)
        ((deriv (deriv ρ₀) (S y) * s1 y) * s1 y ^ 2 + deriv ρ₀ (S y) * (2 * s1 y * s2 y)) y := by
      have h1 := (hρDiff1 (S y)).hasDerivAt.comp y (hSDeriv y)
      have h2 : HasDerivAt (fun t => s1 t ^ 2) (2 * s1 y * s2 y) y := by
        convert (hDerivS1 y).pow 2 using 1; dsimp only [s1, s2]; ring
      exact h1.mul h2
    have hB : HasDerivAt (fun t => ρ₀ (S t) * s2 t)
        ((deriv ρ₀ (S y) * s1 y) * s2 y + ρ₀ (S y) * s3 y) y :=
      ((hρDiff0 (S y)).hasDerivAt.comp y (hSDeriv y)).mul (hDerivS2 y)
    convert hA.add hB using 1; ring
  have hρ'D2_eq : deriv (deriv ρ') = fun y =>
      deriv (deriv ρ₀) (S y) * s1 y ^ 3 + 3 * deriv ρ₀ (S y) * s1 y * s2 y + ρ₀ (S y) * s3 y :=
    funext fun y => (hρ'D2 y).deriv
  have hρ'D3 (y : ℝ) : HasDerivAt (deriv (deriv ρ'))
      (deriv (deriv (deriv ρ₀)) (S y) * s1 y ^ 4 + 6 * deriv (deriv ρ₀) (S y) * s1 y ^ 2 * s2 y +
        3 * deriv ρ₀ (S y) * s2 y ^ 2 + 4 * deriv ρ₀ (S y) * s1 y * s3 y + ρ₀ (S y) * s4 y) y := by
    rw [hρ'D2_eq]
    have hA : HasDerivAt (fun t => deriv (deriv ρ₀) (S t) * s1 t ^ 3)
        ((deriv (deriv (deriv ρ₀)) (S y) * s1 y) * s1 y ^ 3 + deriv (deriv ρ₀) (S y) * (3 * s1 y ^ 2 * s2 y)) y := by
      have h1 := (hρDiff2 (S y)).hasDerivAt.comp y (hSDeriv y)
      have h2 : HasDerivAt (fun t => s1 t ^ 3) (3 * s1 y ^ 2 * s2 y) y := by
        convert (hDerivS1 y).pow 3 using 1
      exact h1.mul h2
    have hB : HasDerivAt (fun t => 3 * deriv ρ₀ (S t) * s1 t * s2 t)
        (((3 * (deriv (deriv ρ₀) (S y) * s1 y)) * s1 y + 3 * deriv ρ₀ (S y) * s2 y) * s2 y +
          (3 * deriv ρ₀ (S y) * s1 y) * s3 y) y := by
      have h1 := (((hρDiff1 (S y)).hasDerivAt.comp y (hSDeriv y)).const_mul 3).mul (hDerivS1 y)
      exact h1.mul (hDerivS2 y)
    have hC : HasDerivAt (fun t => ρ₀ (S t) * s3 t)
        ((deriv ρ₀ (S y) * s1 y) * s3 y + ρ₀ (S y) * s4 y) y :=
      ((hρDiff0 (S y)).hasDerivAt.comp y (hSDeriv y)).mul (hDerivS3 y)
    convert (hA.add hB).add hC using 1; ring
  have hρ'D3_eq : deriv (deriv (deriv ρ')) = fun y =>
      deriv (deriv (deriv ρ₀)) (S y) * s1 y ^ 4 + 6 * deriv (deriv ρ₀) (S y) * s1 y ^ 2 * s2 y +
        3 * deriv ρ₀ (S y) * s2 y ^ 2 + 4 * deriv ρ₀ (S y) * s1 y * s3 y + ρ₀ (S y) * s4 y :=
    funext fun y => (hρ'D3 y).deriv
  refine ⟨hρ'CD3, hρ'NN, hρ'Supp, hStieltjes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `|ρ' y| ≤ D₀`
    intro y; rw [hρ'Eq, abs_mul]
    calc |ρ₀ (S y)| * |s1 y| ≤ B₀ * 2 := mul_le_mul (hρB0 _) (hs1B y) (abs_nonneg _) hB₀
      _ = D₀ := by dsimp only [D₀]; ring
  · -- `|deriv ρ' y| ≤ D₁`
    intro y; rw [hρ'D1_eq]
    have h1 : |deriv ρ₀ (S y) * s1 y ^ 2| ≤ 4 * B₁ := by
      rw [abs_mul, abs_pow]
      calc |deriv ρ₀ (S y)| * |s1 y| ^ 2 ≤ B₁ * 2 ^ 2 :=
            mul_le_mul (hρB1 _) (pow_le_pow_left₀ (abs_nonneg _) (hs1B y) 2) (by positivity) hB₁
        _ = 4 * B₁ := by ring
    have h2 : |ρ₀ (S y) * s2 y| ≤ B₀ * M2 := by
      rw [abs_mul]
      have hs2 : |s2 y| ≤ M2 := (hs2B y).trans (by dsimp only [M2]; nlinarith [hdt1, hL₂])
      exact mul_le_mul (hρB0 _) hs2 (abs_nonneg _) hB₀
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · -- `|deriv² ρ' y| ≤ D₂`
    intro y; rw [hρ'D2_eq]
    have hs2 : |s2 y| ≤ M2 := (hs2B y).trans (by dsimp only [M2]; nlinarith [hdt1, hL₂])
    have hs3 : |s3 y| ≤ M3 := (hs3B y).trans (by dsimp only [M3]; nlinarith [hdt1, hL₃, sq_nonneg L₂])
    have h1 : |deriv (deriv ρ₀) (S y) * s1 y ^ 3| ≤ 8 * B₂ := by
      rw [abs_mul, abs_pow]
      calc _ ≤ B₂ * 2 ^ 3 := mul_le_mul (hρB2 _) (pow_le_pow_left₀ (abs_nonneg _) (hs1B y) 3) (by positivity) hB₂
        _ = 8 * B₂ := by ring
    have h2 : |3 * deriv ρ₀ (S y) * s1 y * s2 y| ≤ 6 * B₁ * M2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |deriv ρ₀ (S y)| * |s1 y| * |s2 y|
          ≤ 3 * B₁ * 2 * M2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hρB1 _) (by simp)) (hs1B y) (abs_nonneg _) (by positivity))
            hs2 (abs_nonneg _) (by positivity)
        _ = 6 * B₁ * M2 := by ring
    have h3 : |ρ₀ (S y) * s3 y| ≤ B₀ * M3 := by
      rw [abs_mul]; exact mul_le_mul (hρB0 _) hs3 (abs_nonneg _) hB₀
    calc _ ≤ |deriv (deriv ρ₀) (S y) * s1 y ^ 3| + |3 * deriv ρ₀ (S y) * s1 y * s2 y| + |ρ₀ (S y) * s3 y| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 8 * B₂ + 6 * B₁ * M2 + B₀ * M3 := add_le_add (add_le_add h1 h2) h3
  · -- `|deriv³ ρ' y| ≤ D₃`
    intro y; rw [hρ'D3_eq]
    have hs2 : |s2 y| ≤ M2 := (hs2B y).trans (by dsimp only [M2]; nlinarith [hdt1, hL₂])
    have hs3 : |s3 y| ≤ M3 := (hs3B y).trans (by dsimp only [M3]; nlinarith [hdt1, hL₃, sq_nonneg L₂])
    have hs4 : |s4 y| ≤ M4 := hs4B y
    have h1 : |deriv (deriv (deriv ρ₀)) (S y) * s1 y ^ 4| ≤ 16 * B₃ := by
      rw [abs_mul, abs_pow]
      calc _ ≤ B₃ * 2 ^ 4 := mul_le_mul (hρB3 _) (pow_le_pow_left₀ (abs_nonneg _) (hs1B y) 4) (by positivity) hB₃
        _ = 16 * B₃ := by ring
    have h2 : |6 * deriv (deriv ρ₀) (S y) * s1 y ^ 2 * s2 y| ≤ 24 * B₂ * M2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
      have hA := mul_le_mul (mul_le_mul_of_nonneg_left (hρB2 (S y)) (by norm_num : (0 : ℝ) ≤ 6))
        (pow_le_pow_left₀ (abs_nonneg _) (hs1B y) 2) (by positivity) (by positivity)
      have hB := mul_le_mul hA hs2 (abs_nonneg _) (by positivity)
      linarith only [hB]
    have h3 : |3 * deriv ρ₀ (S y) * s2 y ^ 2| ≤ 3 * B₁ * M2 ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
      have := mul_le_mul (mul_le_mul_of_nonneg_left (hρB1 (S y)) (by norm_num : (0 : ℝ) ≤ 3))
        (pow_le_pow_left₀ (abs_nonneg _) hs2 2) (by positivity) (by positivity)
      linarith only [this]
    have h4 : |4 * deriv ρ₀ (S y) * s1 y * s3 y| ≤ 8 * B₁ * M3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hA := mul_le_mul (mul_le_mul_of_nonneg_left (hρB1 (S y)) (by norm_num : (0 : ℝ) ≤ 4)) (hs1B y) (abs_nonneg _) (by positivity)
      have hB := mul_le_mul hA hs3 (abs_nonneg _) (by positivity)
      linarith only [hB]
    have h5 : |ρ₀ (S y) * s4 y| ≤ B₀ * M4 := by
      rw [abs_mul]; exact mul_le_mul (hρB0 _) hs4 (abs_nonneg _) hB₀
    have hT1 := abs_add_le (deriv (deriv (deriv ρ₀)) (S y) * s1 y ^ 4 + 6 * deriv (deriv ρ₀) (S y) * s1 y ^ 2 * s2 y +
      3 * deriv ρ₀ (S y) * s2 y ^ 2 + 4 * deriv ρ₀ (S y) * s1 y * s3 y) (ρ₀ (S y) * s4 y)
    have hT2 := abs_add_le (deriv (deriv (deriv ρ₀)) (S y) * s1 y ^ 4 + 6 * deriv (deriv ρ₀) (S y) * s1 y ^ 2 * s2 y +
      3 * deriv ρ₀ (S y) * s2 y ^ 2) (4 * deriv ρ₀ (S y) * s1 y * s3 y)
    have hT3 := abs_add_le (deriv (deriv (deriv ρ₀)) (S y) * s1 y ^ 4 + 6 * deriv (deriv ρ₀) (S y) * s1 y ^ 2 * s2 y)
      (3 * deriv ρ₀ (S y) * s2 y ^ 2)
    have hT4 := abs_add_le (deriv (deriv (deriv ρ₀)) (S y) * s1 y ^ 4) (6 * deriv (deriv ρ₀) (S y) * s1 y ^ 2 * s2 y)
    dsimp only [D₃]; linarith only [hT1, hT2, hT3, hT4, h1, h2, h3, h4, h5]
  · -- `|ρ' y - ρ₀ y| ≤ C_d * dt`
    intro y; rw [hρ'Eq]
    have hEq : ρ₀ (S y) * s1 y - ρ₀ y = (ρ₀ (S y) - ρ₀ y) + ρ₀ (S y) * (s1 y - 1) := by ring
    rw [hEq]
    have h1 : |ρ₀ (S y) - ρ₀ y| ≤ B₁ * L₀ * dt := by
      calc |ρ₀ (S y) - ρ₀ y| ≤ B₁ * |S y - y| := abs_sub_le_of_deriv_le hρDiff0 hρB1 (S y) y
        _ ≤ B₁ * (L₀ * dt) := mul_le_mul_of_nonneg_left (hSDisp y) hB₁
        _ = B₁ * L₀ * dt := by ring
    have h2 : |ρ₀ (S y) * (s1 y - 1)| ≤ 2 * B₀ * L₁ * dt := by
      rw [abs_mul]
      calc |ρ₀ (S y)| * |s1 y - 1| ≤ B₀ * (2 * L₁ * dt) := mul_le_mul (hρB0 _) (hs1Sub y) (abs_nonneg _) hB₀
        _ = 2 * B₀ * L₁ * dt := by ring
    have hC : B₁ * L₀ + 2 * B₀ * L₁ ≤ C_d := le_max_left _ _
    calc _ ≤ (B₁ * L₀ + 2 * B₀ * L₁) * dt := by linarith only [abs_add_le (ρ₀ (S y) - ρ₀ y) (ρ₀ (S y) * (s1 y - 1)), h1, h2]
      _ ≤ C_d * dt := mul_le_mul_of_nonneg_right hC hdt.le
  · -- `|deriv ρ' y - deriv ρ₀ y| ≤ C_d * dt`
    intro y; rw [hρ'D1_eq]
    have hEq : deriv ρ₀ (S y) * s1 y ^ 2 + ρ₀ (S y) * s2 y - deriv ρ₀ y =
        (deriv ρ₀ (S y) - deriv ρ₀ y) + deriv ρ₀ (S y) * (s1 y + 1) * (s1 y - 1) + ρ₀ (S y) * s2 y := by ring
    rw [hEq]
    have h1 : |deriv ρ₀ (S y) - deriv ρ₀ y| ≤ B₂ * L₀ * dt := by
      calc _ ≤ B₂ * |S y - y| := abs_sub_le_of_deriv_le hρDiff1 hρB2 (S y) y
        _ ≤ B₂ * (L₀ * dt) := mul_le_mul_of_nonneg_left (hSDisp y) hB₂
        _ = B₂ * L₀ * dt := by ring
    have h2 : |deriv ρ₀ (S y) * (s1 y + 1) * (s1 y - 1)| ≤ 6 * B₁ * L₁ * dt := by
      rw [abs_mul, abs_mul]
      have hS1p : |s1 y + 1| ≤ 3 := (abs_add_le _ _).trans (by rw [abs_one]; linarith [hs1B y])
      calc _ ≤ (B₁ * 3) * (2 * L₁ * dt) :=
            mul_le_mul (mul_le_mul (hρB1 _) hS1p (abs_nonneg _) hB₁) (hs1Sub y) (abs_nonneg _) (by positivity)
        _ = 6 * B₁ * L₁ * dt := by ring
    have h3 : |ρ₀ (S y) * s2 y| ≤ B₀ * M2 * dt := by
      rw [abs_mul]
      calc _ ≤ B₀ * (8 * L₂ * dt) := mul_le_mul (hρB0 _) (hs2B y) (abs_nonneg _) hB₀
        _ = B₀ * M2 * dt := by dsimp only [M2]; ring
    have hC : B₂ * L₀ + 6 * B₁ * L₁ + B₀ * M2 ≤ C_d :=
      (le_max_left _ _).trans (le_max_right _ _)
    calc _ ≤ (B₂ * L₀ + 6 * B₁ * L₁ + B₀ * M2) * dt :=
          ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans (by linarith only [h1, h2, h3])
      _ ≤ C_d * dt := mul_le_mul_of_nonneg_right hC hdt.le
  · -- `|deriv² ρ' y - deriv² ρ₀ y| ≤ C_d * dt`
    intro y; rw [hρ'D2_eq]
    have hEq : deriv (deriv ρ₀) (S y) * s1 y ^ 3 + 3 * deriv ρ₀ (S y) * s1 y * s2 y + ρ₀ (S y) * s3 y -
        deriv (deriv ρ₀) y =
        (deriv (deriv ρ₀) (S y) - deriv (deriv ρ₀) y) +
        deriv (deriv ρ₀) (S y) * (s1 y ^ 2 + s1 y + 1) * (s1 y - 1) +
        3 * deriv ρ₀ (S y) * s1 y * s2 y + ρ₀ (S y) * s3 y := by ring
    rw [hEq]
    have h1 : |deriv (deriv ρ₀) (S y) - deriv (deriv ρ₀) y| ≤ B₃ * L₀ * dt := by
      calc _ ≤ B₃ * |S y - y| := abs_sub_le_of_deriv_le hρDiff2 hρB3 (S y) y
        _ ≤ B₃ * (L₀ * dt) := mul_le_mul_of_nonneg_left (hSDisp y) hB₃
        _ = B₃ * L₀ * dt := by ring
    have h2 : |deriv (deriv ρ₀) (S y) * (s1 y ^ 2 + s1 y + 1) * (s1 y - 1)| ≤ 14 * B₂ * L₁ * dt := by
      rw [abs_mul, abs_mul]
      have hP : |s1 y ^ 2 + s1 y + 1| ≤ 7 := by
        have hsq : |s1 y ^ 2| ≤ 4 := by
          rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hs1B y) 2).trans_eq (by norm_num)
        exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans (by rw [abs_one]; linarith only [hsq, hs1B y])
      calc _ ≤ (B₂ * 7) * (2 * L₁ * dt) :=
            mul_le_mul (mul_le_mul (hρB2 _) hP (abs_nonneg _) hB₂) (hs1Sub y) (abs_nonneg _) (by positivity)
        _ = 14 * B₂ * L₁ * dt := by ring
    have h3 : |3 * deriv ρ₀ (S y) * s1 y * s2 y| ≤ 6 * B₁ * M2 * dt := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hA := mul_le_mul (mul_le_mul_of_nonneg_left (hρB1 (S y)) (by norm_num : (0 : ℝ) ≤ 3)) (hs1B y) (abs_nonneg _) (by positivity)
      have hB := mul_le_mul hA (hs2B y) (abs_nonneg _) (by positivity)
      dsimp only [M2]; linarith only [hB]
    have h4 : |ρ₀ (S y) * s3 y| ≤ B₀ * M3 * dt := by
      rw [abs_mul]
      calc _ ≤ B₀ * (M3 * dt) := mul_le_mul (hρB0 _) (hs3B y) (abs_nonneg _) hB₀
        _ = B₀ * M3 * dt := by ring
    have hC : B₃ * L₀ + 14 * B₂ * L₁ + 6 * B₁ * M2 + B₀ * M3 ≤ C_d :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hTri1 := abs_add_le (deriv (deriv ρ₀) (S y) - deriv (deriv ρ₀) y +
      deriv (deriv ρ₀) (S y) * (s1 y ^ 2 + s1 y + 1) * (s1 y - 1) +
      3 * deriv ρ₀ (S y) * s1 y * s2 y) (ρ₀ (S y) * s3 y)
    have hTri2 := abs_add_le (deriv (deriv ρ₀) (S y) - deriv (deriv ρ₀) y +
      deriv (deriv ρ₀) (S y) * (s1 y ^ 2 + s1 y + 1) * (s1 y - 1)) (3 * deriv ρ₀ (S y) * s1 y * s2 y)
    have hTri3 := abs_add_le (deriv (deriv ρ₀) (S y) - deriv (deriv ρ₀) y)
      (deriv (deriv ρ₀) (S y) * (s1 y ^ 2 + s1 y + 1) * (s1 y - 1))
    calc _ ≤ (B₃ * L₀ + 14 * B₂ * L₁ + 6 * B₁ * M2 + B₀ * M3) * dt := by
          linarith only [hTri1, hTri2, hTri3, h1, h2, h3, h4]
      _ ≤ C_d * dt := mul_le_mul_of_nonneg_right hC hdt.le
  · -- `|ρ' y - (ρ₀ y - dt * deriv (ρ₀ * v) y)| ≤ C_t * dt²`
    intro y
    have hProdD : deriv (fun x => ρ₀ x * v x) y = deriv ρ₀ y * v y + ρ₀ y * deriv v y :=
      ((hρDiff0 y).hasDerivAt.mul ((hvCD1.differentiable one_ne_zero y).hasDerivAt)).deriv
    rw [hρ'Eq, hProdD]
    -- `S y - y = -dt * v(S y)`
    have hSdiff : S y - y = -(dt * v (S y)) := by
      have h1 := hRight y; dsimp only [T, transportMap] at h1; linarith only [h1]
    have hVdiff : |v (S y) - v y| ≤ L₁ * L₀ * dt := by
      calc |v (S y) - v y| ≤ L₁ * |S y - y| := abs_sub_le_of_deriv_le (hvCD1.differentiable one_ne_zero) hvB1 (S y) y
        _ ≤ L₁ * (L₀ * dt) := mul_le_mul_of_nonneg_left (hSDisp y) hL₁
        _ = L₁ * L₀ * dt := by ring
    -- First-order Taylor of `ρ₀ (S y)` around `y`
    have hρTay : |ρ₀ (S y) - (ρ₀ y - dt * deriv ρ₀ y * v y)| ≤ (B₂ * L₀ ^ 2 + B₁ * L₁ * L₀) * dt ^ 2 := by
      -- FTC: `ρ₀ (S y) - ρ₀ y = ∫ θ in 0..1, deriv ρ₀ (y + θ (S y - y)) * (S y - y)`
      have hFTC : ρ₀ (S y) - ρ₀ y - deriv ρ₀ y * (S y - y) =
          ∫ θ in (0 : ℝ)..1, (deriv ρ₀ (y + θ * (S y - y)) - deriv ρ₀ y) * (S y - y) := by
        let g (θ : ℝ) : ℝ := ρ₀ (y + θ * (S y - y)) - θ * (deriv ρ₀ y * (S y - y))
        have hgD (θ : ℝ) : HasDerivAt g ((deriv ρ₀ (y + θ * (S y - y)) - deriv ρ₀ y) * (S y - y)) θ := by
          have h1 : HasDerivAt (fun t => ρ₀ (y + t * (S y - y))) (deriv ρ₀ (y + θ * (S y - y)) * (S y - y)) θ := by
            have hLin : HasDerivAt (fun t => y + t * (S y - y)) (S y - y) θ := by
              simpa using ((hasDerivAt_id θ).mul_const (S y - y)).const_add y
            exact (hρDiff0 (y + θ * (S y - y))).hasDerivAt.comp θ hLin
          have h2 : HasDerivAt (fun t => t * (deriv ρ₀ y * (S y - y))) (deriv ρ₀ y * (S y - y)) θ := by
            simpa using (hasDerivAt_id θ).mul_const (deriv ρ₀ y * (S y - y))
          convert h1.sub h2 using 1; ring
        have hContG' : Continuous (fun θ : ℝ => (deriv ρ₀ (y + θ * (S y - y)) - deriv ρ₀ y) * (S y - y)) :=
          ((hρDiff1.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
            continuous_const).mul continuous_const
        have hEval := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
          (fun θ _ => hgD θ) (hContG'.intervalIntegrable 0 1)
        have hg1 : g 1 = ρ₀ (S y) - deriv ρ₀ y * (S y - y) := by simp [g]
        have hg0 : g 0 = ρ₀ y := by simp [g]
        rw [hg1, hg0] at hEval; linarith only [hEval]
      have hRem1 : |ρ₀ (S y) - ρ₀ y - deriv ρ₀ y * (S y - y)| ≤ B₂ * L₀ ^ 2 * dt ^ 2 := by
        rw [hFTC]
        calc |∫ θ in (0 : ℝ)..1, (deriv ρ₀ (y + θ * (S y - y)) - deriv ρ₀ y) * (S y - y)|
            ≤ ∫ θ in (0 : ℝ)..1, |(deriv ρ₀ (y + θ * (S y - y)) - deriv ρ₀ y) * (S y - y)| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, (B₂ * L₀ ^ 2 * dt ^ 2) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((((hρDiff1.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
                  continuous_const).mul continuous_const).abs.intervalIntegrable 0 1)
                intervalIntegrable_const fun θ hθ => ?_
              rw [abs_mul]
              have hMV := abs_sub_le_of_deriv_le hρDiff1 hρB2 (y + θ * (S y - y)) y
              rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hθ.1] at hMV
              have hθ1 : θ * |S y - y| ≤ L₀ * dt := by
                calc θ * |S y - y| ≤ 1 * (L₀ * dt) := mul_le_mul hθ.2 (hSDisp y) (abs_nonneg _) zero_le_one
                  _ = L₀ * dt := one_mul _
              calc |deriv ρ₀ (y + θ * (S y - y)) - deriv ρ₀ y| * |S y - y|
                  ≤ (B₂ * (L₀ * dt)) * (L₀ * dt) :=
                    mul_le_mul (hMV.trans (mul_le_mul_of_nonneg_left hθ1 hB₂)) (hSDisp y) (abs_nonneg _) (by positivity)
                _ = B₂ * L₀ ^ 2 * dt ^ 2 := by ring
          _ = B₂ * L₀ ^ 2 * dt ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hRem2 : |deriv ρ₀ y * (S y - y) + dt * deriv ρ₀ y * v y| ≤ B₁ * L₁ * L₀ * dt ^ 2 := by
        rw [hSdiff, show deriv ρ₀ y * -(dt * v (S y)) + dt * deriv ρ₀ y * v y =
          -(dt * deriv ρ₀ y * (v (S y) - v y)) by ring, abs_neg, abs_mul, abs_mul, abs_of_pos hdt]
        calc dt * |deriv ρ₀ y| * |v (S y) - v y|
            ≤ dt * B₁ * (L₁ * L₀ * dt) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hρB1 y) hdt.le) hVdiff (abs_nonneg _) (by positivity)
          _ = B₁ * L₁ * L₀ * dt ^ 2 := by ring
      have hSplit : ρ₀ (S y) - (ρ₀ y - dt * deriv ρ₀ y * v y) =
          (ρ₀ (S y) - ρ₀ y - deriv ρ₀ y * (S y - y)) + (deriv ρ₀ y * (S y - y) + dt * deriv ρ₀ y * v y) := by ring
      rw [hSplit]
      exact (abs_add_le _ _).trans (by linarith only [hRem1, hRem2])
    -- First-order Taylor of `s1 y = (1 + dt * v'(S y))⁻¹` around `1 - dt * v'(y)`
    have hs1Tay : |s1 y - (1 - dt * deriv v y)| ≤ (L₂ * L₀ + 2 * L₁ ^ 2) * dt ^ 2 := by
      have hNe : 1 + dt * deriv v (S y) ≠ 0 := hT'Ne (S y)
      have hEq : s1 y - (1 - dt * deriv v y) =
          -dt * (deriv v (S y) - deriv v y) + (dt * deriv v (S y)) ^ 2 * s1 y := by
        dsimp only [s1, T']; field_simp [hNe]; ring
      rw [hEq]
      have h1 : |-dt * (deriv v (S y) - deriv v y)| ≤ L₂ * L₀ * dt ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos hdt]
        calc dt * |deriv v (S y) - deriv v y|
            ≤ dt * (L₂ * |S y - y|) := mul_le_mul_of_nonneg_left
              (abs_sub_le_of_deriv_le (hvCD_d1.differentiable (by simp)) hvB2 (S y) y) hdt.le
          _ ≤ dt * (L₂ * (L₀ * dt)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSDisp y) hL₂) hdt.le
          _ = L₂ * L₀ * dt ^ 2 := by ring
      have h2 : |(dt * deriv v (S y)) ^ 2 * s1 y| ≤ 2 * L₁ ^ 2 * dt ^ 2 := by
        rw [abs_mul, abs_pow, abs_mul, abs_of_pos hdt]
        calc (dt * |deriv v (S y)|) ^ 2 * |s1 y|
            ≤ (dt * L₁) ^ 2 * 2 := mul_le_mul (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hvB1 _) hdt.le) 2) (hs1B y) (abs_nonneg _) (by positivity)
          _ = 2 * L₁ ^ 2 * dt ^ 2 := by ring
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    -- Combine `ρ₀ (S y) * s1 y` with `(ρ₀ y - dt * ρ₀' y * v y) * (1 - dt * v' y)`
    have hComb : ρ₀ (S y) * s1 y - (ρ₀ y - dt * (deriv ρ₀ y * v y + ρ₀ y * deriv v y)) =
        (ρ₀ (S y) - (ρ₀ y - dt * deriv ρ₀ y * v y)) +
        ρ₀ y * (s1 y - (1 - dt * deriv v y)) +
        (ρ₀ (S y) - ρ₀ y) * (s1 y - 1) := by ring
    rw [hComb]
    have hTerm2 : |ρ₀ y * (s1 y - (1 - dt * deriv v y))| ≤ B₀ * (L₂ * L₀ + 2 * L₁ ^ 2) * dt ^ 2 := by
      rw [abs_mul]
      calc _ ≤ B₀ * ((L₂ * L₀ + 2 * L₁ ^ 2) * dt ^ 2) := mul_le_mul (hρB0 y) hs1Tay (abs_nonneg _) hB₀
        _ = B₀ * (L₂ * L₀ + 2 * L₁ ^ 2) * dt ^ 2 := by ring
    have hTerm3 : |(ρ₀ (S y) - ρ₀ y) * (s1 y - 1)| ≤ 2 * B₁ * L₀ * L₁ * dt ^ 2 := by
      rw [abs_mul]
      have hR1 : |ρ₀ (S y) - ρ₀ y| ≤ B₁ * L₀ * dt :=
        (abs_sub_le_of_deriv_le hρDiff0 hρB1 (S y) y).trans
          ((mul_le_mul_of_nonneg_left (hSDisp y) hB₁).trans_eq (by ring))
      calc _ ≤ (B₁ * L₀ * dt) * (2 * L₁ * dt) := mul_le_mul hR1 (hs1Sub y) (abs_nonneg _) (by positivity)
        _ = 2 * B₁ * L₀ * L₁ * dt ^ 2 := by ring
    have hExtra : 0 ≤ (B₂ * L₀ ^ 2 * L₁ + B₁ * L₁ ^ 2 * L₀) * 2 * dt ^ 2 := by positivity
    dsimp only [C_t]
    exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
      (by linarith only [hρTay, hTerm2, hTerm3, hExtra])

/-! ### Part 5: Smooth Hydrodynamic Flow Uniform Bounds and One-Step Pastur Theorem -/

/-- The effective Dyson drift `v(t, x) = u(t, x) - H(ρ(t))(x)` of a `SmoothHydroFlow`. -/
def dysonFlowDrift {M R₀ : ℝ} (flow : SmoothHydroFlow M R₀) (t x : ℝ) : ℝ :=
  flow.u t x - hilbertTransform (flow.ρ t) x

/-- The Dyson/Matytsin hydrodynamic action `(1 / 2) ∫₀¹ ∫ v(t, x)² ρ(t, x) dx dt`. -/
def dysonFlowAction {M R₀ : ℝ} (flow : SmoothHydroFlow M R₀) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ∫ x : ℝ, (dysonFlowDrift flow t x) ^ 2 * flow.ρ t x

/-- Helper: spatial partial derivative of a jointly `C^∞` function is jointly `C^∞`. -/
private theorem contDiff_spatial_deriv {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t => deriv (F t)) := by
  have hEq : Function.uncurry (fun t => deriv (F t)) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p (0, 1) := by
    funext ⟨t, x⟩
    change deriv (F t) x = _
    have hIn : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have hOut := ((hF.differentiable (by simp)) (t, x)).hasFDerivAt
    exact (hOut.comp_hasDerivAt x hIn).deriv
  rw [hEq]
  exact ((hF.fderiv_right (by simp)).clm_apply contDiff_const)

/-- Helper: time partial derivative of a jointly `C^∞` function is jointly `C^∞`. -/
private theorem contDiff_time_deriv {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x => deriv (fun s => F s x) t) := by
  have hEq : Function.uncurry (fun t x => deriv (fun s => F s x) t) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p (1, 0) := by
    funext ⟨t, x⟩
    change deriv (fun s => F s x) t = _
    have hIn : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hOut := ((hF.differentiable (by simp)) (t, x)).hasFDerivAt
    exact (hOut.comp_hasDerivAt t hIn).deriv
  rw [hEq]
  exact ((hF.fderiv_right (by simp)).clm_apply contDiff_const)

/-- Helper: iterated spatial derivatives of a jointly `C^∞` function compactly supported in `[-R₀, R₀]`
are jointly `C^∞`, supported in `[-R₀, R₀]`, and uniformly bounded on `[0, 1] × ℝ`. -/
private theorem exists_uniform_spatial_bound {F : ℝ → ℝ → ℝ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (hSupp : ∀ t x, R₀ < |x| → F t x = 0) :
    ∀ m : ℕ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t => (deriv^[m] (F t))) ∧
      (∀ t x, R₀ < |x| → (deriv^[m] (F t)) x = 0) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, |(deriv^[m] (F t)) x| ≤ B := by
  intro m
  induction m with
  | zero =>
    refine ⟨hF, hSupp, ?_⟩
    have hComp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₀) R₀) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hComp.exists_bound_of_continuousOn hF.continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t ht x => ?_⟩
    by_cases hx : x ∈ Icc (-R₀) R₀
    · have h1 := hB (t, x) ⟨ht, hx⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hGt : R₀ < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rw [lt_abs]; rcases hx with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl h
      simp [hSupp t x hGt]
  | succ m ih =>
    rcases ih with ⟨hCDm, hSuppm, _⟩
    have hEq (t : ℝ) : deriv^[m + 1] (F t) = deriv (deriv^[m] (F t)) :=
      Function.iterate_succ_apply' deriv m (F t)
    simp only [hEq]
    have hCD' : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t => deriv (deriv^[m] (F t))) :=
      contDiff_spatial_deriv hCDm
    have hSupp' : ∀ t x, R₀ < |x| → deriv (deriv^[m] (F t)) x = 0 :=
      fun t x hx => deriv_eq_zero_of_supp (hSuppm t) hx
    have hComp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₀) R₀) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hComp.exists_bound_of_continuousOn hCD'.continuous.continuousOn
    refine ⟨hCD', hSupp', max B 0, le_max_right _ _, fun t ht x => ?_⟩
    by_cases hx : x ∈ Icc (-R₀) R₀
    · have h1 := hB (t, x) ⟨ht, hx⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hGt : R₀ < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rw [lt_abs]; rcases hx with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl h
      simp [hSupp' t x hGt]

/-- Helper: `ContDiff ℝ (⊤ : ℕ∞)` slice `x ↦ F t x`. -/
private theorem contDiff_slice_of_uncurry {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (F t) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

/-- Helper: `hilbertTransform` is linear in `f` for `C¹` compactly supported functions. -/
theorem hilbertTransform_sub {f g : ℝ → ℝ} {R B₀ B₁ : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hfDiff : Differentiable ℝ f) (hfCD : Continuous (deriv f))
    (hfSupp : ∀ x, R < |x| → f x = 0) (hfB0 : ∀ x, |f x| ≤ B₀) (hfB1 : ∀ x, |deriv f x| ≤ B₁)
    (hgDiff : Differentiable ℝ g) (hgCD : Continuous (deriv g))
    (hgSupp : ∀ x, R < |x| → g x = 0) (hgB0 : ∀ x, |g x| ≤ B₀) (hgB1 : ∀ x, |deriv g x| ≤ B₁)
    (x : ℝ) :
    hilbertTransform (fun t => f t - g t) x = hilbertTransform f x - hilbertTransform g x := by
  unfold hilbertTransform
  have hIf := integrableOn_hilbert_integrand hR hB₀ hB₁ hfDiff hfCD hfSupp hfB0 hfB1 x
  have hIg := integrableOn_hilbert_integrand hR hB₀ hB₁ hgDiff hgCD hgSupp hgB0 hgB1 x
  rw [← integral_sub hIf hIg]
  apply setIntegral_congr_fun measurableSet_Ioi; intro y _; ring

/-- Helper: `hilbertTransform f` is `C⁴` with explicit uniform derivative bounds whenever `f` is `C^∞_c`. -/
private theorem hilbertTransform_contDiff4 {f : ℝ → ℝ} {R B₀ B₁ B₂ B₃ B₄ B₅ : ℝ}
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hB₄ : 0 ≤ B₄) (hB₅ : 0 ≤ B₅)
    (hCD : ContDiff ℝ (⊤ : ℕ∞) f) (hSupp : ∀ x, R < |x| → f x = 0)
    (h0 : ∀ x, |f x| ≤ B₀)
    (h1 : ∀ x, |deriv f x| ≤ B₁)
    (h2 : ∀ x, |deriv (deriv f) x| ≤ B₂)
    (h3 : ∀ x, |deriv (deriv (deriv f)) x| ≤ B₃)
    (h4 : ∀ x, |deriv (deriv (deriv (deriv f))) x| ≤ B₄)
    (h5 : ∀ x, |deriv (deriv (deriv (deriv (deriv f)))) x| ≤ B₅) :
    ContDiff ℝ 4 (hilbertTransform f) ∧
    (∀ x, |hilbertTransform f x| ≤ 2 * B₁ + 4 * R * B₀) ∧
    (∀ x, |deriv (hilbertTransform f) x| ≤ 2 * B₂ + 4 * R * B₁) ∧
    (∀ x, |deriv (deriv (hilbertTransform f)) x| ≤ 2 * B₃ + 4 * R * B₂) ∧
    (∀ x, |deriv (deriv (deriv (hilbertTransform f))) x| ≤ 2 * B₄ + 4 * R * B₃) ∧
    (∀ x, |deriv (deriv (deriv (deriv (hilbertTransform f)))) x| ≤ 2 * B₅ + 4 * R * B₄) := by
  have hCD1 : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := contDiff_deriv_of_le hCD (by simp)
  have hCD2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := contDiff_deriv_of_le hCD1 (by simp)
  have hCD3 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv f))) := contDiff_deriv_of_le hCD2 (by simp)
  have hCD4 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv (deriv f)))) := contDiff_deriv_of_le hCD3 (by simp)
  have hCD5 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv (deriv (deriv f))))) := contDiff_deriv_of_le hCD4 (by simp)
  have hS1 : ∀ x, R < |x| → deriv f x = 0 := fun x hx => deriv_eq_zero_of_supp hSupp hx
  have hS2 : ∀ x, R < |x| → deriv (deriv f) x = 0 := fun x hx => deriv_eq_zero_of_supp hS1 hx
  have hS3 : ∀ x, R < |x| → deriv (deriv (deriv f)) x = 0 := fun x hx => deriv_eq_zero_of_supp hS2 hx
  have hS4 : ∀ x, R < |x| → deriv (deriv (deriv (deriv f))) x = 0 := fun x hx => deriv_eq_zero_of_supp hS3 hx
  have hD1 : ∀ x, HasDerivAt (hilbertTransform f) (hilbertTransform (deriv f) x) x :=
    hasDerivAt_hilbertTransform hR hB₀ hB₁ hB₂ (hCD.of_le (WithTop.coe_le_coe.mpr le_top)) hSupp h0 h1 h2
  have hD2 : ∀ x, HasDerivAt (hilbertTransform (deriv f)) (hilbertTransform (deriv (deriv f)) x) x :=
    hasDerivAt_hilbertTransform hR hB₁ hB₂ hB₃ (hCD1.of_le (WithTop.coe_le_coe.mpr le_top)) hS1 h1 h2 h3
  have hD3 : ∀ x, HasDerivAt (hilbertTransform (deriv (deriv f))) (hilbertTransform (deriv (deriv (deriv f))) x) x :=
    hasDerivAt_hilbertTransform hR hB₂ hB₃ hB₄ (hCD2.of_le (WithTop.coe_le_coe.mpr le_top)) hS2 h2 h3 h4
  have hD4 : ∀ x, HasDerivAt (hilbertTransform (deriv (deriv (deriv f)))) (hilbertTransform (deriv (deriv (deriv (deriv f)))) x) x :=
    hasDerivAt_hilbertTransform hR hB₃ hB₄ hB₅ (hCD3.of_le (WithTop.coe_le_coe.mpr le_top)) hS3 h3 h4 h5
  have hEq1 : deriv (hilbertTransform f) = hilbertTransform (deriv f) := funext fun x => (hD1 x).deriv
  have hEq2 : deriv (deriv (hilbertTransform f)) = hilbertTransform (deriv (deriv f)) := by
    rw [hEq1]; exact funext fun x => (hD2 x).deriv
  have hEq3 : deriv (deriv (deriv (hilbertTransform f))) = hilbertTransform (deriv (deriv (deriv f))) := by
    rw [hEq2]; exact funext fun x => (hD3 x).deriv
  have hEq4 : deriv (deriv (deriv (deriv (hilbertTransform f)))) = hilbertTransform (deriv (deriv (deriv (deriv f)))) := by
    rw [hEq3]; exact funext fun x => (hD4 x).deriv
  -- Prove `ContDiff ℝ 4` by 4 steps of `contDiff_succ_iff_deriv`
  have hCont4 : Continuous (hilbertTransform (deriv (deriv (deriv (deriv f))))) := by
    have hCD6 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv (deriv (deriv (deriv f)))))) :=
      contDiff_deriv_of_le hCD5 (by simp)
    have hS5 : ∀ x, R < |x| → deriv (deriv (deriv (deriv (deriv f)))) x = 0 :=
      fun x hx => deriv_eq_zero_of_supp hS4 hx
    obtain ⟨B₆, hB₆⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hCD6.continuous.continuousOn
    have h6 : ∀ x, |deriv (deriv (deriv (deriv (deriv (deriv f))))) x| ≤ max B₆ 0 := fun x => by
      by_cases hx : x ∈ Icc (-R) R
      · exact (by simpa [Real.norm_eq_abs] using hB₆ x hx : |_| ≤ B₆).trans (le_max_left _ _)
      · have hGt : R < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rw [lt_abs]; rcases hx with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl h
        rw [deriv_eq_zero_of_supp hS5 hGt, abs_zero]; exact le_max_right _ _
    have hD5 : ∀ x, HasDerivAt (hilbertTransform (deriv (deriv (deriv (deriv f)))))
        (hilbertTransform (deriv (deriv (deriv (deriv (deriv f))))) x) x :=
      hasDerivAt_hilbertTransform hR hB₄ hB₅ (le_max_right B₆ 0) (hCD4.of_le (WithTop.coe_le_coe.mpr le_top)) hS4 h4 h5 h6
    exact continuous_iff_continuousAt.mpr fun x => (hD5 x).continuousAt
  have hH_CD1 : ContDiff ℝ 1 (hilbertTransform (deriv (deriv (deriv f)))) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hD4 x).differentiableAt, by rw [funext fun x => (hD4 x).deriv]; exact hCont4⟩
  have hH_CD2 : ContDiff ℝ 2 (hilbertTransform (deriv (deriv f))) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hD3 x).differentiableAt, by simp, by rw [funext fun x => (hD3 x).deriv]; exact hH_CD1⟩
  have hH_CD3 : ContDiff ℝ 3 (hilbertTransform (deriv f)) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hD2 x).differentiableAt, by simp, by rw [funext fun x => (hD2 x).deriv]; exact hH_CD2⟩
  have hH_CD4 : ContDiff ℝ 4 (hilbertTransform f) := by
    rw [show (4 : WithTop ℕ∞) = (3 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hD1 x).differentiableAt, by simp, by rw [hEq1]; exact hH_CD3⟩
  refine ⟨hH_CD4, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_hilbertTransform_le hR hB₀ hB₁ (hCD.differentiable (by simp)) hCD1.continuous hSupp h0 h1
  · rw [hEq1]; exact abs_hilbertTransform_le hR hB₁ hB₂ (hCD1.differentiable (by simp)) hCD2.continuous hS1 h1 h2
  · rw [hEq2]; exact abs_hilbertTransform_le hR hB₂ hB₃ (hCD2.differentiable (by simp)) hCD3.continuous hS2 h2 h3
  · rw [hEq3]; exact abs_hilbertTransform_le hR hB₃ hB₄ (hCD3.differentiable (by simp)) hCD4.continuous hS3 h3 h4
  · rw [hEq4]; exact abs_hilbertTransform_le hR hB₄ hB₅ (hCD4.differentiable (by simp)) hCD5.continuous hS4 h4 h5

set_option maxHeartbeats 1200000 in
/-- **Master Continuum One-Step Pastur Theorem (`smoothHydroFlow_pastur_oneStep`)**:
for any `flow : SmoothHydroFlow M R₀`, there exist uniform constants `L₀, L₁, dt₀, C_flow` such that:
1. The drift `v t x = dysonFlowDrift flow t x` is uniformly bounded (`|v t x| ≤ L₀`),
   uniformly Lipschitz in `x` (`|deriv (v t) x| ≤ L₁`), and uniformly Lipschitz in `t`
   (`|v t₁ x - v t₂ x| ≤ C_flow * |t₁ - t₂|`) for `t, t₁, t₂ ∈ [0, 1]`.
2. For EVERY `dt ∈ (0, dt₀]`, EVERY `t ∈ [0, 1 - dt]`, and EVERY `z : ℂ` with `0 < z.im`,
   there exists `wStar : ℂ` (`wStar.im ≤ 0`) solving the pushed-forward Pastur equation
   `wStar = ∫ x, (flow.ρ t x : ℂ) / ((z - dt * wStar) - (transportMap dt (v t) x : ℂ))`
   with `2`-Lipschitz stability and `O(dt² + z.im)` accuracy to `flow.ρ (t + dt) z.re`! -/
theorem smoothHydroFlow_pastur_oneStep {M R₀ : ℝ} (flow : SmoothHydroFlow M R₀) :
    ∃ L₀ L₁ dt₀ C_flow : ℝ,
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 < dt₀ ∧ dt₀ ≤ 1 ∧ dt₀ * L₁ ≤ 1 / 2 ∧ 0 ≤ C_flow ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
        |dysonFlowDrift flow t x| ≤ L₀ ∧ |deriv (dysonFlowDrift flow t) x| ≤ L₁) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℝ (dysonFlowDrift flow t)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
        |dysonFlowDrift flow t₁ x - dysonFlowDrift flow t₂ x| ≤ C_flow * |t₁ - t₂| ∧
        |flow.ρ t₁ x - flow.ρ t₂ x| ≤ C_flow * |t₁ - t₂|) ∧
      (∀ dt : ℝ, 0 < dt → dt ≤ dt₀ →
        ∀ t ∈ Icc (0 : ℝ) (1 - dt), ∀ z : ℂ, 0 < z.im →
          ∃ wStar : ℂ, wStar.im ≤ 0 ∧
            wStar = ∫ x : ℝ, (flow.ρ t x : ℂ) / ((z - (dt : ℂ) * wStar) - (transportMap dt (dysonFlowDrift flow t) x : ℂ)) ∧
            (∀ w : ℂ, w.im ≤ 0 →
              ‖w - wStar‖ ≤ 2 * ‖w - ∫ x : ℝ, (flow.ρ t x : ℂ) / ((z - (dt : ℂ) * w) - (transportMap dt (dysonFlowDrift flow t) x : ℂ))‖) ∧
            |-(1 / Real.pi) * wStar.im - flow.ρ (t + dt) z.re| ≤ C_flow * (dt ^ 2 + z.im)) := by
  have hR₀0 : 0 ≤ R₀ := le_trans zero_le_one flow.hR₀
  -- Extract uniform spatial bounds on `flow.ρ` (orders 0..5) and `flow.u` (orders 0..4)
  have hρSp := exists_uniform_spatial_bound hR₀0 flow.hρ_smooth flow.hρ_supp
  have huSp := exists_uniform_spatial_bound hR₀0 flow.hu_smooth flow.hu_supp
  obtain ⟨_, _, B₀, hB₀, hρ0⟩ := hρSp 0
  obtain ⟨_, _, B₁, hB₁, hρ1⟩ := hρSp 1
  obtain ⟨_, _, B₂, hB₂, hρ2⟩ := hρSp 2
  obtain ⟨_, _, B₃, hB₃, hρ3⟩ := hρSp 3
  obtain ⟨_, _, B₄, hB₄, hρ4⟩ := hρSp 4
  obtain ⟨_, _, B₅, hB₅, hρ5⟩ := hρSp 5
  obtain ⟨_, _, U₀, hU₀, hu0⟩ := huSp 0
  obtain ⟨_, _, U₁, hU₁, hu1⟩ := huSp 1
  obtain ⟨_, _, U₂, hU₂, hu2⟩ := huSp 2
  obtain ⟨_, _, U₃, hU₃, hu3⟩ := huSp 3
  obtain ⟨_, _, U₄, hU₄, hu4⟩ := huSp 4
  -- Uniform time-derivative bounds on `ρ`, `∂_x ρ`, `∂_t² ρ`, `∂_t u`
  have hρ_t_CD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x => deriv (fun s => flow.ρ s x) t) :=
    contDiff_time_deriv flow.hρ_smooth
  have hρ_t_supp : ∀ t x, R₀ < |x| → deriv (fun s => flow.ρ s x) t = 0 := fun t x hx => by
    have h0 : (fun s => flow.ρ s x) = fun _ => (0 : ℝ) := funext fun s => flow.hρ_supp s x hx
    rw [h0, deriv_const]
  obtain ⟨_, _, B_t0, hBt0, hρt0⟩ := exists_uniform_spatial_bound hR₀0 hρ_t_CD hρ_t_supp 0
  obtain ⟨_, _, B_t1, hBt1, hρt1⟩ := exists_uniform_spatial_bound hR₀0 hρ_t_CD hρ_t_supp 1
  have hρ_tt_CD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x => deriv (fun s => deriv (fun r => flow.ρ r x) s) t) :=
    contDiff_time_deriv hρ_t_CD
  have hρ_tt_supp : ∀ t x, R₀ < |x| → deriv (fun s => deriv (fun r => flow.ρ r x) s) t = 0 := fun t x hx => by
    have h0 : (fun s => deriv (fun r => flow.ρ r x) s) = fun _ => (0 : ℝ) := funext fun s => hρ_t_supp s x hx
    rw [h0, deriv_const]
  obtain ⟨_, _, B_tt, hBtt, hρtt⟩ := exists_uniform_spatial_bound hR₀0 hρ_tt_CD hρ_tt_supp 0
  have hu_t_CD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x => deriv (fun s => flow.u s x) t) :=
    contDiff_time_deriv flow.hu_smooth
  have hu_t_supp : ∀ t x, R₀ < |x| → deriv (fun s => flow.u s x) t = 0 := fun t x hx => by
    have h0 : (fun s => flow.u s x) = fun _ => (0 : ℝ) := funext fun s => flow.hu_supp s x hx
    rw [h0, deriv_const]
  obtain ⟨_, _, U_t, hUt, hut0⟩ := exists_uniform_spatial_bound hR₀0 hu_t_CD hu_t_supp 0
  -- Uniform `C⁴` bounds on `v t = u t - H(ρ t)`
  let L₀ : ℝ := U₀ + (2 * B₁ + 4 * R₀ * B₀)
  let L₁ : ℝ := U₁ + (2 * B₂ + 4 * R₀ * B₁)
  let L₂ : ℝ := U₂ + (2 * B₃ + 4 * R₀ * B₂)
  let L₃ : ℝ := U₃ + (2 * B₄ + 4 * R₀ * B₃)
  let L₄ : ℝ := U₄ + (2 * B₅ + 4 * R₀ * B₄)
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  have hL₃ : 0 ≤ L₃ := by dsimp only [L₃]; positivity
  have hL₄ : 0 ≤ L₄ := by dsimp only [L₄]; positivity
  have hvProps (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiff ℝ 4 (dysonFlowDrift flow t) ∧
      (∀ x, |dysonFlowDrift flow t x| ≤ L₀) ∧
      (∀ x, |deriv (dysonFlowDrift flow t) x| ≤ L₁) ∧
      (∀ x, |deriv (deriv (dysonFlowDrift flow t)) x| ≤ L₂) ∧
      (∀ x, |deriv (deriv (deriv (dysonFlowDrift flow t))) x| ≤ L₃) ∧
      (∀ x, |deriv (deriv (deriv (deriv (dysonFlowDrift flow t)))) x| ≤ L₄) := by
    have hH := hilbertTransform_contDiff4 hR₀0 hB₀ hB₁ hB₂ hB₃ hB₄ hB₅
      (contDiff_slice_of_uncurry flow.hρ_smooth t) (flow.hρ_supp t)
      (hρ0 t ht) (hρ1 t ht) (hρ2 t ht) (hρ3 t ht) (hρ4 t ht) (hρ5 t ht)
    have huSl : ContDiff ℝ (⊤ : ℕ∞) (flow.u t) := contDiff_slice_of_uncurry flow.hu_smooth t
    have hVCD : ContDiff ℝ 4 (dysonFlowDrift flow t) := (huSl.of_le (WithTop.coe_le_coe.mpr le_top)).sub hH.1
    have hD1 : deriv (dysonFlowDrift flow t) = fun x => deriv (flow.u t) x - deriv (hilbertTransform (flow.ρ t)) x :=
      funext fun x => (((huSl.differentiable (by simp)) x).hasDerivAt.sub ((hH.1.differentiable (by simp)) x).hasDerivAt).deriv
    have hD2 : deriv (deriv (dysonFlowDrift flow t)) =
        fun x => deriv (deriv (flow.u t)) x - deriv (deriv (hilbertTransform (flow.ρ t))) x := by
      rw [hD1]
      exact funext fun x => (((contDiff_deriv_of_le (n := (⊤ : ℕ∞)) huSl (by simp)).differentiable (by simp) x).hasDerivAt.sub
        ((contDiff_deriv_of_le (n := 3) hH.1 (by norm_num)).differentiable (by norm_num) x).hasDerivAt).deriv
    have hD3 : deriv (deriv (deriv (dysonFlowDrift flow t))) =
        fun x => deriv (deriv (deriv (flow.u t))) x - deriv (deriv (deriv (hilbertTransform (flow.ρ t)))) x := by
      rw [hD2]
      exact funext fun x => (((contDiff_deriv_of_le (n := (⊤ : ℕ∞)) (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) huSl (by simp)) (by simp)).differentiable (by simp) x).hasDerivAt.sub
        ((contDiff_deriv_of_le (n := 2) (contDiff_deriv_of_le (n := 3) hH.1 (by norm_num)) (by norm_num)).differentiable (by norm_num) x).hasDerivAt).deriv
    have hD4 : deriv (deriv (deriv (deriv (dysonFlowDrift flow t)))) =
        fun x => deriv (deriv (deriv (deriv (flow.u t)))) x - deriv (deriv (deriv (deriv (hilbertTransform (flow.ρ t))))) x := by
      rw [hD3]
      exact funext fun x => (((contDiff_deriv_of_le (n := (⊤ : ℕ∞)) (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) huSl (by simp)) (by simp)) (by simp)).differentiable (by simp) x).hasDerivAt.sub
        ((contDiff_deriv_of_le (n := 1) (contDiff_deriv_of_le (n := 2) (contDiff_deriv_of_le (n := 3) hH.1 (by norm_num)) (by norm_num)) (by norm_num)).differentiable one_ne_zero x).hasDerivAt).deriv
    refine ⟨hVCD,
      fun x => (abs_sub _ _).trans (add_le_add (hu0 t ht x) (hH.2.1 x)),
      fun x => by rw [hD1]; exact (abs_sub _ _).trans (add_le_add (hu1 t ht x) (hH.2.2.1 x)),
      fun x => by rw [hD2]; exact (abs_sub _ _).trans (add_le_add (hu2 t ht x) (hH.2.2.2.1 x)),
      fun x => by rw [hD3]; exact (abs_sub _ _).trans (add_le_add (hu3 t ht x) (hH.2.2.2.2.1 x)),
      fun x => by rw [hD4]; exact (abs_sub _ _).trans (add_le_add (hu4 t ht x) (hH.2.2.2.2.2 x))⟩
  -- Explicit pushforward + Pastur constants (completely independent of `t` and `dt`!)
  let R' : ℝ := R₀ + L₀
  have hR'0 : 0 ≤ R' := by dsimp only [R']; positivity
  let M2 : ℝ := 8 * L₂
  let M3 : ℝ := 16 * L₃ + 96 * L₂ ^ 2
  let M4 : ℝ := 32 * L₄ + 640 * L₃ * L₂ + 1920 * L₂ ^ 3
  let D₀ : ℝ := 2 * B₀
  let D₁ : ℝ := 4 * B₁ + B₀ * M2
  let D₂ : ℝ := 8 * B₂ + 6 * B₁ * M2 + B₀ * M3
  let D₃ : ℝ := 16 * B₃ + 24 * B₂ * M2 + 3 * B₁ * M2 ^ 2 + 8 * B₁ * M3 + B₀ * M4
  let C_d : ℝ := max (B₁ * L₀ + 2 * B₀ * L₁)
    (max (B₂ * L₀ + 6 * B₁ * L₁ + B₀ * M2) (B₃ * L₀ + 14 * B₂ * L₁ + 6 * B₁ * M2 + B₀ * M3))
  let C_t : ℝ := (B₂ * L₀ ^ 2 + B₁ * L₁ * L₀) + (B₀ * (L₂ * L₀ + 2 * L₁ ^ 2)) +
    (B₁ * L₀ * L₁ + B₂ * L₀ ^ 2 * L₁ + B₁ * L₁ ^ 2 * L₀) * 2
  let S₀ : ℝ := Real.pi * D₀ + 2 * D₁ + 4 * R' * D₀
  let S₁ : ℝ := Real.pi * D₁ + 2 * D₂ + 4 * R' * D₁
  let S₂ : ℝ := Real.pi * D₂ + 2 * D₃ + 4 * R' * D₂
  let C_dt2 : ℝ := (S₁ ^ 2 * S₀ + (1 / 2 : ℝ) * S₂ * S₀ ^ 2) / Real.pi
  let C_b : ℝ := (D₂ + 4 * D₀) / Real.pi +
    (S₀ * (Real.pi * D₂ + D₃ + 4 * D₁) + (Real.pi * D₁ + D₂ + 4 * D₀) * S₁) / Real.pi
  let C_Hdiff : ℝ := (2 + 4 * R') * C_d
  let C_burg : ℝ := C_d * (2 * B₁ + 4 * R₀ * B₀) + D₀ * C_Hdiff +
    C_d * (2 * B₂ + 4 * R₀ * B₁) + D₁ * C_Hdiff
  let C_timeLip : ℝ := max B_t0 (U_t + (2 * B_t1 + 4 * R₀ * B_t0))
  let C_flow : ℝ := max C_timeLip (max (C_dt2 + C_t + C_burg + B_tt) C_b)
  let dt₀ : ℝ := min 1 (min (1 / (2 * (L₁ + 1))) (1 / (2 * (S₁ + 1))))
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁, M2]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp only [D₂, M2, M3]; positivity
  have hD₃ : 0 ≤ D₃ := by dsimp only [D₃, M2, M3, M4]; positivity
  have hCd0 : 0 ≤ C_d := le_trans (by positivity) (le_max_left _ _)
  have hS₁0 : 0 ≤ S₁ := by dsimp only [S₁]; positivity
  have hdt₀Pos : 0 < dt₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hdt₀1 : dt₀ ≤ 1 := min_le_left _ _
  have hdt₀L₁ : dt₀ * L₁ ≤ 1 / 2 := by
    have h1 : dt₀ ≤ 1 / (2 * (L₁ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc dt₀ * L₁ ≤ (1 / (2 * (L₁ + 1))) * L₁ := mul_le_mul_of_nonneg_right h1 hL₁
      _ ≤ (1 / (2 * (L₁ + 1))) * (L₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [(by linarith : L₁ + 1 ≠ 0)]
  have hdt₀S₁ : dt₀ * S₁ ≤ 1 / 2 := by
    have h1 : dt₀ ≤ 1 / (2 * (S₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc dt₀ * S₁ ≤ (1 / (2 * (S₁ + 1))) * S₁ := mul_le_mul_of_nonneg_right h1 hS₁0
      _ ≤ (1 / (2 * (S₁ + 1))) * (S₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [(by linarith : S₁ + 1 ≠ 0)]
  have hCflow0 : 0 ≤ C_flow := le_trans (le_trans hBt0 (le_max_left _ _)) (le_max_left _ _)
  refine ⟨L₀, L₁, dt₀, C_flow, hL₀, hL₁, hdt₀Pos, hdt₀1, hdt₀L₁, hCflow0,
    fun t ht x => ⟨(hvProps t ht).2.1 x, (hvProps t ht).2.2.1 x⟩,
    fun t ht => (hvProps t ht).1.differentiable (by simp), ?_, ?_⟩
  · -- Time Lipschitz for `v` and `ρ` on `[0, 1]`
    intro t₁ ht₁ t₂ ht₂ x
    have hρLip (y : ℝ) : |flow.ρ t₁ y - flow.ρ t₂ y| ≤ B_t0 * |t₁ - t₂| := by
      have hSl : ContDiff ℝ (⊤ : ℕ∞) (fun s => flow.ρ s y) := flow.hρ_smooth.comp (contDiff_id.prodMk contDiff_const)
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) 1)
        (fun s _ => hSl.differentiable (by simp) s)
        (fun s hs => by simpa [Real.norm_eq_abs] using hρt0 s hs y)
        (convex_Icc 0 1) ht₂ ht₁
      simpa [Real.norm_eq_abs] using h1
    have hρ'Lip (y : ℝ) : |deriv (flow.ρ t₁) y - deriv (flow.ρ t₂) y| ≤ B_t1 * |t₁ - t₂| := by
      -- `t ↦ deriv (flow.ρ t) y` has derivative `deriv (fun s => deriv (flow.ρ s) y) t = deriv (deriv_t ρ t) y`!
      -- Use Clairaut symmetry `fderiv₂` via `ContDiff.isSymmSndFDerivAt`!
      have hSl : ContDiff ℝ (⊤ : ℕ∞) (fun s => deriv (flow.ρ s) y) :=
        (contDiff_spatial_deriv flow.hρ_smooth).comp (contDiff_id.prodMk contDiff_const)
      have hDerivEq (s : ℝ) : deriv (fun r => deriv (flow.ρ r) y) s = deriv (fun z => deriv (fun r => flow.ρ r z) s) y := by
        have hSym := ((flow.hρ_smooth.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ 2 (Function.uncurry flow.ρ)).contDiffAt (x := (s, y))).isSymmSndFDerivAt
          (by simp)
        have hLHS : deriv (fun r => deriv (flow.ρ r) y) s =
            fderiv ℝ (fderiv ℝ (Function.uncurry flow.ρ)) (s, y) (1, 0) (0, 1) := by
          have hEq1 : (fun r => deriv (flow.ρ r) y) = fun r => fderiv ℝ (Function.uncurry flow.ρ) (r, y) (0, 1) := by
            funext r
            exact (((flow.hρ_smooth.differentiable (by simp)) (r, y)).hasFDerivAt.comp_hasDerivAt y
              ((hasDerivAt_const y r).prodMk (hasDerivAt_id y))).deriv
          rw [hEq1]
          have hOut := (((flow.hρ_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) (s, y)).hasFDerivAt
          have hIn : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
          let hEv := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
          simpa only [hEv, Function.comp_def, ContinuousLinearMap.apply_apply] using
            (hEv.hasFDerivAt.comp_hasDerivAt s (hOut.comp_hasDerivAt s hIn)).deriv
        have hRHS : deriv (fun z => deriv (fun r => flow.ρ r z) s) y =
            fderiv ℝ (fderiv ℝ (Function.uncurry flow.ρ)) (s, y) (0, 1) (1, 0) := by
          have hEq1 : (fun z => deriv (fun r => flow.ρ r z) s) = fun z => fderiv ℝ (Function.uncurry flow.ρ) (s, z) (1, 0) := by
            funext z
            exact (((flow.hρ_smooth.differentiable (by simp)) (s, z)).hasFDerivAt.comp_hasDerivAt s
              ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))).deriv
          rw [hEq1]
          have hOut := (((flow.hρ_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) (s, y)).hasFDerivAt
          have hIn : HasDerivAt (fun z : ℝ => (s, z)) (0, 1) y := (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
          let hEv := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
          simpa only [hEv, Function.comp_def, ContinuousLinearMap.apply_apply] using
            (hEv.hasFDerivAt.comp_hasDerivAt y (hOut.comp_hasDerivAt y hIn)).deriv
        rw [hLHS, hRHS]
        exact hSym.eq (1, 0) (0, 1)
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) 1)
        (fun s _ => hSl.differentiable (by simp) s)
        (fun s hs => by rw [Real.norm_eq_abs, hDerivEq s]; exact hρt1 s hs y)
        (convex_Icc 0 1) ht₂ ht₁
      simpa [Real.norm_eq_abs] using h1
    have huLip : |flow.u t₁ x - flow.u t₂ x| ≤ U_t * |t₁ - t₂| := by
      have hSl : ContDiff ℝ (⊤ : ℕ∞) (fun s => flow.u s x) := flow.hu_smooth.comp (contDiff_id.prodMk contDiff_const)
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) 1)
        (fun s _ => hSl.differentiable (by simp) s)
        (fun s hs => by simpa [Real.norm_eq_abs] using hut0 s hs x)
        (convex_Icc 0 1) ht₂ ht₁
      simpa [Real.norm_eq_abs] using h1
    have hHLip : |hilbertTransform (flow.ρ t₁) x - hilbertTransform (flow.ρ t₂) x| ≤
        (2 * B_t1 + 4 * R₀ * B_t0) * |t₁ - t₂| := by
      have hS1 := contDiff_slice_of_uncurry flow.hρ_smooth t₁
      have hS2 := contDiff_slice_of_uncurry flow.hρ_smooth t₂
      rw [← hilbertTransform_sub hR₀0 hB₀ hB₁ (hS1.differentiable (by simp)) (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) hS1 (by simp)).continuous
        (flow.hρ_supp t₁) (hρ0 t₁ ht₁) (hρ1 t₁ ht₁)
        (hS2.differentiable (by simp)) (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) hS2 (by simp)).continuous
        (flow.hρ_supp t₂) (hρ0 t₂ ht₂) (hρ1 t₂ ht₂) x]
      have hDsub : deriv (fun z => flow.ρ t₁ z - flow.ρ t₂ z) = fun y => deriv (flow.ρ t₁) y - deriv (flow.ρ t₂) y :=
        funext fun y => ((hS1.differentiable (by simp) y).hasDerivAt.sub (hS2.differentiable (by simp) y).hasDerivAt).deriv
      have hB := abs_hilbertTransform_le (f := fun z => flow.ρ t₁ z - flow.ρ t₂ z)
        hR₀0 (mul_nonneg hBt0 (abs_nonneg _)) (mul_nonneg hBt1 (abs_nonneg _))
        (fun y => (hS1.differentiable (by simp) y).sub (hS2.differentiable (by simp) y))
        (by rw [hDsub]; exact (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) hS1 (by simp)).continuous.sub (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) hS2 (by simp)).continuous)
        (fun y hy => by rw [flow.hρ_supp t₁ y hy, flow.hρ_supp t₂ y hy, sub_self])
        hρLip (fun y => by rw [hDsub]; exact hρ'Lip y) x
      linarith only [hB]
    have hVSub : |dysonFlowDrift flow t₁ x - dysonFlowDrift flow t₂ x| ≤
        (U_t + (2 * B_t1 + 4 * R₀ * B_t0)) * |t₁ - t₂| := by
      have hEq : dysonFlowDrift flow t₁ x - dysonFlowDrift flow t₂ x =
          (flow.u t₁ x - flow.u t₂ x) - (hilbertTransform (flow.ρ t₁) x - hilbertTransform (flow.ρ t₂) x) := by
        dsimp only [dysonFlowDrift]; ring
      rw [hEq]; exact (abs_sub _ _).trans (by linarith only [huLip, hHLip])
    have hC1 : B_t0 ≤ C_flow := (le_max_left _ _).trans (le_max_left _ _)
    have hC2 : U_t + (2 * B_t1 + 4 * R₀ * B_t0) ≤ C_flow := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨hVSub.trans (mul_le_mul_of_nonneg_right hC2 (abs_nonneg _)),
      (hρLip x).trans (mul_le_mul_of_nonneg_right hC1 (abs_nonneg _))⟩
  · -- One-step Pastur existence, stability, and `O(dt² + z.im)` accuracy
    intro dt hdt hdtLe t ht z hz
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hdt]⟩
    have hdt1 : dt ≤ 1 := hdtLe.trans hdt₀1
    have hdtL₁ : dt * L₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hdtLe hL₁).trans hdt₀L₁
    have hdtS₁ : dt * S₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hdtLe hS₁0).trans hdt₀S₁
    have hvP := hvProps t ht01
    have hρSl := contDiff_slice_of_uncurry flow.hρ_smooth t
    have hPush := pushforwardDensity_props flow.hR₀ hB₀ hB₁ hB₂ hB₃ hL₀ hL₁ hL₂ hL₃ hL₄
      hdt hdt1 hdtL₁ (hρSl.of_le (WithTop.coe_le_coe.mpr le_top)) (flow.hρ_nonneg t) (flow.hρ_supp t)
      (hρ0 t ht01) (hρ1 t ht01) (hρ2 t ht01) (hρ3 t ht01)
      hvP.1 hvP.2.1 hvP.2.2.1 hvP.2.2.2.1 hvP.2.2.2.2.1 hvP.2.2.2.2.2
    let ρ' := pushforwardDensity dt (flow.ρ t) (dysonFlowDrift flow t)
    rcases hPush with ⟨hρ'CD3, hρ'NN, hρ'Supp, hStieltjesEq, hρ'B0, hρ'B1, hρ'B2, hρ'B3,
      hDiff0, hDiff1, hDiff2, hPushTay⟩
    have hS₁Bnd : ∀ u : ℂ, 0 < u.im → ‖stieltjesOfDensity (deriv ρ') u‖ ≤ S₁ := fun u hu =>
      norm_stieltjesOfDensity_le hR'0 hD₁ hD₂
        ((contDiff_deriv_of_le (n := 2) hρ'CD3 (by norm_num)).differentiable (by norm_num))
        (fun y hy => deriv_eq_zero_of_supp hρ'Supp hy) hρ'B1 hρ'B2 hu
    obtain ⟨wStar, hwIm, hFix, hStab⟩ := exists_unique_pasturFixedPoint hR'0 hS₁0 hdt hdtS₁
      (hρ'CD3.of_le (by simp)) hρ'NN hρ'Supp hS₁Bnd hz
    have hImShift (w : ℂ) (hw : w.im ≤ 0) : 0 < (z - (dt : ℂ) * w).im := by
      simp only [Complex.sub_im, Complex.im_ofReal_mul]; nlinarith [hz, hdt, hw]
    refine ⟨wStar, hwIm, by rw [← hStieltjesEq _ (hImShift wStar hwIm)]; exact hFix,
      fun w hw => by rw [← hStieltjesEq _ (hImShift w hw)]; exact hStab w hw, ?_⟩
    -- Combine: Pastur Burgers accuracy on `ρ'` + `ρ' ≈ ρ₀ - dt * (ρ₀ v)'` + `(ρ' H ρ')' ≈ (ρ₀ H ρ₀)'` + continuity eq + time Taylor
    let a := z.re; let b := z.im
    have hzEq : z = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hPastur := abs_neg_div_pi_pastur_im_sub_le hR'0 hD₀ hD₁ hD₂ hD₃ hdt hdt1 hρ'CD3 hρ'NN hρ'Supp
      hρ'B0 hρ'B1 hρ'B2 hρ'B3 a hz hwIm (by rw [← hzEq]; exact hFix)
    -- Bound `|deriv (ρ' * H ρ') a - deriv (ρ₀ * H ρ₀) a| ≤ C_burg * dt`
    have hBurgDiff : |deriv (fun x => ρ' x * hilbertTransform ρ' x) a -
        deriv (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x) a| ≤ C_burg * dt := by
      have hρ'Diff0 : Differentiable ℝ ρ' := hρ'CD3.differentiable (by simp)
      have hρ'Diff1 : Differentiable ℝ (deriv ρ') := (contDiff_deriv_of_le (n := 2) hρ'CD3 (by norm_num)).differentiable (by norm_num)
      have hρ'Diff2 : Differentiable ℝ (deriv (deriv ρ')) :=
        (contDiff_deriv_of_le (n := 1) (contDiff_deriv_of_le (n := 2) hρ'CD3 (by norm_num)) (by norm_num)).differentiable one_ne_zero
      have hρ0Diff0 : Differentiable ℝ (flow.ρ t) := hρSl.differentiable (by simp)
      have hρ0Diff1 : Differentiable ℝ (deriv (flow.ρ t)) := (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) hρSl (by simp)).differentiable (by simp)
      have hρ0Diff2 : Differentiable ℝ (deriv (deriv (flow.ρ t))) :=
        (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) (contDiff_deriv_of_le (n := (⊤ : ℕ∞)) hρSl (by simp)) (by simp)).differentiable (by simp)
      have hD_ρ' : deriv (fun x => ρ' x * hilbertTransform ρ' x) a =
          deriv ρ' a * hilbertTransform ρ' a + ρ' a * hilbertTransform (deriv ρ') a :=
        ((hρ'Diff0 a).hasDerivAt.mul (hasDerivAt_hilbertTransform hR'0 hD₀ hD₁ hD₂
          (hρ'CD3.of_le (by norm_num)) hρ'Supp hρ'B0 hρ'B1 hρ'B2 a)).deriv
      have hD_ρ0 : deriv (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x) a =
          deriv (flow.ρ t) a * hilbertTransform (flow.ρ t) a + flow.ρ t a * hilbertTransform (deriv (flow.ρ t)) a :=
        ((hρ0Diff0 a).hasDerivAt.mul (hasDerivAt_hilbertTransform hR₀0 hB₀ hB₁ hB₂
          (hρSl.of_le (WithTop.coe_le_coe.mpr le_top)) (flow.hρ_supp t) (hρ0 t ht01) (hρ1 t ht01) (hρ2 t ht01) a)).deriv
      rw [hD_ρ', hD_ρ0]
      have hρ0Supp' : ∀ y, R' < |y| → flow.ρ t y = 0 := fun y hy => flow.hρ_supp t y (by dsimp only [R'] at hy; linarith)
      have hH0Diff : |hilbertTransform ρ' a - hilbertTransform (flow.ρ t) a| ≤ C_Hdiff * dt := by
        rw [← hilbertTransform_sub hR'0 (le_trans hB₀ (le_max_right _ _)) (le_trans hB₁ (le_max_right _ _)) hρ'Diff0 hρ'Diff1.continuous hρ'Supp
          (fun y => (hρ'B0 y).trans (le_max_left _ _)) (fun y => (hρ'B1 y).trans (le_max_left _ _))
          hρ0Diff0 hρ0Diff1.continuous hρ0Supp'
          (fun y => (hρ0 t ht01 y).trans (le_max_right _ _)) (fun y => (hρ1 t ht01 y).trans (le_max_right _ _)) a]
        have hDsub : deriv (fun y => ρ' y - flow.ρ t y) = fun y => deriv ρ' y - deriv (flow.ρ t) y :=
          funext fun y => ((hρ'Diff0 y).hasDerivAt.sub (hρ0Diff0 y).hasDerivAt).deriv
        have hB := abs_hilbertTransform_le (f := fun y => ρ' y - flow.ρ t y)
          hR'0 (mul_nonneg hCd0 hdt.le) (mul_nonneg hCd0 hdt.le)
          (fun y => (hρ'Diff0 y).sub (hρ0Diff0 y)) (by rw [hDsub]; exact hρ'Diff1.continuous.sub hρ0Diff1.continuous)
          (fun y hy => by dsimp only [ρ']; rw [hρ'Supp y hy, hρ0Supp' y hy, sub_self])
          hDiff0 (fun y => by rw [hDsub]; exact hDiff1 y) a
        dsimp only [C_Hdiff]; linarith only [hB]
      have hH1Diff : |hilbertTransform (deriv ρ') a - hilbertTransform (deriv (flow.ρ t)) a| ≤ C_Hdiff * dt := by
        have hS1' : ∀ y, R' < |y| → deriv ρ' y = 0 := fun y hy => deriv_eq_zero_of_supp hρ'Supp hy
        have hS10 : ∀ y, R' < |y| → deriv (flow.ρ t) y = 0 := fun y hy => deriv_eq_zero_of_supp hρ0Supp' hy
        rw [← hilbertTransform_sub hR'0 (le_trans hB₁ (le_max_right _ _)) (le_trans hB₂ (le_max_right _ _)) hρ'Diff1 hρ'Diff2.continuous hS1'
          (fun y => (hρ'B1 y).trans (le_max_left _ _)) (fun y => (hρ'B2 y).trans (le_max_left _ _))
          hρ0Diff1 hρ0Diff2.continuous hS10
          (fun y => (hρ1 t ht01 y).trans (le_max_right _ _)) (fun y => (hρ2 t ht01 y).trans (le_max_right _ _)) a]
        have hDsub : deriv (fun y => deriv ρ' y - deriv (flow.ρ t) y) =
            fun y => deriv (deriv ρ') y - deriv (deriv (flow.ρ t)) y :=
          funext fun y => ((hρ'Diff1 y).hasDerivAt.sub (hρ0Diff1 y).hasDerivAt).deriv
        have hB := abs_hilbertTransform_le (f := fun y => deriv ρ' y - deriv (flow.ρ t) y)
          hR'0 (mul_nonneg hCd0 hdt.le) (mul_nonneg hCd0 hdt.le)
          (fun y => (hρ'Diff1 y).sub (hρ0Diff1 y)) (by rw [hDsub]; exact hρ'Diff2.continuous.sub hρ0Diff2.continuous)
          (fun y hy => by rw [hS1' y hy, hS10 y hy, sub_self])
          hDiff1 (fun y => by rw [hDsub]; exact hDiff2 y) a
        dsimp only [C_Hdiff]; linarith only [hB]
      have hH0Bnd := abs_hilbertTransform_le hR₀0 hB₀ hB₁ hρ0Diff0 hρ0Diff1.continuous
        (flow.hρ_supp t) (hρ0 t ht01) (hρ1 t ht01) a
      have hH1Bnd := abs_hilbertTransform_le hR₀0 hB₁ hB₂ hρ0Diff1 hρ0Diff2.continuous
        (fun y hy => deriv_eq_zero_of_supp (flow.hρ_supp t) hy) (hρ1 t ht01) (hρ2 t ht01) a
      have hEq : (deriv ρ' a * hilbertTransform ρ' a + ρ' a * hilbertTransform (deriv ρ') a) -
          (deriv (flow.ρ t) a * hilbertTransform (flow.ρ t) a + flow.ρ t a * hilbertTransform (deriv (flow.ρ t)) a) =
          (deriv ρ' a - deriv (flow.ρ t) a) * hilbertTransform (flow.ρ t) a +
          deriv ρ' a * (hilbertTransform ρ' a - hilbertTransform (flow.ρ t) a) +
          (ρ' a - flow.ρ t a) * hilbertTransform (deriv (flow.ρ t)) a +
          ρ' a * (hilbertTransform (deriv ρ') a - hilbertTransform (deriv (flow.ρ t)) a) := by ring
      rw [hEq]
      have h1 : |(deriv ρ' a - deriv (flow.ρ t) a) * hilbertTransform (flow.ρ t) a| ≤
          C_d * (2 * B₁ + 4 * R₀ * B₀) * dt := by
        rw [abs_mul]
        calc _ ≤ (C_d * dt) * (2 * B₁ + 4 * R₀ * B₀) :=
              mul_le_mul (hDiff1 a) hH0Bnd (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |deriv ρ' a * (hilbertTransform ρ' a - hilbertTransform (flow.ρ t) a)| ≤
          D₁ * C_Hdiff * dt := by
        rw [abs_mul]
        calc _ ≤ D₁ * (C_Hdiff * dt) :=
              mul_le_mul (hρ'B1 a) hH0Diff (abs_nonneg _) hD₁
          _ = _ := by ring
      have h3 : |(ρ' a - flow.ρ t a) * hilbertTransform (deriv (flow.ρ t)) a| ≤
          C_d * (2 * B₂ + 4 * R₀ * B₁) * dt := by
        rw [abs_mul]
        calc _ ≤ (C_d * dt) * (2 * B₂ + 4 * R₀ * B₁) :=
              mul_le_mul (hDiff0 a) hH1Bnd (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h4 : |ρ' a * (hilbertTransform (deriv ρ') a - hilbertTransform (deriv (flow.ρ t)) a)| ≤
          D₀ * C_Hdiff * dt := by
        rw [abs_mul]
        calc _ ≤ D₀ * (C_Hdiff * dt) :=
              mul_le_mul (hρ'B0 a) hH1Diff (abs_nonneg _) hD₀
          _ = _ := by ring
      have hT1 := abs_add_le ((deriv ρ' a - deriv (flow.ρ t) a) * hilbertTransform (flow.ρ t) a +
        deriv ρ' a * (hilbertTransform ρ' a - hilbertTransform (flow.ρ t) a) +
        (ρ' a - flow.ρ t a) * hilbertTransform (deriv (flow.ρ t)) a)
        (ρ' a * (hilbertTransform (deriv ρ') a - hilbertTransform (deriv (flow.ρ t)) a))
      have hT2 := abs_add_le ((deriv ρ' a - deriv (flow.ρ t) a) * hilbertTransform (flow.ρ t) a +
        deriv ρ' a * (hilbertTransform ρ' a - hilbertTransform (flow.ρ t) a))
        ((ρ' a - flow.ρ t a) * hilbertTransform (deriv (flow.ρ t)) a)
      have hT3 := abs_add_le ((deriv ρ' a - deriv (flow.ρ t) a) * hilbertTransform (flow.ρ t) a)
        (deriv ρ' a * (hilbertTransform ρ' a - hilbertTransform (flow.ρ t) a))
      dsimp only [C_burg]; linarith only [hT1, hT2, hT3, h1, h2, h3, h4]
    -- Continuity equation + time Taylor: `|flow.ρ (t + dt) a - (flow.ρ t a - dt * deriv (ρ₀ * u₀) a)| ≤ B_tt * dt²`
    have hTimeTay : |flow.ρ (t + dt) a - (flow.ρ t a - dt * deriv (fun x => flow.ρ t x * flow.u t x) a)| ≤
        B_tt * dt ^ 2 := by
      have hCont := flow.hContEq t ht01 a
      have hEq1 : -deriv (fun x => flow.ρ t x * flow.u t x) a = deriv (fun s => flow.ρ s a) t := by
        linarith only [hCont]
      rw [show flow.ρ t a - dt * deriv (fun x => flow.ρ t x * flow.u t x) a =
        flow.ρ t a + dt * deriv (fun s => flow.ρ s a) t by rw [← hEq1]; ring]
      have hSlT : ContDiff ℝ (⊤ : ℕ∞) (fun s => flow.ρ s a) := flow.hρ_smooth.comp (contDiff_id.prodMk contDiff_const)
      have hSlT' : ContDiff ℝ (⊤ : ℕ∞) (fun s => deriv (fun r => flow.ρ r a) s) :=
        hρ_t_CD.comp (contDiff_id.prodMk contDiff_const)
      have hFTC : flow.ρ (t + dt) a - (flow.ρ t a + dt * deriv (fun s => flow.ρ s a) t) =
          ∫ s in t..(t + dt), (deriv (fun r => flow.ρ r a) s - deriv (fun r => flow.ρ r a) t) := by
        have hD (s : ℝ) : HasDerivAt (fun r => flow.ρ r a - r * deriv (fun r' => flow.ρ r' a) t)
            (deriv (fun r => flow.ρ r a) s - deriv (fun r => flow.ρ r a) t) s := by
          simpa [Pi.sub_def, id_eq] using!
          (hSlT.differentiable (by simp) s).hasDerivAt.sub ((hasDerivAt_id s).mul_const _)
        have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := t + dt)
          (fun s _ => hD s) ((hSlT'.continuous.sub continuous_const).intervalIntegrable t (t + dt))
        linarith only [hE]
      rw [hFTC]
      calc |∫ s in t..(t + dt), (deriv (fun r => flow.ρ r a) s - deriv (fun r => flow.ρ r a) t)|
          ≤ ∫ s in t..(t + dt), |deriv (fun r => flow.ρ r a) s - deriv (fun r => flow.ρ r a) t| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _ in t..(t + dt), (B_tt * dt) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hSlT'.continuous.sub continuous_const).abs.intervalIntegrable t (t + dt)) intervalIntegrable_const fun s hs => ?_
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
            have hMV := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) 1)
              (fun r _ => hSlT'.differentiable (by simp) r)
              (fun r hr => by simpa [Real.norm_eq_abs] using hρtt r hr a)
              (convex_Icc 0 1) ht01 hs01
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hMV
            exact hMV.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hBtt)
        _ = B_tt * dt ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    -- Exact sum `deriv (ρ₀ * v) + deriv (ρ₀ * H ρ₀) = deriv (ρ₀ * u)`
    have hDriftSum : deriv (fun x => flow.ρ t x * dysonFlowDrift flow t x) a +
        deriv (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x) a =
        deriv (fun x => flow.ρ t x * flow.u t x) a := by
      have h1 : HasDerivAt (fun x => flow.ρ t x * dysonFlowDrift flow t x)
          (deriv (fun x => flow.ρ t x * dysonFlowDrift flow t x) a) a :=
        ((hρSl.differentiable (by simp) a).mul (hvP.1.differentiable (by simp) a)).hasDerivAt
      have h2 : HasDerivAt (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x)
          (deriv (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x) a) a :=
        ((hρSl.differentiable (by simp) a).mul (hasDerivAt_hilbertTransform hR₀0 hB₀ hB₁ hB₂
          (hρSl.of_le (WithTop.coe_le_coe.mpr le_top)) (flow.hρ_supp t) (hρ0 t ht01) (hρ1 t ht01) (hρ2 t ht01) a).differentiableAt).hasDerivAt
      have hSum := h1.add h2
      have hFnEq : (fun x => flow.ρ t x * dysonFlowDrift flow t x + flow.ρ t x * hilbertTransform (flow.ρ t) x) =
          fun x => flow.ρ t x * flow.u t x := by
        funext x; dsimp only [dysonFlowDrift]; ring
      rw [← hFnEq]; exact hSum.deriv.symm
    -- Final triangle inequality!
    have hSplitFinal : -(1 / Real.pi) * wStar.im - flow.ρ (t + dt) a =
        (-(1 / Real.pi) * wStar.im - (ρ' a - dt * deriv (fun x => ρ' x * hilbertTransform ρ' x) a)) +
        (ρ' a - (flow.ρ t a - dt * deriv (fun x => flow.ρ t x * dysonFlowDrift flow t x) a)) -
        dt * (deriv (fun x => ρ' x * hilbertTransform ρ' x) a -
          deriv (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x) a) -
        (flow.ρ (t + dt) a - (flow.ρ t a - dt * deriv (fun x => flow.ρ t x * flow.u t x) a)) := by
      rw [← hDriftSum]; ring
    rw [hSplitFinal]
    have hT1 := abs_sub (( -(1 / Real.pi) * wStar.im - (ρ' a - dt * deriv (fun x => ρ' x * hilbertTransform ρ' x) a)) +
        (ρ' a - (flow.ρ t a - dt * deriv (fun x => flow.ρ t x * dysonFlowDrift flow t x) a)) -
        dt * (deriv (fun x => ρ' x * hilbertTransform ρ' x) a -
          deriv (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x) a))
        (flow.ρ (t + dt) a - (flow.ρ t a - dt * deriv (fun x => flow.ρ t x * flow.u t x) a))
    have hT2 := abs_sub ((-(1 / Real.pi) * wStar.im - (ρ' a - dt * deriv (fun x => ρ' x * hilbertTransform ρ' x) a)) +
        (ρ' a - (flow.ρ t a - dt * deriv (fun x => flow.ρ t x * dysonFlowDrift flow t x) a)))
        (dt * (deriv (fun x => ρ' x * hilbertTransform ρ' x) a -
          deriv (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x) a))
    have hT3 := abs_add_le (-(1 / Real.pi) * wStar.im - (ρ' a - dt * deriv (fun x => ρ' x * hilbertTransform ρ' x) a))
        (ρ' a - (flow.ρ t a - dt * deriv (fun x => flow.ρ t x * dysonFlowDrift flow t x) a))
    have hBdt : |dt * (deriv (fun x => ρ' x * hilbertTransform ρ' x) a -
        deriv (fun x => flow.ρ t x * hilbertTransform (flow.ρ t) x) a)| ≤ C_burg * dt ^ 2 := by
      rw [abs_mul, abs_of_pos hdt]
      calc dt * |_| ≤ dt * (C_burg * dt) := mul_le_mul_of_nonneg_left hBurgDiff hdt.le
        _ = C_burg * dt ^ 2 := by ring
    have hCdt2Le : C_dt2 + C_t + C_burg + B_tt ≤ C_flow :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hCbLe : C_b ≤ C_flow :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc |_| ≤ (C_dt2 + C_t + C_burg + B_tt) * dt ^ 2 + C_b * b := by
          linarith only [hT1, hT2, hT3, hPastur, hPushTay a, hBdt, hTimeTay]
      _ ≤ C_flow * dt ^ 2 + C_flow * b :=
          add_le_add (mul_le_mul_of_nonneg_right hCdt2Le (sq_nonneg dt))
            (mul_le_mul_of_nonneg_right hCbLe hz.le)
      _ = C_flow * (dt ^ 2 + z.im) := by dsimp only [b]; ring

/-! ### Part 6: Exact Quantile Sampling and `O(1 / k)` Riemann–Stieltjes Approximation -/

/-- Cumulative distribution function `F(x) = ∫_{-∞}^x ρ(t) dt` of a density `ρ`. -/
def densityCDF (ρ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, ρ t

/-- Midpoint quantile `q_i = inf {x | (i + 1/2) / k ≤ F(x)}` for `i : Fin n`. -/
def densityQuantile (ρ : ℝ → ℝ) (k : ℕ) {n : ℕ} (i : Fin n) : ℝ :=
  sInf {x : ℝ | ((i.val : ℝ) + 1 / 2) / (k : ℝ) ≤ densityCDF ρ x}

/-- Boundary quantile `a_j = inf {x | j / k ≤ F(x)}` (with `a_0 = -R`, `a_n = R`). -/
private def densityCellEdge (ρ : ℝ → ℝ) (R : ℝ) (k n j : ℕ) : ℝ :=
  if j = 0 then -R else if n ≤ j then R else sInf {x : ℝ | (j : ℝ) / (k : ℝ) ≤ densityCDF ρ x}

theorem densityCDF_continuous_mono {ρ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R)
    (hCont : Continuous ρ) (hNN : ∀ t, 0 ≤ ρ t) (hSupp : ∀ t, R < |t| → ρ t = 0)
    (hMass : (∫ t, ρ t) = M) :
    Continuous (densityCDF ρ) ∧ Monotone (densityCDF ρ) ∧
    (∀ x ≤ -R, densityCDF ρ x = 0) ∧
    (∀ x, R ≤ x → densityCDF ρ x = M) ∧
    (∀ a b, a ≤ b → densityCDF ρ b - densityCDF ρ a = ∫ t in a..b, ρ t) := by
  have hInt : Integrable ρ volume := integrable_of_continuous_supp hR hCont hSupp
  have hρNegR : ρ (-R) = 0 := by
    have h1 : Tendsto (fun s : ℝ => -R - s) (𝓝[>] 0) (𝓝 (-R)) := by
      have hC : Continuous (fun s : ℝ => -R - s) := continuous_const.sub continuous_id
      simpa using (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hLim : Tendsto (fun s : ℝ => ρ (-R - s)) (𝓝[>] 0) (𝓝 (ρ (-R))) :=
      hCont.continuousAt.tendsto.comp h1
    have hEv0 : (fun s : ℝ => ρ (-R - s)) =ᶠ[𝓝[>] 0] (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s := hs
      exact hSupp (-R - s) (by rw [lt_abs]; right; linarith)
    exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' hEv0.symm)
  have hZeroL (x : ℝ) (hx : x ≤ -R) : densityCDF ρ x = 0 := by
    unfold densityCDF
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    by_cases hEq : t = -R
    · rw [hEq, hρNegR]
    · exact hSupp t (by rw [lt_abs]; right; have : t < -R := lt_of_le_of_ne (le_trans ht hx) hEq; linarith)
  have hFullR (x : ℝ) (hx : R ≤ x) : densityCDF ρ x = M := by
    unfold densityCDF; rw [← hMass]
    have hCompl : (∫ t in (Iic x)ᶜ, ρ t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
        have hGt : x < t := not_le.mp ht
        exact hSupp t (lt_of_lt_of_le (lt_of_le_of_lt hx hGt) (le_abs_self t))
    have hAdd := integral_add_compl (s := Iic x) measurableSet_Iic hInt
    linarith only [hAdd, hCompl]
  have hDiff (a b : ℝ) (hab : a ≤ b) : densityCDF ρ b - densityCDF ρ a = ∫ t in a..b, ρ t := by
    unfold densityCDF
    rw [intervalIntegral.integral_of_le hab]
    have hU : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
    have hDisj : Disjoint (Iic a) (Ioc a b) := disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1 h2.1
    rw [hU, setIntegral_union hDisj measurableSet_Ioc hInt.integrableOn hInt.integrableOn]
    ring
  have hMono : Monotone (densityCDF ρ) := fun a b hab => by
    have h1 := hDiff a b hab
    have h2 : 0 ≤ ∫ t in a..b, ρ t := intervalIntegral.integral_nonneg hab fun t _ => hNN t
    linarith only [h1, h2]
  have hContF : Continuous (densityCDF ρ) := by
    have hEq : densityCDF ρ = fun x => ∫ t in (-R)..x, ρ t := by
      funext x
      by_cases hx : -R ≤ x
      · have h1 := hDiff (-R) x hx
        rw [hZeroL (-R) le_rfl, sub_zero] at h1; exact h1
      · push_neg at hx
        rw [hZeroL x hx.le, intervalIntegral.integral_symm,
          intervalIntegral.integral_of_le hx.le]
        have hZ : (∫ t in Ioc x (-R), ρ t) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
            by_cases hEq : t = -R
            · rw [hEq, hρNegR]
            · exact hSupp t (by rw [lt_abs]; right; have : t < -R := lt_of_le_of_ne ht.2 hEq; linarith)
        rw [hZ, neg_zero]
    rw [hEq]
    exact intervalIntegral.continuous_primitive (fun a b => hCont.intervalIntegrable a b) (-R)
  exact ⟨hContF, hMono, hZeroL, hFullR, hDiff⟩

/-- Exact properties of `densityQuantile ρ k`: monotonicity, support bound `[-R, R]`,
`TallTailApprox (1 / k)`, and `O(2 R L / k)` Riemann–Stieltjes error for ANY `L`-Lipschitz
observable `g : ℝ → E` (covering both `E = ℝ` and `E = ℂ`)! -/
theorem densityQuantile_props {ρ : ℝ → ℝ} {R : ℝ} {n k : ℕ} (hR : 0 ≤ R) (hk : 0 < k)
    (hCont : Continuous ρ) (hNN : ∀ t, 0 ≤ ρ t) (hSupp : ∀ t, R < |t| → ρ t = 0)
    (hMass : (∫ t, ρ t) = (n : ℝ) / (k : ℝ)) :
    let q := densityQuantile ρ k (n := n)
    Monotone q ∧
    (∀ i : Fin n, |q i| ≤ R) ∧
    (∀ i : Fin n, densityCDF ρ (q i) = ((i.val : ℝ) + 1 / 2) / (k : ℝ)) ∧
    TallTailApprox (1 / (k : ℝ)) (tallEmpiricalTail k q) (fun z => ∫ t in Ici z, ρ t) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (g : ℝ → E) {L : ℝ}, 0 ≤ L →
      (∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ‖g x - g y‖ ≤ L * |x - y|) →
      ‖((1 / (k : ℝ)) • ∑ i : Fin n, g (q i)) - ∫ t : ℝ, (ρ t) • g t‖ ≤ 2 * R * L / (k : ℝ)) := by
  intro q
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hInt : Integrable ρ volume := integrable_of_continuous_supp hR hCont hSupp
  obtain ⟨hContF, hMonoF, hZeroL, hFullR, hDiffF⟩ :=
    densityCDF_continuous_mono hR hCont hNN hSupp hMass
  -- General helper for `sInf {x | c ≤ densityCDF ρ x}` when `c ∈ (0, M]`
  have hQuant (c : ℝ) (hc0 : 0 < c) (hcM : c ≤ (n : ℝ) / (k : ℝ)) :
      let S := {x : ℝ | c ≤ densityCDF ρ x}
      S.Nonempty ∧ BddBelow S ∧ sInf S ∈ Icc (-R) R ∧ densityCDF ρ (sInf S) = c := by
    intro S
    have hRmem : R ∈ S := by change c ≤ densityCDF ρ R; rw [hFullR R le_rfl]; exact hcM
    have hLB : ∀ x ∈ S, -R ≤ x := fun x hx => by
      by_contra! hlt
      have h0 : densityCDF ρ x = 0 := hZeroL x hlt.le
      change c ≤ densityCDF ρ x at hx; linarith
    have hNE : S.Nonempty := ⟨R, hRmem⟩
    have hBB : BddBelow S := ⟨-R, hLB⟩
    have hMemIcc : sInf S ∈ Icc (-R) R := ⟨le_csInf hNE hLB, csInf_le hBB hRmem⟩
    have hClosed : IsClosed S := isClosed_le continuous_const hContF
    have hGe : c ≤ densityCDF ρ (sInf S) := hClosed.csInf_mem hNE hBB
    have hLe : densityCDF ρ (sInf S) ≤ c := by
      by_contra! hGt
      have hOpen : IsOpen {x : ℝ | c < densityCDF ρ x} := isOpen_lt continuous_const hContF
      obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen (sInf S) hGt
      have hMem2 : sInf S - δ / 2 ∈ S := by
        have h1 : sInf S - δ / 2 ∈ Metric.ball (sInf S) δ := by
          rw [Metric.mem_ball, Real.dist_eq, show sInf S - δ / 2 - sInf S = -(δ / 2) by ring,
            abs_neg, abs_of_pos (half_pos hδ)]; linarith
        have h2 : c < densityCDF ρ (sInf S - δ / 2) := hBall h1
        exact h2.le
      have hInfLe := csInf_le hBB hMem2
      linarith
    exact ⟨hNE, hBB, hMemIcc, le_antisymm hLe hGe⟩
  have hQProp (i : Fin n) : q i ∈ Icc (-R) R ∧ densityCDF ρ (q i) = ((i.val : ℝ) + 1 / 2) / (k : ℝ) := by
    have hc0 : 0 < ((i.val : ℝ) + 1 / 2) / (k : ℝ) := by positivity
    have hcM : ((i.val : ℝ) + 1 / 2) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hkR.le
      have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      linarith
    have h := hQuant (((i.val : ℝ) + 1 / 2) / (k : ℝ)) hc0 hcM
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hQMono : Monotone q := fun i j hij => by
    have hci : 0 < ((i.val : ℝ) + 1 / 2) / (k : ℝ) := by positivity
    have hcj : 0 < ((j.val : ℝ) + 1 / 2) / (k : ℝ) := by positivity
    have hciM : ((i.val : ℝ) + 1 / 2) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hkR.le
      have : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      linarith
    have hcjM : ((j.val : ℝ) + 1 / 2) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hkR.le
      have : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
      linarith
    have hi := hQuant _ hci hciM
    have hj := hQuant _ hcj hcjM
    refine csInf_le_csInf hi.2.1 hj.1 fun x hx => ?_
    change ((i.val : ℝ) + 1 / 2) / (k : ℝ) ≤ densityCDF ρ x
    have hle : ((i.val : ℝ) + 1 / 2) / (k : ℝ) ≤ ((j.val : ℝ) + 1 / 2) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hkR.le
      have : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
      linarith
    exact hle.trans hx
  -- Cell edges `a_0 = -R ≤ q_0 ≤ a_1 ≤ q_1 ≤ ... ≤ a_n = R`
  let a (j : ℕ) : ℝ := densityCellEdge ρ R k n j
  have haCDF (j : ℕ) (hj : j ≤ n) : a j ∈ Icc (-R) R ∧ densityCDF ρ (a j) = (j : ℝ) / (k : ℝ) := by
    dsimp only [a, densityCellEdge]
    by_cases h0 : j = 0
    · subst h0; simp [hZeroL (-R) le_rfl, hR]
    · rw [if_neg h0]
      by_cases hn : n ≤ j
      · have hEq : j = n := le_antisymm hj hn
        subst hEq; rw [if_pos le_rfl]
        exact ⟨⟨by linarith, le_rfl⟩, hFullR R le_rfl⟩
      · rw [if_neg hn]
        have hc0 : 0 < (j : ℝ) / (k : ℝ) := by
          have hjPos : 0 < j := Nat.pos_of_ne_zero h0
          positivity
        have hcM : (j : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hj) hkR.le
        have h := hQuant ((j : ℝ) / (k : ℝ)) hc0 hcM
        exact ⟨h.2.2.1, h.2.2.2⟩
  have hQBetween (i : Fin n) : a i.val ≤ q i ∧ q i ≤ a (i.val + 1) := by
    have hci : 0 < ((i.val : ℝ) + 1 / 2) / (k : ℝ) := by positivity
    have hciM : ((i.val : ℝ) + 1 / 2) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hkR.le
      have : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      linarith
    have hqi := hQuant _ hci hciM
    constructor
    · dsimp only [a, densityCellEdge]
      by_cases h0 : i.val = 0
      · rw [if_pos h0]; exact (hQProp i).1.1
      · rw [if_neg h0, if_neg (not_le.mpr i.isLt)]
        have hc0 : 0 < (i.val : ℝ) / (k : ℝ) := by
          have : 0 < i.val := Nat.pos_of_ne_zero h0; positivity
        have hcM : (i.val : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast i.isLt.le) hkR.le
        have ha_i := hQuant _ hc0 hcM
        refine csInf_le_csInf ha_i.2.1 hqi.1 fun x hx => ?_
        have hle : (i.val : ℝ) / (k : ℝ) ≤ ((i.val : ℝ) + 1 / 2) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hkR.le
        exact hle.trans hx
    · dsimp only [a, densityCellEdge]
      rw [if_neg (Nat.succ_ne_zero i.val)]
      by_cases hn : n ≤ i.val + 1
      · rw [if_pos hn]; exact (hQProp i).1.2
      · rw [if_neg hn]
        have hc0 : 0 < ((i.val + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
        have hcM : ((i.val + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast i.isLt) hkR.le
        have ha_s := hQuant _ hc0 hcM
        refine csInf_le_csInf hqi.2.1 ha_s.1 fun x hx => ?_
        have hle : ((i.val : ℝ) + 1 / 2) / (k : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / (k : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hkR.le; push_cast; linarith
        exact hle.trans hx
  -- Tail approximation `TallTailApprox (1 / k)`
  have hTailApp : TallTailApprox (1 / (k : ℝ)) (tallEmpiricalTail k q) (fun z => ∫ t in Ici z, ρ t) := by
    have hTailEq (z : ℝ) : (∫ t in Ici z, ρ t) = (n : ℝ) / (k : ℝ) - densityCDF ρ z := by
      unfold densityCDF
      have hAdd := integral_add_compl (s := Iic z) measurableSet_Iic hInt
      have hCompl : (∫ t in (Iic z)ᶜ, ρ t) = ∫ t in Ici z, ρ t := by
        rw [compl_Iic]; exact setIntegral_congr_set Ioi_ae_eq_Ici
      rw [hCompl, hMass] at hAdd; linarith only [hAdd]
    have hEmpCard (z : ℝ) :
        tallEmpiricalTail k q z = ((Finset.univ.filter fun i : Fin n => z ≤ q i).card : ℝ) / (k : ℝ) := by
      unfold tallEmpiricalTail; simp
    -- In fact `|tallEmpiricalTail k q z - (∫ t in Ici z, ρ t)| ≤ 1 / k` holds WITHOUT even shifting `z`!
    have hPtClose (z : ℝ) : |tallEmpiricalTail k q z - ∫ t in Ici z, ρ t| ≤ 1 / (k : ℝ) := by
      rw [hTailEq z, hEmpCard z]
      let S := Finset.univ.filter (fun i : Fin n => z ≤ q i)
      let c := S.card
      have hcLe : c ≤ n := by simpa [c] using S.card_le_univ
      -- For `i` with `q i < z`, `densityCDF ρ (q i) ≤ densityCDF ρ z`; for `i` with `z ≤ q i`, `densityCDF ρ z ≤ densityCDF ρ (q i)`!
      -- Specifically, `n - c` particles have `q i < z`, so `c` particles have `z ≤ q i`.
      have hNotCard : (Finset.univ.filter (fun i : Fin n => q i < z)).card = n - c := by
        have hCompl : (Finset.univ.filter fun i : Fin n => q i < z) = Sᶜ := by
          ext i; simp [S, not_le]
        rw [hCompl, Finset.card_compl, Fintype.card_fin]
      -- Lower bound on `densityCDF ρ z`: if `0 < n - c`, then `i₀ := ⟨n - c - 1, _⟩` has `q i₀ < z`
      have hCDFLo : ((n - c : ℕ) : ℝ) / (k : ℝ) - 1 / (k : ℝ) ≤ densityCDF ρ z := by
        by_cases h0 : n - c = 0
        · rw [h0]; simp only [Nat.cast_zero, zero_div, zero_sub]
          have hNNF : 0 ≤ densityCDF ρ z := setIntegral_nonneg measurableSet_Iic fun t _ => hNN t
          linarith [one_div_pos.mpr hkR]
        · have hPos : 0 < n - c := Nat.pos_of_ne_zero h0
          -- Since `Finset.filter (q · < z)` has card `n - c` and `q` is monotone, `q ⟨n - c - 1, _⟩ < z`!
          let i₀ : Fin n := ⟨n - c - 1, by omega⟩
          have hi₀Lt : q i₀ < z := by
            by_contra! hge
            have hSub : Finset.univ.filter (fun i : Fin n => q i < z) ⊆ Finset.univ.filter (fun i : Fin n => i.val < i₀.val) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_contra! hle
              exact not_lt_of_ge (hge.trans (hQMono hle)) hi
            have hCardLe := Finset.card_le_card hSub
            have hCardLt : (Finset.univ.filter (fun i : Fin n => i.val < i₀.val)).card = i₀.val := by
              have hEq : (Finset.univ.filter fun i : Fin n => i.val < i₀.val) =
                  (Finset.range i₀.val).attach.map ⟨fun x => ⟨x.val, lt_trans (Finset.mem_range.mp x.property) i₀.isLt⟩,
                    fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Finset.mem_attach, Function.Embedding.coeFn_mk, true_and, Subtype.exists]
                exact ⟨fun h => ⟨i.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
                  fun ⟨m, hm, hmEq⟩ => by rw [← hmEq]; exact Finset.mem_range.mp hm⟩
              rw [hEq, Finset.card_map, Finset.card_attach, Finset.card_range]
            rw [hNotCard, hCardLt] at hCardLe
            dsimp only [i₀] at hCardLe; omega
          have hF := hMonoF hi₀Lt.le
          rw [(hQProp i₀).2] at hF
          have hi₀Val : (i₀.val : ℝ) = ((n - c : ℕ) : ℝ) - 1 := by
            dsimp only [i₀]; rw [Nat.cast_sub hPos, Nat.cast_one]
          rw [hi₀Val] at hF
          have h1 : ((n - c : ℕ) : ℝ) / (k : ℝ) - 1 / (k : ℝ) ≤ (((n - c : ℕ) : ℝ) - 1 + 1 / 2) / (k : ℝ) := by
            rw [← sub_div]; refine div_le_div_of_nonneg_right (by linarith) hkR.le
          exact h1.trans hF
      -- Upper bound on `densityCDF ρ z`: if `0 < c`, then `i₁ := ⟨n - c, _⟩` has `z ≤ q i₁`
      have hCDFHi : densityCDF ρ z ≤ ((n - c : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
        by_cases h0 : c = 0
        · rw [h0, Nat.sub_zero]
          have hLeM : densityCDF ρ z ≤ (n : ℝ) / (k : ℝ) := by
            by_cases hzR : z ≤ R
            · rw [← hFullR R le_rfl]; exact hMonoF hzR
            · rw [hFullR z (le_of_not_ge hzR)]
          linarith [one_div_pos.mpr hkR]
        · have hPos : 0 < c := Nat.pos_of_ne_zero h0
          let i₁ : Fin n := ⟨n - c, by omega⟩
          have hi₁Ge : z ≤ q i₁ := by
            by_contra! hlt
            have hSub : Finset.univ.filter (fun i : Fin n => i.val ≤ i₁.val) ⊆
                Finset.univ.filter (fun i : Fin n => q i < z) := fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact lt_of_le_of_lt (hQMono hi) hlt
            have hCardLe := Finset.card_le_card hSub
            have hCardI : (Finset.univ.filter (fun i : Fin n => i.val ≤ i₁.val)).card = i₁.val + 1 := by
              have hEq : (Finset.univ.filter fun i : Fin n => i.val ≤ i₁.val) =
                  (Finset.range (i₁.val + 1)).attach.map ⟨fun x => ⟨x.val,
                    Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp x.property)) i₁.isLt⟩,
                    fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Finset.mem_attach, Function.Embedding.coeFn_mk, true_and, Subtype.exists]
                exact ⟨fun h => ⟨i.val, Finset.mem_range.mpr (Nat.lt_succ_of_le h), Fin.ext rfl⟩,
                  fun ⟨m, hm, hmEq⟩ => by
                    have hVal : m = i.val := congrArg Fin.val hmEq
                    rw [← hVal]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩
              rw [hEq, Finset.card_map, Finset.card_attach, Finset.card_range]
            rw [hCardI, hNotCard] at hCardLe
            dsimp only [i₁] at hCardLe; omega
          have hF := hMonoF hi₁Ge
          rw [(hQProp i₁).2] at hF
          have h1 : ((i₁.val : ℝ) + 1 / 2) / (k : ℝ) ≤ ((n - c : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
            rw [← add_div]; refine div_le_div_of_nonneg_right (by dsimp only [i₁]; linarith) hkR.le
          exact hF.trans h1
      have hSubEq : (c : ℝ) / (k : ℝ) - ((n : ℝ) / (k : ℝ) - densityCDF ρ z) =
          densityCDF ρ z - ((n - c : ℕ) : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub hcLe]; ring
      rw [hSubEq, abs_le]
      exact ⟨by linarith only [hCDFLo], by linarith only [hCDFHi]⟩
    intro z
    have hAnt : Antitone (fun u => ∫ t in Ici u, ρ t) := fun u v huv =>
      setIntegral_mono_set hInt.integrableOn (ae_of_all _ hNN) (Filter.Eventually.of_forall (Ici_subset_Ici.mpr huv))
    have hP := abs_le.mp (hPtClose z)
    have h1 := hAnt (show z ≤ z + 1 / (k : ℝ) by linarith [one_div_pos.mpr hkR])
    have h2 := hAnt (show z - 1 / (k : ℝ) ≤ z by linarith [one_div_pos.mpr hkR])
    exact ⟨by linarith only [hP.1, h1], by linarith only [hP.2, h2]⟩
  refine ⟨hQMono, fun i => abs_le.mpr (hQProp i).1, fun i => (hQProp i).2, hTailApp, ?_⟩
  -- `O(2 R L / k)` Riemann–Stieltjes error for ANY `L`-Lipschitz `g : ℝ → E`
  intro E _ _ _ g L hL hgLip
  have hgContOn : ContinuousOn g (Icc (-R) R) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy hxy => ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    refine (hgLip y hy x hx).trans_lt ?_
    rw [Real.norm_eq_abs] at hxy
    have h1 : L * |y - x| < (L + 1) * (ε / (L + 1)) := by
      rcases eq_or_lt_of_le hL with rfl | hLpos
      · simp; positivity
      · calc L * |y - x| < L * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy hLpos
          _ ≤ (L + 1) * (ε / (L + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rwa [mul_div_cancel₀ _ (by linarith : L + 1 ≠ 0)] at h1
  have hIntG : (∫ t : ℝ, (ρ t) • g t) = ∫ t in (-R)..R, (ρ t) • g t := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc]
    congr 1; funext t
    by_cases ht : t ∈ Icc (-R) R
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hGt : R < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rw [lt_abs]; rcases ht with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl h
      rw [hSupp t hGt, zero_smul]
  have hCellInt (i : Fin n) : (∫ t in (a i.val)..(a (i.val + 1)), ρ t) = 1 / (k : ℝ) := by
    have hle : a i.val ≤ a (i.val + 1) := (hQBetween i).1.trans (hQBetween i).2
    rw [← hDiffF _ _ hle, (haCDF (i.val + 1) i.isLt).2, (haCDF i.val i.isLt.le).2]
    push_cast; ring
  have hCellIntegrable (j₁ j₂ : ℕ) (h1 : j₁ ≤ n) (h2 : j₂ ≤ n) (hle : a j₁ ≤ a j₂) :
      IntervalIntegrable (fun t => (ρ t) • g t) volume (a j₁) (a j₂) := by
    have hSub : Icc (a j₁) (a j₂) ⊆ Icc (-R) R :=
      Icc_subset_Icc (haCDF j₁ h1).1.1 (haCDF j₂ h2).1.2
    exact (hCont.continuousOn.smul (hgContOn.mono hSub)).intervalIntegrable_of_Icc hle
  -- Split `∫_{-R}^R` into the sum of cell integrals `∑_{i : Fin n} ∫_{a_i}^{a_{i+1}}`
  have hSplitInt : ∀ m : ℕ, m ≤ n →
      (∫ t in (-R)..(a m), (ρ t) • g t) =
        ∑ i : Fin m, ∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • g t := by
    intro m
    induction m with
    | zero =>
      intro _
      have ha0 : a 0 = -R := by simp [a, densityCellEdge]
      rw [ha0, intervalIntegral.integral_same]; simp
    | succ m ih =>
      intro hm
      have hle1 : -R ≤ a m := (haCDF m (by omega)).1.1
      have hle2 : a m ≤ a (m + 1) := (hQBetween ⟨m, hm⟩).1.trans (hQBetween ⟨m, hm⟩).2
      have hI1 : IntervalIntegrable (fun t => (ρ t) • g t) volume (-R) (a m) := by
        have ha0 : a 0 = -R := by simp [a, densityCellEdge]
        rw [← ha0]; exact hCellIntegrable 0 m (Nat.zero_le _) (by omega) (by rw [ha0]; exact hle1)
      have hI2 : IntervalIntegrable (fun t => (ρ t) • g t) volume (a m) (a (m + 1)) :=
        hCellIntegrable m (m + 1) (by omega) hm hle2
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, ih (by omega), Fin.sum_univ_castSucc]
      rfl
  have hFullSplit : (∫ t in (-R)..R, (ρ t) • g t) =
      ∑ i : Fin n, ∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • g t := by
    by_cases hn0 : n = 0
    · subst hn0
      have hR0 : (∫ t in (-R)..R, (ρ t) • g t) = 0 := by
        have hρ0 : ∀ t, ρ t = 0 := fun t => by
          by_contra hne
          have hPos : 0 < ρ t := lt_of_le_of_ne (hNN t) (Ne.symm hne)
          have hIntPos : 0 < ∫ x, ρ x := integral_pos_of_integrable_nonneg_nonzero hCont hInt hNN hne
          rw [hMass] at hIntPos; simp at hIntPos
        simp [hρ0]
      simp [hR0]
    · have han : a n = R := by simp [a, densityCellEdge, hn0]
      have hS := hSplitInt n le_rfl
      rwa [han] at hS
  rw [hIntG, hFullSplit]
  -- Rewrite each term `(1 / k) • g (q i) - ∫_{a_i}^{a_{i+1}} ρ(t) • g(t)` as `∫_{a_i}^{a_{i+1}} ρ(t) • (g (q i) - g t)`
  have hTermEq (i : Fin n) :
      (1 / (k : ℝ)) • g (q i) - (∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • g t) =
        ∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • (g (q i) - g t) := by
    have hle : a i.val ≤ a (i.val + 1) := (hQBetween i).1.trans (hQBetween i).2
    have hConst : (1 / (k : ℝ)) • g (q i) = ∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • g (q i) := by
      rw [intervalIntegral.integral_smul_const, hCellInt i]
    have hIntConst : IntervalIntegrable (fun t => ρ t • g (q i)) volume (a i.val) (a (i.val + 1)) :=
      (hCont.smul (show Continuous (fun _ : ℝ => g (q i)) from continuous_const)).intervalIntegrable _ _
    rw [hConst, ← intervalIntegral.integral_sub hIntConst
      (hCellIntegrable i.val (i.val + 1) i.isLt.le i.isLt hle)]
    refine intervalIntegral.integral_congr fun t _ => (smul_sub _ _ _).symm
  have hDiffSum : ((1 / (k : ℝ)) • ∑ i : Fin n, g (q i)) -
      (∑ i : Fin n, ∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • g t) =
      ∑ i : Fin n, ∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • (g (q i) - g t) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hTermEq i
  rw [hDiffSum]
  have hEachNorm (i : Fin n) :
      ‖∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • (g (q i) - g t)‖ ≤
        (L * (a (i.val + 1) - a i.val)) * (1 / (k : ℝ)) := by
    have hle : a i.val ≤ a (i.val + 1) := (hQBetween i).1.trans (hQBetween i).2
    have hSub : Icc (a i.val) (a (i.val + 1)) ⊆ Icc (-R) R :=
      Icc_subset_Icc (haCDF i.val i.isLt.le).1.1 (haCDF (i.val + 1) i.isLt).1.2
    have hContDiff : ContinuousOn (fun t => (ρ t) • (g (q i) - g t)) (Icc (a i.val) (a (i.val + 1))) :=
      hCont.continuousOn.smul (continuousOn_const.sub (hgContOn.mono hSub))
    calc ‖∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • (g (q i) - g t)‖
        ≤ ∫ t in (a i.val)..(a (i.val + 1)), ‖(ρ t) • (g (q i) - g t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ t in (a i.val)..(a (i.val + 1)), (L * (a (i.val + 1) - a i.val)) * ρ t := by
          refine intervalIntegral.integral_mono_on hle
            (hContDiff.norm.intervalIntegrable_of_Icc hle)
            ((continuous_const.mul hCont).intervalIntegrable (a i.val) (a (i.val + 1))) fun t ht => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hNN t), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (hNN t)
          have hDist : |q i - t| ≤ a (i.val + 1) - a i.val := by
            rw [abs_le]
            exact ⟨by linarith [(hQBetween i).1, ht.2], by linarith [(hQBetween i).2, ht.1]⟩
          exact (hgLip (q i) (hQProp i).1 t (hSub ht)).trans (mul_le_mul_of_nonneg_left hDist hL)
      _ = (L * (a (i.val + 1) - a i.val)) * (1 / (k : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, hCellInt i]
  have hTele : (∑ i : Fin n, (a (i.val + 1) - a i.val)) ≤ 2 * R := by
    by_cases hn0 : n = 0
    · subst hn0; simp; linarith
    · have hSum : ∀ m : ℕ, (∑ i : Fin m, (a (i.val + 1) - a i.val)) = a m - a 0 := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.coe_castSucc, Fin.val_last, ih]; ring
      rw [hSum n]
      have ha0 : a 0 = -R := by simp [a, densityCellEdge]
      have han : a n = R := by simp [a, densityCellEdge, hn0]
      rw [ha0, han]; linarith
  calc ‖∑ i : Fin n, ∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • (g (q i) - g t)‖
      ≤ ∑ i : Fin n, ‖∫ t in (a i.val)..(a (i.val + 1)), (ρ t) • (g (q i) - g t)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, (L * (a (i.val + 1) - a i.val)) * (1 / (k : ℝ)) :=
        Finset.sum_le_sum fun i _ => hEachNorm i
    _ = (L * (1 / (k : ℝ))) * ∑ i : Fin n, (a (i.val + 1) - a i.val) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (L * (1 / (k : ℝ))) * (2 * R) := mul_le_mul_of_nonneg_left hTele (by positivity)
    _ = 2 * R * L / (k : ℝ) := by ring

end

end AggarwalHuang

