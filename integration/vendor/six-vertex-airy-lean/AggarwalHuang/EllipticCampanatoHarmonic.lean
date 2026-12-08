import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant-Coefficient 2D Elliptic Campanato Engine via Holomorphic Parseval

This module provides the sharp constant-coefficient Campanato decay estimates for
2D elliptic operators `div(diag(1, a₀) ∇w) = 0` on ellipses
`E(p₀, a₀, R) = {(t, y) | (t - t₀)² + a₀⁻¹ (y - y₀)² < R²}`, completely bypassing
Sobolev boundary spaces, Poisson kernels, and subharmonicity:

1. **Holomorphic Parseval on `D(0, R) ⊂ ℂ`**:
   For any `DifferentiableOn ℂ f (Metric.ball 0 R)` and `0 < ρ ≤ r < R`, using
   `DifferentiableOn.hasFPowerSeriesOnBall`, `HasFPowerSeriesOnBall.tendstoUniformlyOn`,
   1D Fourier orthogonality, and `Complex.integral_comp_polarCoord_symm`, we prove:
   - `∫_{D_ρ} ‖f‖² ≤ (ρ / r)² ∫_{D_r} ‖f‖²`
   - `∫_{D_ρ} ‖f - f 0‖² ≤ (ρ / r)⁴ ∫_{D_r} ‖f - f 0‖²`
   - `∫_{D_r} f = (π r²) • f 0` (exact mean-value identity).
2. **Weak Cauchy–Riemann → Mollification → Holomorphic Campanato**:
   For any `(u, w) ∈ L²(D_R)` solving weak div = 0 and weak curl = 0 on `D_R`,
   mollifying with `ContDiffBump` gives pointwise Cauchy–Riemann ⇒ holomorphic ⇒
   both sharp Campanato decays pass to `ε → 0⁺` via Young's `L²` inequality and
   density of `C_c(ℂ)` in `L²(ℂ)`.
3. **Hilbert Orthogonal Projection Split (`exists_ellipticHarmonic_split`)**:
   Rescaling `E(p₀, a₀, R)` to `D(0, R)` and projecting orthogonally onto
   `V₀ = closure {∇ψ : ψ ∈ C^∞_c(D_R)} ⊂ L²(D_R) × L²(D_R)` splits ANY weakly
   curl-free `L²` vector field `(g_t, g_y)` as `g = v + z` where `z ∈ V₀` and `v`
   satisfies both sharp Campanato decays with constant `1`!
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Complex
open scoped BigOperators Topology InnerProductSpace Real ENNReal NNReal Convolution

noncomputable section

/-! ### Part 1: 1D Fourier Orthogonality and Holomorphic Parseval Campanato Decays -/

/-- For any nonzero integer `k`, `∫_{-π}^{π} exp(i k θ) dθ = 0`. -/
lemma intervalIntegral_exp_int_mul_I_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I)) = 0 := by
  let c : ℂ := (k : ℂ) * Complex.I
  have hcNe : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  let F : ℝ → ℂ := fun θ => c⁻¹ * Complex.exp (c * (θ : ℂ))
  have hDeriv (θ : ℝ) : HasDerivAt F (Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I)) θ := by
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (θ : ℂ)) * c) θ :=
      h1.cexp
    have h3 := h2.const_mul c⁻¹
    have hEqD : c⁻¹ * (Complex.exp (c * (θ : ℂ)) * c) = Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) := by
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hcNe, one_mul]
      congr 1; dsimp only [c]; ring
    rwa [hEqD] at h3
  have hCont : Continuous (fun θ : ℝ => Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hDeriv θ) (hCont.intervalIntegrable (-Real.pi) Real.pi)]
  dsimp only [F, c]
  have hExpEq : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) =
      Complex.exp ((k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
    rw [← sub_eq_zero]
    have hDiff : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
        (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hDiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
  rw [hExpEq, sub_self]

/-- Helper: `Complex.exp (θ * I) * star (Complex.exp (θ * I)) = 1` and its power identity. -/
private lemma exp_I_mul_conj_exp_I_pow (θ : ℝ) (n m : ℕ) :
    (Complex.exp ((θ : ℂ) * Complex.I)) ^ n * star ((Complex.exp ((θ : ℂ) * Complex.I)) ^ m) =
      Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Circle Parseval identity for a finite complex polynomial `S(z) = ∑_{n < N} c_n z^n`. -/
lemma poly_parseval_circle (c : ℕ → ℂ) (N : ℕ) {s : ℝ} (_hs : 0 ≤ s) :
    (∫ θ in (-Real.pi)..Real.pi,
      ‖∑ n ∈ Finset.range N, c n * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2) =
    (2 * Real.pi) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * s ^ (2 * n) := by
  -- Express `‖S(s e^{iθ})‖² = Re (S * conj S)` as a double finite sum and integrate termwise!
  have hNormSq (θ : ℝ) :
      ‖∑ n ∈ Finset.range N, c n * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (c n * star (c m) * ((s : ℂ) ^ (n + m)) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    let S := ∑ n ∈ Finset.range N, c n * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n
    have h1 : ‖S‖ ^ 2 = (S * star S).re := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hConjS : star ((s : ℂ) ^ m) = (s : ℂ) ^ m := by
      rw [RCLike.star_def, map_pow, Complex.conj_ofReal]
    rw [mul_pow, mul_pow, star_mul', star_mul', hConjS]
    have hPow : (s : ℂ) ^ n * (s : ℂ) ^ m = (s : ℂ) ^ (n + m) := (pow_add (s : ℂ) n m).symm
    have hExp := exp_I_mul_conj_exp_I_pow θ n m
    calc c n * ((s : ℂ) ^ n * Complex.exp ((θ : ℂ) * Complex.I) ^ n) *
          (star (c m) * ((s : ℂ) ^ m * star (Complex.exp ((θ : ℂ) * Complex.I) ^ m)))
        = (c n * star (c m)) * ((s : ℂ) ^ n * (s : ℂ) ^ m) *
          (Complex.exp ((θ : ℂ) * Complex.I) ^ n * star (Complex.exp ((θ : ℂ) * Complex.I) ^ m)) := by ring
      _ = c n * star (c m) * (s : ℂ) ^ (n + m) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [hPow, hExp]
  simp_rw [hNormSq]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_eq_single n]
      · simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
        have hTerm : (c n * star (c n) * (s : ℂ) ^ (n + n)).re = ‖c n‖ ^ 2 * s ^ (2 * n) := by
          rw [RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq, two_mul]
        rw [hTerm, intervalIntegral.integral_const, smul_eq_mul]
        ring
      · intro m _ hmn
        have hContM : Continuous (fun θ : ℝ => c n * star (c m) * (s : ℂ) ^ (n + m) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by fun_prop
        have hInt : (∫ θ in (-Real.pi)..Real.pi,
            (c n * star (c m) * (s : ℂ) ^ (n + m) *
              Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re) =
            (∫ θ in (-Real.pi)..Real.pi,
              c n * star (c m) * (s : ℂ) ^ (n + m) *
                Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
          exact Complex.reCLM.intervalIntegral_comp_comm (hContM.intervalIntegrable (-Real.pi) Real.pi)
        rw [hInt, intervalIntegral.integral_const_mul,
          intervalIntegral_exp_int_mul_I_eq_zero (sub_ne_zero.mpr (by omega)), mul_zero, Complex.zero_re]
      · intro h; exact absurd hn h
    · intro m _
      exact (show Continuous (fun θ : ℝ => (c n * star (c m) * (s : ℂ) ^ (n + m) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re) by fun_prop).intervalIntegrable (-Real.pi) Real.pi
  · intro n _
    exact (show Continuous (fun θ : ℝ => ∑ m ∈ Finset.range N, (c n * star (c m) * (s : ℂ) ^ (n + m) *
      Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re) by fun_prop).intervalIntegrable (-Real.pi) Real.pi

/-- Circle mean-value identity for a finite complex polynomial `S(z) = ∑_{n < N} c_n z^n`. -/
lemma poly_mean_circle (c : ℕ → ℂ) (N : ℕ) (s : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi,
      ∑ n ∈ Finset.range N, c n * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n) =
    ((2 * Real.pi : ℝ) : ℂ) * (if 0 < N then c 0 else 0) := by
  rw [intervalIntegral.integral_finsetSum]
  · by_cases hN : 0 < N
    · rw [if_pos hN, Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, intervalIntegral.integral_const, Complex.real_smul]
        push_cast; ring
      · intro n _ hn0
        have hEq (θ : ℝ) : c n * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n =
            (c n * (s : ℂ) ^ n) * Complex.exp (((((n : ℤ) : ℂ)) * (θ : ℂ)) * Complex.I) := by
          rw [mul_pow, ← Complex.exp_nat_mul]; simp only [Int.cast_natCast]; ring_nf
        simp_rw [hEq]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral_exp_int_mul_I_eq_zero (Int.natCast_ne_zero.mpr hn0), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr hN)).elim
    · have hN0 : N = 0 := by omega
      subst hN0; simp
  · intro n _
    exact (show Continuous (fun θ : ℝ => c n * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n) by
      fun_prop).intervalIntegrable (-Real.pi) Real.pi

/-- Helper reducing a set integral on `Metric.ball (0 : ℂ) r` (`r > 0`) to polar coordinates
`∫ s in 0..r, s • ∫ θ in (-π)..π, f (s * exp(θ * I))`. -/
lemma setIntegral_ball_zero_complex_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℝ} (hr : 0 < r) {f : ℂ → E} (hf : Continuous f) :
    (∫ z in Metric.ball (0 : ℂ) r, f z) =
    ∫ s in (0 : ℝ)..r, s • ∫ θ in (-Real.pi)..Real.pi, f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hInd : (∫ z in Metric.ball (0 : ℂ) r, f z) = ∫ z, (Metric.ball (0 : ℂ) r).indicator f z :=
    (integral_indicator measurableSet_ball).symm
  rw [hInd, ← Complex.integral_comp_polarCoord_symm]
  have hPolarEq : (∫ p in polarCoord.target,
      p.1 • (Metric.ball (0 : ℂ) r).indicator f (Complex.polarCoord.symm p)) =
      ∫ p in Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    rw [polarCoord_target]
    have hSub : Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
      Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; funext p
    by_cases hp : p ∈ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem (hSub hp), Set.indicator_of_mem hp]
      have hBall : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2
      rw [Set.indicator_of_mem hBall]
      congr 2
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    · rw [Set.indicator_of_notMem hp]
      by_cases hpT : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hpT]
        have hNotBall : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hpT.1]
          intro hLt; exact hp ⟨⟨hpT.1, hLt⟩, hpT.2⟩
        rw [Set.indicator_of_notMem hNotBall, smul_zero]
      · rw [Set.indicator_of_notMem hpT]
  rw [hPolarEq]
  have hContProd : Continuous (fun p : ℝ × ℝ => p.1 • f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) :=
    continuous_fst.smul (hf.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))))
  have hIntProd : IntegrableOn (fun p : ℝ × ℝ => p.1 • f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hContProd.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod ℝ ℝ] at hIntProd ⊢
  rw [setIntegral_prod _ hIntProd]
  have hIooR : (∫ s in Ioo (0 : ℝ) r, ∫ θ in Ioo (-Real.pi) Real.pi,
      s • f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      ∫ s in (0 : ℝ)..r, ∫ θ in (-Real.pi)..Real.pi,
        s • f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le hr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    rw [intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIooR]
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact intervalIntegral.integral_smul s _

/-- Exact `L²` Parseval identity on `Metric.ball (0 : ℂ) r` for a finite complex polynomial. -/
lemma poly_parseval_ball (c : ℕ → ℂ) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ z in Metric.ball (0 : ℂ) r, ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ^ 2) =
    (2 * Real.pi) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n + 2) / ((2 * n + 2 : ℕ) : ℝ) := by
  have hCont : Continuous (fun z : ℂ => ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ^ 2) := by
    fun_prop
  rw [setIntegral_ball_zero_complex_eq_polar hr hCont]
  have hInner : EqOn
      (fun s : ℝ => s • ∫ θ in (-Real.pi)..Real.pi,
        ‖∑ n ∈ Finset.range N, c n * ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2)
      (fun s : ℝ => (2 * Real.pi) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * s ^ (2 * n + 1))
      (uIcc 0 r) := by
    intro s hs
    have hs0 : 0 ≤ s := (Set.uIcc_of_le hr.le ▸ hs).1
    dsimp only
    rw [smul_eq_mul, poly_parseval_circle c N hs0]
    rw [← mul_assoc, mul_comm s (2 * Real.pi), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [pow_succ]; ring
  rw [intervalIntegral.integral_congr hInner, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have h2 : ((2 * n + 1 : ℕ) : ℝ) + 1 = ((2 * n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [h2, mul_div_assoc]
  · intro n _
    exact (show Continuous (fun s : ℝ => ‖c n‖ ^ 2 * s ^ (2 * n + 1)) by fun_prop).intervalIntegrable 0 r

/-- Exact ball mean-value identity for a finite complex polynomial. -/
lemma poly_mean_ball (c : ℕ → ℂ) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ z in Metric.ball (0 : ℂ) r, ∑ n ∈ Finset.range N, c n * z ^ n) =
    ((Real.pi * r ^ 2 : ℝ) : ℂ) * (if 0 < N then c 0 else 0) := by
  have hCont : Continuous (fun z : ℂ => ∑ n ∈ Finset.range N, c n * z ^ n) := by fun_prop
  rw [setIntegral_ball_zero_complex_eq_polar hr hCont]
  simp_rw [poly_mean_circle c N, Complex.real_smul, ← mul_assoc]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hInt : (∫ s in (0 : ℝ)..r, (s : ℂ)) = ((r ^ 2 / 2 : ℝ) : ℂ) := by
    have h1 := Complex.ofRealCLM.intervalIntegral_comp_comm (f := fun s : ℝ => s) (a := 0) (b := r)
      (continuous_id.intervalIntegrable (μ := volume) 0 r)
    simp only [Complex.ofRealCLM_apply] at h1
    rw [h1]
    have h2 : (∫ s in (0 : ℝ)..r, s) = r ^ 2 / 2 := by
      simpa only [pow_one, zero_pow two_ne_zero, sub_zero, Nat.cast_one, one_add_one_eq_two] using
        integral_pow (a := (0 : ℝ)) (b := r) 1
    rw [h2]
  rw [hInt]
  push_cast; ring

set_option maxHeartbeats 1200000 in
/-- **Sharp Holomorphic Parseval Campanato Theorem**:
for ANY `f : ℂ → ℂ` differentiable on `Metric.ball 0 R` and any `0 < ρ ≤ r < R`:
1. `(Mean value)` `∫_{D_r} f = (π r²) * f 0`
2. `(Energy decay)` `∫_{D_ρ} ‖f‖² ≤ (ρ / r)² ∫_{D_r} ‖f‖²`
3. `(Mean-oscillation decay)` `∫_{D_ρ} ‖f - f 0‖² ≤ (ρ / r)⁴ ∫_{D_r} ‖f - f 0‖²`
4. `(Best constant)` for every `c : ℂ`, `∫_{D_r} ‖f - f 0‖² ≤ ∫_{D_r} ‖f - c‖²`. -/
theorem holomorphic_campanato_decays {f : ℂ → ℂ} {R ρ r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrR : r < R) :
    ((∫ z in Metric.ball (0 : ℂ) r, f z) = ((Real.pi * r ^ 2 : ℝ) : ℂ) * f 0) ∧
    ((∫ z in Metric.ball (0 : ℂ) ρ, ‖f z‖ ^ 2) ≤ (ρ / r) ^ 2 * ∫ z in Metric.ball (0 : ℂ) r, ‖f z‖ ^ 2) ∧
    ((∫ z in Metric.ball (0 : ℂ) ρ, ‖f z - f 0‖ ^ 2) ≤
      (ρ / r) ^ 4 * ∫ z in Metric.ball (0 : ℂ) r, ‖f z - f 0‖ ^ 2) ∧
    (∀ c : ℂ, (∫ z in Metric.ball (0 : ℂ) r, ‖f z - f 0‖ ^ 2) ≤
      ∫ z in Metric.ball (0 : ℂ) r, ‖f z - c‖ ^ 2) := by
  have hr : 0 < r := hρ.trans_le hρr
  let r₁ : ℝ≥0 := ⟨(r + R) / 2, by linarith only [hr, hrR]⟩
  have hr₁Pos : 0 < r₁ := by change (0 : ℝ) < (r + R) / 2; linarith only [hr, hrR]
  have hr₁LtR : (r₁ : ℝ) < R := by change (r + R) / 2 < R; linarith only [hrR]
  have hrLtr₁ : r < (r₁ : ℝ) := by change r < (r + R) / 2; linarith only [hrR]
  have hDiffClosed : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r₁) :=
    hf.mono (Metric.closedBall_subset_ball hr₁LtR)
  have hPS := hDiffClosed.hasFPowerSeriesOnBall hr₁Pos
  let p := cauchyPowerSeries f 0 r₁
  let r_nn : ℝ≥0 := ⟨r, hr.le⟩
  have hUnifR : TendstoUniformlyOn (fun N z => p.partialSum N z) f atTop (Metric.ball (0 : ℂ) r) := by
    have h1 := hPS.tendstoUniformlyOn (r' := r_nn) (by exact_mod_cast hrLtr₁)
    simpa only [zero_add, r_nn, p] using! h1
  let c : ℕ → ℂ := fun n => p n (fun _ => 1)
  have hc0 : c 0 = f 0 := by
    have h0 := hPS.coeff_zero (fun _ => 1)
    simpa only [c] using h0
  have hPartialEq (N : ℕ) (z : ℂ) : p.partialSum N z = ∑ n ∈ Finset.range N, c n * z ^ n := by
    unfold FormalMultilinearSeries.partialSum
    refine Finset.sum_congr rfl fun n _ => ?_
    have hSmul : p n (fun _ => z) = (z ^ n) • p n (fun _ => 1) := by
      have := (p n).map_smul_univ (fun _ : Fin n => z) (fun _ : Fin n => (1 : ℂ))
      simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
    rw [hSmul, smul_eq_mul, mul_comm]
  -- Helper: uniform convergence on `ball 0 s` (`s ≤ r`) implies convergence of `∫_{D_s} g_N → ∫_{D_s} g`!
  have hIntTendsto {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (gN : ℕ → ℂ → E) (g : ℂ → E)
      (hContN : ∀ N, Continuous (gN N)) (hContG : ContinuousOn g (Metric.closedBall (0 : ℂ) s))
      (hUnif : TendstoUniformlyOn gN g atTop (Metric.ball (0 : ℂ) s)) :
      Tendsto (fun N => ∫ z in Metric.ball (0 : ℂ) s, gN N z) atTop (𝓝 (∫ z in Metric.ball (0 : ℂ) s, g z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hFin : volume (Metric.ball (0 : ℂ) s) < ⊤ := MeasureTheory.measure_ball_lt_top
    let V := volume.real (Metric.ball (0 : ℂ) s) + 1
    have hVPos : 0 < V := by dsimp only [V]; linarith only [measureReal_nonneg (μ := volume) (s := Metric.ball (0 : ℂ) s)]
    rw [Metric.tendstoUniformlyOn_iff] at hUnif
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hUnif (ε / (2 * V)) (by positivity))
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hInt1 : IntegrableOn (gN N) (Metric.ball (0 : ℂ) s) :=
      ((hContN N).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) s)).mono_set Metric.ball_subset_closedBall
    have hInt2 : IntegrableOn g (Metric.ball (0 : ℂ) s) :=
      (hContG.integrableOn_compact (isCompact_closedBall (0 : ℂ) s)).mono_set Metric.ball_subset_closedBall
    rw [← integral_sub hInt1 hInt2]
    have h1 : ‖∫ z in Metric.ball (0 : ℂ) s, (gN N z - g z)‖ ≤
        ∫ z in Metric.ball (0 : ℂ) s, ‖gN N z - g z‖ := norm_integral_le_integral_norm _
    have h2 : (∫ z in Metric.ball (0 : ℂ) s, ‖gN N z - g z‖) ≤
        ∫ _z in Metric.ball (0 : ℂ) s, (ε / (2 * V)) := by
      refine setIntegral_mono_on (hInt1.sub hInt2).norm (integrableOn_const hFin.ne) measurableSet_ball fun z hz => ?_
      have hD := hN₀ N hN z hz
      rw [dist_comm, dist_eq_norm] at hD
      exact hD.le
    rw [setIntegral_const, smul_eq_mul] at h2
    have h3 : volume.real (Metric.ball (0 : ℂ) s) * (ε / (2 * V)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      dsimp only [V]; nlinarith only [hε, measureReal_nonneg (μ := volume) (s := Metric.ball (0 : ℂ) s)]
    exact (h1.trans h2).trans_lt h3
  have hfContR : ContinuousOn f (Metric.closedBall (0 : ℂ) r) :=
    (hf.mono (Metric.closedBall_subset_ball hrR)).continuousOn
  -- Also uniform convergence of `‖S_N z‖² → ‖f z‖²` and `‖S_N z - c 0‖² → ‖f z - f 0‖²` on `ball 0 r`!
  have hUnifSq (a : ℂ) :
      TendstoUniformlyOn (fun N z => ‖p.partialSum N z - a‖ ^ 2) (fun z => ‖f z - a‖ ^ 2) atTop
        (Metric.ball (0 : ℂ) r) := by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hfContR.sub continuousOn_const).norm).bddAbove
    let M := max B 0 + 1
    have hMPos : 0 < M := by dsimp only [M]; linarith only [le_max_right B 0]
    have hMB (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) : ‖f z - a‖ ≤ M - 1 :=
      (hB ⟨z, Metric.ball_subset_closedBall hz, rfl⟩).trans (by dsimp only [M]; linarith only [le_max_left B 0])
    rw [Metric.tendstoUniformlyOn_iff] at hUnifR ⊢
    intro ε hε
    let δ := min 1 (ε / (4 * M))
    have hδPos : 0 < δ := lt_min zero_lt_one (by positivity)
    filter_upwards [hUnifR δ hδPos] with N hN z hz
    rw [Real.dist_eq]
    have hDiff : ‖p.partialSum N z - a‖ - ‖f z - a‖ ≤ δ ∧ ‖f z - a‖ - ‖p.partialSum N z - a‖ ≤ δ := by
      have hD := hN z hz
      rw [dist_eq_norm] at hD
      have hSub : (f z - a) - (p.partialSum N z - a) = f z - p.partialSum N z := by ring
      have h1 := norm_sub_norm_le (f z - a) (p.partialSum N z - a)
      have h2 := norm_sub_norm_le (p.partialSum N z - a) (f z - a)
      rw [hSub] at h1
      rw [show (p.partialSum N z - a) - (f z - a) = -(f z - p.partialSum N z) by ring, norm_neg] at h2
      exact ⟨h2.trans hD.le, h1.trans hD.le⟩
    have hAbsDiff : |‖f z - a‖ - ‖p.partialSum N z - a‖| ≤ δ := abs_le.mpr ⟨by linarith only [hDiff.1], hDiff.2⟩
    have hSum : |‖f z - a‖ + ‖p.partialSum N z - a‖| ≤ 2 * M := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hLe1 : δ ≤ 1 := min_le_left _ _
      linarith only [hMB z hz, hDiff.1, hLe1]
    have hSqDiff : ‖f z - a‖ ^ 2 - ‖p.partialSum N z - a‖ ^ 2 =
        (‖f z - a‖ - ‖p.partialSum N z - a‖) * (‖f z - a‖ + ‖p.partialSum N z - a‖) := by ring
    rw [hSqDiff, abs_mul]
    refine (mul_le_mul hAbsDiff hSum (abs_nonneg _) hδPos.le).trans_lt ?_
    have hδ2 : δ ≤ ε / (4 * M) := min_le_right _ _
    have h1 : δ * (2 * M) ≤ (ε / (4 * M)) * (2 * M) := mul_le_mul_of_nonneg_right hδ2 (by positivity)
    have h2 : (ε / (4 * M)) * (2 * M) = ε / 2 := by field_simp [hMPos.ne']; ring
    linarith only [h1, h2, hε]
  -- (1) Exact mean-value identity on `ball 0 r`:
  have hMean : (∫ z in Metric.ball (0 : ℂ) r, f z) = ((Real.pi * r ^ 2 : ℝ) : ℂ) * f 0 := by
    have hLim := hIntTendsto hr le_rfl (fun N z => p.partialSum N z) f
      (fun N => by have : (fun z => p.partialSum N z) = fun z => ∑ n ∈ Finset.range N, c n * z ^ n := funext (hPartialEq N); rw [this]; fun_prop)
      hfContR hUnifR
    have hEv : ∀ᶠ N in atTop, (∫ z in Metric.ball (0 : ℂ) r, p.partialSum N z) =
        ((Real.pi * r ^ 2 : ℝ) : ℂ) * f 0 := by
      refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      simp_rw [hPartialEq]
      rw [poly_mean_ball c N hr, if_pos (Nat.succ_le_iff.mp hN), hc0]
    exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hEv.mono fun _ h => h.symm))
  -- (2) Sharp energy decay `(ρ / r)²`:
  have hEnergy : (∫ z in Metric.ball (0 : ℂ) ρ, ‖f z‖ ^ 2) ≤
      (ρ / r) ^ 2 * ∫ z in Metric.ball (0 : ℂ) r, ‖f z‖ ^ 2 := by
    have hCR : ContinuousOn (fun z => ‖f z‖ ^ 2) (Metric.closedBall (0 : ℂ) r) :=
      hfContR.norm.pow 2
    have hCρ : ContinuousOn (fun z => ‖f z‖ ^ 2) (Metric.closedBall (0 : ℂ) ρ) :=
      hCR.mono (Metric.closedBall_subset_closedBall hρr)
    have hLimρ := hIntTendsto hρ hρr (fun N z => ‖p.partialSum N z‖ ^ 2) (fun z => ‖f z‖ ^ 2)
      (fun N => by have : (fun z => ‖p.partialSum N z‖ ^ 2) = fun z => ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ^ 2 := funext (fun z => by rw [hPartialEq]); rw [this]; fun_prop)
      hCρ
      (by simpa only [sub_zero] using (hUnifSq 0).mono (Metric.ball_subset_ball hρr))
    have hLimR := (hIntTendsto hr le_rfl (fun N z => ‖p.partialSum N z‖ ^ 2) (fun z => ‖f z‖ ^ 2)
      (fun N => by have : (fun z => ‖p.partialSum N z‖ ^ 2) = fun z => ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ^ 2 := funext (fun z => by rw [hPartialEq]); rw [this]; fun_prop)
      (hfContR.norm.pow 2)
      (by simpa only [sub_zero] using hUnifSq 0)).const_mul ((ρ / r) ^ 2)
    refine le_of_tendsto_of_tendsto hLimρ hLimR (Eventually.of_forall fun N => ?_)
    simp_rw [hPartialEq]
    rw [poly_parseval_ball c N hρ, poly_parseval_ball c N hr]
    rw [← mul_assoc ((ρ / r) ^ 2) (2 * Real.pi), mul_comm ((ρ / r) ^ 2) (2 * Real.pi), mul_assoc (2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hRatio : ρ ^ (2 * n + 2) ≤ (ρ / r) ^ 2 * r ^ (2 * n + 2) := by
      have hLe1 : (ρ / r) ^ (2 * n) ≤ 1 := pow_le_one₀ (div_nonneg hρ.le hr.le) ((div_le_one hr).mpr hρr)
      have hEq : ρ ^ (2 * n + 2) = (ρ / r) ^ (2 * n) * ((ρ / r) ^ 2 * r ^ (2 * n + 2)) := by
        rw [div_pow, div_pow, pow_add r (2 * n) 2]
        field_simp [hr.ne']; rw [pow_add]
      rw [hEq]
      exact mul_le_of_le_one_left (by positivity) hLe1
    calc ‖c n‖ ^ 2 * ρ ^ (2 * n + 2) / ((2 * n + 2 : ℕ) : ℝ)
        ≤ ‖c n‖ ^ 2 * ((ρ / r) ^ 2 * r ^ (2 * n + 2)) / ((2 * n + 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (sq_nonneg _)) (Nat.cast_nonneg _)
      _ = (ρ / r) ^ 2 * (‖c n‖ ^ 2 * r ^ (2 * n + 2) / ((2 * n + 2 : ℕ) : ℝ)) := by ring
  -- (3) Sharp mean-oscillation decay `(ρ / r)⁴`:
  have hOsc : (∫ z in Metric.ball (0 : ℂ) ρ, ‖f z - f 0‖ ^ 2) ≤
      (ρ / r) ^ 4 * ∫ z in Metric.ball (0 : ℂ) r, ‖f z - f 0‖ ^ 2 := by
    let c' : ℕ → ℂ := fun n => if n = 0 then 0 else c n
    have hSubEq (N : ℕ) (hN : 1 ≤ N) (z : ℂ) :
        p.partialSum N z - f 0 = ∑ n ∈ Finset.range N, c' n * z ^ n := by
      rw [hPartialEq N z, ← hc0]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [c', if_pos rfl, pow_zero, mul_one, add_zero, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [if_neg (Nat.succ_ne_zero n)]
    have hLimρ := hIntTendsto hρ hρr (fun N z => ‖p.partialSum N z - f 0‖ ^ 2) (fun z => ‖f z - f 0‖ ^ 2)
      (fun N => by have : (fun z => ‖p.partialSum N z - f 0‖ ^ 2) = fun z => ‖(∑ n ∈ Finset.range N, c n * z ^ n) - f 0‖ ^ 2 := funext (fun z => by rw [hPartialEq]); rw [this]; fun_prop)
      (((hfContR.mono (Metric.closedBall_subset_closedBall hρr)).sub continuousOn_const).norm.pow 2)
      ((hUnifSq (f 0)).mono (Metric.ball_subset_ball hρr))
    have hLimR := (hIntTendsto hr le_rfl (fun N z => ‖p.partialSum N z - f 0‖ ^ 2) (fun z => ‖f z - f 0‖ ^ 2)
      (fun N => by have : (fun z => ‖p.partialSum N z - f 0‖ ^ 2) = fun z => ‖(∑ n ∈ Finset.range N, c n * z ^ n) - f 0‖ ^ 2 := funext (fun z => by rw [hPartialEq]); rw [this]; fun_prop)
      ((hfContR.sub continuousOn_const).norm.pow 2) (hUnifSq (f 0))).const_mul ((ρ / r) ^ 4)
    refine le_of_tendsto_of_tendsto hLimρ hLimR (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    simp_rw [hSubEq N hN]
    rw [poly_parseval_ball c' N hρ, poly_parseval_ball c' N hr]
    rw [← mul_assoc ((ρ / r) ^ 4) (2 * Real.pi), mul_comm ((ρ / r) ^ 4) (2 * Real.pi), mul_assoc (2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [c']
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hRatio : ρ ^ (2 * n + 2) ≤ (ρ / r) ^ 4 * r ^ (2 * n + 2) := by
        have hLe1 : (ρ / r) ^ (2 * n - 2) ≤ 1 := pow_le_one₀ (div_nonneg hρ.le hr.le) ((div_le_one hr).mpr hρr)
        have hExp : 2 * n + 2 = (2 * n - 2) + 4 := by omega
        have hEq : ρ ^ (2 * n + 2) = (ρ / r) ^ (2 * n - 2) * ((ρ / r) ^ 4 * r ^ (2 * n + 2)) := by
          rw [hExp, div_pow, div_pow, pow_add r (2 * n - 2) 4]
          field_simp [hr.ne']; rw [pow_add]
        rw [hEq]
        exact mul_le_of_le_one_left (by positivity) hLe1
      calc ‖c' n‖ ^ 2 * ρ ^ (2 * n + 2) / ((2 * n + 2 : ℕ) : ℝ)
          ≤ ‖c' n‖ ^ 2 * ((ρ / r) ^ 4 * r ^ (2 * n + 2)) / ((2 * n + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (sq_nonneg _)) (Nat.cast_nonneg _)
        _ = (ρ / r) ^ 4 * (‖c' n‖ ^ 2 * r ^ (2 * n + 2) / ((2 * n + 2 : ℕ) : ℝ)) := by ring
  -- (4) Exact orthogonality `∫_{D_r} ‖f - c‖² = ∫_{D_r} ‖f - f 0‖² + (π r²) ‖f 0 - c‖²`:
  have hBest (a : ℂ) : (∫ z in Metric.ball (0 : ℂ) r, ‖f z - f 0‖ ^ 2) ≤
      ∫ z in Metric.ball (0 : ℂ) r, ‖f z - a‖ ^ 2 := by
    have hExp (z : ℂ) : ‖f z - a‖ ^ 2 =
        (‖f z - f 0‖ ^ 2 + 2 * ((f z - f 0) * star (f 0 - a)).re) + ‖f 0 - a‖ ^ 2 := by
      have hSplit : f z - a = (f z - f 0) + (f 0 - a) := by ring
      rw [hSplit, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, RCLike.star_def]
      ring
    have hInt1 : IntegrableOn (fun z => ‖f z - f 0‖ ^ 2) (Metric.ball (0 : ℂ) r) :=
      (((hfContR.sub continuousOn_const).norm.pow 2).integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set Metric.ball_subset_closedBall
    have hInt2 : IntegrableOn (fun z => 2 * ((f z - f 0) * star (f 0 - a)).re) (Metric.ball (0 : ℂ) r) :=
      ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ((hfContR.sub continuousOn_const).mul continuousOn_const))).integrableOn_compact
        (isCompact_closedBall (0 : ℂ) r)).mono_set Metric.ball_subset_closedBall
    have hInt12 : IntegrableOn (fun z => ‖f z - f 0‖ ^ 2 + 2 * ((f z - f 0) * star (f 0 - a)).re) (Metric.ball (0 : ℂ) r) :=
      hInt1.add hInt2
    have hInt3 : IntegrableOn (fun _ : ℂ => ‖f 0 - a‖ ^ 2) (Metric.ball (0 : ℂ) r) :=
      integrableOn_const MeasureTheory.measure_ball_lt_top.ne
    have hCrossZero : (∫ z in Metric.ball (0 : ℂ) r, ((f z - f 0) * star (f 0 - a)).re) = 0 := by
      have hIntC : IntegrableOn (fun z => (f z - f 0) * star (f 0 - a)) (Metric.ball (0 : ℂ) r) :=
        (((hfContR.sub continuousOn_const).mul continuousOn_const).integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
          Metric.ball_subset_closedBall
      rw [show (∫ z in Metric.ball (0 : ℂ) r, ((f z - f 0) * star (f 0 - a)).re) =
          (∫ z in Metric.ball (0 : ℂ) r, (f z - f 0) * star (f 0 - a)).re from
        Complex.reCLM.integral_comp_comm hIntC]
      rw [integral_mul_const]
      have hFInt : IntegrableOn f (Metric.ball (0 : ℂ) r) :=
        (hfContR.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set Metric.ball_subset_closedBall
      rw [integral_sub hFInt (integrableOn_const MeasureTheory.measure_ball_lt_top.ne),
        hMean, setIntegral_const, Complex.real_smul]
      have hVol : volume.real (Metric.ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
        have hOne := poly_mean_ball (fun _ => (1 : ℂ)) 1 hr
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_lt_one, if_true,
          setIntegral_const, Complex.real_smul] at hOne
        exact_mod_cast hOne
      rw [hVol, sub_self, zero_mul, Complex.zero_re]
    have hEqInt : (∫ z in Metric.ball (0 : ℂ) r, ‖f z - a‖ ^ 2) =
        ∫ z in Metric.ball (0 : ℂ) r, ((‖f z - f 0‖ ^ 2 + 2 * ((f z - f 0) * star (f 0 - a)).re) + ‖f 0 - a‖ ^ 2) :=
      setIntegral_congr_fun measurableSet_ball fun z _ => hExp z
    rw [hEqInt, integral_add hInt12 hInt3, integral_add hInt1 hInt2, integral_const_mul,
      hCrossZero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
  exact ⟨hMean, hEnergy, hOsc, hBest⟩

/-- Volume of a complex disk `Metric.ball (0 : ℂ) r` (`r > 0`) equals `π r²`. -/
lemma volume_real_complex_ball {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
  have hOne := poly_mean_ball (fun _ => (1 : ℂ)) 1 hr
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_lt_one, if_true,
    setIntegral_const, Complex.real_smul] at hOne
  exact_mod_cast hOne

/-! ### Part 2: `L²` Mollifier Convergence and Weak Cauchy–Riemann → Holomorphic Campanato -/

/-- Convenience shorthand for scalar mollification `(φ.normed volume) ⋆ h` on `ℂ`. -/
def complexMollify (φ : ContDiffBump (0 : ℂ)) (h : ℂ → ℝ) : ℂ → ℝ :=
  (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h

set_option maxHeartbeats 1200000 in
/-- Elementary Jensen + Tonelli `L²` contraction for `complexMollify`:
`complexMollify φ h` is in `L²(ℂ)` with `∫ (complexMollify φ h)² ≤ ∫ h²`. -/
lemma complexMollify_L2_contraction (φ : ContDiffBump (0 : ℂ)) {h : ℂ → ℝ}
    (hh : MemLp h 2 volume) :
    MemLp (complexMollify φ h) 2 volume ∧
    (∫ z : ℂ, (complexMollify φ h z) ^ 2) ≤ ∫ z : ℂ, (h z) ^ 2 := by
  let ρ : ℂ → ℝ := φ.normed volume
  have hρNN : ∀ t, 0 ≤ ρ t := fun t => φ.nonneg_normed t
  have hρInt : Integrable ρ volume := φ.integrable_normed
  have hρOne : (∫ t : ℂ, ρ t) = 1 := φ.integral_normed
  have hρCont : Continuous ρ := φ.continuous_normed
  have hρSupp : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρBdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℂ, ρ t ≤ B := by
    obtain ⟨B, hB⟩ := (hρSupp.isCompact.image hρCont).bddAbove
    refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ tsupport ρ
    · exact (hB ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht]; exact le_max_right _ _
  obtain ⟨B, hBNN, hB⟩ := hρBdd
  have hMeasH : AEStronglyMeasurable h volume := hh.aestronglyMeasurable
  have hhSqInt : Integrable (fun z : ℂ => (h z) ^ 2) volume := hh.integrable_sq
  -- Replace `h` by a genuinely measurable a.e.-equal representative `h₀` for Tonelli:
  let h₀ : ℂ → ℝ := hMeasH.mk h
  have hh₀Meas : StronglyMeasurable h₀ := hMeasH.stronglyMeasurable_mk
  have hh₀AE : h =ᵐ[volume] h₀ := hMeasH.ae_eq_mk
  have hh₀SqInt : Integrable (fun z : ℂ => (h₀ z) ^ 2) volume := hhSqInt.congr (hh₀AE.mono fun _ hp => by dsimp only; rw [hp])
  have hMollEq (z : ℂ) : complexMollify φ h z = ∫ t : ℂ, ρ t * h₀ (z - t) := by
    unfold complexMollify MeasureTheory.convolution
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    have hSubAE : (fun t : ℂ => h (z - t)) =ᵐ[volume] (fun t : ℂ => h₀ (z - t)) := by
      have hMp : MeasurePreserving (fun t : ℂ => z - t) volume volume :=
        Measure.measurePreserving_sub_left volume z
      exact hMp.quasiMeasurePreserving.ae_eq_comp hh₀AE
    filter_upwards [hSubAE] with t ht; rw [ht]
  -- Pointwise Jensen inequality: `(∫ ρ t * h₀ (z - t))² ≤ ∫ ρ t * h₀ (z - t)²`!
  have hPointwise (z : ℂ) : (complexMollify φ h z) ^ 2 ≤ ∫ t : ℂ, ρ t * (h₀ (z - t)) ^ 2 := by
    have hShiftSq : Integrable (fun t : ℂ => (h₀ (z - t)) ^ 2) volume := by
      change Integrable ((fun t : ℂ => h₀ t ^ 2) ∘ fun t : ℂ => z - t) volume
      exact (Measure.measurePreserving_sub_left volume z).integrable_comp_of_integrable hh₀SqInt
    have hIntSq : Integrable (fun t : ℂ => ρ t * (h₀ (z - t)) ^ 2) volume :=
      Integrable.mono' (hShiftSq.const_mul B)
        (hρCont.aestronglyMeasurable.mul ((hh₀Meas.comp_measurable (measurable_const.sub measurable_id)).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρNN t) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hB t) (sq_nonneg _))
    have hIntLin : Integrable (fun t : ℂ => ρ t * h₀ (z - t)) volume := by
      refine Integrable.mono' (hρInt.add hIntSq)
        (hρCont.aestronglyMeasurable.mul (hh₀Meas.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρNN t)]
      have hAM : |h₀ (z - t)| ≤ 1 + (h₀ (z - t)) ^ 2 := by
        have h1 : 0 ≤ (|h₀ (z - t)| - 1) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs] at h1; linarith only [h1, abs_nonneg (h₀ (z - t))]
      change ρ t * |h₀ (z - t)| ≤ ρ t + ρ t * (h₀ (z - t)) ^ 2
      nlinarith only [hρNN t, hAM]
    let C := complexMollify φ h z
    have hExp (t : ℂ) : ρ t * (h₀ (z - t) - C) ^ 2 =
        (ρ t * (h₀ (z - t)) ^ 2 - (2 * C) * (ρ t * h₀ (z - t))) + C ^ 2 * ρ t := by ring
    have hNN : 0 ≤ ∫ t : ℂ, ρ t * (h₀ (z - t) - C) ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hρNN t) (sq_nonneg _)
    simp_rw [hExp] at hNN
    have hIntSub : Integrable (fun t : ℂ => ρ t * (h₀ (z - t)) ^ 2 - (2 * C) * (ρ t * h₀ (z - t))) volume :=
      hIntSq.sub (hIntLin.const_mul (2 * C))
    have hIntC2 : Integrable (fun t : ℂ => C ^ 2 * ρ t) volume := hρInt.const_mul (C ^ 2)
    rw [integral_add hIntSub hIntC2,
      integral_sub hIntSq (hIntLin.const_mul (2 * C)), integral_const_mul, integral_const_mul,
      hρOne, mul_one, ← hMollEq z] at hNN
    dsimp only [C] at hNN ⊢
    linarith only [hNN]
  -- Continuity of `complexMollify φ h` (from `HasCompactSupport.continuous_convolution_left`):
  have hContMoll : Continuous (complexMollify φ h) :=
    hρSupp.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρCont (hh.locallyIntegrable one_le_two)
  -- Tonelli bound on `lintegral`:
  have hLIntLe : (∫⁻ z : ℂ, ENNReal.ofReal ((complexMollify φ h z) ^ 2)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal ((h₀ z) ^ 2) := by
    have h1 : (∫⁻ z : ℂ, ENNReal.ofReal ((complexMollify φ h z) ^ 2)) ≤
        ∫⁻ z : ℂ, ∫⁻ t : ℂ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2) := by
      refine lintegral_mono fun z => ?_
      have hShiftSq : Integrable (fun t : ℂ => (h₀ (z - t)) ^ 2) volume :=
        (Measure.measurePreserving_sub_left volume z).integrable_comp_emb (MeasurableEquiv.subLeft z).measurableEmbedding |>.mpr hh₀SqInt
      have hIntSq : Integrable (fun t : ℂ => ρ t * (h₀ (z - t)) ^ 2) volume :=
        Integrable.mono' (hShiftSq.const_mul B)
          (hρCont.aestronglyMeasurable.mul ((hh₀Meas.comp_measurable (measurable_const.sub measurable_id)).pow 2).aestronglyMeasurable)
          (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρNN t) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hB t) (sq_nonneg _))
      calc ENNReal.ofReal ((complexMollify φ h z) ^ 2)
          ≤ ENNReal.ofReal (∫ t : ℂ, ρ t * (h₀ (z - t)) ^ 2) := ENNReal.ofReal_le_ofReal (hPointwise z)
        _ = ∫⁻ t : ℂ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2) :=
            ofReal_integral_eq_lintegral_ofReal hIntSq (Eventually.of_forall fun t => mul_nonneg (hρNN t) (sq_nonneg _))
    have hMeas2 : Measurable (fun p : ℂ × ℂ => ENNReal.ofReal (ρ p.2 * (h₀ (p.1 - p.2)) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hρCont.measurable.comp measurable_snd).mul
        ((hh₀Meas.measurable.comp (measurable_fst.sub measurable_snd)).pow_const 2))
    have hSwap : (∫⁻ z : ℂ, ∫⁻ t : ℂ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2)) =
        ∫⁻ t : ℂ, ∫⁻ z : ℂ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2) :=
      lintegral_lintegral_swap hMeas2.aemeasurable
    have hEval : (∫⁻ t : ℂ, ∫⁻ z : ℂ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2)) =
        ∫⁻ z : ℂ, ENNReal.ofReal ((h₀ z) ^ 2) := by
      have hIn (t : ℂ) : (∫⁻ z : ℂ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2)) =
          ENNReal.ofReal (ρ t) * ∫⁻ z : ℂ, ENNReal.ofReal ((h₀ z) ^ 2) := by
        simp_rw [ENNReal.ofReal_mul (hρNN t)]
        have hM1 : Measurable (fun z : ℂ => ENNReal.ofReal ((h₀ (z - t)) ^ 2)) :=
          ENNReal.measurable_ofReal.comp ((hh₀Meas.measurable.comp (measurable_id.sub measurable_const)).pow_const 2)
        rw [lintegral_const_mul _ hM1]
        congr 1
        exact MeasureTheory.lintegral_sub_right_eq_self (fun z => ENNReal.ofReal ((h₀ z) ^ 2)) t
      simp_rw [hIn]
      have hM2 : Measurable (fun t : ℂ => ENNReal.ofReal (ρ t)) :=
        ENNReal.measurable_ofReal.comp hρCont.measurable
      rw [lintegral_mul_const _ hM2,
        ← ofReal_integral_eq_lintegral_ofReal hρInt (Eventually.of_forall hρNN),
        hρOne, ENNReal.ofReal_one, one_mul]
    exact h1.trans_eq (hSwap.trans hEval)
  -- Deduce `MemLp (complexMollify φ h) 2 volume` and the Bochner integral bound!
  have hh₀Fin : (∫⁻ z : ℂ, ENNReal.ofReal ((h₀ z) ^ 2)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hh₀SqInt (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hMollIntSq : Integrable (fun z : ℂ => (complexMollify φ h z) ^ 2) volume := by
    refine ⟨(hContMoll.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hLIntLe.trans_lt hh₀Fin
  have hMollMemLp : MemLp (complexMollify φ h) 2 volume := by
    rw [memLp_two_iff_integrable_sq hContMoll.aestronglyMeasurable]
    exact hMollIntSq
  refine ⟨hMollMemLp, ?_⟩
  have hL := ofReal_integral_eq_lintegral_ofReal hMollIntSq (Eventually.of_forall fun _ => sq_nonneg _)
  have hR := ofReal_integral_eq_lintegral_ofReal hh₀SqInt (Eventually.of_forall fun _ => sq_nonneg _)
  have hSqEq : (∫ z : ℂ, (h z) ^ 2) = ∫ z : ℂ, (h₀ z) ^ 2 :=
    integral_congr_ae (hh₀AE.mono fun _ hp => by dsimp only; rw [hp])
  rw [hSqEq]
  have hLeENN : ENNReal.ofReal (∫ z : ℂ, (complexMollify φ h z) ^ 2) ≤
      ENNReal.ofReal (∫ z : ℂ, (h₀ z) ^ 2) := by
    rw [hL, hR]; exact hLIntLe
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hLeENN

/-- Strong `L²(ℂ)` convergence of `complexMollify (φ k) h → h` as `(φ k).rOut → 0`. -/
lemma complexMollify_L2_tendsto {φ : ℕ → ContDiffBump (0 : ℂ)}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0))
    {h : ℂ → ℝ} (hh : MemLp h 2 volume) :
    Tendsto (fun k => ∫ z : ℂ, (complexMollify (φ k) h z - h z) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Approximate `h` in `L²(ℂ)` by `g ∈ C_c(ℂ)` with `∫ (h - g)² ≤ ε / 12`!
  let δ_lp : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (ε / 12))
  have hδNe : δ_lp ≠ 0 := by
    simp only [δ_lp, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.mpr (by positivity)
  obtain ⟨g, hgSupp, hgDiff, hgCont, hgLp⟩ := hh.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδNe
  have hgDiffSq : (∫ z : ℂ, (h z - g z) ^ 2) ≤ ε / 12 := by
    have hSubLp : MemLp (h - g) 2 volume := hh.sub hgLp
    have hNorm : ‖hSubLp.toLp (h - g)‖ ≤ Real.sqrt (ε / 12) := by
      rw [Lp.norm_toLp]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgDiff
      simpa only [δ_lp, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using h1
    have hSq : (∫ z : ℂ, (h z - g z) ^ 2) = ‖hSubLp.toLp (h - g)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hSubLp.coeFn_toLp] with z hz
      rw [RCLike.inner_apply, conj_trivial, hz, Pi.sub_apply, sq]
    rw [hSq]
    calc ‖hSubLp.toLp (h - g)‖ ^ 2 ≤ (Real.sqrt (ε / 12)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
      _ = ε / 12 := Real.sq_sqrt (by positivity)
  -- `g` is compactly supported & continuous, hence uniformly continuous with `tsupport g ⊆ ball 0 R_g`!
  obtain ⟨R_g, hRg⟩ := hgSupp.isCompact.isBounded.subset_ball (0 : ℂ)
  let R₁ := max R_g 0 + 1
  have hR₁Pos : 0 < R₁ := by dsimp only [R₁]; linarith only [le_max_right R_g 0]
  have hVolFin : volume (Metric.closedBall (0 : ℂ) (R₁ + 1)) < ⊤ := MeasureTheory.measure_closedBall_lt_top
  let V := volume.real (Metric.closedBall (0 : ℂ) (R₁ + 1)) + 1
  have hVPos : 0 < V := by dsimp only [V]; linarith only [measureReal_nonneg (μ := volume) (s := Metric.closedBall (0 : ℂ) (R₁ + 1))]
  have hUC := hgSupp.uniformContinuous_of_continuous hgCont
  rw [Metric.uniformContinuous_iff] at hUC
  obtain ⟨η, hηPos, hη⟩ := hUC (Real.sqrt (ε / (12 * V))) (Real.sqrt_pos.mpr (by positivity))
  rw [Metric.tendsto_atTop] at hφ
  obtain ⟨N₀, hN₀⟩ := hφ (min 1 η) (lt_min zero_lt_one hηPos)
  refine ⟨N₀, fun k hk => ?_⟩
  have hOutLt : (φ k).rOut < min 1 η := by
    have h1 := hN₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (φ k).rOut_pos] at h1; exact h1
  have hOut1 : (φ k).rOut < 1 := hOutLt.trans_le (min_le_left _ _)
  have hOutη : (φ k).rOut < η := hOutLt.trans_le (min_le_right _ _)
  -- Split `complexMollify (φ k) h - h = complexMollify (φ k) (h - g) + (complexMollify (φ k) g - g) + (g - h)`!
  have hSubMoll (z : ℂ) : complexMollify (φ k) h z - complexMollify (φ k) g z = complexMollify (φ k) (h - g) z := by
    unfold complexMollify MeasureTheory.convolution
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.sub_apply]
    have h1 : Integrable (fun t : ℂ => (φ k).normed volume t * h (z - t)) volume :=
      (φ k).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ k).continuous_normed (hh.locallyIntegrable one_le_two) z
    have h2 : Integrable (fun t : ℂ => (φ k).normed volume t * g (z - t)) volume :=
      (φ k).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ k).continuous_normed (hgLp.locallyIntegrable one_le_two) z
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hTerm1 := (complexMollify_L2_contraction (φ k) (hh.sub hgLp)).2.trans hgDiffSq
  have hTerm2 : (∫ z : ℂ, (complexMollify (φ k) g z - g z) ^ 2) ≤ ε / 12 := by
    have hZeroOut (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) (R₁ + 1)) :
        complexMollify (φ k) g z - g z = 0 := by
      have hDistG : R₁ + 1 < ‖z‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have hgZero (w : ℂ) (hw : w ∈ Metric.ball z (φ k).rOut) : g w = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hwS => ?_
        have h1 : ‖w‖ < R_g := by simpa only [Metric.mem_ball, dist_zero_right] using hRg hwS
        have h2 : ‖w - z‖ < (φ k).rOut := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
        have h3 : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
          calc ‖z‖ = ‖w + (z - w)‖ := by rw [add_sub_cancel]
            _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le w (z - w)
            _ = ‖w‖ + ‖w - z‖ := by rw [norm_sub_rev]
        dsimp only [R₁] at hDistG
        linarith only [h1, h2, h3, hOut1, hDistG, le_max_left R_g 0]
      have hGz : g z = 0 := hgZero z (Metric.mem_ball_self (φ k).rOut_pos)
      have hMz : complexMollify (φ k) g z = 0 := by
        unfold complexMollify
        rw [(φ k).normed_convolution_eq_right (g := g) (fun w hw => by rw [hgZero w hw, hGz]), hGz]
      rw [hMz, hGz, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hZeroOut z hz, zero_pow two_ne_zero]]
    have hPt (z : ℂ) : (complexMollify (φ k) g z - g z) ^ 2 ≤ ε / (12 * V) := by
      have hDist : dist (complexMollify (φ k) g z) (g z) ≤ Real.sqrt (ε / (12 * V)) := by
        unfold complexMollify
        exact (φ k).dist_normed_convolution_le hgCont.aestronglyMeasurable fun w hw => by
          have hwLt : dist w z < η := (Metric.mem_ball.mp hw).trans hOutη
          exact (hη hwLt).le
      rw [Real.dist_eq] at hDist
      calc (complexMollify (φ k) g z - g z) ^ 2 = |complexMollify (φ k) g z - g z| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (ε / (12 * V))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDist 2
        _ = ε / (12 * V) := Real.sq_sqrt (by positivity)
    have hIntDiff : IntegrableOn (fun z => (complexMollify (φ k) g z - g z) ^ 2) (Metric.closedBall (0 : ℂ) (R₁ + 1)) :=
      (((complexMollify_L2_contraction (φ k) hgLp).1.sub hgLp).integrable_sq).integrableOn
    refine (setIntegral_mono_on hIntDiff (integrableOn_const hVolFin.ne) measurableSet_closedBall fun z _ => hPt z).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    dsimp only [V]
    nlinarith only [hε, measureReal_nonneg (μ := volume) (s := Metric.closedBall (0 : ℂ) (R₁ + 1))]
  -- Combine via `(a + b + c)² ≤ 3 (a² + b² + c²)`!
  have hPt3 (z : ℂ) : (complexMollify (φ k) h z - h z) ^ 2 ≤
      3 * (((complexMollify (φ k) (h - g) z) ^ 2 + (complexMollify (φ k) g z - g z) ^ 2) + (h z - g z) ^ 2) := by
    have hSplit : complexMollify (φ k) h z - h z =
        complexMollify (φ k) (h - g) z + (complexMollify (φ k) g z - g z) - (h z - g z) := by
      rw [← hSubMoll z]; ring
    rw [hSplit]
    nlinarith only [sq_nonneg (complexMollify (φ k) (h - g) z - (complexMollify (φ k) g z - g z)),
      sq_nonneg (complexMollify (φ k) (h - g) z + (h z - g z)),
      sq_nonneg ((complexMollify (φ k) g z - g z) + (h z - g z))]
  have hI0 : Integrable (fun z : ℂ => (complexMollify (φ k) h z - h z) ^ 2) volume :=
    ((complexMollify_L2_contraction (φ k) hh).1.sub hh).integrable_sq
  have hI1 : Integrable (fun z : ℂ => (complexMollify (φ k) (h - g) z) ^ 2) volume :=
    (complexMollify_L2_contraction (φ k) (hh.sub hgLp)).1.integrable_sq
  have hI2 : Integrable (fun z : ℂ => (complexMollify (φ k) g z - g z) ^ 2) volume :=
    ((complexMollify_L2_contraction (φ k) hgLp).1.sub hgLp).integrable_sq
  have hI3 : Integrable (fun z : ℂ => (h z - g z) ^ 2) volume := (hh.sub hgLp).integrable_sq
  have hI12 : Integrable (fun z : ℂ => (complexMollify (φ k) (h - g) z) ^ 2 + (complexMollify (φ k) g z - g z) ^ 2) volume :=
    hI1.add hI2
  have hI123 : Integrable (fun z : ℂ => ((complexMollify (φ k) (h - g) z) ^ 2 + (complexMollify (φ k) g z - g z) ^ 2) + (h z - g z) ^ 2) volume :=
    hI12.add hI3
  have hSumLe : (∫ z : ℂ, (complexMollify (φ k) h z - h z) ^ 2) ≤ 3 * (ε / 12 + ε / 12 + ε / 12) := by
    refine (integral_mono hI0 (hI123.const_mul 3) hPt3).trans ?_
    rw [integral_const_mul, integral_add hI12 hI3, integral_add hI1 hI2]
    linarith only [hTerm1, hTerm2, hgDiffSq]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith only [hSumLe, hε]

/-- **Weak Cauchy–Riemann → Holomorphic Mollifier**:
if `u, w : ℂ → ℝ` are in `L²(ℂ)` and satisfy weak div = 0 and weak curl = 0 on `Metric.ball 0 R`,
then for any `φ : ContDiffBump (0 : ℂ)` with `φ.rOut < R`,
`z ↦ complexMollify φ u z - I * complexMollify φ w z` is complex-differentiable on
`Metric.ball 0 (R - φ.rOut)`. -/
theorem weak_cauchyRiemann_mollifier_differentiableOn {R : ℝ} {u w : ℂ → ℝ}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (hDiv : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (u ζ * fderiv ℝ ψ ζ 1 + w ζ * fderiv ℝ ψ ζ Complex.I)) = 0)
    (hCurl : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (u ζ * fderiv ℝ ψ ζ Complex.I - w ζ * fderiv ℝ ψ ζ 1)) = 0)
    (φ : ContDiffBump (0 : ℂ)) (hφR : φ.rOut < R) :
    DifferentiableOn ℂ (fun z : ℂ => (complexMollify φ u z : ℂ) - (complexMollify φ w z : ℂ) * Complex.I)
      (Metric.ball (0 : ℂ) (R - φ.rOut)) := by
  let ρ : ℂ → ℝ := φ.normed volume
  have hρSmooth : ContDiff ℝ (⊤ : ℕ∞) ρ := φ.contDiff_normed
  have hρSupp : HasCompactSupport ρ := φ.hasCompactSupport_normed
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hzNorm : ‖z‖ < R - φ.rOut := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  -- Compute real Fréchet derivatives of `complexMollify φ u` and `complexMollify φ w` at `z`!
  have hdU : HasFDerivAt (complexMollify φ u)
      ((fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ, volume] u) z) z :=
    hρSupp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρSmooth.of_le (by simp))
      (hu.locallyIntegrable one_le_two) z
  have hdW : HasFDerivAt (complexMollify φ w)
      ((fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ, volume] w) z) z :=
    hρSupp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρSmooth.of_le (by simp))
      (hw.locallyIntegrable one_le_two) z
  let dU := (fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ, volume] u) z
  let dW := (fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ, volume] w) z
  -- Test function `ψ_z(ζ) := ρ (z - ζ)` is `C^∞_c(ball 0 R)`!
  let ψ : ℂ → ℝ := fun ζ => ρ (z - ζ)
  have hψSmooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hρSmooth.comp (contDiff_const.sub contDiff_id)
  have hψSub : tsupport ψ ⊆ Metric.ball (0 : ℂ) R := by
    have hSuppEq : tsupport ψ ⊆ Metric.closedBall z φ.rOut := by
      refine closure_minimal (fun ζ hζ => ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      have hMem : z - ζ ∈ tsupport ρ := subset_tsupport ρ hζ
      rw [φ.tsupport_normed_eq (μ := volume), Metric.mem_closedBall, dist_zero_right] at hMem
      exact hMem
    refine hSuppEq.trans fun ζ hζ => ?_
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖ζ - z‖ ≤ φ.rOut := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hζ
    have h2 : ‖ζ‖ ≤ ‖ζ - z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (ζ - z) z
    linarith only [h1, h2, hzNorm]
  have hψSupp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z φ.rOut) (subset_tsupport ψ |>.trans (by
      refine closure_minimal (fun ζ hζ => ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      have hMem : z - ζ ∈ tsupport ρ := subset_tsupport ρ hζ
      rw [φ.tsupport_normed_eq (μ := volume), Metric.mem_closedBall, dist_zero_right] at hMem
      exact hMem))
  -- Relate `dU v` and `dW v` to `-∫ g ζ * fderiv ℝ ψ ζ v`!
  have hDerivVal {g : ℂ → ℝ} (hg : MemLp g 2 volume) (v : ℂ) :
      ((fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ, volume] g) z) v =
      -(∫ ζ : ℂ, g ζ * fderiv ℝ ψ ζ v) := by
    have hIntConv : Integrable (fun t : ℂ => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ) (fderiv ℝ ρ t) (g (z - t))) volume := by
      have hSuppF : HasCompactSupport (fderiv ℝ ρ) := hρSupp.fderiv ℝ
      have hContF : Continuous (fderiv ℝ ρ) := hρSmooth.continuous_fderiv (by simp)
      obtain ⟨BF, hBF⟩ := (hSuppF.isCompact.image hContF.norm).bddAbove
      let B := max BF 0
      have hBNN : 0 ≤ B := le_max_right BF 0
      have hFBd (t : ℂ) : ‖fderiv ℝ ρ t‖ ≤ B := by
        by_cases ht : t ∈ tsupport (fderiv ℝ ρ)
        · exact (hBF ⟨t, ht, rfl⟩).trans (le_max_left BF 0)
        · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]; exact hBNN
      have hShiftLp : MemLp (fun t : ℂ => g (z - t)) 2 volume :=
        hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume z)
      haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) φ.rOut)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_closedBall_lt_top⟩
      have hDom : Integrable (fun t : ℂ => B * (Metric.closedBall (0 : ℂ) φ.rOut).indicator (fun w => ‖g (z - w)‖) t) volume :=
        ((integrable_indicator_iff measurableSet_closedBall).mpr ((hShiftLp.restrict _).integrable one_le_two).norm).const_mul B
      have hFunEq : (fun t : ℂ => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ) (fderiv ℝ ρ t) (g (z - t))) =
          fun t : ℂ => g (z - t) • fderiv ℝ ρ t := by
        funext t; ext w
        simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
      rw [hFunEq]
      refine Integrable.mono' hDom (hShiftLp.aestronglyMeasurable.smul hContF.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, mul_comm]
      by_cases ht : t ∈ Metric.closedBall (0 : ℂ) φ.rOut
      · rw [Set.indicator_of_mem ht]
        exact mul_le_mul_of_nonneg_right (hFBd t) (norm_nonneg _)
      · rw [Set.indicator_of_notMem ht, mul_zero]
        have hNot : t ∉ tsupport (fderiv ℝ ρ) := fun h => by
          have h1 : t ∈ tsupport ρ := tsupport_fderiv_subset ℝ h
          rw [φ.tsupport_normed_eq (μ := volume)] at h1; exact ht h1
        have h0 : fderiv ℝ ρ t = 0 := image_eq_zero_of_notMem_tsupport hNot
        simp only [h0, norm_zero, zero_mul, le_rfl]
    have hEval := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hIntConv
    rw [convolution_def]
    change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t : ℂ, ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ) (fderiv ℝ ρ t) (g (z - t))) = _
    rw [← hEval]
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℂ => fderiv ℝ ρ t v * g (z - t)) volume z]
    simp only [sub_sub_cancel]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    have hChain : fderiv ℝ ψ ζ v = -(fderiv ℝ ρ (z - ζ) v) := by
      have h1 : HasFDerivAt (fun w : ℂ => z - w) (-ContinuousLinearMap.id ℝ ℂ) ζ := by
        simpa only [zero_sub, Pi.sub_apply, id_eq] using! (hasFDerivAt_const z ζ).sub (hasFDerivAt_id (𝕜 := ℝ) ζ)
      have h2 := ((hρSmooth.differentiable (by simp) (z - ζ)).hasFDerivAt.comp ζ h1).fderiv
      change fderiv ℝ ψ ζ = (fderiv ℝ ρ (z - ζ)).comp (-ContinuousLinearMap.id ℝ ℂ) at h2
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply, map_neg]
    dsimp only; rw [hChain]; ring
  -- Deduce Cauchy–Riemann: `dU 1 + dW I = 0` and `dU I - dW 1 = 0`!
  have hCR1 : dU 1 + dW Complex.I = 0 := by
    dsimp only [dU, dW]
    rw [hDerivVal hu 1, hDerivVal hw Complex.I]
    have hInt1 : Integrable (fun ζ : ℂ => u ζ * fderiv ℝ ψ ζ 1) volume := by
      have hC : Continuous (fun ζ : ℂ => fderiv ℝ ψ ζ 1) := (hψSmooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hS : HasCompactSupport (fun ζ : ℂ => fderiv ℝ ψ ζ 1) :=
        HasCompactSupport.of_support_subset_isCompact hψSupp.isCompact fun ζ hζ => by
          by_contra hNot; apply hζ
          have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hNot (tsupport_fderiv_subset ℝ h))
          simp [h0]
      exact hu.integrable_mul (show MemLp _ 2 volume from hC.memLp_of_hasCompactSupport hS)
    have hInt2 : Integrable (fun ζ : ℂ => w ζ * fderiv ℝ ψ ζ Complex.I) volume := by
      have hC : Continuous (fun ζ : ℂ => fderiv ℝ ψ ζ Complex.I) := (hψSmooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hS : HasCompactSupport (fun ζ : ℂ => fderiv ℝ ψ ζ Complex.I) :=
        HasCompactSupport.of_support_subset_isCompact hψSupp.isCompact fun ζ hζ => by
          by_contra hNot; apply hζ
          have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hNot (tsupport_fderiv_subset ℝ h))
          simp [h0]
      exact hw.integrable_mul (show MemLp _ 2 volume from hC.memLp_of_hasCompactSupport hS)
    rw [← neg_add, ← integral_add hInt1 hInt2, hDiv ψ hψSmooth hψSupp hψSub, neg_zero]
  have hCR2 : dU Complex.I - dW 1 = 0 := by
    dsimp only [dU, dW]
    rw [hDerivVal hu Complex.I, hDerivVal hw 1]
    have hInt1 : Integrable (fun ζ : ℂ => u ζ * fderiv ℝ ψ ζ Complex.I) volume := by
      have hC : Continuous (fun ζ : ℂ => fderiv ℝ ψ ζ Complex.I) := (hψSmooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hS : HasCompactSupport (fun ζ : ℂ => fderiv ℝ ψ ζ Complex.I) :=
        HasCompactSupport.of_support_subset_isCompact hψSupp.isCompact fun ζ hζ => by
          by_contra hNot; apply hζ
          have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hNot (tsupport_fderiv_subset ℝ h))
          simp [h0]
      exact hu.integrable_mul (show MemLp _ 2 volume from hC.memLp_of_hasCompactSupport hS)
    have hInt2 : Integrable (fun ζ : ℂ => w ζ * fderiv ℝ ψ ζ 1) volume := by
      have hC : Continuous (fun ζ : ℂ => fderiv ℝ ψ ζ 1) := (hψSmooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hS : HasCompactSupport (fun ζ : ℂ => fderiv ℝ ψ ζ 1) :=
        HasCompactSupport.of_support_subset_isCompact hψSupp.isCompact fun ζ hζ => by
          by_contra hNot; apply hζ
          have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hNot (tsupport_fderiv_subset ℝ h))
          simp [h0]
      exact hw.integrable_mul (show MemLp _ 2 volume from hC.memLp_of_hasCompactSupport hS)
    have hSub : -(∫ ζ : ℂ, u ζ * fderiv ℝ ψ ζ Complex.I) - -(∫ ζ : ℂ, w ζ * fderiv ℝ ψ ζ 1) =
        -(∫ ζ : ℂ, (u ζ * fderiv ℝ ψ ζ Complex.I - w ζ * fderiv ℝ ψ ζ 1)) := by
      rw [integral_sub hInt1 hInt2]; ring
    rw [hSub, hCurl ψ hψSmooth hψSupp hψSub, neg_zero]
  -- Assemble complex differentiability of `F(ζ) = u_ε(ζ) - I * w_ε(ζ)` at `z` with derivative `c = dU 1 - I * dW 1`!
  let F : ℂ → ℂ := fun ζ => (complexMollify φ u ζ : ℂ) - (complexMollify φ w ζ : ℂ) * Complex.I
  let c : ℂ := (dU 1 : ℂ) - (dW 1 : ℂ) * Complex.I
  have hFReal : HasFDerivAt F
      (Complex.ofRealCLM.comp dU - Complex.I • (Complex.ofRealCLM.comp dW)) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hdU).sub ((Complex.ofRealCLM.hasFDerivAt.comp z hdW).mul_const Complex.I)
  have hLinEq (h : ℂ) :
      (Complex.ofRealCLM.comp dU - Complex.I • (Complex.ofRealCLM.comp dW)) h = c * h := by
    have hhSplit : h = h.re • (1 : ℂ) + h.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    have hU : dU h = h.re * dU 1 + h.im * dU Complex.I := by
      conv_lhs => rw [hhSplit]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hW : dW h = h.re * dW 1 + h.im * dW Complex.I := by
      conv_lhs => rw [hhSplit]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : dW Complex.I = -(dU 1) := by linarith only [hCR1]
    have h2 : dU Complex.I = dW 1 := by linarith only [hCR2]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [hU, hW, h1, h2]
    dsimp only [c]
    have hReIm : h = (h.re : ℂ) + (h.im : ℂ) * Complex.I := (Complex.re_add_im h).symm
    conv_rhs => rw [hReIm]
    push_cast
    linear_combination ((h.im : ℂ) * (dW 1 : ℂ)) * Complex.I_sq
  have hHasDeriv : HasDerivAt F c z := by
    rw [hasDerivAt_iff_isLittleO]
    have hLO := hFReal.isLittleO
    refine hLO.congr' (Eventually.of_forall fun ζ => ?_) EventuallyEq.rfl
    dsimp only
    rw [hLinEq (ζ - z), smul_eq_mul]
    ring
  exact hHasDeriv.differentiableAt

/-- Helper: global `L²(ℂ)` convergence `∫_ℂ (g_k - g)² → 0` implies `L²`-norm and mean
convergence on every finite disk `Metric.ball (0 : ℂ) t`. -/
private lemma l2_ball_tendsto_of_global {t : ℝ} {g : ℂ → ℝ} (hg : MemLp g 2 volume)
    (g_k : ℕ → ℂ → ℝ) (hg_k : ∀ k, MemLp (g_k k) 2 volume)
    (hLim : Tendsto (fun k => ∫ z : ℂ, (g_k k z - g z) ^ 2) atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun k => ∫ z in Metric.ball (0 : ℂ) t, (g_k k z - a) ^ 2) atTop
      (𝓝 (∫ z in Metric.ball (0 : ℂ) t, (g z - a) ^ 2)) ∧
    Tendsto (fun k => ∫ z in Metric.ball (0 : ℂ) t, g_k k z) atTop
      (𝓝 (∫ z in Metric.ball (0 : ℂ) t, g z)) := by
  have hFin : volume (Metric.ball (0 : ℂ) t) < ⊤ := MeasureTheory.measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hFin⟩
  have hDiffBall : Tendsto (fun k => ∫ z in Metric.ball (0 : ℂ) t, (g_k k z - g z) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
      (fun k => setIntegral_le_integral ((hg_k k).sub hg).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _))
      hLim
  have hLpA : MemLp (fun z : ℂ => g z - a) 2 (volume.restrict (Metric.ball (0 : ℂ) t)) :=
    (hg.restrict _).sub (memLp_const a)
  have hLpkA (k : ℕ) : MemLp (fun z : ℂ => g_k k z - a) 2 (volume.restrict (Metric.ball (0 : ℂ) t)) :=
    ((hg_k k).restrict _).sub (memLp_const a)
  have hNormSq {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : ℂ) t))) :
      ‖hf.toLp f‖ ^ 2 = ∫ z in Metric.ball (0 : ℂ) t, (f z) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [RCLike.inner_apply, conj_trivial, hz, sq]
  have hDistZero : Tendsto (fun k => ‖(hLpkA k).toLp (fun z => g_k k z - a) - hLpA.toLp (fun z => g z - a)‖) atTop (𝓝 0) := by
    have hEq (k : ℕ) : ‖(hLpkA k).toLp (fun z => g_k k z - a) - hLpA.toLp (fun z => g z - a)‖ =
        Real.sqrt (∫ z in Metric.ball (0 : ℂ) t, (g_k k z - g z) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hLpkA k).toLp _) (hLpA.toLp _), (hLpkA k).coeFn_toLp, hLpA.coeFn_toLp] with z hs1 hs2 hs3
      rw [hs1, Pi.sub_apply, hs2, hs3, RCLike.inner_apply, conj_trivial, ← sq]; ring_nf
    simp_rw [hEq]
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hDiffBall
  have hNormConv : Tendsto (fun k => ‖(hLpkA k).toLp (fun z => g_k k z - a)‖) atTop
      (𝓝 ‖hLpA.toLp (fun z => g z - a)‖) := by
    rw [Metric.tendsto_atTop] at hDistZero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hDistZero ε hε
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans_lt h1
  constructor
  · have hSqConv := hNormConv.pow 2
    simpa only [hNormSq] using hSqConv
  · have hOneLp : MemLp (fun _ : ℂ => (1 : ℝ)) 2 (volume.restrict (Metric.ball (0 : ℂ) t)) := memLp_const 1
    have hIntDiff (k : ℕ) : (∫ z in Metric.ball (0 : ℂ) t, g_k k z) - (∫ z in Metric.ball (0 : ℂ) t, g z) =
        ⟪hOneLp.toLp (fun _ => 1), (hLpkA k).toLp (fun z => g_k k z - a) - hLpA.toLp (fun z => g z - a)⟫_ℝ := by
      rw [L2.inner_def, ← integral_sub (((hg_k k).restrict _).integrable one_le_two) ((hg.restrict _).integrable one_le_two)]
      refine integral_congr_ae ?_
      filter_upwards [hOneLp.coeFn_toLp, Lp.coeFn_sub ((hLpkA k).toLp _) (hLpA.toLp _),
        (hLpkA k).coeFn_toLp, hLpA.coeFn_toLp] with z h1 hs1 hs2 hs3
      rw [hs1, Pi.sub_apply, hs2, hs3, h1, RCLike.inner_apply, conj_trivial]; ring
    have hZero : Tendsto (fun k => (∫ z in Metric.ball (0 : ℂ) t, g_k k z) - (∫ z in Metric.ball (0 : ℂ) t, g z)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hMul : Tendsto (fun k => ‖hOneLp.toLp (fun _ => 1)‖ * ‖(hLpkA k).toLp (fun z => g_k k z - a) - hLpA.toLp (fun z => g z - a)‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hDistZero.const_mul ‖hOneLp.toLp (fun _ => 1)‖
      rw [Metric.tendsto_atTop] at hMul
      obtain ⟨N, hN⟩ := hMul ε hε
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, hIntDiff k]
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
      exact (abs_real_inner_le_norm _ _).trans_lt h1
    simpa only [sub_add_cancel, zero_add] using hZero.add (tendsto_const_nhds (x := ∫ z in Metric.ball (0 : ℂ) t, g z))

set_option maxHeartbeats 600000 in
/-- **Weak Cauchy–Riemann Sharp Campanato Decays on `D(0, R)`**:
if `u, w : ℂ → ℝ` are in `L²(Metric.ball 0 R)` and satisfy weak div = 0 and weak curl = 0 on `D(0, R)`,
then for EVERY `0 < ρ ≤ R` and EVERY constants `c₁, c₂ : ℝ`, letting
`u_ρ := (π ρ²)⁻¹ ∫_{D_ρ} u`, `w_ρ := (π ρ²)⁻¹ ∫_{D_ρ} w`:
1. `∫_{D_ρ} (u² + w²) ≤ (ρ / R)² ∫_{D_R} (u² + w²)`
2. `∫_{D_ρ} ((u - u_ρ)² + (w - w_ρ)²) ≤ (ρ / R)⁴ ∫_{D_R} ((u - c₁)² + (w - c₂)²)`. -/
theorem weak_cauchyRiemann_campanato_decays {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {u w : ℂ → ℝ} (hu : MemLp u 2 (volume.restrict (Metric.ball (0 : ℂ) R)))
    (hw : MemLp w 2 (volume.restrict (Metric.ball (0 : ℂ) R)))
    (hDiv : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (u ζ * fderiv ℝ ψ ζ 1 + w ζ * fderiv ℝ ψ ζ Complex.I)) = 0)
    (hCurl : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (u ζ * fderiv ℝ ψ ζ Complex.I - w ζ * fderiv ℝ ψ ζ 1)) = 0) :
    let u_avg : ℝ := (Real.pi * ρ ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) ρ, u z
    let w_avg : ℝ := (Real.pi * ρ ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) ρ, w z
    ((∫ z in Metric.ball (0 : ℂ) ρ, ((u z) ^ 2 + (w z) ^ 2)) ≤
      (ρ / R) ^ 2 * ∫ z in Metric.ball (0 : ℂ) R, ((u z) ^ 2 + (w z) ^ 2)) ∧
    (∀ c₁ c₂ : ℝ,
      (∫ z in Metric.ball (0 : ℂ) ρ, ((u z - u_avg) ^ 2 + (w z - w_avg) ^ 2)) ≤
      (ρ / R) ^ 4 * ∫ z in Metric.ball (0 : ℂ) R, ((u z - c₁) ^ 2 + (w z - c₂) ^ 2)) := by
  intro u_avg w_avg
  have hR : 0 < R := hρ.trans_le hρR
  -- First prove for any `0 < ρ' ≤ r < R`, then take `r → R⁻` and `ρ' → ρ⁻`!
  -- Extend `u, w` by `0` outside `ball 0 R` so `u₀, w₀ ∈ L²(volume)`:
  let u₀ : ℂ → ℝ := (Metric.ball (0 : ℂ) R).indicator u
  let w₀ : ℂ → ℝ := (Metric.ball (0 : ℂ) R).indicator w
  have hu₀ : MemLp u₀ 2 volume := (memLp_indicator_iff_restrict (measurableSet_ball.nullMeasurableSet)).mpr hu
  have hw₀ : MemLp w₀ 2 volume := (memLp_indicator_iff_restrict (measurableSet_ball.nullMeasurableSet)).mpr hw
  have hDiv₀ : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (u₀ ζ * fderiv ℝ ψ ζ 1 + w₀ ζ * fderiv ℝ ψ ζ Complex.I)) = 0 := by
    intro ψ hψ hSupp hSub
    rw [← hDiv ψ hψ hSupp hSub]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) R
    · simp only [u₀, w₀, Set.indicator_of_mem hζ]
    · have hNot : ζ ∉ tsupport ψ := fun h => hζ (hSub h)
      have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
      simp [h0]
  have hCurl₀ : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (u₀ ζ * fderiv ℝ ψ ζ Complex.I - w₀ ζ * fderiv ℝ ψ ζ 1)) = 0 := by
    intro ψ hψ hSupp hSub
    rw [← hCurl ψ hψ hSupp hSub]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) R
    · simp only [u₀, w₀, Set.indicator_of_mem hζ]
    · have hNot : ζ ∉ tsupport ψ := fun h => hζ (hSub h)
      have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
      simp [h0]
  -- Helper: given `0 < s ≤ r < R`, passing `k → ∞` along bumps with `rOut k = (R - r) / (k + 2)`!
  have hStrict (s r : ℝ) (hs : 0 < s) (hsr : s ≤ r) (hrR : r < R) :
      let us_avg : ℝ := (Real.pi * s ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) s, u z
      let ws_avg : ℝ := (Real.pi * s ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) s, w z
      ((∫ z in Metric.ball (0 : ℂ) s, ((u z) ^ 2 + (w z) ^ 2)) ≤
        (s / r) ^ 2 * ∫ z in Metric.ball (0 : ℂ) r, ((u z) ^ 2 + (w z) ^ 2)) ∧
      (∀ c₁ c₂ : ℝ,
        (∫ z in Metric.ball (0 : ℂ) s, ((u z - us_avg) ^ 2 + (w z - ws_avg) ^ 2)) ≤
        (s / r) ^ 4 * ∫ z in Metric.ball (0 : ℂ) r, ((u z - c₁) ^ 2 + (w z - c₂) ^ 2)) := by
    intro us_avg ws_avg
    have hr : 0 < r := hs.trans_le hsr
    let δ := R - r
    have hδPos : 0 < δ := sub_pos.mpr hrR
    let φ : ℕ → ContDiffBump (0 : ℂ) := fun k =>
      { rIn := δ / (2 * ((k + 2 : ℕ) : ℝ))
        rOut := δ / ((k + 2 : ℕ) : ℝ)
        rIn_pos := by positivity
        rIn_lt_rOut := by
          have hkPos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have : δ / (2 * ((k + 2 : ℕ) : ℝ)) = (δ / ((k + 2 : ℕ) : ℝ)) / 2 := by ring
          rw [this]; exact half_lt_self (div_pos hδPos hkPos) }
    have hφZero : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp h1).const_mul δ |>.congr fun k => by
        dsimp only [φ, Function.comp_apply]; ring
    let u_k (k : ℕ) : ℂ → ℝ := complexMollify (φ k) u₀
    let w_k (k : ℕ) : ℂ → ℝ := complexMollify (φ k) w₀
    let f_k (k : ℕ) : ℂ → ℂ := fun z => (u_k k z : ℂ) - (w_k k z : ℂ) * Complex.I
    have huL2 := complexMollify_L2_tendsto hφZero hu₀
    have hwL2 := complexMollify_L2_tendsto hφZero hw₀
    have hukLp (k : ℕ) : MemLp (u_k k) 2 volume := (complexMollify_L2_contraction (φ k) hu₀).1
    have hwkLp (k : ℕ) : MemLp (w_k k) 2 volume := (complexMollify_L2_contraction (φ k) hw₀).1
    -- Helper: if `∫_ℂ (g_k - g)² → 0`, then on any ball `B_t ⊆ B_R`, `∫_{B_t} (g_k - a)² → ∫_{B_t} (g - a)²` and `∫_{B_t} g_k → ∫_{B_t} g`!
    have hBallConv {t : ℝ} (_htR : t ≤ R) {g : ℂ → ℝ} (hg : MemLp g 2 volume)
        (g_k : ℕ → ℂ → ℝ) (hg_k : ∀ k, MemLp (g_k k) 2 volume)
        (hLim : Tendsto (fun k => ∫ z : ℂ, (g_k k z - g z) ^ 2) atTop (𝓝 0)) (a : ℝ) :=
      l2_ball_tendsto_of_global (t := t) hg g_k hg_k hLim a
    -- On every `k : ℕ`, `f_k k` is holomorphic on `ball 0 (R - (φ k).rOut) ⊇ closedBall 0 r`!
    have hfDiff (k : ℕ) : DifferentiableOn ℂ (f_k k) (Metric.ball (0 : ℂ) (R - (φ k).rOut)) := by
      have hOutLtR : (φ k).rOut < R := by
        have h1 : (φ k).rOut < δ := by
          dsimp only [φ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
          have : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
          nlinarith only [hδPos, this]
        linarith only [h1, hr]
      exact weak_cauchyRiemann_mollifier_differentiableOn hu₀ hw₀ hDiv₀ hCurl₀ (φ k) hOutLtR
    have hrLtOut (k : ℕ) : r < R - (φ k).rOut := by
      have h1 : (φ k).rOut < δ := by
        dsimp only [φ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
        have : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
        nlinarith only [hδPos, this]
      linarith only [h1]
    have hNormSqComplex (a b : ℝ) : ‖(a : ℂ) - (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    -- Also `u₀ = u` and `w₀ = w` on `ball 0 s` and `ball 0 r`!
    have hSetEq {t : ℝ} (htR : t ≤ R) {g : ℂ → ℝ} (F : ℝ → ℝ) :
        (∫ z in Metric.ball (0 : ℂ) t, F ((Metric.ball (0 : ℂ) R).indicator g z)) =
        ∫ z in Metric.ball (0 : ℂ) t, F (g z) :=
      setIntegral_congr_fun measurableSet_ball fun z hz => by
        rw [Set.indicator_of_mem (Metric.ball_subset_ball htR hz)]
    constructor
    · -- Energy decay `(s / r)²`:
      have hLimL := ((hBallConv (hsr.trans hrR.le) hu₀ u_k hukLp huL2 0).1).add
        ((hBallConv (hsr.trans hrR.le) hw₀ w_k hwkLp hwL2 0).1)
      have hLimR := (((hBallConv hrR.le hu₀ u_k hukLp huL2 0).1).add
        ((hBallConv hrR.le hw₀ w_k hwkLp hwL2 0).1)).const_mul ((s / r) ^ 2)
      have hIntAdd (t : ℝ) (g₁ g₂ : ℂ → ℝ)
          (h1 : Integrable (fun z => (g₁ z) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) t)))
          (h2 : Integrable (fun z => (g₂ z) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) t))) :
          (∫ z in Metric.ball (0 : ℂ) t, ((g₁ z) ^ 2 + (g₂ z) ^ 2)) =
          (∫ z in Metric.ball (0 : ℂ) t, (g₁ z) ^ 2) + (∫ z in Metric.ball (0 : ℂ) t, (g₂ z) ^ 2) :=
        MeasureTheory.integral_add (μ := volume.restrict (Metric.ball (0 : ℂ) t)) h1 h2
      have hStep : (∫ z in Metric.ball (0 : ℂ) s, (u₀ z) ^ 2) + (∫ z in Metric.ball (0 : ℂ) s, (w₀ z) ^ 2) ≤
          (s / r) ^ 2 * ((∫ z in Metric.ball (0 : ℂ) r, (u₀ z) ^ 2) + (∫ z in Metric.ball (0 : ℂ) r, (w₀ z) ^ 2)) := by
        simp only [sub_zero] at hLimL hLimR
        refine le_of_tendsto_of_tendsto hLimL hLimR (Eventually.of_forall fun k => ?_)
        have hHC := (holomorphic_campanato_decays (hfDiff k) hs hsr (hrLtOut k)).2.1
        simp only [f_k, hNormSqComplex] at hHC
        rw [hIntAdd s _ _ (hukLp k).integrable_sq.integrableOn (hwkLp k).integrable_sq.integrableOn,
          hIntAdd r _ _ (hukLp k).integrable_sq.integrableOn (hwkLp k).integrable_sq.integrableOn] at hHC
        exact hHC
      rw [hIntAdd s u w (hu.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (hsr.trans hrR.le)) le_rfl)).integrable_sq
          (hw.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (hsr.trans hrR.le)) le_rfl)).integrable_sq,
        hIntAdd r u w (hu.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl)).integrable_sq
          (hw.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl)).integrable_sq]
      rw [← hSetEq (hsr.trans hrR.le) (g := u) (fun x => x ^ 2), ← hSetEq (hsr.trans hrR.le) (g := w) (fun x => x ^ 2),
        ← hSetEq hrR.le (g := u) (fun x => x ^ 2), ← hSetEq hrR.le (g := w) (fun x => x ^ 2)]
      exact hStep
    · -- Mean-oscillation decay `(s / r)⁴`!
      intro c₁ c₂
      -- For every `k`, `f_k k 0 = (u_k k 0 : ℂ) - I * (w_k k 0)` = `(π s²)⁻¹ * ∫_{D_s} f_k k`, so `u_k k 0 → us_avg` and `w_k k 0 → ws_avg`!
      have hu0Lim : Tendsto (fun k => u_k k 0) atTop (𝓝 us_avg) := by
        have hMeanK (k : ℕ) : u_k k 0 = (Real.pi * s ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) s, u_k k z := by
          have hM := (holomorphic_campanato_decays (hfDiff k) hs le_rfl (hsr.trans_lt (hrLtOut k))).1
          have hRe := congrArg Complex.re hM
          have hIntFk : IntegrableOn (f_k k) (Metric.ball (0 : ℂ) s) :=
            ((hfDiff k).mono (Metric.closedBall_subset_ball (hsr.trans_lt (hrLtOut k)))).continuousOn.integrableOn_compact
              (isCompact_closedBall (0 : ℂ) s) |>.mono_set Metric.ball_subset_closedBall
          change Complex.reCLM (∫ z in Metric.ball (0 : ℂ) s, f_k k z) = _ at hRe
          rw [← Complex.reCLM.integral_comp_comm hIntFk] at hRe
          simp only [Complex.reCLM_apply, f_k, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, mul_one, sub_self, sub_zero, add_zero, zero_sub] at hRe
          have hπs : Real.pi * s ^ 2 ≠ 0 := by positivity
          rw [hRe]; field_simp [hπs]
        simp_rw [hMeanK]
        have h1 := ((hBallConv (hsr.trans hrR.le) hu₀ u_k hukLp huL2 0).2).const_mul (Real.pi * s ^ 2)⁻¹
        dsimp only [u₀] at h1
        rw [hSetEq (hsr.trans hrR.le) (g := u) (fun x => x)] at h1
        exact h1
      have hw0Lim : Tendsto (fun k => w_k k 0) atTop (𝓝 ws_avg) := by
        have hMeanK (k : ℕ) : w_k k 0 = (Real.pi * s ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) s, w_k k z := by
          have hM := (holomorphic_campanato_decays (hfDiff k) hs le_rfl (hsr.trans_lt (hrLtOut k))).1
          have hIm := congrArg Complex.im hM
          have hIntFk : IntegrableOn (f_k k) (Metric.ball (0 : ℂ) s) :=
            ((hfDiff k).mono (Metric.closedBall_subset_ball (hsr.trans_lt (hrLtOut k)))).continuousOn.integrableOn_compact
              (isCompact_closedBall (0 : ℂ) s) |>.mono_set Metric.ball_subset_closedBall
          change Complex.imCLM (∫ z in Metric.ball (0 : ℂ) s, f_k k z) = _ at hIm
          rw [← Complex.imCLM.integral_comp_comm hIntFk] at hIm
          simp only [Complex.imCLM_apply, f_k, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, zero_mul, add_zero, zero_sub, sub_zero, mul_neg] at hIm
          have hπs : Real.pi * s ^ 2 ≠ 0 := by positivity
          have hNeg : (∫ z in Metric.ball (0 : ℂ) s, w_k k z) = (Real.pi * s ^ 2) * w_k k 0 := by
            rw [integral_neg] at hIm; linarith only [hIm]
          rw [hNeg]; field_simp [hπs]
        simp_rw [hMeanK]
        have h1 := ((hBallConv (hsr.trans hrR.le) hw₀ w_k hwkLp hwL2 0).2).const_mul (Real.pi * s ^ 2)⁻¹
        dsimp only [w₀] at h1
        rw [hSetEq (hsr.trans hrR.le) (g := w) (fun x => x)] at h1
        exact h1
      -- Notice `∫_{D_s} (u_k - u_k 0)² = ∫_{D_s} (u_k - us_avg)² - (π s²) (u_k 0 - us_avg)²`!
      have hLimLs : Tendsto (fun k =>
          (∫ z in Metric.ball (0 : ℂ) s, (u_k k z - u_k k 0) ^ 2) +
          (∫ z in Metric.ball (0 : ℂ) s, (w_k k z - w_k k 0) ^ 2)) atTop
          (𝓝 ((∫ z in Metric.ball (0 : ℂ) s, (u z - us_avg) ^ 2) +
              (∫ z in Metric.ball (0 : ℂ) s, (w z - ws_avg) ^ 2))) := by
        have hShiftLim {g : ℂ → ℝ} (hg : MemLp g 2 volume) (g_k : ℕ → ℂ → ℝ)
            (hg_k : ∀ k, MemLp (g_k k) 2 volume)
            (hL : Tendsto (fun k => ∫ z : ℂ, (g_k k z - g z) ^ 2) atTop (𝓝 0))
            (a_k : ℕ → ℝ) (a : ℝ) (ha : Tendsto a_k atTop (𝓝 a)) :
            Tendsto (fun k => ∫ z in Metric.ball (0 : ℂ) s, (g_k k z - a_k k) ^ 2) atTop
              (𝓝 (∫ z in Metric.ball (0 : ℂ) s, (g z - a) ^ 2)) := by
          have hFin : volume (Metric.ball (0 : ℂ) s) < ⊤ := MeasureTheory.measure_ball_lt_top
          haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) s)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact hFin⟩
          have hExp (k : ℕ) : (∫ z in Metric.ball (0 : ℂ) s, (g_k k z - a_k k) ^ 2) =
              (∫ z in Metric.ball (0 : ℂ) s, (g_k k z - a) ^ 2) +
              2 * (a - a_k k) * (∫ z in Metric.ball (0 : ℂ) s, (g_k k z - a)) +
              volume.real (Metric.ball (0 : ℂ) s) * (a - a_k k) ^ 2 := by
            have hPt (z : ℂ) : (g_k k z - a_k k) ^ 2 =
                ((g_k k z - a) ^ 2 + 2 * (a - a_k k) * (g_k k z - a)) + (a - a_k k) ^ 2 := by ring
            simp_rw [hPt]
            have h1 : IntegrableOn (fun z => (g_k k z - a) ^ 2) (Metric.ball (0 : ℂ) s) :=
              (((hg_k k).restrict _).sub (memLp_const a)).integrable_sq
            have h2 : IntegrableOn (fun z => 2 * (a - a_k k) * (g_k k z - a)) (Metric.ball (0 : ℂ) s) :=
              ((((hg_k k).restrict _).sub (memLp_const a)).integrable one_le_two).const_mul _
            have h12 : IntegrableOn (fun z => (g_k k z - a) ^ 2 + 2 * (a - a_k k) * (g_k k z - a)) (Metric.ball (0 : ℂ) s) :=
              h1.add h2
            have h3 : IntegrableOn (fun _ : ℂ => (a - a_k k) ^ 2) (Metric.ball (0 : ℂ) s) :=
              integrableOn_const hFin.ne
            rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul]
          simp_rw [hExp]
          have hA := (hBallConv (hsr.trans hrR.le) hg g_k hg_k hL a).1
          have hB : Tendsto (fun k => ∫ z in Metric.ball (0 : ℂ) s, (g_k k z - a)) atTop
              (𝓝 ((∫ z in Metric.ball (0 : ℂ) s, g z) - volume.real (Metric.ball (0 : ℂ) s) * a)) := by
            have hEq (k : ℕ) : (∫ z in Metric.ball (0 : ℂ) s, (g_k k z - a)) =
                (∫ z in Metric.ball (0 : ℂ) s, g_k k z) - volume.real (Metric.ball (0 : ℂ) s) * a := by
              rw [integral_sub (((hg_k k).restrict _).integrable one_le_two) (integrableOn_const hFin.ne), setIntegral_const, smul_eq_mul]
            simp_rw [hEq]
            exact (hBallConv (hsr.trans hrR.le) hg g_k hg_k hL a).2.sub tendsto_const_nhds
          have hC : Tendsto (fun k => a - a_k k) atTop (𝓝 0) := by
            simpa only [sub_self] using (tendsto_const_nhds (x := a)).sub ha
          have hTot := (hA.add ((hC.const_mul 2).mul hB)).add ((hC.pow 2).const_mul (volume.real (Metric.ball (0 : ℂ) s)))
          simpa only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero] using hTot
        have h1 := hShiftLim hu₀ u_k hukLp huL2 (fun k => u_k k 0) us_avg hu0Lim
        have h2 := hShiftLim hw₀ w_k hwkLp hwL2 (fun k => w_k k 0) ws_avg hw0Lim
        rw [hSetEq (hsr.trans hrR.le) (g := u) (fun x => (x - us_avg) ^ 2)] at h1
        rw [hSetEq (hsr.trans hrR.le) (g := w) (fun x => (x - ws_avg) ^ 2)] at h2
        exact h1.add h2
      have hLimRr : Tendsto (fun k =>
          (s / r) ^ 4 * ((∫ z in Metric.ball (0 : ℂ) r, (u_k k z - c₁) ^ 2) +
            (∫ z in Metric.ball (0 : ℂ) r, (w_k k z - c₂) ^ 2))) atTop
          (𝓝 ((s / r) ^ 4 * ((∫ z in Metric.ball (0 : ℂ) r, (u z - c₁) ^ 2) +
            (∫ z in Metric.ball (0 : ℂ) r, (w z - c₂) ^ 2)))) := by
        have h1 := (hBallConv hrR.le hu₀ u_k hukLp huL2 c₁).1
        have h2 := (hBallConv hrR.le hw₀ w_k hwkLp hwL2 c₂).1
        rw [hSetEq hrR.le (g := u) (fun x => (x - c₁) ^ 2)] at h1
        rw [hSetEq hrR.le (g := w) (fun x => (x - c₂) ^ 2)] at h2
        exact (h1.add h2).const_mul ((s / r) ^ 4)
      have hSubSqInt {t : ℝ} {g : ℂ → ℝ} (hg : MemLp g 2 (volume.restrict (Metric.ball (0 : ℂ) t))) (c : ℝ) :
          Integrable (fun z => (g z - c) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) t)) := by
        haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) t)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
        exact (hg.sub (memLp_const c)).integrable_sq
      have hStep : (∫ z in Metric.ball (0 : ℂ) s, (u z - us_avg) ^ 2) +
            (∫ z in Metric.ball (0 : ℂ) s, (w z - ws_avg) ^ 2) ≤
          (s / r) ^ 4 * ((∫ z in Metric.ball (0 : ℂ) r, (u z - c₁) ^ 2) +
            (∫ z in Metric.ball (0 : ℂ) r, (w z - c₂) ^ 2)) := by
        refine le_of_tendsto_of_tendsto hLimLs hLimRr (Eventually.of_forall fun k => ?_)
        have hHC := holomorphic_campanato_decays (hfDiff k) hs hsr (hrLtOut k)
        have hIneq := hHC.2.2.1.trans (mul_le_mul_of_nonneg_left (hHC.2.2.2 ((c₁ : ℂ) - (c₂ : ℂ) * Complex.I)) (by positivity))
        have hSubC (a₁ b₁ a₂ b₂ : ℝ) :
            ‖((a₁ : ℂ) - (b₁ : ℂ) * Complex.I) - ((a₂ : ℂ) - (b₂ : ℂ) * Complex.I)‖ ^ 2 =
            (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
          rw [show ((a₁ : ℂ) - (b₁ : ℂ) * Complex.I) - ((a₂ : ℂ) - (b₂ : ℂ) * Complex.I) =
              (((a₁ - a₂ : ℝ) : ℂ) - ((b₁ - b₂ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
          exact hNormSqComplex (a₁ - a₂) (b₁ - b₂)
        simp only [f_k, hSubC] at hIneq
        rw [integral_add (hSubSqInt ((hukLp k).restrict _) (u_k k 0)) (hSubSqInt ((hwkLp k).restrict _) (w_k k 0)),
          integral_add (hSubSqInt ((hukLp k).restrict _) c₁) (hSubSqInt ((hwkLp k).restrict _) c₂)] at hIneq
        exact hIneq
      rw [integral_add (hSubSqInt (hu.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (hsr.trans hrR.le)) le_rfl)) us_avg)
          (hSubSqInt (hw.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (hsr.trans hrR.le)) le_rfl)) ws_avg),
        integral_add (hSubSqInt (hu.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl)) c₁)
          (hSubSqInt (hw.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl)) c₂)]
      exact hStep
  -- Now pass `r → R⁻` (and if `ρ = R`, both sides are identical or follow by `best constant`!)
  by_cases hEq : ρ = R
  · subst hEq
    simp only [div_self hρ.ne', one_pow, one_mul]
    refine ⟨le_rfl, fun c₁ c₂ => ?_⟩
    -- Directly: `u_avg, w_avg` minimize `∫_{D_ρ} ((u - c₁)² + (w - c₂)²)`!
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) ρ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    have hMin (g : ℂ → ℝ) (hg : MemLp g 2 (volume.restrict (Metric.ball (0 : ℂ) ρ))) (c : ℝ) :
        let avg := (Real.pi * ρ ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) ρ, g z
        (∫ z in Metric.ball (0 : ℂ) ρ, (g z - avg) ^ 2) ≤ ∫ z in Metric.ball (0 : ℂ) ρ, (g z - c) ^ 2 := by
      intro avg
      have hPt (z : ℂ) : (g z - c) ^ 2 = ((g z - avg) ^ 2 + 2 * (avg - c) * (g z - avg)) + (avg - c) ^ 2 := by ring
      simp_rw [hPt]
      have h1 : IntegrableOn (fun z => (g z - avg) ^ 2) (Metric.ball (0 : ℂ) ρ) := (hg.sub (memLp_const _)).integrable_sq
      have h2 : IntegrableOn (fun z => 2 * (avg - c) * (g z - avg)) (Metric.ball (0 : ℂ) ρ) :=
        ((hg.sub (memLp_const _)).integrable one_le_two).const_mul _
      have h12 : IntegrableOn (fun z => (g z - avg) ^ 2 + 2 * (avg - c) * (g z - avg)) (Metric.ball (0 : ℂ) ρ) :=
        h1.add h2
      have h3 : IntegrableOn (fun _ : ℂ => (avg - c) ^ 2) (Metric.ball (0 : ℂ) ρ) :=
        integrableOn_const MeasureTheory.measure_ball_lt_top.ne
      rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul,
        integral_sub (hg.integrable one_le_two) (integrableOn_const MeasureTheory.measure_ball_lt_top.ne),
        setIntegral_const, smul_eq_mul, volume_real_complex_ball hρ]
      have hZero : (∫ z in Metric.ball (0 : ℂ) ρ, g z) - Real.pi * ρ ^ 2 * avg = 0 := by
        dsimp only [avg]; have : Real.pi * ρ ^ 2 ≠ 0 := by positivity
        field_simp [this]; ring
      rw [hZero, mul_zero, add_zero]
      exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
    have hSubSq (g : ℂ → ℝ) (hg : MemLp g 2 (volume.restrict (Metric.ball (0 : ℂ) ρ))) (c : ℝ) :
        Integrable (fun z => (g z - c) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) ρ)) :=
      (hg.sub (memLp_const c)).integrable_sq
    rw [integral_add (hSubSq u hu u_avg) (hSubSq w hw w_avg),
      integral_add (hSubSq u hu c₁) (hSubSq w hw c₂)]
    exact add_le_add (hMin u hu c₁) (hMin w hw c₂)
  · have hρLtR : ρ < R := lt_of_le_of_ne hρR hEq
    -- Take `r_n = R - (R - ρ) / (n + 2) → R⁻`, bounding `∫_{D_{r_n}} ≤ ∫_{D_R}` by nonnegativity!
    let r_n : ℕ → ℝ := fun n => R - (R - ρ) / ((n + 2 : ℕ) : ℝ)
    have hrnLim : Tendsto r_n atTop (𝓝 R) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      have h2 : Tendsto (fun n : ℕ => (R - ρ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp h1).const_mul (R - ρ) |>.congr fun n => by
          simp only [Function.comp_apply]; ring
      simpa only [sub_zero] using tendsto_const_nhds.sub h2
    have hrnProps (n : ℕ) : ρ ≤ r_n n ∧ r_n n < R := by
      have hPos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hGe1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      have hDivLe : (R - ρ) / ((n + 2 : ℕ) : ℝ) ≤ R - ρ :=
        div_le_self (sub_pos.mpr hρLtR).le hGe1
      have hDivPos : 0 < (R - ρ) / ((n + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr hρLtR) hPos
      exact ⟨by dsimp only [r_n]; linarith only [hDivLe], by dsimp only [r_n]; linarith only [hDivPos]⟩
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    constructor
    · have hLimRHS : Tendsto (fun n => (ρ / r_n n) ^ 2 * ∫ z in Metric.ball (0 : ℂ) R, ((u z) ^ 2 + (w z) ^ 2))
          atTop (𝓝 ((ρ / R) ^ 2 * ∫ z in Metric.ball (0 : ℂ) R, ((u z) ^ 2 + (w z) ^ 2))) :=
        (((tendsto_const_nhds.div hrnLim hR.ne').pow 2)).mul_const _
      refine ge_of_tendsto hLimRHS (Eventually.of_forall fun n => ?_)
      have h1 := (hStrict ρ (r_n n) hρ (hrnProps n).1 (hrnProps n).2).1
      have hMono : (∫ z in Metric.ball (0 : ℂ) (r_n n), ((u z) ^ 2 + (w z) ^ 2)) ≤
          ∫ z in Metric.ball (0 : ℂ) R, ((u z) ^ 2 + (w z) ^ 2) :=
        setIntegral_mono_set (hu.integrable_sq.add hw.integrable_sq)
          (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
          (Eventually.of_forall fun _ hz => Metric.ball_subset_ball (hrnProps n).2.le hz)
      exact h1.trans (mul_le_mul_of_nonneg_left hMono (sq_nonneg _))
    · intro c₁ c₂
      have hLimRHS : Tendsto (fun n => (ρ / r_n n) ^ 4 * ∫ z in Metric.ball (0 : ℂ) R, ((u z - c₁) ^ 2 + (w z - c₂) ^ 2))
          atTop (𝓝 ((ρ / R) ^ 4 * ∫ z in Metric.ball (0 : ℂ) R, ((u z - c₁) ^ 2 + (w z - c₂) ^ 2))) :=
        (((tendsto_const_nhds.div hrnLim hR.ne').pow 4)).mul_const _
      refine ge_of_tendsto hLimRHS (Eventually.of_forall fun n => ?_)
      have h1 := (hStrict ρ (r_n n) hρ (hrnProps n).1 (hrnProps n).2).2 c₁ c₂
      have hMono : (∫ z in Metric.ball (0 : ℂ) (r_n n), ((u z - c₁) ^ 2 + (w z - c₂) ^ 2)) ≤
          ∫ z in Metric.ball (0 : ℂ) R, ((u z - c₁) ^ 2 + (w z - c₂) ^ 2) :=
        setIntegral_mono_set ((hu.sub (memLp_const _)).integrable_sq.add (hw.sub (memLp_const _)).integrable_sq)
          (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
          (Eventually.of_forall fun _ hz => Metric.ball_subset_ball (hrnProps n).2.le hz)
      exact h1.trans (mul_le_mul_of_nonneg_left hMono (by positivity))

/-! ### Part 3: Hilbert Orthogonal Projection Split on `D(0, R)` and Ellipses `E(p₀, a₀, R)` -/

/-- 1D integration by parts for compactly supported `C¹` functions on `ℝ`:
`∫ x, deriv f x * g x = -(∫ x, f x * deriv g x)`. -/
lemma integral_deriv_mul_eq_neg_real {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hSuppF : HasCompactSupport f) :
    (∫ x : ℝ, deriv f x * g x) = -(∫ x : ℝ, f x * deriv g x) := by
  obtain ⟨M, hM⟩ := hSuppF.isCompact.isBounded.subset_ball (0 : ℝ)
  let L := max M 0 + 1
  have hLPos : 0 < L := by dsimp only [L]; linarith only [le_max_right M 0]
  have hZeroOut (x : ℝ) (hx : L ≤ |x|) : f x = 0 ∧ deriv f x = 0 := by
    have hNot : x ∉ tsupport f := fun h => by
      have h1 : |x| < M := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hM h
      dsimp only [L] at hx; linarith only [h1, hx, le_max_left M 0]
    have hOpen : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hNot
    obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
    have hEv : f =ᶠ[𝓝 x] (fun _ => 0) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds x hrPos) fun y hy =>
        image_eq_zero_of_notMem_tsupport (hrBall hy)
    exact ⟨image_eq_zero_of_notMem_tsupport hNot, by rw [hEv.deriv_eq, deriv_const]⟩
  have hProdDeriv (x : ℝ) : HasDerivAt (fun t => f t * g t) (deriv f x * g x + f x * deriv g x) x :=
    (hf.differentiable (by decide) x).hasDerivAt.mul (hg.differentiable (by decide) x).hasDerivAt
  have hCont1 : Continuous (fun x => deriv f x * g x) := (hf.continuous_deriv le_rfl).mul hg.continuous
  have hCont2 : Continuous (fun x => f x * deriv g x) := hf.continuous.mul (hg.continuous_deriv le_rfl)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := L)
    (fun x _ => hProdDeriv x) ((hCont1.add hCont2).intervalIntegrable (-L) L)
  rw [(hZeroOut L (by rw [abs_of_pos hLPos])).1, (hZeroOut (-L) (by rw [abs_neg, abs_of_pos hLPos])).1,
    zero_mul, zero_mul, sub_self] at hFTC
  rw [intervalIntegral.integral_add (hCont1.intervalIntegrable (-L) L) (hCont2.intervalIntegrable (-L) L)] at hFTC
  have hEq1 : (∫ x : ℝ, deriv f x * g x) = ∫ x in (-L)..L, deriv f x * g x := by
    rw [intervalIntegral.integral_of_le (by linarith only [hLPos])]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-L) L) fun x hx => by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      have hAbs : L ≤ |x| := by
        rcases hx with h | h
        · rw [abs_of_nonpos (by linarith only [h, hLPos])]; linarith only [h]
        · rw [abs_of_pos (by linarith only [h, hLPos])]; linarith only [h]
      rw [(hZeroOut x hAbs).2, zero_mul]]
  have hEq2 : (∫ x : ℝ, f x * deriv g x) = ∫ x in (-L)..L, f x * deriv g x := by
    rw [intervalIntegral.integral_of_le (by linarith only [hLPos])]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-L) L) fun x hx => by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      have hAbs : L ≤ |x| := by
        rcases hx with h | h
        · rw [abs_of_nonpos (by linarith only [h, hLPos])]; linarith only [h]
        · rw [abs_of_pos (by linarith only [h, hLPos])]; linarith only [h]
      rw [(hZeroOut x hAbs).1, zero_mul]]
  linarith only [hFTC, hEq1, hEq2]

/-- Smooth gradients `(fderiv ψ · 1, fderiv ψ · I)` of compactly supported `C^∞` functions on `ℂ`
are weakly curl-free against every compactly supported `C^∞` test function `η`:
`∫ (fderiv ψ · 1 * fderiv η · I - fderiv ψ · I * fderiv η · 1) = 0`. -/
lemma integral_grad_curl_eq_zero {ψ η : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSuppψ : HasCompactSupport ψ) :
    (∫ ζ : ℂ, (fderiv ℝ ψ ζ 1 * fderiv ℝ η ζ Complex.I - fderiv ℝ ψ ζ Complex.I * fderiv ℝ η ζ 1)) = 0 := by
  -- Pull back to `ℝ × ℝ` via `Complex.volume_preserving_equiv_real_prod`, apply Fubini + 1D IBP + Clairaut!
  let ψr (p : ℝ × ℝ) : ℝ := ψ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  let ηr (p : ℝ × ℝ) : ℝ := η ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hψr : ContDiff ℝ (⊤ : ℕ∞) ψr := hψ.comp hMap
  have hηr : ContDiff ℝ (⊤ : ℕ∞) ηr := hη.comp hMap
  have hProdX (x y : ℝ) : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x := by
    exact (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hProdY (x y : ℝ) : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y := by
    exact (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hDxψr (p : ℝ × ℝ) : deriv (fun t => ψr (t, p.2)) p.1 = fderiv ℝ ψr p (1, 0) := by
    rcases p with ⟨x, y⟩
    exact ((hψr.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x (hProdX x y)).deriv
  have hDyψr (p : ℝ × ℝ) : deriv (fun s => ψr (p.1, s)) p.2 = fderiv ℝ ψr p (0, 1) := by
    rcases p with ⟨x, y⟩
    exact ((hψr.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y (hProdY x y)).deriv
  have hDxηr (p : ℝ × ℝ) : deriv (fun t => ηr (t, p.2)) p.1 = fderiv ℝ ηr p (1, 0) := by
    rcases p with ⟨x, y⟩
    exact ((hηr.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x (hProdX x y)).deriv
  have hDyηr (p : ℝ × ℝ) : deriv (fun s => ηr (p.1, s)) p.2 = fderiv ℝ ηr p (0, 1) := by
    rcases p with ⟨x, y⟩
    exact ((hηr.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y (hProdY x y)).deriv
  have hDxψ (x y : ℝ) : fderiv ℝ ψ ((x : ℂ) + (y : ℂ) * Complex.I) 1 = deriv (fun t => ψr (t, y)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
      simpa only [add_zero, Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (Complex.ofRealCLM.hasDerivAt (x := x)).add (hasDerivAt_const x ((y : ℂ) * Complex.I))
    exact ((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  have hDyψ (x y : ℝ) : fderiv ℝ ψ ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I = deriv (fun s => ψr (x, s)) y := by
    have h1 : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
      simpa only [zero_add, one_mul, Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (hasDerivAt_const y (x : ℂ)).add ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
    exact ((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y h1).deriv.symm
  have hDxη (x y : ℝ) : fderiv ℝ η ((x : ℂ) + (y : ℂ) * Complex.I) 1 = deriv (fun t => ηr (t, y)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
      simpa only [add_zero, Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (Complex.ofRealCLM.hasDerivAt (x := x)).add (hasDerivAt_const x ((y : ℂ) * Complex.I))
    exact ((hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  have hDyη (x y : ℝ) : fderiv ℝ η ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I = deriv (fun s => ηr (x, s)) y := by
    have h1 : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
      simpa only [zero_add, one_mul, Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (hasDerivAt_const y (x : ℂ)).add ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
    exact ((hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y h1).deriv.symm
  have hEqPt (p : ℝ × ℝ) : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  have hSuppψr : HasCompactSupport ψr := by
    have h := hSuppψ.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph.symm
    convert h using 1; funext p; exact congrArg ψ (hEqPt p).symm
  have hInt1 : Integrable (fun p : ℝ × ℝ => deriv (fun t => ψr (t, p.2)) p.1 * deriv (fun s => ηr (p.1, s)) p.2) volume := by
    have hC1 : Continuous (fun p : ℝ × ℝ => deriv (fun t => ψr (t, p.2)) p.1) := by
      simp_rw [hDxψr]; exact (hψr.continuous_fderiv (by simp)).clm_apply continuous_const
    have hC2 : Continuous (fun p : ℝ × ℝ => deriv (fun s => ηr (p.1, s)) p.2) := by
      simp_rw [hDyηr]; exact (hηr.continuous_fderiv (by simp)).clm_apply continuous_const
    have hS1 : HasCompactSupport (fun p : ℝ × ℝ => deriv (fun t => ψr (t, p.2)) p.1 * deriv (fun s => ηr (p.1, s)) p.2) :=
      HasCompactSupport.of_support_subset_isCompact hSuppψr.isCompact fun p hp => by
        by_contra hNot; apply hp
        have h0 : fderiv ℝ ψr p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
        dsimp only; rw [hDxψr p, h0, ContinuousLinearMap.zero_apply, zero_mul]
    exact (hC1.mul hC2).integrable_of_hasCompactSupport hS1
  have hInt2 : Integrable (fun p : ℝ × ℝ => deriv (fun s => ψr (p.1, s)) p.2 * deriv (fun t => ηr (t, p.2)) p.1) volume := by
    have hC1 : Continuous (fun p : ℝ × ℝ => deriv (fun s => ψr (p.1, s)) p.2) := by
      simp_rw [hDyψr]; exact (hψr.continuous_fderiv (by simp)).clm_apply continuous_const
    have hC2 : Continuous (fun p : ℝ × ℝ => deriv (fun t => ηr (t, p.2)) p.1) := by
      simp_rw [hDxηr]; exact (hηr.continuous_fderiv (by simp)).clm_apply continuous_const
    have hS2 : HasCompactSupport (fun p : ℝ × ℝ => deriv (fun s => ψr (p.1, s)) p.2 * deriv (fun t => ηr (t, p.2)) p.1) :=
      HasCompactSupport.of_support_subset_isCompact hSuppψr.isCompact fun p hp => by
        by_contra hNot; apply hp
        have h0 : fderiv ℝ ψr p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
        dsimp only; rw [hDyψr p, h0, ContinuousLinearMap.zero_apply, zero_mul]
    exact (hC1.mul hC2).integrable_of_hasCompactSupport hS2
  -- Rewrite the `ℂ` integral as a `ℝ × ℝ` integral via `Complex.volume_preserving_equiv_real_prod.symm`:
  have hSubC : (∫ ζ : ℂ, (fderiv ℝ ψ ζ 1 * fderiv ℝ η ζ Complex.I - fderiv ℝ ψ ζ Complex.I * fderiv ℝ η ζ 1)) =
      (∫ p : ℝ × ℝ, deriv (fun t => ψr (t, p.2)) p.1 * deriv (fun s => ηr (p.1, s)) p.2) -
      (∫ p : ℝ × ℝ, deriv (fun s => ψr (p.1, s)) p.2 * deriv (fun t => ηr (t, p.2)) p.1) := by
    have hSymm := (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun ζ : ℂ => fderiv ℝ ψ ζ 1 * fderiv ℝ η ζ Complex.I - fderiv ℝ ψ ζ Complex.I * fderiv ℝ η ζ 1)
    rw [← hSymm]
    simp_rw [hEqPt, hDxψ, hDyψ, hDxη, hDyη]
    exact integral_sub hInt1 hInt2
  rw [hSubC, sub_eq_zero]
  -- Evaluate both integrals as `-∫_x ∫_y ψr(x,y) * fderiv₂ ηr (x,y) (1,0) (0,1)` via Fubini + 1D IBP + Clairaut!
  have hFDerivη : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ηr) := hηr.fderiv_right (by simp)
  have hD1 (x y : ℝ) : deriv (fun t => fderiv ℝ ηr (t, y) (0, 1)) x = fderiv ℝ (fderiv ℝ ηr) (x, y) (1, 0) (0, 1) := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt (x := fderiv ℝ ηr (x, y))).comp_hasDerivAt x
      ((hFDerivη.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x (hProdX x y))
    exact h1.deriv
  have hD2 (x y : ℝ) : deriv (fun s => fderiv ℝ ηr (x, s) (1, 0)) y = fderiv ℝ (fderiv ℝ ηr) (x, y) (0, 1) (1, 0) := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt (x := fderiv ℝ ηr (x, y))).comp_hasDerivAt y
      ((hFDerivη.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y (hProdY x y))
    exact h1.deriv
  have hClairaut (x y : ℝ) :
      deriv (fun t => deriv (fun s => ηr (t, s)) y) x =
      deriv (fun s => deriv (fun t => ηr (t, s)) x) y := by
    have hEq1 : (fun t => deriv (fun s => ηr (t, s)) y) = fun t => fderiv ℝ ηr (t, y) (0, 1) :=
      funext fun t => hDyηr (t, y)
    have hEq2 : (fun s => deriv (fun t => ηr (t, s)) x) = fun s => fderiv ℝ ηr (x, s) (1, 0) :=
      funext fun s => hDxηr (x, s)
    rw [hEq1, hEq2, hD1 x y, hD2 x y]
    exact (hηr.contDiffAt (x := (x, y))).isSymmSndFDerivAt
      (by simp) (1, 0) (0, 1)
  have hSuppX (y : ℝ) : HasCompactSupport (fun x => ψr (x, y)) := by
    obtain ⟨M, hM⟩ := hSuppψr.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun x hx => ?_
    have h1 : dist (x, y) (0, 0) < M := hM (subset_tsupport ψr hx)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
    exact abs_le.mp ((le_max_left _ _).trans h1.le)
  have hSuppY (x : ℝ) : HasCompactSupport (fun y => ψr (x, y)) := by
    obtain ⟨M, hM⟩ := hSuppψr.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun y hy => ?_
    have h1 : dist (x, y) (0, 0) < M := hM (subset_tsupport ψr hy)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
    exact abs_le.mp ((le_max_right _ _).trans h1.le)
  have hIntM : Integrable (fun p : ℝ × ℝ => ψr p * deriv (fun s => deriv (fun t => ηr (t, s)) p.1) p.2) volume := by
    have hC : Continuous (fun p : ℝ × ℝ => deriv (fun s => deriv (fun t => ηr (t, s)) p.1) p.2) := by
      have hEq : (fun p : ℝ × ℝ => deriv (fun s => deriv (fun t => ηr (t, s)) p.1) p.2) =
          fun p => fderiv ℝ (fderiv ℝ ηr) p (0, 1) (1, 0) := by
        funext p; rcases p with ⟨x, y⟩
        have hIn : (fun s => deriv (fun t => ηr (t, s)) x) = fun s => fderiv ℝ ηr (x, s) (1, 0) :=
          funext fun s => hDxηr (x, s)
        rw [hIn]; exact hD2 x y
      rw [hEq]; exact ((hFDerivη.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const
    exact (hψr.continuous.mul hC).integrable_of_hasCompactSupport (hSuppψr.mul_right)
  rw [Measure.volume_eq_prod ℝ ℝ] at hInt1 hInt2 hIntM ⊢
  rw [MeasureTheory.integral_prod_symm _ hInt1, MeasureTheory.integral_prod _ hInt2]
  have hL : (∫ y : ℝ, ∫ x : ℝ, deriv (fun t => ψr (t, y)) x * deriv (fun s => ηr (x, s)) y) =
      -(∫ y : ℝ, ∫ x : ℝ, ψr (x, y) * deriv (fun s => deriv (fun t => ηr (t, s)) x) y) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hCD1 : ContDiff ℝ 1 (fun t => ψr (t, y)) := (hψr.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hCD2 : ContDiff ℝ 1 (fun t => deriv (fun s => ηr (t, s)) y) := by
      have hEq : (fun t => deriv (fun s => ηr (t, s)) y) = fun t => fderiv ℝ ηr (t, y) (0, 1) :=
        funext fun t => hDyηr (t, y)
      rw [hEq]
      exact ((hFDerivη.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const).of_le (by simp)
    dsimp only
    rw [integral_deriv_mul_eq_neg_real hCD1 hCD2 (hSuppX y)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hClairaut x y]
  have hR : (∫ x : ℝ, ∫ y : ℝ, deriv (fun s => ψr (x, s)) y * deriv (fun t => ηr (t, y)) x) =
      -(∫ x : ℝ, ∫ y : ℝ, ψr (x, y) * deriv (fun s => deriv (fun t => ηr (t, s)) x) y) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hCD1 : ContDiff ℝ 1 (fun s => ψr (x, s)) := (hψr.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have hCD2 : ContDiff ℝ 1 (fun s => deriv (fun t => ηr (t, s)) x) := by
      have hEq : (fun s => deriv (fun t => ηr (t, s)) x) = fun s => fderiv ℝ ηr (x, s) (1, 0) :=
        funext fun s => hDxηr (x, s)
      rw [hEq]
      exact ((hFDerivη.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const).of_le (by simp)
    exact integral_deriv_mul_eq_neg_real hCD1 hCD2 (hSuppY x)
  rw [hL, hR, ← MeasureTheory.integral_prod_symm _ hIntM, ← MeasureTheory.integral_prod _ hIntM]

set_option maxHeartbeats 1000000 in
/-- **Hilbert Orthogonal Projection Campanato Split on `D(0, R) ⊂ ℂ`**:
any weakly curl-free `L²(D_R)` pair `(g₁, g₂)` splits orthogonally as `g = v + z` where
`z` lies in the `L²(D_R)`-closure of `{(fderiv ψ · 1, fderiv ψ · I) : ψ ∈ C^∞_c(D_R)}` and
`v` satisfies BOTH sharp Campanato decays on `D_ρ ⊂ D_R` with constant `1`. -/
theorem exists_diskHarmonic_split {R : ℝ} (_hR : 0 < R) {g₁ g₂ : ℂ → ℝ}
    (hg₁ : MemLp g₁ 2 (volume.restrict (Metric.ball (0 : ℂ) R)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Metric.ball (0 : ℂ) R)))
    (hCurl : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (g₁ ζ * fderiv ℝ ψ ζ Complex.I - g₂ ζ * fderiv ℝ ψ ζ 1)) = 0) :
    ∃ (v₁ v₂ z₁ z₂ : ℂ → ℝ),
      MemLp v₁ 2 (volume.restrict (Metric.ball (0 : ℂ) R)) ∧
      MemLp v₂ 2 (volume.restrict (Metric.ball (0 : ℂ) R)) ∧
      MemLp z₁ 2 (volume.restrict (Metric.ball (0 : ℂ) R)) ∧
      MemLp z₂ 2 (volume.restrict (Metric.ball (0 : ℂ) R)) ∧
      (g₁ =ᵐ[volume.restrict (Metric.ball (0 : ℂ) R)] fun ζ => v₁ ζ + z₁ ζ) ∧
      (g₂ =ᵐ[volume.restrict (Metric.ball (0 : ℂ) R)] fun ζ => v₂ ζ + z₂ ζ) ∧
      ((∫ ζ in Metric.ball (0 : ℂ) R, (v₁ ζ * z₁ ζ + v₂ ζ * z₂ ζ)) = 0) ∧
      (∀ ε > 0, ∃ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball (0 : ℂ) R ∧
        (∫ ζ in Metric.ball (0 : ℂ) R, ((fderiv ℝ ψ ζ 1 - z₁ ζ) ^ 2 + (fderiv ℝ ψ ζ Complex.I - z₂ ζ) ^ 2)) < ε) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
        ((∫ ζ in Metric.ball (0 : ℂ) ρ, ((v₁ ζ) ^ 2 + (v₂ ζ) ^ 2)) ≤
          (ρ / R) ^ 2 * ∫ ζ in Metric.ball (0 : ℂ) R, ((v₁ ζ) ^ 2 + (v₂ ζ) ^ 2)) ∧
        (∀ c₁ c₂ : ℝ,
          let v₁_avg := (Real.pi * ρ ^ 2)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) ρ, v₁ ζ
          let v₂_avg := (Real.pi * ρ ^ 2)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) ρ, v₂ ζ
          (∫ ζ in Metric.ball (0 : ℂ) ρ, ((v₁ ζ - v₁_avg) ^ 2 + (v₂ ζ - v₂_avg) ^ 2)) ≤
          (ρ / R) ^ 4 * ∫ ζ in Metric.ball (0 : ℂ) R, ((v₁ ζ - c₁) ^ 2 + (v₂ ζ - c₂) ^ 2))) := by
  let μ := volume.restrict (Metric.ball (0 : ℂ) R)
  let H := WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ)
  -- Smooth compactly supported gradients on `D_R`:
  have hGradMemLp (ψ : ℂ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hSupp : HasCompactSupport ψ) :
      MemLp (fun ζ => fderiv ℝ ψ ζ 1) 2 μ ∧ MemLp (fun ζ => fderiv ℝ ψ ζ Complex.I) 2 μ := by
    have hC1 : Continuous (fun ζ => fderiv ℝ ψ ζ 1) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hC2 : Continuous (fun ζ => fderiv ℝ ψ ζ Complex.I) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hS1 : HasCompactSupport (fun ζ => fderiv ℝ ψ ζ 1) :=
      HasCompactSupport.of_support_subset_isCompact hSupp.isCompact fun ζ hζ => by
        by_contra hNot; apply hζ
        have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
        simp [h0]
    have hS2 : HasCompactSupport (fun ζ => fderiv ℝ ψ ζ Complex.I) :=
      HasCompactSupport.of_support_subset_isCompact hSupp.isCompact fun ζ hζ => by
        by_contra hNot; apply hζ
        have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
        simp [h0]
    exact ⟨(hC1.memLp_of_hasCompactSupport hS1).restrict _,
      (hC2.memLp_of_hasCompactSupport hS2).restrict _⟩
  let gradVec (ψ : ℂ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hSupp : HasCompactSupport ψ) : H :=
    WithLp.toLp 2 ((hGradMemLp ψ hψ hSupp).1.toLp _, (hGradMemLp ψ hψ hSupp).2.toLp _)
  let S_set : Set H :=
    {x | ∃ (ψ : ℂ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hSupp : HasCompactSupport ψ),
      tsupport ψ ⊆ Metric.ball (0 : ℂ) R ∧ x = gradVec ψ hψ hSupp}
  -- Note `S_set` is ALREADY a linear subspace of `H`!
  have hS_zero : (0 : H) ∈ S_set := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp only [tsupport, Function.support_zero, closure_empty, Set.empty_subset], ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext <;> ext1
    · simp only [gradVec, WithLp.ofLp_zero, WithLp.ofLp_toLp, Prod.fst_zero]
      filter_upwards [(hGradMemLp 0 contDiff_const HasCompactSupport.zero).1.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with ζ h1 h2
      rw [h1, h2]; simp
    · simp only [gradVec, WithLp.ofLp_zero, WithLp.ofLp_toLp, Prod.snd_zero]
      filter_upwards [(hGradMemLp 0 contDiff_const HasCompactSupport.zero).2.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with ζ h1 h2
      rw [h1, h2]; simp
  have hS_add {x y : H} (hx : x ∈ S_set) (hy : y ∈ S_set) : x + y ∈ S_set := by
    rcases hx with ⟨ψ₁, hψ₁, hS₁, hSub₁, rfl⟩
    rcases hy with ⟨ψ₂, hψ₂, hS₂, hSub₂, rfl⟩
    refine ⟨ψ₁ + ψ₂, hψ₁.add hψ₂, hS₁.add hS₂, (tsupport_add _ _).trans (Set.union_subset hSub₁ hSub₂), ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext <;> ext1
    · filter_upwards [Lp.coeFn_add ((hGradMemLp ψ₁ hψ₁ hS₁).1.toLp _) ((hGradMemLp ψ₂ hψ₂ hS₂).1.toLp _),
        (hGradMemLp (ψ₁ + ψ₂) (hψ₁.add hψ₂) (hS₁.add hS₂)).1.coeFn_toLp,
        (hGradMemLp ψ₁ hψ₁ hS₁).1.coeFn_toLp, (hGradMemLp ψ₂ hψ₂ hS₂).1.coeFn_toLp] with ζ hA h12 h1 h2
      change (((hGradMemLp ψ₁ hψ₁ hS₁).1.toLp _ + (hGradMemLp ψ₂ hψ₂ hS₂).1.toLp _ : Lp ℝ 2 μ) : ℂ → ℝ) ζ =
        (((hGradMemLp (ψ₁ + ψ₂) (hψ₁.add hψ₂) (hS₁.add hS₂)).1.toLp _ : Lp ℝ 2 μ) : ℂ → ℝ) ζ
      rw [hA, Pi.add_apply, h12, h1, h2, fderiv_add (hψ₁.differentiable (by simp) ζ) (hψ₂.differentiable (by simp) ζ)]
      rfl
    · filter_upwards [Lp.coeFn_add ((hGradMemLp ψ₁ hψ₁ hS₁).2.toLp _) ((hGradMemLp ψ₂ hψ₂ hS₂).2.toLp _),
        (hGradMemLp (ψ₁ + ψ₂) (hψ₁.add hψ₂) (hS₁.add hS₂)).2.coeFn_toLp,
        (hGradMemLp ψ₁ hψ₁ hS₁).2.coeFn_toLp, (hGradMemLp ψ₂ hψ₂ hS₂).2.coeFn_toLp] with ζ hA h12 h1 h2
      change (((hGradMemLp ψ₁ hψ₁ hS₁).2.toLp _ + (hGradMemLp ψ₂ hψ₂ hS₂).2.toLp _ : Lp ℝ 2 μ) : ℂ → ℝ) ζ =
        (((hGradMemLp (ψ₁ + ψ₂) (hψ₁.add hψ₂) (hS₁.add hS₂)).2.toLp _ : Lp ℝ 2 μ) : ℂ → ℝ) ζ
      rw [hA, Pi.add_apply, h12, h1, h2, fderiv_add (hψ₁.differentiable (by simp) ζ) (hψ₂.differentiable (by simp) ζ)]
      rfl
  have hS_smul (c : ℝ) {x : H} (hx : x ∈ S_set) : c • x ∈ S_set := by
    rcases hx with ⟨ψ, hψ, hS, hSub, rfl⟩
    refine ⟨fun ζ => c * ψ ζ, contDiff_const.mul hψ, hS.mul_left,
      (tsupport_mul_subset_right (f := fun _ => c) (g := ψ)).trans hSub, ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext <;> ext1
    · filter_upwards [Lp.coeFn_smul c ((hGradMemLp ψ hψ hS).1.toLp _),
        (hGradMemLp (fun ζ => c * ψ ζ) (contDiff_const.mul hψ) hS.mul_left).1.coeFn_toLp,
        (hGradMemLp ψ hψ hS).1.coeFn_toLp] with ζ hSm h12 h1
      change ((c • (hGradMemLp ψ hψ hS).1.toLp _ : Lp ℝ 2 μ) : ℂ → ℝ) ζ =
        (((hGradMemLp (fun ζ => c * ψ ζ) (contDiff_const.mul hψ) hS.mul_left).1.toLp _ : Lp ℝ 2 μ) : ℂ → ℝ) ζ
      rw [hSm, Pi.smul_apply, h12, h1, fderiv_const_mul (hψ.differentiable (by simp) ζ)]
      rfl
    · filter_upwards [Lp.coeFn_smul c ((hGradMemLp ψ hψ hS).2.toLp _),
        (hGradMemLp (fun ζ => c * ψ ζ) (contDiff_const.mul hψ) hS.mul_left).2.coeFn_toLp,
        (hGradMemLp ψ hψ hS).2.coeFn_toLp] with ζ hSm h12 h1
      change ((c • (hGradMemLp ψ hψ hS).2.toLp _ : Lp ℝ 2 μ) : ℂ → ℝ) ζ =
        (((hGradMemLp (fun ζ => c * ψ ζ) (contDiff_const.mul hψ) hS.mul_left).2.toLp _ : Lp ℝ 2 μ) : ℂ → ℝ) ζ
      rw [hSm, Pi.smul_apply, h12, h1, fderiv_const_mul (hψ.differentiable (by simp) ζ)]
      rfl
  let V₀_pre : Submodule ℝ H :=
    { carrier := S_set
      add_mem' := hS_add
      zero_mem' := hS_zero
      smul_mem' := fun c _ hx => hS_smul c hx }
  let V₀ : Submodule ℝ H := V₀_pre.topologicalClosure
  haveI : CompleteSpace V₀ := V₀_pre.isClosed_topologicalClosure.completeSpace_coe
  let g_vec : H := WithLp.toLp 2 (hg₁.toLp g₁, hg₂.toLp g₂)
  let z_vec : H := (V₀.orthogonalProjection g_vec : H)
  let v_vec : H := g_vec - z_vec
  have hzMem : z_vec ∈ V₀ := (V₀.orthogonalProjection g_vec).property
  have hvOrth : v_vec ∈ V₀ᗮ := Submodule.sub_starProjection_mem_orthogonal g_vec
  let v₁ : ℂ → ℝ := (v_vec.fst : ℂ → ℝ)
  let v₂ : ℂ → ℝ := (v_vec.snd : ℂ → ℝ)
  let z₁ : ℂ → ℝ := (z_vec.fst : ℂ → ℝ)
  let z₂ : ℂ → ℝ := (z_vec.snd : ℂ → ℝ)
  have hv₁Lp : MemLp v₁ 2 μ := Lp.memLp v_vec.fst
  have hv₂Lp : MemLp v₂ 2 μ := Lp.memLp v_vec.snd
  have hz₁Lp : MemLp z₁ 2 μ := Lp.memLp z_vec.fst
  have hz₂Lp : MemLp z₂ 2 μ := Lp.memLp z_vec.snd
  have hSplit1 : g₁ =ᵐ[μ] fun ζ => v₁ ζ + z₁ ζ := by
    have hEq : g_vec.fst = v_vec.fst + z_vec.fst := (sub_add_cancel g_vec.fst z_vec.fst).symm
    filter_upwards [hg₁.coeFn_toLp, Lp.coeFn_add v_vec.fst z_vec.fst] with ζ h1 h2
    have h3 : ((hg₁.toLp g₁ : Lp ℝ 2 μ) : ℂ → ℝ) ζ = (v_vec.fst + z_vec.fst : Lp ℝ 2 μ) ζ := by
      change (g_vec.fst : ℂ → ℝ) ζ = _; rw [hEq]
    rw [← h1, h3, h2]; rfl
  have hSplit2 : g₂ =ᵐ[μ] fun ζ => v₂ ζ + z₂ ζ := by
    have hEq : g_vec.snd = v_vec.snd + z_vec.snd := (sub_add_cancel g_vec.snd z_vec.snd).symm
    filter_upwards [hg₂.coeFn_toLp, Lp.coeFn_add v_vec.snd z_vec.snd] with ζ h1 h2
    have h3 : ((hg₂.toLp g₂ : Lp ℝ 2 μ) : ℂ → ℝ) ζ = (v_vec.snd + z_vec.snd : Lp ℝ 2 μ) ζ := by
      change (g_vec.snd : ℂ → ℝ) ζ = _; rw [hEq]
    rw [← h1, h3, h2]; rfl
  -- Helper expressing `⟪x, y⟫_ℝ` in `H` as `∫_{D_R} (x₁ y₁ + x₂ y₂)`!
  have hInnerH (x y : H) : ⟪x, y⟫_ℝ = ∫ ζ in Metric.ball (0 : ℂ) R, ((x.fst : ℂ → ℝ) ζ * (y.fst : ℂ → ℝ) ζ + (x.snd : ℂ → ℝ) ζ * (y.snd : ℂ → ℝ) ζ) := by
    change ⟪x.fst, y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ = _
    rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner x.fst y.fst) (L2.integrable_inner x.snd y.snd)]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hOrthInt : (∫ ζ in Metric.ball (0 : ℂ) R, (v₁ ζ * z₁ ζ + v₂ ζ * z₂ ζ)) = 0 := by
    rw [← hInnerH v_vec z_vec, real_inner_comm]
    exact hvOrth z_vec hzMem
  have hApprox : ∀ ε > 0, ∃ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball (0 : ℂ) R ∧
      (∫ ζ in Metric.ball (0 : ℂ) R, ((fderiv ℝ ψ ζ 1 - z₁ ζ) ^ 2 + (fderiv ℝ ψ ζ Complex.I - z₂ ζ) ^ 2)) < ε := by
    intro ε hε
    obtain ⟨x, hxPre, hxDist⟩ := Metric.mem_closure_iff.mp hzMem (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    rcases hxPre with ⟨ψ, hψ, hSupp, hSub, rfl⟩
    refine ⟨ψ, hψ, hSupp, hSub, ?_⟩
    have hNormSq : (∫ ζ in Metric.ball (0 : ℂ) R, ((fderiv ℝ ψ ζ 1 - z₁ ζ) ^ 2 + (fderiv ℝ ψ ζ Complex.I - z₂ ζ) ^ 2)) =
        ‖gradVec ψ hψ hSupp - z_vec‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hInnerH]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (gradVec ψ hψ hSupp).fst z_vec.fst, Lp.coeFn_sub (gradVec ψ hψ hSupp).snd z_vec.snd,
        (hGradMemLp ψ hψ hSupp).1.coeFn_toLp, (hGradMemLp ψ hψ hSupp).2.coeFn_toLp] with ζ h1 h2 h3 h4
      have hs1 : ((gradVec ψ hψ hSupp - z_vec).fst : ℂ → ℝ) ζ = fderiv ℝ ψ ζ 1 - z₁ ζ := by
        change ((gradVec ψ hψ hSupp).fst - z_vec.fst : Lp ℝ 2 μ) ζ = _
        rw [h1, Pi.sub_apply]
        change ((hGradMemLp ψ hψ hSupp).1.toLp _ : ℂ → ℝ) ζ - z₁ ζ = _
        rw [h3]
      have hs2 : ((gradVec ψ hψ hSupp - z_vec).snd : ℂ → ℝ) ζ = fderiv ℝ ψ ζ Complex.I - z₂ ζ := by
        change ((gradVec ψ hψ hSupp).snd - z_vec.snd : Lp ℝ 2 μ) ζ = _
        rw [h2, Pi.sub_apply]
        change ((hGradMemLp ψ hψ hSupp).2.toLp _ : ℂ → ℝ) ζ - z₂ ζ = _
        rw [h4]
      rw [hs1, hs2]; ring
    rw [hNormSq]
    rw [dist_comm, dist_eq_norm] at hxDist
    calc ‖gradVec ψ hψ hSupp - z_vec‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
          sq_lt_sq' (by linarith only [norm_nonneg (gradVec ψ hψ hSupp - z_vec), Real.sqrt_pos.mpr hε]) hxDist
      _ = ε := Real.sq_sqrt hε.le
  -- Verify `v` satisfies weak div = 0 and weak curl = 0 on `D_R`!
  have hvDiv : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (v₁ ζ * fderiv ℝ ψ ζ 1 + v₂ ζ * fderiv ℝ ψ ζ Complex.I)) = 0 := by
    intro ψ hψ hSupp hSub
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : ℂ) R) fun ζ hζ => by
      have hNot : ζ ∉ tsupport ψ := fun h => hζ (hSub h)
      have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
      simp [h0]]
    have hEq : (∫ ζ in Metric.ball (0 : ℂ) R, (v₁ ζ * fderiv ℝ ψ ζ 1 + v₂ ζ * fderiv ℝ ψ ζ Complex.I)) =
        ⟪v_vec, gradVec ψ hψ hSupp⟫_ℝ := by
      rw [hInnerH]
      refine integral_congr_ae ?_
      filter_upwards [(hGradMemLp ψ hψ hSupp).1.coeFn_toLp, (hGradMemLp ψ hψ hSupp).2.coeFn_toLp] with ζ h1 h2
      change _ = v₁ ζ * ((hGradMemLp ψ hψ hSupp).1.toLp _ : ℂ → ℝ) ζ + v₂ ζ * ((hGradMemLp ψ hψ hSupp).2.toLp _ : ℂ → ℝ) ζ
      rw [h1, h2]
    rw [hEq, real_inner_comm]
    exact hvOrth (gradVec ψ hψ hSupp) (V₀_pre.le_topologicalClosure ⟨ψ, hψ, hSupp, hSub, rfl⟩)
  have hzCurl : ∀ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (z₁ ζ * fderiv ℝ η ζ Complex.I - z₂ ζ * fderiv ℝ η ζ 1)) = 0 := by
    intro η hη hSuppη hSubη
    -- Define the continuous linear functional `L(x) = ⟪x, (η_y, -η_x)⟫_ℝ` on `H`; `L = 0` on `V₀_pre` by `integral_grad_curl_eq_zero`, hence on `V₀`!
    let w_η : H := WithLp.toLp 2 ((hGradMemLp η hη hSuppη).2.toLp _, -((hGradMemLp η hη hSuppη).1.toLp _))
    have hZeroOnPre : ∀ x ∈ V₀_pre, ⟪x, w_η⟫_ℝ = 0 := by
      rintro _ ⟨ψ, hψ, hSuppψ, hSubψ, rfl⟩
      rw [hInnerH]
      have hEq : (∫ ζ in Metric.ball (0 : ℂ) R,
          (((gradVec ψ hψ hSuppψ).fst : ℂ → ℝ) ζ * (w_η.fst : ℂ → ℝ) ζ +
            ((gradVec ψ hψ hSuppψ).snd : ℂ → ℝ) ζ * (w_η.snd : ℂ → ℝ) ζ)) =
          ∫ ζ in Metric.ball (0 : ℂ) R,
            (fderiv ℝ ψ ζ 1 * fderiv ℝ η ζ Complex.I - fderiv ℝ ψ ζ Complex.I * fderiv ℝ η ζ 1) := by
        refine integral_congr_ae ?_
        filter_upwards [(hGradMemLp ψ hψ hSuppψ).1.coeFn_toLp, (hGradMemLp ψ hψ hSuppψ).2.coeFn_toLp,
          (hGradMemLp η hη hSuppη).1.coeFn_toLp, (hGradMemLp η hη hSuppη).2.coeFn_toLp,
          Lp.coeFn_neg ((hGradMemLp η hη hSuppη).1.toLp _)] with ζ h1 h2 h3 h4 hNeg
        change ((hGradMemLp ψ hψ hSuppψ).1.toLp _ : ℂ → ℝ) ζ * ((hGradMemLp η hη hSuppη).2.toLp _ : ℂ → ℝ) ζ +
          ((hGradMemLp ψ hψ hSuppψ).2.toLp _ : ℂ → ℝ) ζ * (-((hGradMemLp η hη hSuppη).1.toLp _) : Lp ℝ 2 μ) ζ = _
        rw [h1, h2, h4, hNeg, Pi.neg_apply, h3]; ring
      rw [hEq, setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by
        have hNot : ζ ∉ tsupport ψ := fun h => hζ (hSubψ h)
        have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
        simp [h0]]
      exact integral_grad_curl_eq_zero hψ hη hSuppψ
    have hZeroOnClos : ⟪z_vec, w_η⟫_ℝ = 0 := by
      have hCont : Continuous (fun x : H => ⟪x, w_η⟫_ℝ) := continuous_id.inner continuous_const
      have hClosed : IsClosed {x : H | ⟪x, w_η⟫_ℝ = 0} := isClosed_eq hCont continuous_const
      exact closure_minimal (show (V₀_pre : Set H) ⊆ {x : H | ⟪x, w_η⟫_ℝ = 0} from hZeroOnPre) hClosed hzMem
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : ℂ) R) fun ζ hζ => by
      have hNot : ζ ∉ tsupport η := fun h => hζ (hSubη h)
      have h0 : fderiv ℝ η ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
      simp [h0]]
    rw [← hZeroOnClos, hInnerH]
    refine integral_congr_ae ?_
    filter_upwards [(hGradMemLp η hη hSuppη).1.coeFn_toLp, (hGradMemLp η hη hSuppη).2.coeFn_toLp,
      Lp.coeFn_neg ((hGradMemLp η hη hSuppη).1.toLp _)] with ζ h3 h4 hNeg
    change _ = z₁ ζ * ((hGradMemLp η hη hSuppη).2.toLp _ : ℂ → ℝ) ζ +
      z₂ ζ * (-((hGradMemLp η hη hSuppη).1.toLp _) : Lp ℝ 2 μ) ζ
    rw [h4, hNeg, Pi.neg_apply, h3]; ring
  have hvCurl : ∀ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (v₁ ζ * fderiv ℝ η ζ Complex.I - v₂ ζ * fderiv ℝ η ζ 1)) = 0 := by
    intro η hη hSuppη hSubη
    have h1 := hCurl η hη hSuppη hSubη
    have h2 := hzCurl η hη hSuppη hSubη
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : ℂ) R) fun ζ hζ => by
      have h0 : fderiv ℝ η ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => (fun h' => hζ (hSubη h')) (tsupport_fderiv_subset ℝ h)
      simp [h0]] at h1 h2 ⊢
    have hSub : (∫ ζ in Metric.ball (0 : ℂ) R, (v₁ ζ * fderiv ℝ η ζ Complex.I - v₂ ζ * fderiv ℝ η ζ 1)) =
        (∫ ζ in Metric.ball (0 : ℂ) R, (g₁ ζ * fderiv ℝ η ζ Complex.I - g₂ ζ * fderiv ℝ η ζ 1)) -
        (∫ ζ in Metric.ball (0 : ℂ) R, (z₁ ζ * fderiv ℝ η ζ Complex.I - z₂ ζ * fderiv ℝ η ζ 1)) := by
      have hI1 : IntegrableOn (fun ζ => g₁ ζ * fderiv ℝ η ζ Complex.I - g₂ ζ * fderiv ℝ η ζ 1) (Metric.ball (0 : ℂ) R) :=
        (hg₁.integrable_mul (hGradMemLp η hη hSuppη).2).sub (hg₂.integrable_mul (hGradMemLp η hη hSuppη).1)
      have hI2 : IntegrableOn (fun ζ => z₁ ζ * fderiv ℝ η ζ Complex.I - z₂ ζ * fderiv ℝ η ζ 1) (Metric.ball (0 : ℂ) R) :=
        (hz₁Lp.integrable_mul (hGradMemLp η hη hSuppη).2).sub (hz₂Lp.integrable_mul (hGradMemLp η hη hSuppη).1)
      rw [← integral_sub hI1 hI2]
      refine integral_congr_ae ?_
      filter_upwards [hSplit1, hSplit2] with ζ hs1 hs2
      rw [hs1, hs2]; ring
    rw [hSub, h1, h2, sub_self]
  refine ⟨v₁, v₂, z₁, z₂, hv₁Lp, hv₂Lp, hz₁Lp, hz₂Lp, hSplit1, hSplit2, hOrthInt, hApprox, ?_⟩
  intro ρ hρ hρR
  exact weak_cauchyRiemann_campanato_decays hρ hρR hv₁Lp hv₂Lp hvDiv hvCurl

/-- Open `a₀`-ellipse `E(p₀, a₀, R) = {(t, y) | (t - t₀)² + a₀⁻¹ (y - y₀)² < R²}` in `ℝ × ℝ`. -/
def ellipticDisk (p₀ : ℝ × ℝ) (a₀ R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - p₀.1) ^ 2 + a₀⁻¹ * (p.2 - p₀.2) ^ 2 < R ^ 2}

/-- Affine bijection `ℂ → ℝ × ℝ` mapping `Metric.ball (0 : ℂ) R` onto `ellipticDisk p₀ a₀ R`. -/
def ellipticMap (p₀ : ℝ × ℝ) (a₀ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (p₀.1 + z.re, p₀.2 + Real.sqrt a₀ * z.im)

/-- Inverse of `ellipticMap p₀ a₀`. -/
def ellipticMapInv (p₀ : ℝ × ℝ) (a₀ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 - p₀.1 : ℝ) : ℂ) + (((Real.sqrt a₀)⁻¹ * (p.2 - p₀.2) : ℝ) : ℂ) * Complex.I

lemma isOpen_ellipticDisk (p₀ : ℝ × ℝ) (a₀ R : ℝ) : IsOpen (ellipticDisk p₀ a₀ R) :=
  isOpen_lt (by fun_prop) continuous_const

lemma measurableSet_ellipticDisk (p₀ : ℝ × ℝ) (a₀ R : ℝ) : MeasurableSet (ellipticDisk p₀ a₀ R) :=
  (isOpen_ellipticDisk p₀ a₀ R).measurableSet

lemma ellipticMap_mem_ellipticDisk_iff (p₀ : ℝ × ℝ) {a₀ R : ℝ} (ha₀ : 0 < a₀) (hR : 0 < R) (z : ℂ) :
    ellipticMap p₀ a₀ z ∈ ellipticDisk p₀ a₀ R ↔ z ∈ Metric.ball (0 : ℂ) R := by
  simp only [ellipticDisk, ellipticMap, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right,
    add_sub_cancel_left]
  have hSq : a₀⁻¹ * (Real.sqrt a₀ * z.im) ^ 2 = z.im ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha₀.le, ← mul_assoc, inv_mul_cancel₀ ha₀.ne', one_mul]
  rw [hSq]
  have hNorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [← hNorm]
  exact ⟨fun h => lt_of_pow_lt_pow_left₀ 2 hR.le h, fun h => sq_lt_sq' (by linarith only [norm_nonneg z, hR]) h⟩

lemma ellipticMap_inv_left (p₀ : ℝ × ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (z : ℂ) :
    ellipticMapInv p₀ a₀ (ellipticMap p₀ a₀ z) = z := by
  have hsPos : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀
  apply Complex.ext <;> simp [ellipticMap, ellipticMapInv, inv_mul_cancel_left₀ hsPos.ne']

lemma ellipticMap_inv_right (p₀ : ℝ × ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (p : ℝ × ℝ) :
    ellipticMap p₀ a₀ (ellipticMapInv p₀ a₀ p) = p := by
  have hsPos : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀
  apply Prod.ext <;> simp [ellipticMap, ellipticMapInv, mul_inv_cancel_left₀ hsPos.ne']

/-- Exact Jacobian change-of-variables formula for `ellipticMap p₀ a₀`:
`∫ p in ellipticDisk p₀ a₀ r, f p = √a₀ * ∫ z in Metric.ball (0 : ℂ) r, f (ellipticMap p₀ a₀ z)`. -/
lemma setIntegral_ellipticDisk_eq_ball {p₀ : ℝ × ℝ} {a₀ r : ℝ} (ha₀ : 0 < a₀) (hr : 0 < r)
    {f : ℝ × ℝ → ℝ} :
    (∫ p in ellipticDisk p₀ a₀ r, f p) =
    Real.sqrt a₀ * ∫ z in Metric.ball (0 : ℂ) r, f (ellipticMap p₀ a₀ z) := by
  have hsPos : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀
  -- Define the `ℝ × ℝ → ℝ × ℝ` affine map `T(x, y) = (p₀.1 + x, p₀.2 + √a₀ * y)`!
  let g (p : ℝ × ℝ) : ℝ := (ellipticDisk p₀ a₀ r).indicator f p
  have h1 : (∫ p in ellipticDisk p₀ a₀ r, f p) = ∫ p : ℝ × ℝ, g p := (integral_indicator (measurableSet_ellipticDisk p₀ a₀ r)).symm
  have h2 : (∫ z in Metric.ball (0 : ℂ) r, f (ellipticMap p₀ a₀ z)) =
      ∫ z : ℂ, g (ellipticMap p₀ a₀ z) := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; funext z
    dsimp only [g]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((ellipticMap_mem_ellipticDisk_iff p₀ ha₀ hr z).mpr hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt (ellipticMap_mem_ellipticDisk_iff p₀ ha₀ hr z).mp hz)]
  rw [h1, h2]
  have hCompC : (∫ z : ℂ, g (ellipticMap p₀ a₀ z)) =
      ∫ q : ℝ × ℝ, g (p₀.1 + q.1, p₀.2 + Real.sqrt a₀ * q.2) := by
    have hSymm := (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z : ℂ => g (ellipticMap p₀ a₀ z))
    rw [← hSymm]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp [ellipticMap, Complex.measurableEquivRealProd]
  rw [hCompC]
  -- Helper: vertical scaling `q ↦ (q.1, c * q.2)` (`c ≠ 0`) preserves `Integrable · volume`!
  have hScaleInt {h : ℝ × ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (hh : Integrable h volume) :
      Integrable (fun q : ℝ × ℝ => h (q.1, c * q.2)) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hh ⊢
    have hProd := (integrable_prod_iff hh.aestronglyMeasurable).mp hh
    have hMapCont : Continuous (fun q : ℝ × ℝ => (q.1, c * q.2)) := by fun_prop
    have hQmp : Measure.QuasiMeasurePreserving (fun q : ℝ × ℝ => (q.1, c * q.2)) (volume.prod volume) (volume.prod volume) := by
      refine ⟨hMapCont.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hSm hS => ?_⟩
      rw [Measure.map_apply hMapCont.measurable hSm]
      rw [Measure.prod_apply hSm] at hS
      rw [Measure.prod_apply (hMapCont.measurable hSm)]
      rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hSm)] at hS
      rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left (hMapCont.measurable hSm))]
      filter_upwards [hS] with x hx
      have hPre : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ => (q.1, c * q.2)) ⁻¹' S) = (fun y => c * y) ⁻¹' (Prod.mk x ⁻¹' S) := rfl
      rw [hPre, Real.volume_preimage_mul_left hc, hx, Pi.zero_apply, mul_zero]
    have hMeas : AEStronglyMeasurable (fun q : ℝ × ℝ => h (q.1, c * q.2)) (volume.prod volume) :=
      hh.aestronglyMeasurable.comp_quasiMeasurePreserving hQmp
    rw [integrable_prod_iff hMeas]
    refine ⟨hProd.1.mono fun x hx => hx.comp_mul_left' hc, ?_⟩
    have hNormEq (x : ℝ) : (∫ y : ℝ, ‖h (x, c * y)‖) = |c|⁻¹ * ∫ y : ℝ, ‖h (x, y)‖ := by
      simpa only [smul_eq_mul, abs_inv] using MeasureTheory.Measure.integral_comp_mul_left (fun y => ‖h (x, y)‖) c
    simp_rw [hNormEq]
    exact hProd.2.const_mul |c|⁻¹
  -- Now compare `∫ p : ℝ × ℝ, g p` and `√a₀ * ∫ q : ℝ × ℝ, g (p₀.1 + q.1, p₀.2 + √a₀ * q.2)`!
  by_cases hInt : Integrable g volume
  · have hIntT : Integrable (fun q : ℝ × ℝ => g (p₀.1 + q.1, p₀.2 + Real.sqrt a₀ * q.2)) volume := by
      have hShift : Integrable (fun p : ℝ × ℝ => g (p₀.1 + p.1, p₀.2 + p.2)) volume :=
        (measurePreserving_add_left volume (p₀.1, p₀.2)).integrable_comp_emb
          (MeasurableEquiv.addLeft (p₀.1, p₀.2)).measurableEmbedding |>.mpr hInt
      exact hScaleInt hsPos.ne' hShift
    rw [Measure.volume_eq_prod ℝ ℝ] at hInt hIntT ⊢
    rw [MeasureTheory.integral_prod _ hInt, MeasureTheory.integral_prod _ hIntT, ← integral_const_mul]
    rw [← MeasureTheory.integral_add_left_eq_self (fun x => ∫ y : ℝ, g (x, y)) p₀.1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← MeasureTheory.integral_add_left_eq_self (fun y => g (p₀.1 + x, y)) p₀.2]
    have hMul := MeasureTheory.Measure.integral_comp_mul_left (fun y => g (p₀.1 + x, p₀.2 + y)) (Real.sqrt a₀)
    rw [abs_inv, abs_of_pos hsPos, smul_eq_mul] at hMul
    rw [hMul, ← mul_assoc, mul_inv_cancel₀ hsPos.ne', one_mul]
  · have hNotIntT : ¬Integrable (fun q : ℝ × ℝ => g (p₀.1 + q.1, p₀.2 + Real.sqrt a₀ * q.2)) volume := by
      intro hIntT
      apply hInt
      have hShift : Integrable (fun p : ℝ × ℝ => g (p₀.1 + p.1, p₀.2 + p.2)) volume := by
        have h1 := hScaleInt (inv_ne_zero hsPos.ne') hIntT
        refine h1.congr (Eventually.of_forall fun p => ?_)
        dsimp only; rw [mul_inv_cancel_left₀ hsPos.ne']
      have hUnshift := (measurePreserving_add_left volume (-p₀.1, -p₀.2)).integrable_comp_emb
        (MeasurableEquiv.addLeft (-p₀.1, -p₀.2)).measurableEmbedding |>.mpr hShift
      refine hUnshift.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add, add_neg_cancel_left]
    rw [integral_undef hInt, integral_undef hNotIntT, mul_zero]

lemma volume_real_ellipticDisk (p₀ : ℝ × ℝ) {a₀ r : ℝ} (ha₀ : 0 < a₀) (hr : 0 < r) :
    volume.real (ellipticDisk p₀ a₀ r) = Real.sqrt a₀ * Real.pi * r ^ 2 := by
  have h1 := setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hr (f := fun _ => (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, volume_real_complex_ball hr] at h1
  linarith only [h1]

set_option maxHeartbeats 600000 in
/-- **Main Export of Module 4 (`exists_ellipticHarmonic_split`)**:
Given `p₀ : ℝ × ℝ`, `0 < a₀`, `0 < R`, and ANY weakly curl-free `L²(E_R)` pair `(g_t, g_y)` on
`E_R := ellipticDisk p₀ a₀ R` (i.e. `∫ (g_t * ∂_y ψ - g_y * ∂_t ψ) = 0` for all `ψ ∈ C^∞_c(E_R)`),
there exist `(v_t, v_y)` and `(z_t, z_y)` in `L²(E_R)` such that:
1. `g_t =ᵐ[E_R] v_t + z_t` and `g_y =ᵐ[E_R] v_y + z_y`
2. `(A₀-Orthogonality)` `∫_{E_R} (v_t z_t + a₀ v_y z_y) = 0`
3. `(V₀-Approximation)` for every `ε > 0`, there is `ψ ∈ C^∞_c(E_R)` with
   `∫_{E_R} ((∂_t ψ - z_t)² + a₀ (∂_y ψ - z_y)²) < ε`
4. `(Sharp Campanato Energy Decay)` for every `0 < ρ ≤ R`:
   `∫_{E_ρ} (v_t² + a₀ v_y²) ≤ (ρ / R)² ∫_{E_R} (v_t² + a₀ v_y²)`
5. `(Sharp Campanato Mean-Oscillation Decay)` for every `0 < ρ ≤ R` and ANY `c₁, c₂ : ℝ`:
   `∫_{E_ρ} ((v_t - (v_t)_ρ)² + a₀ (v_y - (v_y)_ρ)²) ≤ (ρ / R)⁴ ∫_{E_R} ((v_t - c₁)² + a₀ (v_y - c₂)²)`. -/
theorem exists_ellipticHarmonic_split {p₀ : ℝ × ℝ} {a₀ R : ℝ} (ha₀ : 0 < a₀) (hR : 0 < R)
    {g_t g_y : ℝ × ℝ → ℝ}
    (hgt : MemLp g_t 2 (volume.restrict (ellipticDisk p₀ a₀ R)))
    (hgy : MemLp g_y 2 (volume.restrict (ellipticDisk p₀ a₀ R)))
    (hCurl : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ ellipticDisk p₀ a₀ R →
      (∫ p : ℝ × ℝ, (g_t p * fderiv ℝ ψ p (0, 1) - g_y p * fderiv ℝ ψ p (1, 0))) = 0) :
    ∃ (v_t v_y z_t z_y : ℝ × ℝ → ℝ),
      MemLp v_t 2 (volume.restrict (ellipticDisk p₀ a₀ R)) ∧
      MemLp v_y 2 (volume.restrict (ellipticDisk p₀ a₀ R)) ∧
      MemLp z_t 2 (volume.restrict (ellipticDisk p₀ a₀ R)) ∧
      MemLp z_y 2 (volume.restrict (ellipticDisk p₀ a₀ R)) ∧
      (g_t =ᵐ[volume.restrict (ellipticDisk p₀ a₀ R)] fun p => v_t p + z_t p) ∧
      (g_y =ᵐ[volume.restrict (ellipticDisk p₀ a₀ R)] fun p => v_y p + z_y p) ∧
      ((∫ p in ellipticDisk p₀ a₀ R, (v_t p * z_t p + a₀ * v_y p * z_y p)) = 0) ∧
      (∀ ε > 0, ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ellipticDisk p₀ a₀ R ∧
        (∫ p in ellipticDisk p₀ a₀ R, ((fderiv ℝ ψ p (1, 0) - z_t p) ^ 2 + a₀ * (fderiv ℝ ψ p (0, 1) - z_y p) ^ 2)) < ε) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
        ((∫ p in ellipticDisk p₀ a₀ ρ, ((v_t p) ^ 2 + a₀ * (v_y p) ^ 2)) ≤
          (ρ / R) ^ 2 * ∫ p in ellipticDisk p₀ a₀ R, ((v_t p) ^ 2 + a₀ * (v_y p) ^ 2)) ∧
        (∀ c₁ c₂ : ℝ,
          let vol_ρ := Real.sqrt a₀ * Real.pi * ρ ^ 2
          let vt_avg := vol_ρ⁻¹ * ∫ p in ellipticDisk p₀ a₀ ρ, v_t p
          let vy_avg := vol_ρ⁻¹ * ∫ p in ellipticDisk p₀ a₀ ρ, v_y p
          (∫ p in ellipticDisk p₀ a₀ ρ, ((v_t p - vt_avg) ^ 2 + a₀ * (v_y p - vy_avg) ^ 2)) ≤
          (ρ / R) ^ 4 * ∫ p in ellipticDisk p₀ a₀ R, ((v_t p - c₁) ^ 2 + a₀ * (v_y p - c₂) ^ 2))) := by
  have hsPos : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀
  -- Helper: pull `MemLp` and a.e. equality across `ellipticMap` and `ellipticMapInv`!
  let Φ : ℂ → ℝ × ℝ := ellipticMap p₀ a₀
  let Ψ : ℝ × ℝ → ℂ := ellipticMapInv p₀ a₀
  have hΦCont : Continuous Φ := by unfold Φ ellipticMap; fun_prop
  have hΨCont : Continuous Ψ := by unfold Ψ ellipticMapInv; fun_prop
  have hΦSmooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    (contDiff_const.add Complex.reCLM.contDiff).prodMk (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff))
  have hΨSmooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const))).mul contDiff_const)
  have hQmpΦ : Measure.QuasiMeasurePreserving Φ (volume.restrict (Metric.ball (0 : ℂ) R))
      (volume.restrict (ellipticDisk p₀ a₀ R)) := by
    refine ⟨hΦCont.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hSm hS => ?_⟩
    rw [Measure.map_apply hΦCont.measurable hSm]
    rw [Measure.restrict_apply' (measurableSet_ellipticDisk p₀ a₀ R)] at hS
    rw [Measure.restrict_apply' measurableSet_ball]
    have hInt := setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR (f := S.indicator (fun _ => (1 : ℝ)))
    have hL0 : (∫ p in ellipticDisk p₀ a₀ R, S.indicator (fun _ => (1 : ℝ)) p) = 0 := by
      rw [setIntegral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Set.inter_comm, hS, ENNReal.toReal_zero]
    rw [hL0] at hInt
    have hR0 : (∫ z in Metric.ball (0 : ℂ) R, S.indicator (fun _ => (1 : ℝ)) (Φ z)) = 0 :=
      (mul_eq_zero.mp hInt.symm).resolve_left hsPos.ne'
    have hIndEq : (fun z => S.indicator (fun _ => (1 : ℝ)) (Φ z)) = (Φ ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
      funext z; by_cases h : Φ z ∈ S <;> simp [h]
    rw [hIndEq, setIntegral_indicator (hΦCont.measurable hSm), setIntegral_const, smul_eq_mul, mul_one] at hR0
    have hFin : volume (Metric.ball (0 : ℂ) R ∩ Φ ⁻¹' S) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt MeasureTheory.measure_ball_lt_top).ne
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hR0
    rw [Set.inter_comm]
    exact hR0.resolve_right hFin
  have hQmpΨ : Measure.QuasiMeasurePreserving Ψ (volume.restrict (ellipticDisk p₀ a₀ R))
      (volume.restrict (Metric.ball (0 : ℂ) R)) := by
    refine ⟨hΨCont.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hSm hS => ?_⟩
    rw [Measure.map_apply hΨCont.measurable hSm]
    rw [Measure.restrict_apply' measurableSet_ball] at hS
    rw [Measure.restrict_apply' (measurableSet_ellipticDisk p₀ a₀ R)]
    have hInt := setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR (f := (Ψ ⁻¹' S).indicator (fun _ => (1 : ℝ)))
    have hIndEq : (fun z => (Ψ ⁻¹' S).indicator (fun _ => (1 : ℝ)) (Φ z)) = S.indicator (fun _ => (1 : ℝ)) := by
      funext z; by_cases hz : z ∈ S <;> simp [Ψ, Φ, hz, ellipticMap_inv_left p₀ ha₀]
    rw [hIndEq, setIntegral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Set.inter_comm, hS, ENNReal.toReal_zero, mul_zero] at hInt
    rw [setIntegral_indicator (hΨCont.measurable hSm), setIntegral_const, smul_eq_mul, mul_one] at hInt
    have hFin : volume (ellipticDisk p₀ a₀ R ∩ Ψ ⁻¹' S) ≠ ⊤ := by
      have hVol : volume (ellipticDisk p₀ a₀ R) < ⊤ := by
        have h1 : ellipticDisk p₀ a₀ R ⊆ Metric.ball p₀ (R * max 1 (Real.sqrt a₀) + 1) := by
          intro p hp
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [ellipticDisk, Set.mem_setOf_eq] at hp
          have h1 : (p.1 - p₀.1) ^ 2 < R ^ 2 := by nlinarith only [hp, inv_nonneg.mpr ha₀.le, sq_nonneg (p.2 - p₀.2)]
          have h2 : (p.2 - p₀.2) ^ 2 < (R * Real.sqrt a₀) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt ha₀.le]
            have h3 : a₀⁻¹ * (p.2 - p₀.2) ^ 2 < R ^ 2 := by nlinarith only [hp, sq_nonneg (p.1 - p₀.1)]
            have := mul_lt_mul_of_pos_left h3 ha₀
            rwa [← mul_assoc, mul_inv_cancel₀ ha₀.ne', one_mul, mul_comm a₀] at this
          have ha1 : |p.1 - p₀.1| < R := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
          have ha2 : |p.2 - p₀.2| < R * Real.sqrt a₀ := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_pos hR hsPos).le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
          exact max_lt (by nlinarith only [ha1, hR, le_max_left 1 (Real.sqrt a₀)])
            (by nlinarith only [ha2, hR, le_max_right 1 (Real.sqrt a₀)])
        exact (measure_mono h1).trans_lt MeasureTheory.measure_ball_lt_top
      exact ((measure_mono Set.inter_subset_left).trans_lt hVol).ne
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hInt
    rw [Set.inter_comm]
    exact hInt.resolve_right hFin
  have hΦMemLp {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (ellipticDisk p₀ a₀ R))) :
      MemLp (fun z : ℂ => f (Φ z)) 2 (volume.restrict (Metric.ball (0 : ℂ) R)) := by
    have hMeas : AEStronglyMeasurable (fun z : ℂ => f (Φ z)) (volume.restrict (Metric.ball (0 : ℂ) R)) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving hQmpΦ
    rw [memLp_two_iff_integrable_sq hMeas]
    have hEq := setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR (f := fun p => (f p) ^ 2)
    have hPos : IntegrableOn (fun p => (f p) ^ 2) (ellipticDisk p₀ a₀ R) := hf.integrable_sq
    by_contra hNot
    have h1 : (∫ p in ellipticDisk p₀ a₀ R, (f p) ^ 2) = 0 := by
      rw [hEq, integral_undef hNot, mul_zero]
    have hAE0 : (fun p => (f p) ^ 2) =ᵐ[volume.restrict (ellipticDisk p₀ a₀ R)] (fun _ => (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hPos).mp h1
    have hAE0' : ((fun p => (f p) ^ 2) ∘ Φ) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) R)] ((fun _ => (0 : ℝ)) ∘ Φ) :=
      Measure.QuasiMeasurePreserving.ae_eq_comp hQmpΦ hAE0
    exact hNot ((integrable_zero _ _ _).congr (hAE0'.mono fun z hz => by simpa only [Function.comp_apply] using! hz.symm))
  have hΨMemLp {h : ℂ → ℝ} (hh : MemLp h 2 (volume.restrict (Metric.ball (0 : ℂ) R))) :
      MemLp (fun p : ℝ × ℝ => h (Ψ p)) 2 (volume.restrict (ellipticDisk p₀ a₀ R)) := by
    have hMeas : AEStronglyMeasurable (fun p => h (Ψ p)) (volume.restrict (ellipticDisk p₀ a₀ R)) :=
      hh.aestronglyMeasurable.comp_quasiMeasurePreserving hQmpΨ
    rw [memLp_two_iff_integrable_sq hMeas]
    by_contra hNot
    have hEq := setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR (f := fun p => (h (Ψ p)) ^ 2)
    rw [integral_undef hNot] at hEq
    have hR0 : (∫ z in Metric.ball (0 : ℂ) R, (h z) ^ 2) = 0 := by
      have hSymm := (mul_eq_zero.mp hEq.symm).resolve_left hsPos.ne'
      simpa only [Ψ, Φ, ellipticMap_inv_left p₀ ha₀] using hSymm
    have hAE0 : (fun z => (h z) ^ 2) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) R)] (fun _ => (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hh.integrable_sq).mp hR0
    have hAE0' : ((fun z => (h z) ^ 2) ∘ Ψ) =ᵐ[volume.restrict (ellipticDisk p₀ a₀ R)] ((fun _ => (0 : ℝ)) ∘ Ψ) :=
      Measure.QuasiMeasurePreserving.ae_eq_comp hQmpΨ hAE0
    exact hNot ((integrable_zero _ _ _).congr (hAE0'.mono fun p hp => by simpa only [Function.comp_apply] using! hp.symm))
  -- Rescaled field on `D(0, R)`: `g₁(z) = g_t(Φ z)`, `g₂(z) = √a₀ * g_y(Φ z)`!
  let g₁ (z : ℂ) : ℝ := g_t (Φ z)
  let g₂ (z : ℂ) : ℝ := Real.sqrt a₀ * g_y (Φ z)
  have hg₁Lp : MemLp g₁ 2 (volume.restrict (Metric.ball (0 : ℂ) R)) := hΦMemLp hgt
  have hg₂Lp : MemLp g₂ 2 (volume.restrict (Metric.ball (0 : ℂ) R)) := (hΦMemLp hgy).const_mul (Real.sqrt a₀)
  -- Verify `g₁, g₂` is weakly curl-free on `D(0, R)`!
  have hCurlDisk : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : ℂ) R →
      (∫ ζ : ℂ, (g₁ ζ * fderiv ℝ ψ ζ Complex.I - g₂ ζ * fderiv ℝ ψ ζ 1)) = 0 := by
    intro ψ hψ hSupp hSub
    let η : ℝ × ℝ → ℝ := fun p => ψ (Ψ p)
    have hηSmooth : ContDiff ℝ (⊤ : ℕ∞) η := hψ.comp hΨSmooth
    let hHomeo : ℂ ≃ₜ ℝ × ℝ :=
      { toFun := Φ
        invFun := Ψ
        left_inv := ellipticMap_inv_left p₀ ha₀
        right_inv := ellipticMap_inv_right p₀ ha₀
        continuous_toFun := hΦCont
        continuous_invFun := hΨCont }
    have hηSupp : HasCompactSupport η := hSupp.comp_homeomorph hHomeo.symm
    have hηSub : tsupport η ⊆ ellipticDisk p₀ a₀ R := by
      have hSubImg : tsupport η ⊆ Φ '' tsupport ψ := by
        refine closure_minimal (fun p hp => ?_) (hHomeo.isClosed_image.mpr (isClosed_tsupport ψ))
        exact ⟨Ψ p, subset_tsupport ψ hp, ellipticMap_inv_right p₀ ha₀ p⟩
      refine hSubImg.trans ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (ellipticMap_mem_ellipticDisk_iff p₀ ha₀ hR z).mpr (hSub hz)
    have hΦDeriv (z : ℂ) : HasFDerivAt Φ (ContinuousLinearMap.prod Complex.reCLM ((Real.sqrt a₀) • Complex.imCLM)) z := by
      have h1 : HasFDerivAt (fun w : ℂ => p₀.1 + w.re) Complex.reCLM z := by
        simpa only [zero_add] using! (hasFDerivAt_const p₀.1 z).add Complex.reCLM.hasFDerivAt
      have h2 : HasFDerivAt (fun w : ℂ => p₀.2 + Real.sqrt a₀ * w.im) ((Real.sqrt a₀) • Complex.imCLM) z := by
        simpa only [zero_add] using! (hasFDerivAt_const p₀.2 z).add (Complex.imCLM.hasFDerivAt.const_smul (Real.sqrt a₀))
      exact h1.prodMk h2
    have hDeriv1 (z : ℂ) : fderiv ℝ ψ z 1 = fderiv ℝ η (Φ z) (1, 0) := by
      have hComp : HasFDerivAt (fun w => η (Φ w)) ((fderiv ℝ η (Φ z)).comp _) z :=
        (hηSmooth.differentiable (by simp) (Φ z)).hasFDerivAt.comp z (hΦDeriv z)
      have hEqFun : (fun w => η (Φ w)) = ψ := funext fun w => by simp [η, Ψ, Φ, ellipticMap_inv_left p₀ ha₀]
      rw [hEqFun] at hComp
      rw [hComp.fderiv]; simp
    have hDerivI (z : ℂ) : fderiv ℝ ψ z Complex.I = Real.sqrt a₀ * fderiv ℝ η (Φ z) (0, 1) := by
      have hComp : HasFDerivAt (fun w => η (Φ w)) ((fderiv ℝ η (Φ z)).comp _) z :=
        (hηSmooth.differentiable (by simp) (Φ z)).hasFDerivAt.comp z (hΦDeriv z)
      have hEqFun : (fun w => η (Φ w)) = ψ := funext fun w => by simp [η, Ψ, Φ, ellipticMap_inv_left p₀ ha₀]
      rw [hEqFun] at hComp
      rw [hComp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        Complex.reCLM_apply, ContinuousLinearMap.smul_apply, Complex.imCLM_apply,
        Complex.I_re, Complex.I_im, smul_eq_mul, mul_one]
      have hVec : ((0 : ℝ), Real.sqrt a₀) = Real.sqrt a₀ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hVec, map_smul, smul_eq_mul]
    have hZero := hCurl η hηSmooth hηSupp hηSub
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ellipticDisk p₀ a₀ R) fun p hp => by
      have h0 : fderiv ℝ η p = 0 := image_eq_zero_of_notMem_tsupport fun h => (fun h' => hp (hηSub h')) (tsupport_fderiv_subset ℝ h)
      simp [h0]] at hZero
    rw [setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR] at hZero
    have hBall0 : (∫ z in Metric.ball (0 : ℂ) R, (g_t (Φ z) * fderiv ℝ η (Φ z) (0, 1) - g_y (Φ z) * fderiv ℝ η (Φ z) (1, 0))) = 0 :=
      (mul_eq_zero.mp hZero).resolve_left hsPos.ne'
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : ℂ) R) fun z hz => by
      have h0 : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => (fun h' => hz (hSub h')) (tsupport_fderiv_subset ℝ h)
      simp [h0]]
    have hScale : (∫ z in Metric.ball (0 : ℂ) R, (g₁ z * fderiv ℝ ψ z Complex.I - g₂ z * fderiv ℝ ψ z 1)) =
        Real.sqrt a₀ * ∫ z in Metric.ball (0 : ℂ) R, (g_t (Φ z) * fderiv ℝ η (Φ z) (0, 1) - g_y (Φ z) * fderiv ℝ η (Φ z) (1, 0)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [g₁, g₂]; rw [hDeriv1 z, hDerivI z]; ring
    rw [hScale, hBall0, mul_zero]
  -- Apply `exists_diskHarmonic_split` on `D(0, R)` and push forward via `Ψ = ellipticMapInv p₀ a₀`!
  obtain ⟨u₁, u₂, w₁, w₂, hu₁, hu₂, hw₁, hw₂, hSp1, hSp2, hOrthD, hAppD, hDecD⟩ :=
    exists_diskHarmonic_split hR hg₁Lp hg₂Lp hCurlDisk
  let v_t (p : ℝ × ℝ) : ℝ := u₁ (Ψ p)
  let v_y (p : ℝ × ℝ) : ℝ := (Real.sqrt a₀)⁻¹ * u₂ (Ψ p)
  let z_t (p : ℝ × ℝ) : ℝ := w₁ (Ψ p)
  let z_y (p : ℝ × ℝ) : ℝ := (Real.sqrt a₀)⁻¹ * w₂ (Ψ p)
  refine ⟨v_t, v_y, z_t, z_y, hΨMemLp hu₁, (hΨMemLp hu₂).const_mul _, hΨMemLp hw₁, (hΨMemLp hw₂).const_mul _,
    ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Measure.QuasiMeasurePreserving.ae_eq_comp hQmpΨ hSp1] with p hp
    simpa only [Function.comp_apply, g₁, v_t, z_t, Φ, Ψ, ellipticMap_inv_right p₀ ha₀] using hp
  · filter_upwards [Measure.QuasiMeasurePreserving.ae_eq_comp hQmpΨ hSp2] with p hp
    simp only [Function.comp_apply, g₂, Φ, Ψ, ellipticMap_inv_right p₀ ha₀] at hp
    dsimp only [v_y, z_y]
    rw [← mul_add, ← hp, inv_mul_cancel_left₀ hsPos.ne']
  · rw [setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR]
    have hEq : (fun z => v_t (Φ z) * z_t (Φ z) + a₀ * v_y (Φ z) * z_y (Φ z)) =
        fun z => u₁ z * w₁ z + u₂ z * w₂ z := by
      funext z; dsimp only [v_t, v_y, z_t, z_y, Ψ, Φ]; rw [ellipticMap_inv_left p₀ ha₀]
      have hSq : a₀ * ((Real.sqrt a₀)⁻¹ * (Real.sqrt a₀)⁻¹) = 1 := by
        rw [← sq, inv_pow, Real.sq_sqrt ha₀.le, mul_inv_cancel₀ ha₀.ne']
      calc u₁ z * w₁ z + a₀ * ((Real.sqrt a₀)⁻¹ * u₂ z) * ((Real.sqrt a₀)⁻¹ * w₂ z)
          = u₁ z * w₁ z + (a₀ * ((Real.sqrt a₀)⁻¹ * (Real.sqrt a₀)⁻¹)) * (u₂ z * w₂ z) := by ring
        _ = u₁ z * w₁ z + u₂ z * w₂ z := by rw [hSq, one_mul]
    rw [hEq, hOrthD, mul_zero]
  · intro ε hε
    obtain ⟨ψ, hψ, hSupp, hSub, hSmall⟩ := hAppD (ε / Real.sqrt a₀) (div_pos hε hsPos)
    let η (p : ℝ × ℝ) : ℝ := ψ (Ψ p)
    let hHomeo : ℂ ≃ₜ ℝ × ℝ :=
      { toFun := Φ, invFun := Ψ, left_inv := ellipticMap_inv_left p₀ ha₀,
        right_inv := ellipticMap_inv_right p₀ ha₀, continuous_toFun := hΦCont, continuous_invFun := hΨCont }
    have hηSub : tsupport η ⊆ ellipticDisk p₀ a₀ R := by
      have hSubImg : tsupport η ⊆ Φ '' tsupport ψ := by
        refine closure_minimal (fun p hp => ?_) (hHomeo.isClosed_image.mpr (isClosed_tsupport ψ))
        exact ⟨Ψ p, subset_tsupport ψ hp, ellipticMap_inv_right p₀ ha₀ p⟩
      refine hSubImg.trans ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (ellipticMap_mem_ellipticDisk_iff p₀ ha₀ hR z).mpr (hSub hz)
    refine ⟨η, hψ.comp hΨSmooth, hSupp.comp_homeomorph hHomeo.symm, hηSub, ?_⟩
    rw [setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR]
    have hΦDeriv (z : ℂ) : HasFDerivAt Φ (ContinuousLinearMap.prod Complex.reCLM ((Real.sqrt a₀) • Complex.imCLM)) z := by
      have h1 : HasFDerivAt (fun w : ℂ => p₀.1 + w.re) Complex.reCLM z := by
        simpa only [zero_add] using! (hasFDerivAt_const p₀.1 z).add Complex.reCLM.hasFDerivAt
      have h2 : HasFDerivAt (fun w : ℂ => p₀.2 + Real.sqrt a₀ * w.im) ((Real.sqrt a₀) • Complex.imCLM) z := by
        simpa only [zero_add] using! (hasFDerivAt_const p₀.2 z).add (Complex.imCLM.hasFDerivAt.const_smul (Real.sqrt a₀))
      exact h1.prodMk h2
    have hD1 (z : ℂ) : fderiv ℝ η (Φ z) (1, 0) = fderiv ℝ ψ z 1 := by
      have hComp : HasFDerivAt (fun w => η (Φ w)) ((fderiv ℝ η (Φ z)).comp _) z :=
        ((hψ.comp hΨSmooth).differentiable (by simp) (Φ z)).hasFDerivAt.comp z (hΦDeriv z)
      have hEqFun : (fun w => η (Φ w)) = ψ := funext fun w => by simp [η, Ψ, Φ, ellipticMap_inv_left p₀ ha₀]
      rw [hEqFun] at hComp
      simpa using (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hComp.fderiv).symm
    have hD2 (z : ℂ) : Real.sqrt a₀ * fderiv ℝ η (Φ z) (0, 1) = fderiv ℝ ψ z Complex.I := by
      have hComp : HasFDerivAt (fun w => η (Φ w)) ((fderiv ℝ η (Φ z)).comp _) z :=
        ((hψ.comp hΨSmooth).differentiable (by simp) (Φ z)).hasFDerivAt.comp z (hΦDeriv z)
      have hEqFun : (fun w => η (Φ w)) = ψ := funext fun w => by simp [η, Ψ, Φ, ellipticMap_inv_left p₀ ha₀]
      rw [hEqFun] at hComp
      have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) hComp.fderiv
      try dsimp only at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        Complex.reCLM_apply, ContinuousLinearMap.smul_apply, Complex.imCLM_apply,
        Complex.I_re, Complex.I_im, smul_eq_mul, mul_one] at h
      have hVec : ((0 : ℝ), Real.sqrt a₀) = Real.sqrt a₀ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hVec, map_smul, smul_eq_mul] at h
      exact h.symm
    have hEq : (fun z => (fderiv ℝ η (Φ z) (1, 0) - z_t (Φ z)) ^ 2 + a₀ * (fderiv ℝ η (Φ z) (0, 1) - z_y (Φ z)) ^ 2) =
        fun z => (fderiv ℝ ψ z 1 - w₁ z) ^ 2 + (fderiv ℝ ψ z Complex.I - w₂ z) ^ 2 := by
      funext z; dsimp only [z_t, z_y, Ψ, Φ]; rw [ellipticMap_inv_left p₀ ha₀, hD1 z]
      have hY : a₀ * (fderiv ℝ η (Φ z) (0, 1) - (Real.sqrt a₀)⁻¹ * w₂ z) ^ 2 =
          (Real.sqrt a₀ * fderiv ℝ η (Φ z) (0, 1) - w₂ z) ^ 2 := by
        calc a₀ * (fderiv ℝ η (Φ z) (0, 1) - (Real.sqrt a₀)⁻¹ * w₂ z) ^ 2
            = (Real.sqrt a₀) ^ 2 * (fderiv ℝ η (Φ z) (0, 1) - (Real.sqrt a₀)⁻¹ * w₂ z) ^ 2 := by rw [Real.sq_sqrt ha₀.le]
          _ = (Real.sqrt a₀ * (fderiv ℝ η (Φ z) (0, 1) - (Real.sqrt a₀)⁻¹ * w₂ z)) ^ 2 := (mul_pow _ _ 2).symm
          _ = (Real.sqrt a₀ * fderiv ℝ η (Φ z) (0, 1) - w₂ z) ^ 2 := by
            rw [mul_sub, mul_inv_cancel_left₀ hsPos.ne']
      rw [hY, hD2 z]
    rw [hEq]
    calc Real.sqrt a₀ * ∫ z in Metric.ball (0 : ℂ) R, ((fderiv ℝ ψ z 1 - w₁ z) ^ 2 + (fderiv ℝ ψ z Complex.I - w₂ z) ^ 2)
        < Real.sqrt a₀ * (ε / Real.sqrt a₀) := mul_lt_mul_of_pos_left hSmall hsPos
      _ = ε := mul_div_cancel₀ ε hsPos.ne'
  · intro ρ hρ hρR
    have hEqSq (c₁ c₂ : ℝ) (z : ℂ) :
        (v_t (ellipticMap p₀ a₀ z) - c₁) ^ 2 + a₀ * (v_y (ellipticMap p₀ a₀ z) - c₂) ^ 2 =
        (u₁ z - c₁) ^ 2 + (u₂ z - Real.sqrt a₀ * c₂) ^ 2 := by
      dsimp only [v_t, v_y, Ψ]; rw [ellipticMap_inv_left p₀ ha₀]
      have hY : a₀ * ((Real.sqrt a₀)⁻¹ * u₂ z - c₂) ^ 2 = (u₂ z - Real.sqrt a₀ * c₂) ^ 2 := by
        calc a₀ * ((Real.sqrt a₀)⁻¹ * u₂ z - c₂) ^ 2
            = (Real.sqrt a₀) ^ 2 * ((Real.sqrt a₀)⁻¹ * u₂ z - c₂) ^ 2 := by rw [Real.sq_sqrt ha₀.le]
          _ = (Real.sqrt a₀ * ((Real.sqrt a₀)⁻¹ * u₂ z - c₂)) ^ 2 := (mul_pow _ _ 2).symm
          _ = (u₂ z - Real.sqrt a₀ * c₂) ^ 2 := by rw [mul_sub, mul_inv_cancel_left₀ hsPos.ne']
      rw [hY]
    constructor
    · rw [setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hρ,
        setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR]
      have hEq0 (z : ℂ) : (v_t (ellipticMap p₀ a₀ z)) ^ 2 + a₀ * (v_y (ellipticMap p₀ a₀ z)) ^ 2 = (u₁ z) ^ 2 + (u₂ z) ^ 2 := by
        simpa only [sub_zero, mul_zero] using hEqSq 0 0 z
      simp_rw [hEq0]
      rw [← mul_assoc, mul_comm ((ρ / R) ^ 2) (Real.sqrt a₀), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hDecD ρ hρ hρR).1 hsPos.le
    · intro c₁ c₂
      dsimp only
      have hAvg1 : (Real.sqrt a₀ * Real.pi * ρ ^ 2)⁻¹ * ∫ p in ellipticDisk p₀ a₀ ρ, v_t p =
          (Real.pi * ρ ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) ρ, u₁ z := by
        rw [setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hρ]
        have hEq : (fun z => v_t (ellipticMap p₀ a₀ z)) = u₁ := funext fun z => by simp [v_t, Ψ, ellipticMap_inv_left p₀ ha₀]
        rw [hEq]
        have hπρ : Real.pi * ρ ^ 2 ≠ 0 := by positivity
        field_simp [hsPos.ne', hπρ]
      have hAvg2 : Real.sqrt a₀ * ((Real.sqrt a₀ * Real.pi * ρ ^ 2)⁻¹ * ∫ p in ellipticDisk p₀ a₀ ρ, v_y p) =
          (Real.pi * ρ ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) ρ, u₂ z := by
        rw [setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hρ]
        have hEq : (fun z => v_y (ellipticMap p₀ a₀ z)) = fun z => (Real.sqrt a₀)⁻¹ * u₂ z :=
          funext fun z => by simp [v_y, Ψ, ellipticMap_inv_left p₀ ha₀]
        rw [hEq, integral_const_mul]
        have hπρ : Real.pi * ρ ^ 2 ≠ 0 := by positivity
        field_simp [hsPos.ne', hπρ]
      rw [setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hρ,
        setIntegral_ellipticDisk_eq_ball (p₀ := p₀) ha₀ hR]
      simp_rw [hEqSq, hAvg1, hAvg2]
      rw [← mul_assoc, mul_comm ((ρ / R) ^ 4) (Real.sqrt a₀), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hDecD ρ hρ hρR).2 c₁ (Real.sqrt a₀ * c₂)) hsPos.le

end

end AggarwalHuang
