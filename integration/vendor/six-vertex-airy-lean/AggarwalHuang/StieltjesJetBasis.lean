import AggarwalHuang.StieltjesDerivatives
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Universal Stieltjes Jet Basis and Positive Compactly Supported Jet-Matching Densities

This module implements the constructive Stieltjes jet-matching backbone of Pillar 2:

1. **Part 1 — Universal Unit-Interval Stieltjes Jet Basis (`exists_unitInterval_stieltjesJet_basis`)**:
   Using a finite-dimensional orthogonality argument on `EuclideanSpace ℝ (Fin K × Bool)` and a
   degree-`2K` complex polynomial divisibility argument on `(X - I)^K (X + I)^K`, we prove that
   the linear map sending zero-mean continuous functions supported in `(-1/2, 1/2)` to their first
   `K` Stieltjes derivatives at `Complex.I` is surjective. This yields universal basis functions
   `ψ_re, ψ_im` with uniform `L∞` norm bound `M_K`.
2. **Part 2 — Shifted-Box + Perturbation Positive Probability Density (`exists_positive_density_matching_stieltjesJet`)**:
   Given any `ρs ∈ [B⁻¹, B]`, `us ∈ [-B, B]`, `x_c ∈ ℝ`, `L ≥ B⁻¹`, `τs = c₁ L⁻¹`,
   `η = π τs ρs`, and target `K`-jet `a : Fin K → ℂ` at `ws = x_c + i η` with
   `a 0 = us + i π ρs` and `η^j ‖a j‖ ≤ c₁_small` for `1 ≤ j < K`, we construct an explicit
   probability density `ρ₀ = ρs 1_{[a_box, b_box]} + φ((· - x_c) / η)` supported on `[a_box, b_box]`
   of length `1 / ρs` such that:
   - `ρs / 2 ≤ ρ₀ ≤ (3 / 2) ρs` on `[a_box, b_box]`, `∫ ρ₀ = 1`,
   - `iteratedDeriv j (stieltjesTransform μ₀) ws = a j` for all `j < K`,
   - `τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4` on `Metric.ball ws (η / 2)`, and
   - `‖iteratedDeriv k (stieltjesTransform μ₀) w‖ ≤ C_k * η^(-k)` for all `k ≥ 1` on `Metric.ball ws (η / 2)`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Polynomial
open scoped BigOperators Topology Real ENNReal ComplexConjugate InnerProductSpace

noncomputable section

/-! ### Part 1: Universal Unit-Interval Stieltjes Jet Basis -/

/-- Auxiliary tent function supported inside `(c - r, c + r)` with total integral `1`. -/
private def unitTent (c r u : ℝ) : ℝ :=
  r⁻¹ * max 0 (1 - |u - c| / r)

private lemma continuous_unitTent (c r : ℝ) : Continuous (unitTent c r) := by
  unfold unitTent
  fun_prop

private lemma unitTent_nonneg {c r : ℝ} (hr : 0 < r) (u : ℝ) : 0 ≤ unitTent c r u :=
  mul_nonneg (inv_nonneg.mpr hr.le) (le_max_left _ _)

private lemma unitTent_eq_zero_of_ge {c r u : ℝ} (hr : 0 < r) (h : r ≤ |u - c|) :
    unitTent c r u = 0 := by
  unfold unitTent
  have h1 : 1 ≤ |u - c| / r := (one_le_div hr).mpr h
  rw [max_eq_left (by linarith), mul_zero]

private lemma integral_unitTent {c r a b : ℝ} (hr : 0 < r) (ha : a ≤ c - r) (hb : c + r ≤ b) :
    ∫ u in a..b, unitTent c r u = 1 := by
  have hSplit1 : ∫ u in a..b, unitTent c r u = ∫ u in (c - r)..(c + r), unitTent c r u := by
    have hL : ∫ u in a..(c - r), unitTent c r u = 0 := by
      have hCongr : ∫ u in a..(c - r), unitTent c r u = ∫ _u in a..(c - r), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha] at hu
        exact unitTent_eq_zero_of_ge hr (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])
      rw [hCongr, intervalIntegral.integral_zero]
    have hR : ∫ u in (c + r)..b, unitTent c r u = 0 := by
      have hCongr : ∫ u in (c + r)..b, unitTent c r u = ∫ _u in (c + r)..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hb] at hu
        exact unitTent_eq_zero_of_ge hr (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1])
      rw [hCongr, intervalIntegral.integral_zero]
    have hInt (x y : ℝ) := (continuous_unitTent c r).intervalIntegrable (μ := volume) x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt a (c - r)) (hInt (c - r) b),
      hL, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hInt (c - r) (c + r)) (hInt (c + r) b),
      hR, add_zero]
  rw [hSplit1]
  have hInt (x y : ℝ) := (continuous_unitTent c r).intervalIntegrable (μ := volume) x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (c - r) c) (hInt c (c + r))]
  have hLeft : ∫ u in (c - r)..c, unitTent c r u = 1 / 2 := by
    have hEq : EqOn (unitTent c r) (fun u => r⁻¹ * (1 + (u - c) / r)) (uIcc (c - r) c) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      have habs : |u - c| = -(u - c) := abs_of_nonpos (by linarith [hu.2])
      have hnonneg : 0 ≤ 1 + (u - c) / r := by
        have : -r ≤ u - c := by linarith [hu.1]
        have : -1 ≤ (u - c) / r := by rw [le_div_iff₀ hr]; linarith
        linarith
      simp only [unitTent, habs, neg_div, sub_neg_eq_add, max_eq_right hnonneg]
    rw [intervalIntegral.integral_congr hEq]
    have hF (u : ℝ) : HasDerivAt (fun x => r⁻¹ * (x + (x - c) ^ 2 / (2 * r)))
        (r⁻¹ * (1 + (u - c) / r)) u := by
      have h1 : HasDerivAt (fun x => (x - c) ^ 2) (2 * (u - c) ^ 1 * 1) u :=
        ((hasDerivAt_id u).sub_const c).pow 2
      have h2 := ((hasDerivAt_id u).add (h1.div_const (2 * r))).const_mul r⁻¹
      convert h2 using 1
      · rfl
      · simp only [pow_one, mul_one]
        field_simp [hr.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
      ((continuous_const.mul (continuous_const.add ((continuous_id.sub continuous_const).div_const r))).intervalIntegrable _ _)]
    field_simp [hr.ne']; ring
  have hRight : ∫ u in c..(c + r), unitTent c r u = 1 / 2 := by
    have hEq : EqOn (unitTent c r) (fun u => r⁻¹ * (1 - (u - c) / r)) (uIcc c (c + r)) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      have habs : |u - c| = u - c := abs_of_nonneg (by linarith [hu.1])
      have hnonneg : 0 ≤ 1 - (u - c) / r := by
        have : u - c ≤ r := by linarith [hu.2]
        have : (u - c) / r ≤ 1 := (div_le_one hr).mpr this
        linarith
      simp only [unitTent, habs, max_eq_right hnonneg]
    rw [intervalIntegral.integral_congr hEq]
    have hF (u : ℝ) : HasDerivAt (fun x => r⁻¹ * (x - (x - c) ^ 2 / (2 * r)))
        (r⁻¹ * (1 - (u - c) / r)) u := by
      have h1 : HasDerivAt (fun x => (x - c) ^ 2) (2 * (u - c) ^ 1 * 1) u :=
        ((hasDerivAt_id u).sub_const c).pow 2
      have h2 := ((hasDerivAt_id u).sub (h1.div_const (2 * r))).const_mul r⁻¹
      convert h2 using 1
      · rfl
      · simp only [pow_one, mul_one]
        field_simp [hr.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
      ((continuous_const.mul (continuous_const.sub ((continuous_id.sub continuous_const).div_const r))).intervalIntegrable _ _)]
    field_simp [hr.ne']; ring
  rw [hLeft, hRight]; norm_num

/-- A continuous function on `[-1/2, 1/2]` orthogonal to all zero-mean continuous functions
supported in `(-1/2, 1/2)` is constant on `(-1/2, 1/2)`. -/
private lemma continuous_const_of_ortho_zeroMean {h : ℝ → ℝ} (hh : Continuous h)
    (hOrtho : ∀ f : ℝ → ℝ, Continuous f → (∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → f u = 0) →
      (∫ u in (-1 / 2 : ℝ)..(1 / 2), f u = 0) →
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), f u * h u = 0) :
    ∃ α : ℝ, ∀ u ∈ Ioo (-1 / 2 : ℝ) (1 / 2), h u = α := by
  refine ⟨h 0, fun x hx => ?_⟩
  by_contra hne
  have hDiff : 0 < |h x - h 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ := |h x - h 0| / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨r₁, hr₁, hC1⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := x)) δ hδ
  obtain ⟨r₂, hr₂, hC2⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := 0)) δ hδ
  let r := min (min r₁ r₂) (min (min (x + 1 / 2) (1 / 2 - x)) (1 / 4)) / 2
  have hr : 0 < r := by
    have hx1 : 0 < x + 1 / 2 := by linarith [hx.1]
    have hx2 : 0 < 1 / 2 - x := by linarith [hx.2]
    dsimp only [r]; positivity
  have hr_lt_r1 : r < r₁ := by
    have h1 : r ≤ r₁ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hr_lt_r2 : r < r₂ := by
    have h1 : r ≤ r₂ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  have hxrL : -1 / 2 < x - r := by
    have h1 : r ≤ (x + 1 / 2) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) (by norm_num)
    linarith [hx.1]
  have hxrR : x + r < 1 / 2 := by
    have h1 : r ≤ (1 / 2 - x) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) (by norm_num)
    linarith [hx.2]
  have h0rL : -1 / 2 < 0 - r := by
    have h1 : r ≤ (1 / 4) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  have h0rR : 0 + r < 1 / 2 := by
    have h1 : r ≤ (1 / 4) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  let f (u : ℝ) : ℝ := unitTent x r u - unitTent 0 r u
  have hfC : Continuous f := (continuous_unitTent x r).sub (continuous_unitTent 0 r)
  have hfSupp : ∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → f u = 0 := fun u hu => by
    have h1 : r ≤ |u - x| := by
      rcases le_or_gt u (-1 / 2) with hle | hgt
      · rw [abs_of_nonpos (by linarith [hx.1])]; linarith
      · have hge : 1 / 2 ≤ u := not_lt.mp fun hlt => hu ⟨hgt, hlt⟩
        rw [abs_of_nonneg (by linarith [hx.2])]; linarith
    have h2 : r ≤ |u - 0| := by
      rcases le_or_gt u (-1 / 2) with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have hge : 1 / 2 ≤ u := not_lt.mp fun hlt => hu ⟨hgt, hlt⟩
        rw [abs_of_nonneg (by linarith)]; linarith
    simp only [f, unitTent_eq_zero_of_ge hr h1, unitTent_eq_zero_of_ge hr h2, sub_self]
  have hfInt : ∫ u in (-1 / 2 : ℝ)..(1 / 2), f u = 0 := by
    rw [intervalIntegral.integral_sub ((continuous_unitTent x r).intervalIntegrable _ _)
      ((continuous_unitTent 0 r).intervalIntegrable _ _),
      integral_unitTent hr hxrL.le hxrR.le, integral_unitTent hr h0rL.le h0rR.le, sub_self]
  have hZero := hOrtho f hfC hfSupp hfInt
  have hApprox (c : ℝ) (hL : -1 / 2 ≤ c - r) (hR : c + r ≤ 1 / 2)
      (hC : ∀ u, |u - c| < r → |h u - h c| < δ) :
      |(∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent c r u * h u) - h c| ≤ δ := by
    have h1 : h c = ∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent c r u * h c := by
      rw [intervalIntegral.integral_mul_const, integral_unitTent hr hL hR, one_mul]
    have hDiff :
        (∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent c r u * h u - unitTent c r u * h c) =
          (∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent c r u * h u) -
          (∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent c r u * h c) :=
      intervalIntegral.integral_sub
        (((continuous_unitTent c r).mul hh).intervalIntegrable _ _)
        (((continuous_unitTent c r).mul continuous_const).intervalIntegrable _ _)
    rw [h1, ← hDiff]
    have hSub : ∀ u, unitTent c r u * h u - unitTent c r u * h c = unitTent c r u * (h u - h c) :=
      fun u => by ring
    simp_rw [hSub]
    have hAbs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (f := fun u => unitTent c r u * (h u - h c)) (by norm_num)
    refine hAbs.trans ?_
    have hPt : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), |unitTent c r u * (h u - h c)| ≤ unitTent c r u * δ := by
      intro u _
      rw [abs_mul, abs_of_nonneg (unitTent_nonneg hr u)]
      by_cases hlt : |u - c| < r
      · exact mul_le_mul_of_nonneg_left (hC u hlt).le (unitTent_nonneg hr u)
      · rw [unitTent_eq_zero_of_ge hr (le_of_not_gt hlt), zero_mul, zero_mul]
    have hMono := intervalIntegral.integral_mono_on (μ := volume) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
      ((((continuous_unitTent c r).mul (hh.sub continuous_const)).abs).intervalIntegrable _ _)
      (((continuous_unitTent c r).mul continuous_const).intervalIntegrable _ _) hPt
    change (∫ u in (-1 / 2 : ℝ)..(1 / 2), |unitTent c r u * (h u - h c)|) ≤
      (∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent c r u * δ) at hMono
    rw [intervalIntegral.integral_mul_const, integral_unitTent hr hL hR, one_mul] at hMono
    exact hMono
  have hA1 := hApprox x hxrL.le hxrR.le (fun u hu => by
    simpa only [Real.dist_eq] using hC1 (by simpa only [Real.dist_eq] using hu.trans hr_lt_r1))
  have hA2 := hApprox 0 h0rL.le h0rR.le (fun u hu => by
    simpa only [Real.dist_eq] using hC2 (by simpa only [Real.dist_eq] using hu.trans hr_lt_r2))
  have hSplit : ∫ u in (-1 / 2 : ℝ)..(1 / 2), f u * h u =
      (∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent x r u * h u) -
      (∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent 0 r u * h u) := by
    have hEq : (fun u => f u * h u) = fun u => unitTent x r u * h u - unitTent 0 r u * h u := by
      funext u; dsimp only [f]; ring
    rw [hEq]
    exact intervalIntegral.integral_sub (((continuous_unitTent x r).mul hh).intervalIntegrable _ _)
      (((continuous_unitTent 0 r).mul hh).intervalIntegrable _ _)
  rw [hSplit] at hZero
  have hEqInt : ∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent x r u * h u =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent 0 r u * h u := sub_eq_zero.mp hZero
  have hTri : |h x - h 0| ≤
      |(∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent x r u * h u) - h x| +
      |(∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent 0 r u * h u) - h 0| := by
    rw [hEqInt, abs_sub_comm _ (h x)]
    calc |h x - h 0| = |(h x - ∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent 0 r u * h u) +
          ((∫ u in (-1 / 2 : ℝ)..(1 / 2), unitTent 0 r u * h u) - h 0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  dsimp only [δ] at hA1 hA2
  linarith only [hTri, hA1, hA2, hDiff]

/-- Polynomial linear independence of `{(u - I)^{-(j+1)}}_{j < K}` plus `1` on `(-1/2, 1/2)`. -/
private lemma stieltjesJet_coeff_eq_zero_of_re_const {K : ℕ} {c : Fin K → ℂ} {α : ℝ}
    (hConst : ∀ u ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      (∑ j : Fin K, c j * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1))).re = α) :
    ∀ j : Fin K, c j = 0 := by
  -- Define `P(X) = 2 α (X - I)^K (X + I)^K - ∑ c_j j! (X - I)^{K-1-j} (X + I)^K - ∑ conj(c_j) j! (X - I)^K (X + I)^{K-1-j}`.
  let pMinus : ℂ[X] := X - C Complex.I
  let pPlus : ℂ[X] := X + C Complex.I
  let S₁ : ℂ[X] := ∑ j : Fin K, C (c j * (j.val.factorial : ℂ)) * pMinus ^ (K - 1 - j.val)
  let S₂ : ℂ[X] := ∑ j : Fin K, C (conj (c j) * (j.val.factorial : ℂ)) * pPlus ^ (K - 1 - j.val)
  let P : ℂ[X] := C (2 * (α : ℂ)) * pMinus ^ K * pPlus ^ K - S₁ * pPlus ^ K - pMinus ^ K * S₂
  -- Every real `u ∈ (-1/2, 1/2)` is a root of `P`!
  have hRoot : ∀ u ∈ Ioo (-1 / 2 : ℝ) (1 / 2), P.IsRoot (u : ℂ) := by
    intro u hu
    have hNeM : (u : ℂ) - Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    have hNeP : (u : ℂ) + Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    have hRe := hConst u hu
    have hSum2 : (∑ j : Fin K, c j * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1))) +
        (∑ j : Fin K, conj (c j) * ((j.val.factorial : ℂ) / ((u : ℂ) + Complex.I) ^ (j.val + 1))) =
        2 * (α : ℂ) := by
      have hConj : conj (∑ j : Fin K, c j * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1))) =
          ∑ j : Fin K, conj (c j) * ((j.val.factorial : ℂ) / ((u : ℂ) + Complex.I) ^ (j.val + 1)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, map_div₀, map_natCast, map_pow, map_sub, Complex.conj_ofReal, Complex.conj_I,
          sub_neg_eq_add]
      rw [← hConj, Complex.add_conj, hRe]; push_cast; ring
    have hEvalS1 : S₁.eval (u : ℂ) = ((u : ℂ) - Complex.I) ^ K *
        ∑ j : Fin K, c j * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1)) := by
      simp only [S₁, pMinus, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hPow : ((u : ℂ) - Complex.I) ^ K =
          ((u : ℂ) - Complex.I) ^ (K - 1 - j.val) * ((u : ℂ) - Complex.I) ^ (j.val + 1) := by
        rw [← pow_add]; congr 1; have := j.isLt; omega
      rw [hPow]
      have hPowNe : ((u : ℂ) - Complex.I) ^ (j.val + 1) ≠ 0 := pow_ne_zero _ hNeM
      field_simp [hPowNe]
    have hEvalS2 : S₂.eval (u : ℂ) = ((u : ℂ) + Complex.I) ^ K *
        ∑ j : Fin K, conj (c j) * ((j.val.factorial : ℂ) / ((u : ℂ) + Complex.I) ^ (j.val + 1)) := by
      simp only [S₂, pPlus, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hPow : ((u : ℂ) + Complex.I) ^ K =
          ((u : ℂ) + Complex.I) ^ (K - 1 - j.val) * ((u : ℂ) + Complex.I) ^ (j.val + 1) := by
        rw [← pow_add]; congr 1; have := j.isLt; omega
      rw [hPow]
      have hPowNe : ((u : ℂ) + Complex.I) ^ (j.val + 1) ≠ 0 := pow_ne_zero _ hNeP
      field_simp [hPowNe]
    rw [Polynomial.IsRoot.def]
    simp only [P, eval_sub, eval_mul, eval_C, eval_pow, pMinus, pPlus, eval_sub, eval_add, eval_X]
    rw [hEvalS1, hEvalS2]
    have hFact : 2 * (α : ℂ) * ((u : ℂ) - Complex.I) ^ K * ((u : ℂ) + Complex.I) ^ K -
        ((u : ℂ) - Complex.I) ^ K *
          (∑ j : Fin K, c j * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1))) *
          ((u : ℂ) + Complex.I) ^ K -
        ((u : ℂ) - Complex.I) ^ K *
          (((u : ℂ) + Complex.I) ^ K *
            ∑ j : Fin K, conj (c j) * ((j.val.factorial : ℂ) / ((u : ℂ) + Complex.I) ^ (j.val + 1))) =
        ((u : ℂ) - Complex.I) ^ K * ((u : ℂ) + Complex.I) ^ K *
          (2 * (α : ℂ) -
            ((∑ j : Fin K, c j * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1))) +
             (∑ j : Fin K, conj (c j) * ((j.val.factorial : ℂ) / ((u : ℂ) + Complex.I) ^ (j.val + 1))))) := by
      ring
    rw [hFact, hSum2, sub_self, mul_zero]
  -- Infinitely many roots implies `P = 0`!
  have hPZero : P = 0 := by
    by_contra hPne
    have hInf : (Set.image ((↑) : ℝ → ℂ) (Ioo (-1 / 2 : ℝ) (1 / 2))).Infinite :=
      (Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).image Complex.ofReal_injective.injOn
    have hSub : Set.image ((↑) : ℝ → ℂ) (Ioo (-1 / 2 : ℝ) (1 / 2)) ⊆ (P.roots.toFinset : Set ℂ) := by
      rintro z ⟨u, hu, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPne]
      exact hRoot u hu
    exact hInf ((Finset.finite_toSet _).subset hSub)
  -- Check the `X^(2K)` coefficient of `P`: forces `α = 0`!
  have hDegPM : pMinus.natDegree = 1 := natDegree_X_sub_C _
  have hDegPP : pPlus.natDegree = 1 := by
    have : pPlus = X - C (-Complex.I) := by simp [pPlus, sub_neg_eq_add]
    rw [this]; exact natDegree_X_sub_C _
  have hMonPM : pMinus.Monic := monic_X_sub_C _
  have hMonPP : pPlus.Monic := by
    have : pPlus = X - C (-Complex.I) := by simp [pPlus, sub_neg_eq_add]
    rw [this]; exact monic_X_sub_C _
  -- If `K = 0`, vacuous; otherwise extract `coeff (2 * K)` to get `α = 0`!
  intro j
  have hKPos : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  have hDegS1 : S₁.natDegree < K := by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hKPos, fun k _ => ?_⟩
    calc (C (c k * (k.val.factorial : ℂ)) * pMinus ^ (K - 1 - k.val)).natDegree
        ≤ (C (c k * (k.val.factorial : ℂ))).natDegree + (pMinus ^ (K - 1 - k.val)).natDegree :=
          natDegree_mul_le
      _ = K - 1 - k.val := by rw [natDegree_C, zero_add, hMonPM.natDegree_pow, hDegPM, mul_one]
      _ < K := by have := k.isLt; omega
  have hDegS2 : S₂.natDegree < K := by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hKPos, fun k _ => ?_⟩
    calc (C (conj (c k) * (k.val.factorial : ℂ)) * pPlus ^ (K - 1 - k.val)).natDegree
        ≤ (C (conj (c k) * (k.val.factorial : ℂ))).natDegree + (pPlus ^ (K - 1 - k.val)).natDegree :=
          natDegree_mul_le
      _ = K - 1 - k.val := by rw [natDegree_C, zero_add, hMonPP.natDegree_pow, hDegPP, mul_one]
      _ < K := by have := k.isLt; omega
  have hDegS1P : (S₁ * pPlus ^ K).natDegree < 2 * K := by
    calc (S₁ * pPlus ^ K).natDegree ≤ S₁.natDegree + (pPlus ^ K).natDegree := natDegree_mul_le
      _ = S₁.natDegree + K := by rw [hMonPP.natDegree_pow, hDegPP, mul_one]
      _ < 2 * K := by omega
  have hDegS2M : (pMinus ^ K * S₂).natDegree < 2 * K := by
    calc (pMinus ^ K * S₂).natDegree ≤ (pMinus ^ K).natDegree + S₂.natDegree := natDegree_mul_le
      _ = K + S₂.natDegree := by rw [hMonPM.natDegree_pow, hDegPM, mul_one]
      _ < 2 * K := by omega
  have hAlpha : 2 * (α : ℂ) = 0 := by
    have hCoeff := congrArg (fun Q : ℂ[X] => Q.coeff (2 * K)) hPZero
    simp only [P, coeff_sub, coeff_zero] at hCoeff
    rw [coeff_eq_zero_of_natDegree_lt hDegS1P, coeff_eq_zero_of_natDegree_lt hDegS2M,
      sub_zero, sub_zero] at hCoeff
    have hMon2 : (pMinus ^ K * pPlus ^ K).Monic := (hMonPM.pow K).mul (hMonPP.pow K)
    have hDeg2 : (pMinus ^ K * pPlus ^ K).natDegree = 2 * K := by
      rw [hMonPM.pow K |>.natDegree_mul (hMonPP.pow K), hMonPM.natDegree_pow, hMonPP.natDegree_pow,
        hDegPM, hDegPP]; omega
    rw [mul_assoc, coeff_C_mul, ← hDeg2, hMon2.coeff_natDegree, mul_one] at hCoeff
    exact hCoeff
  -- Now `S₁ * pPlus ^ K = -(pMinus ^ K * S₂)`, so `pMinus ^ K ∣ S₁ * pPlus ^ K`, hence `pMinus ^ K ∣ S₁`!
  have hDiv1 : pMinus ^ K ∣ S₁ * pPlus ^ K := by
    refine ⟨-S₂, ?_⟩
    have hEq : S₁ * pPlus ^ K + pMinus ^ K * S₂ = 0 := by
      have h1 := hPZero
      dsimp only [P] at h1
      rw [hAlpha, map_zero, zero_mul, zero_mul, zero_sub] at h1
      linear_combination -h1
    linear_combination hEq
  have hCop : IsCoprime (pMinus ^ K) (pPlus ^ K) := by
    refine (IsCoprime.pow_left (IsCoprime.pow_right ?_))
    refine ⟨C (-(2 * Complex.I)⁻¹), C ((2 * Complex.I)⁻¹), ?_⟩
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    have hAlg : C (-(2 * Complex.I)⁻¹) * (X - C Complex.I) + C ((2 * Complex.I)⁻¹) * (X + C Complex.I) =
        C (-(2 * Complex.I)⁻¹ * (-Complex.I) + (2 * Complex.I)⁻¹ * Complex.I) := by
      simp only [map_add, map_mul, map_neg]; ring
    rw [hAlg]
    have hOne : -(2 * Complex.I)⁻¹ * (-Complex.I) + (2 * Complex.I)⁻¹ * Complex.I = 1 := by
      field_simp [h2I]; ring
    rw [hOne, map_one]
  have hDivS1 : pMinus ^ K ∣ S₁ := hCop.dvd_of_dvd_mul_right hDiv1
  have hS1Zero : S₁ = 0 := by
    by_contra hNe
    have hLe := Polynomial.natDegree_le_of_dvd hDivS1 hNe
    rw [hMonPM.natDegree_pow, hDegPM, mul_one] at hLe
    omega
  -- `S₁ = ∑ c_j j! (X - I)^{K - 1 - j} = 0` implies every `c_j = 0` by evaluating at `X + I`!
  have hComp : S₁.comp (X + C Complex.I) = 0 := by rw [hS1Zero, zero_comp]
  have hEvalC : S₁.comp (X + C Complex.I) =
      ∑ k : Fin K, C (c k * (k.val.factorial : ℂ)) * X ^ (K - 1 - k.val) := by
    simp only [S₁, pMinus, sum_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right]
  rw [hEvalC] at hComp
  have hCj := congrArg (fun Q : ℂ[X] => Q.coeff (K - 1 - j.val)) hComp
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hCj
  rw [Finset.sum_eq_single j] at hCj
  · simp only [↓reduceIte, mul_one] at hCj
    have hFacNe : (j.val.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.mp hCj).resolve_right hFacNe
  · intro k _ hk
    have hNe : K - 1 - j.val ≠ K - 1 - k.val := by
      have hj := j.isLt; have hkLt := k.isLt
      intro heq; apply hk; exact Fin.ext (by omega)
    simp [hNe]
  · intro hjMem; exact absurd (Finset.mem_univ j) hjMem

set_option maxHeartbeats 1000000 in
/-- **Universal Unit-Interval Stieltjes Jet Basis:**
For any `K : ℕ`, there exist continuous functions `ψ_re, ψ_im : Fin K → ℝ → ℝ` supported inside
`(-1/2, 1/2)` with zero integral that realize the `2 K` standard real/imaginary basis vectors of
the `K`-jet of the Stieltjes transform at `Complex.I`. -/
theorem exists_unitInterval_stieltjesJet_basis (K : ℕ) :
    ∃ (ψ_re ψ_im : Fin K → ℝ → ℝ) (M : ℝ), 0 < M ∧
      (∀ k, Continuous (ψ_re k) ∧ Continuous (ψ_im k)) ∧
      (∀ k u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → ψ_re k u = 0 ∧ ψ_im k u = 0) ∧
      (∀ k, (∫ u in (-1 / 2 : ℝ)..(1 / 2), ψ_re k u = 0) ∧
            (∫ u in (-1 / 2 : ℝ)..(1 / 2), ψ_im k u = 0)) ∧
      (∀ k u, |ψ_re k u| ≤ M ∧ |ψ_im k u| ≤ M) ∧
      (∀ j k : Fin K,
        (∫ u in (-1 / 2 : ℝ)..(1 / 2),
          (ψ_re k u : ℂ) * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1))) =
            if j = k then (1 : ℂ) else 0) ∧
      (∀ j k : Fin K,
        (∫ u in (-1 / 2 : ℝ)..(1 / 2),
          (ψ_im k u : ℂ) * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1))) =
            if j = k then Complex.I else 0) := by
  let E := EuclideanSpace ℝ (Fin K × Bool)
  let V : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | Continuous f ∧ (∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → f u = 0) ∧
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), f u = 0}
      zero_mem' := ⟨continuous_const, fun _ _ => rfl, by simp⟩
      add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, fun u hu => by simp [hf.2.1 u hu, hg.2.1 u hu], by
        simp only [Pi.add_apply]
        rw [intervalIntegral.integral_add (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _),
          hf.2.2, hg.2.2, add_zero]⟩
      smul_mem' := fun a {f} hf => ⟨continuous_const.mul hf.1, fun u hu => by simp [hf.2.1 u hu], by
        simpa only [Pi.smul_apply, smul_eq_mul, mul_zero] using!
          (intervalIntegral.integral_const_mul a f (a := -1 / 2) (b := 1 / 2)).trans (by rw [hf.2.2, mul_zero])⟩ }
  let ker (j : Fin K) (u : ℝ) : ℂ := (j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1)
  have hKerC (j : Fin K) : Continuous (ker j) := by
    unfold ker
    have hC : Continuous (fun u : ℝ => ((u : ℂ) - Complex.I) ^ (j.val + 1)) := by fun_prop
    refine continuous_const.div hC (fun u => pow_ne_zero _ (fun h0 => ?_))
    have := congrArg Complex.im h0
    simp at this
  let kerR (idx : Fin K × Bool) (u : ℝ) : ℝ :=
    if idx.2 then (ker idx.1 u).re else (ker idx.1 u).im
  have hKerRC (idx : Fin K × Bool) : Continuous (kerR idx) := by
    unfold kerR; split_ifs
    · exact Complex.continuous_re.comp (hKerC idx.1)
    · exact Complex.continuous_im.comp (hKerC idx.1)
  let T : V →ₗ[ℝ] E :=
    { toFun := fun f => WithLp.toLp 2 (fun idx : Fin K × Bool =>
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), f.val u * kerR idx u)
      map_add' := fun f g => by
        ext idx
        simp only [PiLp.toLp_apply, Submodule.coe_add, Pi.add_apply, add_mul]
        exact intervalIntegral.integral_add ((f.property.1.mul (hKerRC idx)).intervalIntegrable _ _)
          ((g.property.1.mul (hKerRC idx)).intervalIntegrable _ _)
      map_smul' := fun a f => by
        ext idx
        simp only [PiLp.toLp_apply, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul a _ }
  -- Prove `T` is surjective via `(LinearMap.range T)ᗮ = ⊥`!
  have hSurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff]
    rw [Submodule.eq_bot_iff]
    intro v hv
    let c : Fin K → ℂ := fun j => ⟨v (j, true), -v (j, false)⟩
    have hKerSum (u : ℝ) :
        (∑ j : Fin K, c j * ker j u).re =
          ∑ idx : Fin K × Bool, v idx * kerR idx u := by
      rw [Complex.re_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, kerR, ↓reduceIte, Bool.false_eq_true, Complex.mul_re, c]
      ring
    have hOrtho : ∀ f : ℝ → ℝ, Continuous f → (∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → f u = 0) →
        (∫ u in (-1 / 2 : ℝ)..(1 / 2), f u = 0) →
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), f u * (∑ j : Fin K, c j * ker j u).re = 0 := by
      intro f hfC hfS hfI
      have hInner0 : ⟪T ⟨f, hfC, hfS, hfI⟩, v⟫_ℝ = 0 := hv (T ⟨f, hfC, hfS, hfI⟩) ⟨⟨f, hfC, hfS, hfI⟩, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hInner0
      simp only [dotProduct, star_trivial, T, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at hInner0
      have hEq : (fun u => f u * (∑ j : Fin K, c j * ker j u).re) =
          fun u => ∑ idx : Fin K × Bool, v idx * (f u * kerR idx u) := by
        funext u; rw [hKerSum u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      have hInt (idx : Fin K × Bool) :
          IntervalIntegrable (fun u => v idx * (f u * kerR idx u)) volume (-1 / 2) (1 / 2) :=
        (hfC.mul (hKerRC idx)).intervalIntegrable _ _ |>.const_mul _
      rw [hEq, intervalIntegral.integral_finsetSum fun idx _ => hInt idx]
      simp_rw [intervalIntegral.integral_const_mul]
      exact hInner0
    have hhC : Continuous (fun u : ℝ => (∑ j : Fin K, c j * ker j u).re) :=
      Complex.continuous_re.comp (continuous_finsetSum _ fun j _ => continuous_const.mul (hKerC j))
    obtain ⟨α, hα⟩ := continuous_const_of_ortho_zeroMean hhC hOrtho
    have hc0 := stieltjesJet_coeff_eq_zero_of_re_const hα
    ext ⟨j, b⟩
    have hcj := hc0 j
    cases b
    · have := congrArg Complex.im hcj; simp [c] at this; exact this
    · have := congrArg Complex.re hcj; simp [c] at this; exact this
  -- Pick preimages of the standard basis vectors `(k, true)` and `(k, false)`!
  let eVec (k : Fin K) (b : Bool) : E :=
    WithLp.toLp 2 (fun idx : Fin K × Bool => if idx = (k, b) then (1 : ℝ) else 0)
  have hPre (k : Fin K) (b : Bool) : ∃ f : V, T f = eVec k b := hSurj (eVec k b)
  choose f_re hf_re using fun k => hPre k true
  choose f_im hf_im using fun k => hPre k false
  let ψ_re (k : Fin K) : ℝ → ℝ := (f_re k).val
  let ψ_im (k : Fin K) : ℝ → ℝ := (f_im k).val
  -- Uniform bound `M` on `[-1/2, 1/2]` (and hence all of `ℝ` by compact support)!
  have hBdOne (f : V) : ∃ B > 0, ∀ u : ℝ, |f.val u| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).exists_bound_of_continuousOn
      f.property.1.continuousOn
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u => ?_⟩
    by_cases hu : u ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    · have h1 : |f.val u| ≤ B := by simpa only [Real.norm_eq_abs] using hB u (Ioo_subset_Icc_self hu)
      exact h1.trans (le_max_left _ _)
    · rw [f.property.2.1 u hu, abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  choose B_re hBrePos hBre using fun k => hBdOne (f_re k)
  choose B_im hBimPos hBim using fun k => hBdOne (f_im k)
  let M : ℝ := 1 + ∑ k : Fin K, (B_re k + B_im k)
  have hMPos : 0 < M := by
    have hSum : 0 ≤ ∑ k : Fin K, (B_re k + B_im k) :=
      Finset.sum_nonneg fun k _ => add_nonneg (hBrePos k).le (hBimPos k).le
    dsimp only [M]; linarith
  have hEvalC (f : V) (j : Fin K) :
      (∫ u in (-1 / 2 : ℝ)..(1 / 2), (f.val u : ℂ) * ker j u) =
        ⟨(T f) (j, true), (T f) (j, false)⟩ := by
    have hIntC : IntervalIntegrable (fun u => (f.val u : ℂ) * ker j u) volume (-1 / 2) (1 / 2) :=
      ((Complex.continuous_ofReal.comp f.property.1).mul (hKerC j)).intervalIntegrable _ _
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hIntC]
      simp [T, kerR]
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hIntC]
      simp [T, kerR]
  refine ⟨ψ_re, ψ_im, M, hMPos,
    fun k => ⟨(f_re k).property.1, (f_im k).property.1⟩,
    fun k u hu => ⟨(f_re k).property.2.1 u hu, (f_im k).property.2.1 u hu⟩,
    fun k => ⟨(f_re k).property.2.2, (f_im k).property.2.2⟩,
    fun k u => ?_, fun j k => ?_, fun j k => ?_⟩
  · have hLe (g : Fin K → ℝ) (hg : ∀ i, 0 ≤ g i) : g k ≤ ∑ i : Fin K, g i :=
      Finset.single_le_sum (fun i _ => hg i) (Finset.mem_univ k)
    have h1 : B_re k ≤ M := by
      have := hLe (fun i => B_re i + B_im i) (fun i => add_nonneg (hBrePos i).le (hBimPos i).le)
      have hBim0 := (hBimPos k).le; dsimp only [M]; linarith
    have h2 : B_im k ≤ M := by
      have := hLe (fun i => B_re i + B_im i) (fun i => add_nonneg (hBrePos i).le (hBimPos i).le)
      have hBre0 := (hBrePos k).le; dsimp only [M]; linarith
    exact ⟨(hBre k u).trans h1, (hBim k u).trans h2⟩
  · change (∫ u in (-1 / 2 : ℝ)..(1 / 2), ((f_re k).val u : ℂ) * ker j u) = _
    rw [hEvalC (f_re k) j, hf_re k]
    apply Complex.ext <;> by_cases hjk : j = k <;> simp [eVec, hjk]
  · change (∫ u in (-1 / 2 : ℝ)..(1 / 2), ((f_im k).val u : ℂ) * ker j u) = _
    rw [hEvalC (f_im k) j, hf_im k]
    apply Complex.ext <;> by_cases hjk : j = k <;> simp [eVec, hjk]

set_option maxHeartbeats 1200000 in
/-- Linear combination matching any target complex vector `w : Fin K → ℂ` on `(-1/2, 1/2)`. -/
theorem exists_unitInterval_stieltjesJet_matching (K : ℕ) :
    ∃ C_jet > 0, ∀ (w : Fin K → ℂ) {W : ℝ}, (∀ j, ‖w j‖ ≤ W) → 0 ≤ W →
      ∃ φ : ℝ → ℝ, Continuous φ ∧
        (∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → φ u = 0) ∧
        (∫ u in (-1 / 2 : ℝ)..(1 / 2), φ u = 0) ∧
        (∀ u, |φ u| ≤ C_jet * W) ∧
        (∀ j : Fin K,
          (∫ u in (-1 / 2 : ℝ)..(1 / 2),
            (φ u : ℂ) * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1))) = w j) := by
  obtain ⟨ψ_re, ψ_im, M, hM, hC, hSupp, hZero, hBd, hRe, hIm⟩ :=
    exists_unitInterval_stieltjesJet_basis K
  refine ⟨2 * ((K : ℝ) + 1) * M, by positivity, fun w W hw hW => ?_⟩
  let φ (u : ℝ) : ℝ := ∑ k : Fin K, ((w k).re * ψ_re k u + (w k).im * ψ_im k u)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (hC k).1).add (continuous_const.mul (hC k).2)
  · intro u hu
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(hSupp k u hu).1, (hSupp k u hu).2, mul_zero, mul_zero, add_zero]
  · let g (k : Fin K) (u : ℝ) := (w k).re * ψ_re k u + (w k).im * ψ_im k u
    have hI (k : Fin K) : IntervalIntegrable (g k) volume (-1 / 2 : ℝ) (1 / 2) :=
      (((continuous_const.mul (hC k).1).add (continuous_const.mul (hC k).2)).intervalIntegrable _ _)
    change (∫ u in (-1 / 2 : ℝ)..(1 / 2), ∑ k, g k u) = 0
    rw [intervalIntegral.integral_finsetSum (fun k _ => hI k)]
    refine Finset.sum_eq_zero fun k _ => ?_
    dsimp only [g]
    have hRe : IntervalIntegrable (fun u => (w k).re * ψ_re k u) volume (-1 / 2) (1 / 2) :=
      (hC k).1.intervalIntegrable _ _ |>.const_mul _
    have hIm : IntervalIntegrable (fun u => (w k).im * ψ_im k u) volume (-1 / 2) (1 / 2) :=
      (hC k).2.intervalIntegrable _ _ |>.const_mul _
    rw [intervalIntegral.integral_add hRe hIm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (hZero k).1, (hZero k).2, mul_zero, mul_zero, add_zero]
  · intro u
    calc |φ u| ≤ ∑ k : Fin K, |(w k).re * ψ_re k u + (w k).im * ψ_im k u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin K, (2 * M * W) := Finset.sum_le_sum fun k _ => by
          have h1 : |(w k).re * ψ_re k u| ≤ W * M := by
            rw [abs_mul]; exact mul_le_mul ((Complex.abs_re_le_norm (w k)).trans (hw k)) (hBd k u).1 (abs_nonneg _) hW
          have h2 : |(w k).im * ψ_im k u| ≤ W * M := by
            rw [abs_mul]; exact mul_le_mul ((Complex.abs_im_le_norm (w k)).trans (hw k)) (hBd k u).2 (abs_nonneg _) hW
          exact (abs_add_le _ _).trans (by linarith)
      _ = (K : ℝ) * (2 * M * W) := by simp
      _ ≤ 2 * ((K : ℝ) + 1) * M * W := by nlinarith [hM, hW]
  · intro j
    let ker (u : ℝ) : ℂ := (j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1)
    have hKerC : Continuous ker := by
      unfold ker
      have hD : Continuous (fun u : ℝ => ((u : ℂ) - Complex.I) ^ (j.val + 1)) := by fun_prop
      refine continuous_const.div hD (fun u => pow_ne_zero _ fun h0 => ?_)
      have := congrArg Complex.im h0
      simp at this
    have hExpand : (fun u => (φ u : ℂ) * ker u) =
        fun u => ∑ k : Fin K, (((w k).re : ℂ) * ((ψ_re k u : ℂ) * ker u) +
          ((w k).im : ℂ) * ((ψ_im k u : ℂ) * ker u)) := by
      funext u; simp only [φ, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hIntTerm (k : Fin K) :
        IntervalIntegrable (fun u => (((w k).re : ℂ) * ((ψ_re k u : ℂ) * ker u) +
          ((w k).im : ℂ) * ((ψ_im k u : ℂ) * ker u))) volume (-1 / 2) (1 / 2) :=
      ((continuous_const.mul ((Complex.continuous_ofReal.comp (hC k).1).mul hKerC)).add
        (continuous_const.mul ((Complex.continuous_ofReal.comp (hC k).2).mul hKerC))).intervalIntegrable _ _
    rw [hExpand, intervalIntegral.integral_finsetSum (fun k _ => hIntTerm k)]
    have hTerm (k : Fin K) :
        (∫ u in (-1 / 2 : ℝ)..(1 / 2),
          (((w k).re : ℂ) * ((ψ_re k u : ℂ) * ker u) + ((w k).im : ℂ) * ((ψ_im k u : ℂ) * ker u))) =
        if j = k then w j else 0 := by
      have hI1 : IntervalIntegrable (fun u => ((w k).re : ℂ) * ((ψ_re k u : ℂ) * ker u)) volume (-1 / 2) (1 / 2) :=
        (continuous_const.mul ((Complex.continuous_ofReal.comp (hC k).1).mul hKerC)).intervalIntegrable _ _
      have hI2 : IntervalIntegrable (fun u => ((w k).im : ℂ) * ((ψ_im k u : ℂ) * ker u)) volume (-1 / 2) (1 / 2) :=
        (continuous_const.mul ((Complex.continuous_ofReal.comp (hC k).2).mul hKerC)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hI1 hI2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hRe j k, hIm j k]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, mul_one, Complex.re_add_im]
      · simp [hjk]
    simp only [hTerm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### Part 2: Shifted-Box + Perturbation Positive Probability Density -/

/-- Exact `j`-th derivative of `stieltjesTransform μ` on the upper half-plane. -/
lemma iteratedDeriv_stieltjesTransform_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (j : ℕ)
    {w : ℂ} (hw : 0 < w.im) :
    iteratedDeriv j (stieltjesTransform μ) w =
      (j.factorial : ℂ) * stieltjesPowerIntegral μ (j + 1) w := by
  induction j generalizing w with
  | zero => simp [stieltjesTransform]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hEq : iteratedDeriv k (stieltjesTransform μ) =ᶠ[𝓝 w]
        fun z => (k.factorial : ℂ) * stieltjesPowerIntegral μ (k + 1) z :=
      Filter.eventually_of_mem (hU.mem_nhds hw) fun z hz => ih hz
    rw [hEq.deriv_eq]
    have hD := (hasDerivAt_stieltjesPowerIntegral μ k hw).const_mul (k.factorial : ℂ)
    rw [hD.deriv, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Explicit formula for the real and imaginary parts of the box Stieltjes transform
`∫_{a}^{b} (ξ - (x_c + i η))⁻¹ dξ`. -/
lemma box_stieltjesTransform_eval {a b x_c η : ℝ} (hη : 0 < η) (_ha : a < x_c) (_hb : x_c < b) :
    let w : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
    (∫ u in a..b, ((u : ℂ) - w)⁻¹) =
      (((1 / 2 : ℝ) * Real.log (((b - x_c) ^ 2 + η ^ 2) / ((x_c - a) ^ 2 + η ^ 2)) : ℝ) : ℂ) +
      ((Real.arctan ((b - x_c) / η) + Real.arctan ((x_c - a) / η) : ℝ) : ℂ) * Complex.I := by
  intro w
  have hDecomp (u : ℝ) : ((u : ℂ) - w)⁻¹ =
      (((u - x_c) / ((u - x_c) ^ 2 + η ^ 2) : ℝ) : ℂ) +
      ((η / ((u - x_c) ^ 2 + η ^ 2) : ℝ) : ℂ) * Complex.I := by
    have hDen : (u - x_c) ^ 2 + η ^ 2 ≠ 0 := by positivity
    have hNe : (u : ℂ) - w ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp [w] at this; linarith
    have hProd : ((u : ℂ) - w) *
        ((((u - x_c) / ((u - x_c) ^ 2 + η ^ 2) : ℝ) : ℂ) +
         ((η / ((u - x_c) ^ 2 + η ^ 2) : ℝ) : ℂ) * Complex.I) = 1 := by
      apply Complex.ext
      · simp only [w, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.one_re]
        field_simp [hDen]; ring
      · simp only [w, Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.one_im]
        field_simp [hDen]; ring
    exact (eq_inv_of_mul_eq_one_right hProd).symm
  simp_rw [hDecomp]
  have hDenom : Continuous (fun u : ℝ => (u - x_c) ^ 2 + η ^ 2) := by fun_prop
  have hNotZero (u : ℝ) : (u - x_c) ^ 2 + η ^ 2 ≠ 0 := by positivity
  have hC1 : Continuous (fun u : ℝ => (u - x_c) / ((u - x_c) ^ 2 + η ^ 2)) :=
    (continuous_id.sub continuous_const).div hDenom hNotZero
  have hC2 : Continuous (fun u : ℝ => η / ((u - x_c) ^ 2 + η ^ 2)) :=
    continuous_const.div hDenom hNotZero
  have hI1 : IntervalIntegrable (fun u : ℝ => (((u - x_c) / ((u - x_c) ^ 2 + η ^ 2) : ℝ) : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp hC1).intervalIntegrable a b
  have hI2 : IntervalIntegrable (fun u : ℝ => (((η / ((u - x_c) ^ 2 + η ^ 2) : ℝ) : ℂ) * Complex.I)) volume a b :=
    ((Complex.continuous_ofReal.comp hC2).mul continuous_const).intervalIntegrable a b
  rw [intervalIntegral.integral_add hI1 hI2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hReInt : ∫ u in a..b, (u - x_c) / ((u - x_c) ^ 2 + η ^ 2) =
      (1 / 2 : ℝ) * Real.log (((b - x_c) ^ 2 + η ^ 2) / ((x_c - a) ^ 2 + η ^ 2)) := by
    have hD (u : ℝ) : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log ((t - x_c) ^ 2 + η ^ 2))
        ((u - x_c) / ((u - x_c) ^ 2 + η ^ 2)) u := by
      have h1 : HasDerivAt (fun t => (t - x_c) ^ 2 + η ^ 2) (2 * (u - x_c) ^ 1 * 1) u :=
        (((hasDerivAt_id' u).sub_const x_c).pow 2).add_const _
      have h2 := ((Real.hasDerivAt_log (by positivity)).comp u h1).const_mul (1 / 2 : ℝ)
      convert h2 using 1
      · rfl
      · simp only [pow_one, mul_one]
        have hDen : (u - x_c) ^ 2 + η ^ 2 ≠ 0 := by positivity
        field_simp [hDen]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u) (hC1.intervalIntegrable _ _),
      ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; ring
  have hImInt : ∫ u in a..b, η / ((u - x_c) ^ 2 + η ^ 2) =
      Real.arctan ((b - x_c) / η) + Real.arctan ((x_c - a) / η) := by
    have hD (u : ℝ) : HasDerivAt (fun t => Real.arctan ((t - x_c) / η))
        (η / ((u - x_c) ^ 2 + η ^ 2)) u := by
      have h1 : HasDerivAt (fun t => (t - x_c) / η) (1 / η) u :=
        ((hasDerivAt_id u).sub_const x_c).div_const η
      have h2 := h1.arctan
      convert h2 using 1
      have hDen : (u - x_c) ^ 2 + η ^ 2 ≠ 0 := by positivity
      field_simp [hη.ne', hDen]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u) (hC2.intervalIntegrable _ _)]
    have hNeg : Real.arctan ((a - x_c) / η) = -Real.arctan ((x_c - a) / η) := by
      rw [← Real.arctan_neg]; congr 1; ring
    rw [hNeg, sub_neg_eq_add]
  rw [hReInt, hImInt]

/-- Explicit exact value of the `j`-th derivative (`j ≥ 1`) of the box Stieltjes transform. -/
lemma box_stieltjesPowerIntegral_eval {a b : ℝ} {w : ℂ} (hw : 0 < w.im) (j : ℕ) (hj : 1 ≤ j) :
    (j.factorial : ℂ) * (∫ u in a..b, (((u : ℂ) - w)⁻¹) ^ (j + 1)) =
      (((j - 1).factorial : ℂ)) * ((((a : ℂ) - w)⁻¹) ^ j - (((b : ℂ) - w)⁻¹) ^ j) := by
  have hNe (u : ℝ) : (u : ℂ) - w ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith
  have hC : Continuous (fun u : ℝ => (((u : ℂ) - w)⁻¹) ^ (j + 1)) :=
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ hNe).pow (j + 1)
  have hD (u : ℝ) : HasDerivAt (fun t : ℝ => -(((t : ℂ) - w)⁻¹) ^ j)
      ((j : ℂ) * (((u : ℂ) - w)⁻¹) ^ (j + 1)) u := by
    have h2 : HasDerivAt (fun t : ℝ => ((t : ℂ) - w)⁻¹) (-(((u : ℂ) - w) ^ 2)⁻¹) u := by
      have hC2 : HasDerivAt (fun z : ℂ => (z - w)⁻¹) (-(((u : ℂ) - w) ^ 2)⁻¹) (u : ℂ) := by
        simpa only [neg_div, one_div] using (((hasDerivAt_id' (u : ℂ)).sub_const w).fun_inv (hNe u))
      exact hC2.comp_ofReal
    have h3 := (h2.pow j).neg
    convert h3 using 1
    have hNeU := hNe u
    have hPow : (((u : ℂ) - w)⁻¹) ^ (j - 1) * (((u : ℂ) - w) ^ 2)⁻¹ = (((u : ℂ) - w)⁻¹) ^ (j + 1) := by
      rw [inv_pow, inv_pow, ← mul_inv, ← pow_add]
      congr 2; omega
    calc (j : ℂ) * (((u : ℂ) - w)⁻¹) ^ (j + 1)
        = (j : ℂ) * ((((u : ℂ) - w)⁻¹) ^ (j - 1) * (((u : ℂ) - w) ^ 2)⁻¹) := by rw [hPow]
      _ = -((j : ℂ) * (((u : ℂ) - w)⁻¹) ^ (j - 1) * -(((u : ℂ) - w) ^ 2)⁻¹) := by ring
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u)
    ((continuous_const.mul hC).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hInt
  have hFac : (j.factorial : ℂ) = ((j - 1).factorial : ℂ) * (j : ℂ) := by
    cases j with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]; ring
  rw [hFac, mul_assoc, hInt]; ring

/-- Elementary bound `0 ≤ π / 2 - arctan x ≤ x⁻¹` for `x > 0`. -/
private lemma half_pi_sub_arctan_le {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.pi / 2 - Real.arctan x ∧ Real.pi / 2 - Real.arctan x ≤ x⁻¹ := by
  have hEq : Real.pi / 2 - Real.arctan x = Real.arctan x⁻¹ := by
    have hPos : 0 < Real.arctan x := Real.arctan_pos.mpr hx
    have hLt : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
    have hTan : Real.tan (Real.pi / 2 - Real.arctan x) = x⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        ← inv_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    rw [← hTan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)]
  rw [hEq]
  refine ⟨(Real.arctan_pos.mpr (inv_pos.mpr hx)).le, ?_⟩
  -- `arctan t ≤ t` for `t ≥ 0` via MVT (`deriv arctan u = (1 + u^2)⁻¹ ≤ 1`)!
  have hLe (t : ℝ) (ht : 0 ≤ t) : Real.arctan t ≤ t := by
    have hMono : MonotoneOn (fun s => s - Real.arctan s) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_id.sub Real.continuous_arctan).continuousOn
        (fun s _ => ((hasDerivAt_id' s).fun_sub (Real.hasDerivAt_arctan s)).differentiableAt.differentiableWithinAt)
        (fun s _ => by
          rw [((hasDerivAt_id' s).fun_sub (Real.hasDerivAt_arctan s)).deriv, one_div]
          have h1 : (1 + s ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
          linarith)
    have h0 := hMono (mem_Ici.mpr le_rfl) ht ht
    simp only [Real.arctan_zero, sub_zero] at h0
    linarith
  exact hLe x⁻¹ (inv_nonneg.mpr hx.le)

/-- Integrability of `((ξ - u)^2 + v^2)⁻¹` over all of `ℝ` and its exact value `π / v`. -/
lemma integrable_and_integral_cauchy_kernel {u v : ℝ} (hv : 0 < v) :
    Integrable (fun ξ : ℝ => ((ξ - u) ^ 2 + v ^ 2)⁻¹) ∧
    (∫ ξ : ℝ, ((ξ - u) ^ 2 + v ^ 2)⁻¹) = Real.pi / v := by
  have hCont : Continuous (fun ξ : ℝ => ((ξ - u) ^ 2 + v ^ 2)⁻¹) :=
    (show Continuous (fun ξ : ℝ => (ξ - u) ^ 2 + v ^ 2) by fun_prop).inv₀
      (fun ξ => (show 0 < (ξ - u) ^ 2 + v ^ 2 by positivity).ne')
  have hD (t : ℝ) : HasDerivAt (fun s => v⁻¹ * Real.arctan ((s - u) / v))
      (((t - u) ^ 2 + v ^ 2)⁻¹) t := by
    have h1 := (((hasDerivAt_id' t).sub_const u).div_const v).arctan.const_mul v⁻¹
    convert h1 using 1
    have hDen : (t - u) ^ 2 + v ^ 2 ≠ 0 := by positivity
    field_simp [hv.ne', hDen]; ring
  have hEval (R : ℝ) : ∫ ξ in (-R)..R, ((ξ - u) ^ 2 + v ^ 2)⁻¹ =
      v⁻¹ * (Real.arctan ((R - u) / v) - Real.arctan ((-R - u) / v)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hCont.intervalIntegrable _ _)]
    ring
  have hLim : Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, ((ξ - u) ^ 2 + v ^ 2)⁻¹) atTop (𝓝 (Real.pi / v)) := by
    simp_rw [hEval]
    have hPlus : Tendsto (fun R : ℝ => Real.arctan ((R - u) / v)) atTop (𝓝 (Real.pi / 2)) := by
      have h1 : Tendsto (fun R : ℝ => (R + (-u)) / v) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hv
      have h2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
      exact h2.congr fun R => by simp [sub_eq_add_neg]
    have hMinus : Tendsto (fun R : ℝ => Real.arctan ((-R - u) / v)) atTop (𝓝 (-(Real.pi / 2))) := by
      have h1 : Tendsto (fun R : ℝ => (-R + (-u)) / v) atTop atBot :=
        (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds).atBot_div_const hv
      have h2 := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1
      exact h2.congr fun R => by simp [sub_eq_add_neg]
    have hSub := (hPlus.sub hMinus).const_mul v⁻¹
    simpa only [sub_neg_eq_add, add_halves, inv_mul_eq_div] using hSub
  have hNormLim : Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, ‖((ξ - u) ^ 2 + v ^ 2)⁻¹‖) atTop (𝓝 (Real.pi / v)) := by
    refine hLim.congr fun R => ?_
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hInt : Integrable (fun ξ : ℝ => ((ξ - u) ^ 2 + v ^ 2)⁻¹) :=
    integrable_of_intervalIntegral_norm_tendsto (Real.pi / v)
      (fun R => hCont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id hNormLim
  have hLim2 := intervalIntegral_tendsto_integral hInt tendsto_neg_atTop_atBot tendsto_id
  exact ⟨hInt, tendsto_nhds_unique hLim2 hLim⟩

lemma integrable_cauchy_kernel {u v : ℝ} (hv : 0 < v) :
    Integrable (fun ξ : ℝ => ((ξ - u) ^ 2 + v ^ 2)⁻¹) :=
  (integrable_and_integral_cauchy_kernel hv).1

lemma lintegral_cauchy_kernel_eq {u v : ℝ} (hv : 0 < v) :
    ∫ ξ : ℝ, ((ξ - u) ^ 2 + v ^ 2)⁻¹ = Real.pi / v :=
  (integrable_and_integral_cauchy_kernel hv).2

set_option maxHeartbeats 1200000 in
/-- **Main Constructive Theorem of Part 2:**
For any jet order `K ≥ 1` and parameter bound `B ≥ 2`, there exist universal constants `c₁ > 0`
and `C_deriv > 0` (depending only on `K, B`) such that for any `ρs ∈ [B⁻¹, B]`, `us ∈ [-B, B]`,
`x_c ∈ ℝ`, `L ≥ B⁻¹`, `τs = c₁ * L⁻¹`, `η = π * τs * ρs`, and target `K`-jet `a : Fin K → ℂ`
with `a 0 = us + i π ρs` and `η ^ j.val * ‖a j‖ ≤ c₁` for `1 ≤ j.val`, there exists a
piecewise-continuous probability density `ρ₀` supported on `[a_box, b_box]` (`b_box - a_box = ρs⁻¹`)
whose Stieltjes transform matches `a` to order `K` at `ws = x_c + i η`, satisfies
`ρs / 2 ≤ ρ₀ ≤ (3 / 2) ρs` on `[a_box, b_box]`, satisfies `τs * ‖deriv m₀ w‖ ≤ 1 / 4` on
`Metric.ball ws (η / 2)`, and satisfies uniform derivative bounds `‖iteratedDeriv k m₀ w‖ ≤ C_deriv * η^(-k)`
for all `1 ≤ k ≤ K + 2` on `Metric.ball ws (η / 2)`. -/
theorem exists_positive_density_matching_stieltjesJet (K : ℕ) (hK : 1 ≤ K) {B : ℝ} (hB : 2 ≤ B) :
    ∃ (c₁ C_deriv : ℝ), 0 < c₁ ∧ c₁ ≤ 1 / (8 * B) ∧ 0 < C_deriv ∧
      ∀ {ρs us x_c L : ℝ} (hρLo : B⁻¹ ≤ ρs) (hρHi : ρs ≤ B)
        (hu : |us| ≤ B) (hL : B⁻¹ ≤ L)
        (a : Fin K → ℂ)
        (ha0 : a ⟨0, hK⟩ = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I)
        (haHi : ∀ j : Fin K, 1 ≤ j.val → (Real.pi * (c₁ * L⁻¹) * ρs) ^ j.val * ‖a j‖ ≤ c₁),
        let τs := c₁ * L⁻¹
        let η := Real.pi * τs * ρs
        let ws : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
        ∃ (ρ₀ : ℝ → ℝ) (a_box b_box : ℝ),
          a_box < x_c ∧ x_c < b_box ∧ b_box - a_box = ρs⁻¹ ∧
          ContinuousOn ρ₀ (Icc a_box b_box) ∧
          Measurable ρ₀ ∧
          (∀ ξ ∈ Icc a_box b_box, ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs) ∧
          (∀ ξ, ξ ∉ Icc a_box b_box → ρ₀ ξ = 0) ∧
          (∫ ξ : ℝ, ρ₀ ξ = 1) ∧
          (let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
           IsProbabilityMeasure μ₀ ∧
           (∀ j : Fin K, iteratedDeriv j (stieltjesTransform μ₀) ws = a j) ∧
           (∀ w ∈ Metric.ball ws (η / 2),
             0 < w.im ∧
             τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4 ∧
             (∀ k : ℕ, 1 ≤ k → k ≤ K + 2 →
               ‖iteratedDeriv k (stieltjesTransform μ₀) w‖ ≤ C_deriv * η⁻¹ ^ k))) := by
  obtain ⟨C_jet, hCjetPos, hJetMatch⟩ := exists_unitInterval_stieltjesJet_matching K
  -- Universal lower bound `r₀` on `min (x_c - a_box) (b_box - x_c)` for `ρs ∈ [B⁻¹, B], |us| ≤ B`:
  let r₀ : ℝ := B⁻¹ / (1 + Real.exp (B ^ 2))
  have hr₀Pos : 0 < r₀ := by dsimp only [r₀]; positivity
  -- Choose `c₁` small enough to control box approximation, `ρ_pert ≤ ρs/2`, and `τs ‖m₀'‖ ≤ 1/4`!
  let F_K : ℝ := ((K.factorial : ℕ) : ℝ)
  have hFKPos : 0 < F_K := by dsimp only [F_K]; positivity
  let W_fac : ℝ := 1 + 4 * Real.pi * B ^ 3 / r₀ + 4 * F_K * Real.pi * B ^ 3 / r₀
  have hWfacPos : 0 < W_fac := by dsimp only [W_fac]; positivity
  let c₁ : ℝ := min (1 / (8 * B)) (min (r₀ / (4 * Real.pi * B ^ 2))
    (min (1 / (4 * B * C_jet * W_fac)) (min (r₀ / (32 * B ^ 3)) (1 / (16 * B * C_jet * W_fac)))))
  have hc₁Pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₁Le1 : c₁ ≤ 1 / (8 * B) := min_le_left _ _
  have hc₁Le2 : c₁ ≤ r₀ / (4 * Real.pi * B ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁Le3 : c₁ ≤ 1 / (4 * B * C_jet * W_fac) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₁Le4 : c₁ ≤ r₀ / (32 * B ^ 3) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc₁Le5 : c₁ ≤ 1 / (16 * B * C_jet * W_fac) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let C_deriv : ℝ := ((K + 2).factorial : ℝ) * (3 / 2 * B) * Real.pi * 2 ^ (K + 2)
  refine ⟨c₁, C_deriv, hc₁Pos, hc₁Le1, by dsimp only [C_deriv]; positivity, ?_⟩
  intro ρs us x_c L hρLo hρHi hu hL a ha0 haHi τs η ws
  have hBPos : 0 < B := by linarith
  have hρPos : 0 < ρs := lt_of_lt_of_le (inv_pos.mpr hBPos) hρLo
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hL
  have hτPos : 0 < τs := mul_pos hc₁Pos (inv_pos.mpr hLPos)
  have hηPos : 0 < η := mul_pos (mul_pos Real.pi_pos hτPos) hρPos
  have hLInvLe : L⁻¹ ≤ B := by
    rw [inv_le_comm₀ hLPos hBPos]; exact hL
  -- Shifted box `[a_box, b_box]` of exact length `ρs⁻¹` with `(b_box - x_c) / (x_c - a_box) = exp(us / ρs)`!
  let θ_e := Real.exp (us / ρs)
  have hθPos : 0 < θ_e := Real.exp_pos _
  let dL := ρs⁻¹ / (1 + θ_e)
  let dR := ρs⁻¹ * θ_e / (1 + θ_e)
  let a_box := x_c - dL
  let b_box := x_c + dR
  have hdLPos : 0 < dL := div_pos (inv_pos.mpr hρPos) (by positivity)
  have hdRPos : 0 < dR := div_pos (mul_pos (inv_pos.mpr hρPos) hθPos) (by positivity)
  have hBoxLen : b_box - a_box = ρs⁻¹ := by
    dsimp only [a_box, b_box, dL, dR]; field_simp [(show 0 < 1 + θ_e by positivity).ne']; ring
  have hRatio : dR / dL = θ_e := by
    dsimp only [dL, dR]; field_simp [(show 0 < 1 + θ_e by positivity).ne', hρPos.ne']
  have hAbsRatio : |us / ρs| ≤ B ^ 2 := by
    rw [abs_div, abs_of_pos hρPos, div_le_iff₀ hρPos]
    have h1 : B⁻¹ ≤ ρs := hρLo
    rw [inv_le_iff_one_le_mul₀ hBPos] at h1
    nlinarith [hu, hBPos, h1]
  have hdLGe : r₀ ≤ dL := by
    have hExpLe : θ_e ≤ Real.exp (B ^ 2) := Real.exp_le_exp.mpr ((le_abs_self _).trans hAbsRatio)
    have hInvGe : B⁻¹ ≤ ρs⁻¹ := (inv_le_inv₀ hBPos hρPos).mpr hρHi
    exact div_le_div₀ (inv_nonneg.mpr hρPos.le) hInvGe (by positivity) (by linarith)
  have hdRGe : r₀ ≤ dR := by
    have hExpNeg : Real.exp (-(B ^ 2)) ≤ θ_e := Real.exp_le_exp.mpr (by linarith [(neg_le_abs _).trans hAbsRatio])
    have hEq : dR = ρs⁻¹ / (1 + θ_e⁻¹) := by
      dsimp only [dR]; field_simp [hθPos.ne', (show 0 < 1 + θ_e by positivity).ne']; ring
    have hInvLe : θ_e⁻¹ ≤ Real.exp (B ^ 2) := by
      rw [inv_le_comm₀ hθPos (Real.exp_pos _), ← Real.exp_neg]; exact hExpNeg
    have hInvGe : B⁻¹ ≤ ρs⁻¹ := (inv_le_inv₀ hBPos hρPos).mpr hρHi
    rw [hEq]
    exact div_le_div₀ (inv_nonneg.mpr hρPos.le) hInvGe (by positivity) (by linarith)
  -- Check `η ≤ r₀ / 4`!
  have hηLe : η ≤ r₀ / 4 := by
    calc η = Real.pi * c₁ * L⁻¹ * ρs := by dsimp only [η, τs]; ring
      _ ≤ Real.pi * (r₀ / (4 * Real.pi * B ^ 2)) * B * B := by
          gcongr
      _ = r₀ / 4 := by field_simp [Real.pi_ne_zero, hBPos.ne']
  have hηDivR₀ : η / r₀ ≤ Real.pi * B ^ 2 / r₀ * c₁ := by
    have h1 : η ≤ Real.pi * B ^ 2 * c₁ := by
      calc η = Real.pi * c₁ * L⁻¹ * ρs := by dsimp only [η, τs]; ring
        _ ≤ Real.pi * c₁ * B * B := by gcongr
        _ = Real.pi * B ^ 2 * c₁ := by ring
    calc η / r₀ ≤ (Real.pi * B ^ 2 * c₁) / r₀ := div_le_div_of_nonneg_right h1 hr₀Pos.le
      _ = Real.pi * B ^ 2 / r₀ * c₁ := by ring
  -- Compute exact box Stieltjes derivatives `b_jet j` at `ws` and bound `η^j ‖a j - b_jet j‖ ≤ W_fac * c₁`!
  let b_jet (j : Fin K) : ℂ :=
    (ρs : ℂ) * (j.val.factorial : ℂ) * ∫ u in a_box..b_box, (((u : ℂ) - ws)⁻¹) ^ (j.val + 1)
  have hDeltaBd (j : Fin K) : η ^ j.val * ‖a j - b_jet j‖ ≤ W_fac * c₁ := by
    by_cases hj0 : j.val = 0
    · have hjEq : j = ⟨0, hK⟩ := Fin.ext hj0
      rw [hjEq, pow_zero, one_mul]
      have hBox0 : b_jet ⟨0, hK⟩ = (ρs : ℂ) * ∫ u in a_box..b_box, ((u : ℂ) - ws)⁻¹ := by
        simp [b_jet]
      rw [ha0, hBox0, box_stieltjesTransform_eval hηPos (by linarith [hdLPos]) (by linarith [hdRPos])]
      have hReErr : |us - ρs * ((1 / 2 : ℝ) * Real.log ((dR ^ 2 + η ^ 2) / (dL ^ 2 + η ^ 2)))| ≤
          2 * ρs * (η / r₀) := by
        have hLogEq : us = ρs * Real.log (dR / dL) := by
          rw [hRatio, Real.log_exp]; field_simp [hρPos.ne']
        have hLogDiff : (1 / 2 : ℝ) * Real.log ((dR ^ 2 + η ^ 2) / (dL ^ 2 + η ^ 2)) - Real.log (dR / dL) =
            (1 / 2 : ℝ) * (Real.log (1 + (η / dR) ^ 2) - Real.log (1 + (η / dL) ^ 2)) := by
          have h1 : (dR ^ 2 + η ^ 2) / (dL ^ 2 + η ^ 2) =
              (dR / dL) ^ 2 * ((1 + (η / dR) ^ 2) / (1 + (η / dL) ^ 2)) := by
            field_simp [hdRPos.ne', hdLPos.ne', (show 0 < dL ^ 2 + η ^ 2 by positivity).ne',
              (show 0 < 1 + (η / dL) ^ 2 by positivity).ne']
          have hDivLog : Real.log ((1 + (η / dR) ^ 2) / (1 + (η / dL) ^ 2)) =
              Real.log (1 + (η / dR) ^ 2) - Real.log (1 + (η / dL) ^ 2) :=
            Real.log_div (by positivity) (by positivity)
          rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow, hDivLog]
          push_cast; ring
        have hLogLe (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t :=
          ⟨Real.log_nonneg (by linarith), by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)]⟩
        have hDR : (η / dR) ^ 2 ≤ η / r₀ := by
          have h1 : η / dR ≤ η / r₀ := div_le_div_of_nonneg_left hηPos.le hr₀Pos hdRGe
          have h2 : η / r₀ ≤ 1 := (div_le_one hr₀Pos).mpr (by linarith)
          nlinarith [div_nonneg hηPos.le hdRPos.le, div_nonneg hηPos.le hr₀Pos.le]
        have hDL : (η / dL) ^ 2 ≤ η / r₀ := by
          have h1 : η / dL ≤ η / r₀ := div_le_div_of_nonneg_left hηPos.le hr₀Pos hdLGe
          have h2 : η / r₀ ≤ 1 := (div_le_one hr₀Pos).mpr (by linarith)
          nlinarith [div_nonneg hηPos.le hdLPos.le, div_nonneg hηPos.le hr₀Pos.le]
        have hSub : |(1 / 2 : ℝ) * (Real.log (1 + (η / dR) ^ 2) - Real.log (1 + (η / dL) ^ 2))| ≤ η / r₀ := by
          have hA := hLogLe ((η / dR) ^ 2) (sq_nonneg _)
          have hB' := hLogLe ((η / dL) ^ 2) (sq_nonneg _)
          rw [abs_le]; constructor <;> linarith
        rw [hLogEq, ← mul_sub, abs_mul, abs_of_pos hρPos, abs_sub_comm]
        have hStep := hSub
        rw [← hLogDiff] at hStep
        calc ρs * |(1 / 2 : ℝ) * Real.log ((dR ^ 2 + η ^ 2) / (dL ^ 2 + η ^ 2)) - Real.log (dR / dL)|
            ≤ ρs * (η / r₀) := mul_le_mul_of_nonneg_left hStep hρPos.le
          _ ≤ 2 * ρs * (η / r₀) := by
              have hNN : 0 ≤ ρs * (η / r₀) := mul_nonneg hρPos.le (div_nonneg hηPos.le hr₀Pos.le)
              linarith
      have hImErr : |Real.pi * ρs - ρs * (Real.arctan (dR / η) + Real.arctan (dL / η))| ≤
          2 * ρs * (η / r₀) := by
        have hA := half_pi_sub_arctan_le (div_pos hdRPos hηPos)
        have hB' := half_pi_sub_arctan_le (div_pos hdLPos hηPos)
        have hInvR : (dR / η)⁻¹ ≤ η / r₀ := by rw [inv_div]; exact div_le_div_of_nonneg_left hηPos.le hr₀Pos hdRGe
        have hInvL : (dL / η)⁻¹ ≤ η / r₀ := by rw [inv_div]; exact div_le_div_of_nonneg_left hηPos.le hr₀Pos hdLGe
        have hDiff : Real.pi * ρs - ρs * (Real.arctan (dR / η) + Real.arctan (dL / η)) =
            ρs * ((Real.pi / 2 - Real.arctan (dR / η)) + (Real.pi / 2 - Real.arctan (dL / η))) := by ring
        rw [hDiff, abs_mul, abs_of_pos hρPos, abs_of_nonneg (by linarith [hA.1, hB'.1])]
        exact (mul_le_mul_of_nonneg_left (by linarith [hA.2, hB'.2, hInvR, hInvL] :
          (Real.pi / 2 - Real.arctan (dR / η)) + (Real.pi / 2 - Real.arctan (dL / η)) ≤ 2 * (η / r₀))
          hρPos.le).trans_eq (by ring)
      have hComplex : ‖((us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I) -
          (ρs : ℂ) * ((((1 / 2 : ℝ) * Real.log (((b_box - x_c) ^ 2 + η ^ 2) / ((x_c - a_box) ^ 2 + η ^ 2)) : ℝ) : ℂ) +
            ((Real.arctan ((b_box - x_c) / η) + Real.arctan ((x_c - a_box) / η) : ℝ) : ℂ) * Complex.I)‖ ≤
          |us - ρs * ((1 / 2 : ℝ) * Real.log ((dR ^ 2 + η ^ 2) / (dL ^ 2 + η ^ 2)))| +
          |Real.pi * ρs - ρs * (Real.arctan (dR / η) + Real.arctan (dL / η))| := by
        have hEqL : x_c - a_box = dL := by dsimp only [a_box]; ring
        have hEqR : b_box - x_c = dR := by dsimp only [b_box]; ring
        rw [hEqL, hEqR]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
          mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
      refine hComplex.trans ?_
      have h4 : 4 * ρs * (η / r₀) ≤ W_fac * c₁ := by
        calc 4 * ρs * (η / r₀)
            ≤ 4 * B * (Real.pi * B ^ 2 / r₀ * c₁) := by gcongr
          _ = (4 * Real.pi * B ^ 3 / r₀) * c₁ := by ring
          _ ≤ W_fac * c₁ := mul_le_mul_of_nonneg_right
              (by
                have hExtra : 0 ≤ 4 * F_K * Real.pi * B ^ 3 / r₀ := by positivity
                dsimp only [W_fac]; linarith) hc₁Pos.le
      linarith
    · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
      have hA := haHi j hj1
      have hBoxJ : b_jet j = (ρs : ℂ) * (((j.val - 1).factorial : ℂ) *
          ((((a_box : ℂ) - ws)⁻¹) ^ j.val - (((b_box : ℂ) - ws)⁻¹) ^ j.val)) := by
        dsimp only [b_jet]
        rw [mul_assoc, box_stieltjesPowerIntegral_eval (by simp [ws]; exact hηPos) j.val hj1]
      have hDistA : r₀ ≤ ‖(a_box : ℂ) - ws‖ := by
        have h1 : dL ≤ ‖(a_box : ℂ) - ws‖ := by
          have := Complex.abs_re_le_norm ((a_box : ℂ) - ws)
          simpa [ws, a_box, abs_of_pos hdLPos] using this
        exact hdLGe.trans h1
      have hDistB : r₀ ≤ ‖(b_box : ℂ) - ws‖ := by
        have h1 : dR ≤ ‖(b_box : ℂ) - ws‖ := by
          have := Complex.abs_re_le_norm ((b_box : ℂ) - ws)
          simpa [ws, b_box, abs_of_pos hdRPos] using this
        exact hdRGe.trans h1
      have hNormB : η ^ j.val * ‖b_jet j‖ ≤ 2 * F_K * ρs * (η / r₀) ^ j.val := by
        rw [hBoxJ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρPos.le,
          Complex.norm_natCast]
        have hSub : ‖(((a_box : ℂ) - ws)⁻¹) ^ j.val - (((b_box : ℂ) - ws)⁻¹) ^ j.val‖ ≤
            2 * r₀⁻¹ ^ j.val := by
          have h1 : ‖(((a_box : ℂ) - ws)⁻¹) ^ j.val‖ ≤ r₀⁻¹ ^ j.val := by
            rw [norm_pow, norm_inv]
            exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
              ((inv_le_inv₀ (hr₀Pos.trans_le hDistA) hr₀Pos).mpr hDistA) _
          have h2 : ‖(((b_box : ℂ) - ws)⁻¹) ^ j.val‖ ≤ r₀⁻¹ ^ j.val := by
            rw [norm_pow, norm_inv]
            exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
              ((inv_le_inv₀ (hr₀Pos.trans_le hDistB) hr₀Pos).mpr hDistB) _
          exact (norm_sub_le _ _).trans (by linarith)
        have hFacLe : ((j.val - 1).factorial : ℝ) ≤ F_K := by
          dsimp only [F_K]; exact_mod_cast Nat.factorial_le (by have := j.isLt; omega)
        calc η ^ j.val * (ρs * (((j.val - 1).factorial : ℝ) *
                ‖(((a_box : ℂ) - ws)⁻¹) ^ j.val - (((b_box : ℂ) - ws)⁻¹) ^ j.val‖))
            ≤ η ^ j.val * (ρs * (F_K * (2 * r₀⁻¹ ^ j.val))) := by gcongr
          _ = 2 * F_K * ρs * (η * r₀⁻¹) ^ j.val := by rw [mul_pow]; ring
          _ = 2 * F_K * ρs * (η / r₀) ^ j.val := by rw [div_eq_mul_inv]
      have hPowLe : (η / r₀) ^ j.val ≤ η / r₀ := by
        have hLe1 : η / r₀ ≤ 1 := (div_le_one hr₀Pos).mpr (by linarith)
        exact pow_le_of_le_one (div_nonneg hηPos.le hr₀Pos.le) hLe1 (by omega)
      have hBnd2 : η ^ j.val * ‖b_jet j‖ ≤ (4 * F_K * Real.pi * B ^ 3 / r₀) * c₁ := by
        calc η ^ j.val * ‖b_jet j‖ ≤ 2 * F_K * ρs * (η / r₀) :=
              hNormB.trans (mul_le_mul_of_nonneg_left hPowLe (by positivity))
          _ ≤ 2 * F_K * B * (Real.pi * B ^ 2 / r₀ * c₁) := by gcongr
          _ = (2 * F_K * Real.pi * B ^ 3 / r₀) * c₁ := by ring
          _ ≤ (4 * F_K * Real.pi * B ^ 3 / r₀) * c₁ := by
              have hNN : 0 ≤ F_K * Real.pi * B ^ 3 / r₀ := by positivity
              have hLe : 2 * F_K * Real.pi * B ^ 3 / r₀ ≤ 4 * F_K * Real.pi * B ^ 3 / r₀ := by
                rw [show 2 * F_K * Real.pi * B ^ 3 / r₀ = 2 * (F_K * Real.pi * B ^ 3 / r₀) by ring,
                  show 4 * F_K * Real.pi * B ^ 3 / r₀ = 4 * (F_K * Real.pi * B ^ 3 / r₀) by ring]
                linarith
              exact mul_le_mul_of_nonneg_right hLe hc₁Pos.le
      calc η ^ j.val * ‖a j - b_jet j‖
          ≤ η ^ j.val * (‖a j‖ + ‖b_jet j‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ = η ^ j.val * ‖a j‖ + η ^ j.val * ‖b_jet j‖ := by ring
        _ ≤ c₁ + (4 * F_K * Real.pi * B ^ 3 / r₀) * c₁ := add_le_add hA hBnd2
        _ ≤ W_fac * c₁ := by
            have hExtra : 0 ≤ (4 * Real.pi * B ^ 3 / r₀) * c₁ := by positivity
            have hEq : W_fac * c₁ = c₁ + (4 * Real.pi * B ^ 3 / r₀) * c₁ + (4 * F_K * Real.pi * B ^ 3 / r₀) * c₁ := by
              dsimp only [W_fac]; ring
            linarith
  -- Invoke the universal jet-matching basis with target `w_tgt j := η ^ j.val * (a j - b_jet j)`!
  let w_tgt (j : Fin K) : ℂ := ((η ^ j.val : ℝ) : ℂ) * (a j - b_jet j)
  have hwTgt (j : Fin K) : ‖w_tgt j‖ ≤ W_fac * c₁ := by
    dsimp only [w_tgt]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hηPos.le _)]
    exact hDeltaBd j
  obtain ⟨φ, hφC, hφSupp, hφZero, hφBd, hφMatch⟩ :=
    hJetMatch w_tgt hwTgt (mul_nonneg hWfacPos.le hc₁Pos.le)
  -- Define `ρ₀(ξ) = ρs 1_{[a_box, b_box]}(ξ) + φ((ξ - x_c) / η)`!
  let ρ_pert (ξ : ℝ) : ℝ := φ ((ξ - x_c) / η)
  let ρ₀ (ξ : ℝ) : ℝ := (Icc a_box b_box).indicator (fun _ => ρs) ξ + ρ_pert ξ
  have hPertBd (ξ : ℝ) : |ρ_pert ξ| ≤ ρs / 2 := by
    have h1 : C_jet * (W_fac * c₁) ≤ 1 / (4 * B) := by
      have hMul := mul_le_mul_of_nonneg_left hc₁Le3 (mul_nonneg hCjetPos.le hWfacPos.le)
      calc C_jet * (W_fac * c₁) = (C_jet * W_fac) * c₁ := by ring
        _ ≤ (C_jet * W_fac) * (1 / (4 * B * C_jet * W_fac)) := hMul
        _ = 1 / (4 * B) := by field_simp [hBPos.ne', hCjetPos.ne', hWfacPos.ne']
    have h2 : 1 / (4 * B) ≤ ρs / 2 := by
      calc 1 / (4 * B) ≤ 1 / (2 * B) := by gcongr; norm_num
        _ = B⁻¹ / 2 := by ring
        _ ≤ ρs / 2 := by linarith [hρLo]
    exact (hφBd _).trans (h1.trans h2)
  have hPertBdSharp (ξ : ℝ) : |ρ_pert ξ| ≤ 1 / (16 * B) := by
    have hMul := mul_le_mul_of_nonneg_left hc₁Le5 (mul_nonneg hCjetPos.le hWfacPos.le)
    calc |ρ_pert ξ| ≤ C_jet * (W_fac * c₁) := hφBd _
      _ = (C_jet * W_fac) * c₁ := by ring
      _ ≤ (C_jet * W_fac) * (1 / (16 * B * C_jet * W_fac)) := hMul
      _ = 1 / (16 * B) := by field_simp [hBPos.ne', hCjetPos.ne', hWfacPos.ne']
  have hPertSupp (ξ : ℝ) (hOut : ξ ∉ Ioo (x_c - η / 2) (x_c + η / 2)) : ρ_pert ξ = 0 := by
    refine hφSupp _ fun hIn => hOut ?_
    rw [mem_Ioo] at hIn ⊢
    constructor <;> [have := (lt_div_iff₀ hηPos).mp hIn.1; have := (div_lt_iff₀ hηPos).mp hIn.2] <;> linarith
  have hSubBox : Ioo (x_c - η / 2) (x_c + η / 2) ⊆ Ioo a_box b_box := by
    intro ξ hξ; constructor <;> linarith [hξ.1, hξ.2, hdLGe, hdRGe, hηLe]
  have hPertC : Continuous ρ_pert := hφC.comp ((continuous_id.sub continuous_const).div_const η)
  have hρ₀Out (ξ : ℝ) (hOut : ξ ∉ Icc a_box b_box) : ρ₀ ξ = 0 := by
    have h1 : ξ ∉ Ioo (x_c - η / 2) (x_c + η / 2) := fun hIn => hOut (Ioo_subset_Icc_self (hSubBox hIn))
    simp only [ρ₀, indicator_of_notMem hOut, hPertSupp ξ h1, add_zero]
  have hρ₀Bounds (ξ : ℝ) (hIn : ξ ∈ Icc a_box b_box) : ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs := by
    simp only [ρ₀, indicator_of_mem hIn]
    have hB' := abs_le.mp (hPertBd ξ)
    constructor <;> linarith
  have hρ₀ContOn : ContinuousOn ρ₀ (Icc a_box b_box) := by
    have hEq : EqOn ρ₀ (fun ξ => ρs + ρ_pert ξ) (Icc a_box b_box) := fun ξ hξ => by
      simp only [ρ₀, indicator_of_mem hξ]
    exact (continuous_const.add hPertC).continuousOn.congr hEq
  have hρ₀Meas : Measurable ρ₀ :=
    (measurable_const.indicator measurableSet_Icc).add hPertC.measurable
  -- Total integral `∫ ρ₀ = 1`!
  have hPertInt0 : ∫ ξ : ℝ, ρ_pert ξ = 0 := by
    have hSuppIcc : Function.support ρ_pert ⊆ Icc (x_c - η / 2) (x_c + η / 2) := fun ξ hξ =>
      Ioo_subset_Icc_self (by by_contra hNot; exact hξ (hPertSupp ξ hNot))
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (x_c - η / 2) (x_c + η / 2))
        fun ξ hξ => hPertSupp ξ (fun h => hξ ⟨h.1, h.2.le⟩),
      ← intervalIntegral.integral_of_le (by linarith : x_c - η / 2 ≤ x_c + η / 2)]
    have hSub : ∫ ξ in (x_c - η / 2)..(x_c + η / 2), φ ((ξ - x_c) / η) =
        η * ∫ u in (-1 / 2 : ℝ)..(1 / 2), φ u := by
      have hComp := intervalIntegral.integral_comp_mul_add (f := φ) (a := x_c - η / 2) (b := x_c + η / 2)
        (c := η⁻¹) (d := -x_c / η) (inv_ne_zero hηPos.ne')
      have hFunEq : (fun ξ : ℝ => φ ((ξ - x_c) / η)) = fun ξ => φ (η⁻¹ * ξ + (-x_c / η)) := by
        funext ξ; congr 1; field_simp [hηPos.ne']; ring
      have hLo : η⁻¹ * (x_c - η / 2) + -x_c / η = -1 / 2 := by field_simp [hηPos.ne']; ring
      have hHi : η⁻¹ * (x_c + η / 2) + -x_c / η = 1 / 2 := by field_simp [hηPos.ne']; ring
      rw [hFunEq, hComp, hLo, hHi, inv_inv, smul_eq_mul]
    rw [show (fun ξ => ρ_pert ξ) = (fun ξ => φ ((ξ - x_c) / η)) from rfl, hSub, hφZero, mul_zero]
  have hρ₀Int : ∫ ξ : ℝ, ρ₀ ξ = 1 := by
    have hInt1 : Integrable ((Icc a_box b_box).indicator (fun _ => ρs)) :=
      (integrableOn_const (C := ρs) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hInt2 : Integrable ρ_pert :=
      hPertC.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := a_box) (b := b_box)) fun ξ hξ => by
          by_contra hNot; exact hξ (hPertSupp ξ fun h => hNot (Ioo_subset_Icc_self (hSubBox h))))
    rw [show ρ₀ = fun ξ => (Icc a_box b_box).indicator (fun _ => ρs) ξ + ρ_pert ξ from rfl,
      integral_add hInt1 hInt2, hPertInt0, add_zero, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [hdLPos, hdRPos]),
      hBoxLen, inv_mul_cancel₀ hρPos.ne']
  -- Build `μ₀` and verify `IsProbabilityMeasure μ₀`!
  let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
  have hρ₀NN (ξ : ℝ) : 0 ≤ ρ₀ ξ := by
    by_cases hIn : ξ ∈ Icc a_box b_box
    · exact le_trans (by positivity) (hρ₀Bounds ξ hIn).1
    · rw [hρ₀Out ξ hIn]
  have hρ₀Int' : Integrable ρ₀ := by
    have h1 : Integrable ((Icc a_box b_box).indicator (fun _ => ρs)) :=
      (integrableOn_const (C := ρs) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have h2 : Integrable ρ_pert :=
      hPertC.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := a_box) (b := b_box)) fun ξ hξ => by
          by_contra hNot; exact hξ (hPertSupp ξ fun h => hNot (Ioo_subset_Icc_self (hSubBox h))))
    exact h1.add h2
  have hProb : IsProbabilityMeasure μ₀ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ₀Int' (ae_of_all _ hρ₀NN), hρ₀Int, ENNReal.ofReal_one]
  -- Helper: rewriting `stieltjesPowerIntegral μ₀ m w` as box integral + perturbation integral!
  have hSplitPower (m : ℕ) {w : ℂ} (hw : 0 < w.im) :
      stieltjesPowerIntegral μ₀ m w =
        (ρs : ℂ) * (∫ u in a_box..b_box, (((u : ℂ) - w)⁻¹) ^ m) +
        ∫ u in (x_c - η / 2)..(x_c + η / 2), (ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ m := by
    have hNe (u : ℝ) : (u : ℂ) - w ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith
    have hPowC : Continuous (fun u : ℝ => (((u : ℂ) - w)⁻¹) ^ m) :=
      ((Complex.continuous_ofReal.sub continuous_const).inv₀ hNe).pow m
    have hPowBd (u : ℝ) : ‖(((u : ℂ) - w)⁻¹) ^ m‖ ≤ w.im⁻¹ ^ m := by
      rw [norm_pow, norm_inv]
      have hIm : w.im ≤ ‖(u : ℂ) - w‖ := by
        simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hw] using
          Complex.abs_im_le_norm ((u : ℂ) - w)
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
        ((inv_le_inv₀ (hw.trans_le hIm) hw).mpr hIm) m
    rw [stieltjesPowerIntegral]
    dsimp only [μ₀]
    have hMeasDens : Measurable (fun ξ => ENNReal.ofReal (ρ₀ ξ)) := ENNReal.continuous_ofReal.measurable.comp hρ₀Meas
    rw [integral_withDensity_eq_integral_toReal_smul hMeasDens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hEq1 : (fun u : ℝ => (ENNReal.ofReal (ρ₀ u)).toReal • stieltjesPowerIntegrand m w u) =
        fun u => ((Icc a_box b_box).indicator (fun _ => (ρs : ℂ)) u * (((u : ℂ) - w)⁻¹) ^ m) +
          (ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ m := by
      funext u
      rw [ENNReal.toReal_ofReal (hρ₀NN u), Complex.real_smul]
      dsimp only [stieltjesPowerIntegrand, ρ₀]
      by_cases hIn : u ∈ Icc a_box b_box <;> simp [hIn, add_mul]
    rw [hEq1]
    have hIntBox : Integrable (fun u : ℝ => (Icc a_box b_box).indicator (fun _ => (ρs : ℂ)) u *
        (((u : ℂ) - w)⁻¹) ^ m) := by
      refine ((integrableOn_const (s := Icc a_box b_box) (C := ρs * w.im⁻¹ ^ m)
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
        (((measurable_const.indicator measurableSet_Icc).mul hPowC.measurable).aestronglyMeasurable)
        (ae_of_all _ fun u => ?_)
      by_cases hIn : u ∈ Icc a_box b_box
      · simp only [indicator_of_mem hIn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρPos.le]
        exact mul_le_mul_of_nonneg_left (hPowBd u) hρPos.le
      · simp [hIn]
    have hIntPert : Integrable (fun u : ℝ => (ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ m) := by
      refine ((Complex.continuous_ofReal.comp hPertC).mul hPowC).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a_box) (b := b_box)) fun u hu => by
          by_contra hNot; apply hu
          change (ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ m = 0
          rw [hPertSupp u fun h => hNot (Ioo_subset_Icc_self (hSubBox h))]
          simp)
    rw [integral_add hIntBox hIntPert]
    congr 1
    · have hEqInd : (fun u : ℝ => (Icc a_box b_box).indicator (fun _ => (ρs : ℂ)) u * (((u : ℂ) - w)⁻¹) ^ m) =
          (Icc a_box b_box).indicator (fun u => (ρs : ℂ) * (((u : ℂ) - w)⁻¹) ^ m) := by
        funext u; by_cases hIn : u ∈ Icc a_box b_box <;> simp [hIn]
      rw [hEqInd, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hdLPos, hdRPos] : a_box ≤ b_box),
        intervalIntegral.integral_const_mul]
    · rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (x_c - η / 2) (x_c + η / 2))
          fun u hu => by rw [hPertSupp u (fun h => hu ⟨h.1, h.2.le⟩)]; simp,
        ← intervalIntegral.integral_of_le (by linarith : x_c - η / 2 ≤ x_c + η / 2)]
  -- Verify exact `K`-jet matching at `ws`!
  have hMatchAll (j : Fin K) : iteratedDeriv j (stieltjesTransform μ₀) ws = a j := by
    have hwPos : 0 < ws.im := by simp [ws]; exact hηPos
    rw [iteratedDeriv_stieltjesTransform_eq j.val hwPos, hSplitPower (j.val + 1) hwPos, mul_add]
    have hBoxTerm : (j.val.factorial : ℂ) * ((ρs : ℂ) * ∫ u in a_box..b_box, (((u : ℂ) - ws)⁻¹) ^ (j.val + 1)) =
        b_jet j := by dsimp only [b_jet]; ring
    have hPertTerm : (j.val.factorial : ℂ) *
        ∫ ξ in (x_c - η / 2)..(x_c + η / 2), (ρ_pert ξ : ℂ) * (((ξ : ℂ) - ws)⁻¹) ^ (j.val + 1) =
        a j - b_jet j := by
      have hSub : ∫ ξ in (x_c - η / 2)..(x_c + η / 2),
            (φ ((ξ - x_c) / η) : ℂ) * ((j.val.factorial : ℂ) / ((ξ : ℂ) - ws) ^ (j.val + 1)) =
          ((η⁻¹ ^ j.val : ℝ) : ℂ) * ∫ u in (-1 / 2 : ℝ)..(1 / 2),
            (φ u : ℂ) * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1)) := by
        have hComp := intervalIntegral.integral_comp_mul_add
          (f := fun u : ℝ => (φ u : ℂ) * ((j.val.factorial : ℂ) / ((u : ℂ) - Complex.I) ^ (j.val + 1)))
          (a := x_c - η / 2) (b := x_c + η / 2) (c := η⁻¹) (d := -x_c / η) (inv_ne_zero hηPos.ne')
        have hLo : η⁻¹ * (x_c - η / 2) + -x_c / η = -1 / 2 := by field_simp [hηPos.ne']; ring
        have hHi : η⁻¹ * (x_c + η / 2) + -x_c / η = 1 / 2 := by field_simp [hηPos.ne']; ring
        rw [hLo, hHi, inv_inv, Complex.real_smul] at hComp
        have hPt (ξ : ℝ) : (φ ((ξ - x_c) / η) : ℂ) * ((j.val.factorial : ℂ) / ((ξ : ℂ) - ws) ^ (j.val + 1)) =
            ((η⁻¹ ^ (j.val + 1) : ℝ) : ℂ) *
              ((φ (η⁻¹ * ξ + -x_c / η) : ℂ) *
                ((j.val.factorial : ℂ) / (((η⁻¹ * ξ + -x_c / η : ℝ) : ℂ) - Complex.I) ^ (j.val + 1))) := by
          have hArg : (ξ - x_c) / η = η⁻¹ * ξ + -x_c / η := by field_simp [hηPos.ne']; ring
          have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hηPos.ne'
          have hDen : ((ξ : ℂ) - ws) = (η : ℂ) * (((η⁻¹ * ξ + -x_c / η : ℝ) : ℂ) - Complex.I) := by
            dsimp only [ws]; push_cast; field_simp [hηC]; ring
          have hNeI : (((η⁻¹ * ξ + -x_c / η : ℝ) : ℂ) - Complex.I) ^ (j.val + 1) ≠ 0 :=
            pow_ne_zero _ (fun h0 => by have := congrArg Complex.im h0; simp at this)
          rw [hArg, hDen, mul_pow]
          push_cast; rw [inv_pow]; field_simp [hηC, hNeI]
        simp_rw [hPt]
        rw [intervalIntegral.integral_const_mul, hComp, ← mul_assoc]
        congr 1
        have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hηPos.ne'
        push_cast; rw [pow_succ]; field_simp [hηC]
      have hPull : (j.val.factorial : ℂ) *
          ∫ ξ in (x_c - η / 2)..(x_c + η / 2), (ρ_pert ξ : ℂ) * (((ξ : ℂ) - ws)⁻¹) ^ (j.val + 1) =
          ∫ ξ in (x_c - η / 2)..(x_c + η / 2),
            (φ ((ξ - x_c) / η) : ℂ) * ((j.val.factorial : ℂ) / ((ξ : ℂ) - ws) ^ (j.val + 1)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext ξ; dsimp only [ρ_pert]; rw [inv_pow, div_eq_mul_inv]; ring
      rw [hPull, hSub, hφMatch j]
      dsimp only [w_tgt]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ hηPos.ne', one_pow,
        Complex.ofReal_one, one_mul]
    rw [hBoxTerm, hPertTerm, add_sub_cancel]
  -- Verify uniform derivative bounds on `Metric.ball ws (η / 2)`!
  refine ⟨ρ₀, a_box, b_box, by linarith [hdLPos], by linarith [hdRPos], hBoxLen,
    hρ₀ContOn, hρ₀Meas, hρ₀Bounds, hρ₀Out, hρ₀Int, hProb, hMatchAll, ?_⟩
  intro w hwBall
  have hwDist : ‖w - ws‖ < η / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hwBall
  have hwImGe : η / 2 < w.im := by
    have h1 := (abs_lt.mp ((Complex.abs_im_le_norm (w - ws)).trans_lt hwDist)).1
    have hWsIm : ws.im = η := by simp [ws]
    rw [Complex.sub_im, hWsIm] at h1
    linarith
  have hwImPos : 0 < w.im := lt_trans (half_pos hηPos) hwImGe
  have hwReDist : |w.re - x_c| < η / 2 := by
    have h1 := (Complex.abs_re_le_norm (w - ws)).trans_lt hwDist
    simpa [ws] using h1
  refine ⟨hwImPos, ?_, ?_⟩
  · -- Bound `τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4` via box + perturbation split!
    have hD1 : deriv (stieltjesTransform μ₀) w = stieltjesPowerIntegral μ₀ 2 w := by
      simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul] using
        iteratedDeriv_stieltjesTransform_eq (μ := μ₀) 1 hwImPos
    rw [hD1, hSplitPower 2 hwImPos]
    have hBoxD : (ρs : ℂ) * ∫ u in a_box..b_box, (((u : ℂ) - w)⁻¹) ^ 2 =
        (ρs : ℂ) * (((a_box : ℂ) - w)⁻¹ - ((b_box : ℂ) - w)⁻¹) := by
      have h1 := box_stieltjesPowerIntegral_eval (a := a_box) (b := b_box) hwImPos 1 le_rfl
      simpa only [Nat.factorial_one, Nat.cast_one, one_mul, Nat.sub_self, Nat.factorial_zero,
        pow_one] using congrArg ((ρs : ℂ) * ·) h1
    have hDistAW : r₀ / 2 ≤ ‖(a_box : ℂ) - w‖ := by
      have h1 : |a_box - w.re| ≤ ‖(a_box : ℂ) - w‖ := by
        simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((a_box : ℂ) - w)
      have h2 : r₀ / 2 ≤ w.re - a_box := by linarith [(abs_le.mp hwReDist.le).1, hdLGe, hηLe]
      exact h2.trans ((le_abs_self _).trans (by rwa [abs_sub_comm]))
    have hDistBW : r₀ / 2 ≤ ‖(b_box : ℂ) - w‖ := by
      have h1 : |b_box - w.re| ≤ ‖(b_box : ℂ) - w‖ := by
        simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((b_box : ℂ) - w)
      have h2 : r₀ / 2 ≤ b_box - w.re := by linarith [(abs_le.mp hwReDist.le).2, hdRGe, hηLe]
      exact h2.trans ((le_abs_self _).trans h1)
    have hBoxNorm : τs * ‖(ρs : ℂ) * ∫ u in a_box..b_box, (((u : ℂ) - w)⁻¹) ^ 2‖ ≤ 1 / 8 := by
      rw [hBoxD, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρPos.le]
      have hDiffLe : ‖((a_box : ℂ) - w)⁻¹ - ((b_box : ℂ) - w)⁻¹‖ ≤ 4 / r₀ := by
        have h1 : ‖((a_box : ℂ) - w)⁻¹‖ ≤ 2 / r₀ := by
          rw [norm_inv, show 2 / r₀ = (r₀ / 2)⁻¹ by ring]
          exact (inv_le_inv₀ (lt_of_lt_of_le (half_pos hr₀Pos) hDistAW) (half_pos hr₀Pos)).mpr hDistAW
        have h2 : ‖((b_box : ℂ) - w)⁻¹‖ ≤ 2 / r₀ := by
          rw [norm_inv, show 2 / r₀ = (r₀ / 2)⁻¹ by ring]
          exact (inv_le_inv₀ (lt_of_lt_of_le (half_pos hr₀Pos) hDistBW) (half_pos hr₀Pos)).mpr hDistBW
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      calc τs * (ρs * ‖((a_box : ℂ) - w)⁻¹ - ((b_box : ℂ) - w)⁻¹‖)
          ≤ (c₁ * L⁻¹) * (ρs * (4 / r₀)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDiffLe hρPos.le) hτPos.le
        _ ≤ ((r₀ / (32 * B ^ 3)) * B) * (B * (4 / r₀)) := by gcongr
        _ = 1 / (8 * B) := by field_simp [hr₀Pos.ne', hBPos.ne']; ring
        _ ≤ 1 / 8 := by gcongr; linarith
    have hPertNorm : τs * ‖∫ u in (x_c - η / 2)..(x_c + η / 2), (ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ 2‖ ≤ 1 / 8 := by
      have hBoundI : ‖∫ u in (x_c - η / 2)..(x_c + η / 2), (ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ 2‖ ≤
          (1 / (16 * B)) * (Real.pi / w.im) := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (a := x_c - η / 2) (b := x_c + η / 2)
          (f := fun u : ℝ => (ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ 2) (by linarith)
        refine h1.trans ?_
        have hPt (u : ℝ) : ‖(ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ 2‖ ≤
            (1 / (16 * B)) * ((u - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
          have hSq : ‖(u : ℂ) - w‖ ^ 2 = (u - w.re) ^ 2 + w.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub,
              neg_mul_neg, sq]
          rw [inv_pow, hSq]
          exact mul_le_mul_of_nonneg_right (hPertBdSharp u) (by positivity)
        have hCauchyInt : Integrable (fun u : ℝ => ((u - w.re) ^ 2 + w.im ^ 2)⁻¹) :=
          integrable_cauchy_kernel hwImPos
        have hNeW (u : ℝ) : (u : ℂ) - w ≠ 0 := fun h0 => by
          have := congrArg Complex.im h0; simp at this; linarith
        have hContNorm : Continuous (fun u : ℝ => ‖(ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ 2‖) :=
          ((Complex.continuous_ofReal.comp hPertC).mul (((Complex.continuous_ofReal.sub continuous_const).inv₀ hNeW).pow 2)).norm
        have hContRhs : Continuous (fun u : ℝ => (1 / (16 * B)) * ((u - w.re) ^ 2 + w.im ^ 2)⁻¹) :=
          continuous_const.mul ((show Continuous (fun u : ℝ => (u - w.re) ^ 2 + w.im ^ 2) by fun_prop).inv₀
            (fun u => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hwImPos)).ne'))
        have hMono1 := intervalIntegral.integral_mono_on (μ := volume) (a := x_c - η / 2) (b := x_c + η / 2) (by linarith)
          (hContNorm.intervalIntegrable _ _) (hContRhs.intervalIntegrable _ _) (fun u _ => hPt u)
        refine hMono1.trans ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∫ u in Ioc (x_c - η / 2) (x_c + η / 2), ((u - w.re) ^ 2 + w.im ^ 2)⁻¹
            ≤ ∫ u : ℝ, ((u - w.re) ^ 2 + w.im ^ 2)⁻¹ :=
              setIntegral_le_integral hCauchyInt (ae_of_all _ fun _ => by positivity)
          _ = Real.pi / w.im := lintegral_cauchy_kernel_eq hwImPos
      calc τs * ‖∫ u in (x_c - η / 2)..(x_c + η / 2), (ρ_pert u : ℂ) * (((u : ℂ) - w)⁻¹) ^ 2‖
          ≤ τs * ((1 / (16 * B)) * (Real.pi / w.im)) := mul_le_mul_of_nonneg_left hBoundI hτPos.le
        _ ≤ τs * ((1 / (16 * B)) * (Real.pi / (η / 2))) := by gcongr
        _ = 1 / (8 * B * ρs) := by dsimp only [η]; field_simp [hτPos.ne', Real.pi_ne_zero, hρPos.ne', hBPos.ne']; ring
        _ ≤ 1 / 8 := by
            have h1 := hρLo
            rw [inv_le_iff_one_le_mul₀ hBPos] at h1
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hτPos.le).trans (by rw [mul_add]; linarith)
  · -- Uniform derivative bound `‖iteratedDeriv k (stieltjesTransform μ₀) w‖ ≤ C_deriv * η⁻¹ ^ k` (`1 ≤ k ≤ K + 2`)!
    intro k hk1 hkHi
    rw [iteratedDeriv_stieltjesTransform_eq k hwImPos, norm_mul, Complex.norm_natCast]
    have hPowerBd : ‖stieltjesPowerIntegral μ₀ (k + 1) w‖ ≤ (3 / 2 * B) * Real.pi * w.im⁻¹ ^ k := by
      have hUpper (u : ℝ) : ρ₀ u ≤ 3 / 2 * B := by
        by_cases hIn : u ∈ Icc a_box b_box
        · exact (hρ₀Bounds u hIn).2.trans (by linarith)
        · rw [hρ₀Out u hIn]; positivity
      rw [stieltjesPowerIntegral]
      dsimp only [μ₀]
      have hMeasDens : Measurable (fun ξ => ENNReal.ofReal (ρ₀ ξ)) := ENNReal.continuous_ofReal.measurable.comp hρ₀Meas
      rw [integral_withDensity_eq_integral_toReal_smul hMeasDens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hCauchyInt : Integrable (fun u : ℝ => ((u - w.re) ^ 2 + w.im ^ 2)⁻¹) :=
        integrable_cauchy_kernel hwImPos
      have hIntNorm : Integrable (fun u : ℝ => ‖(ENNReal.ofReal (ρ₀ u)).toReal • stieltjesPowerIntegrand (k + 1) w u‖) := by
        have hBase := integrable_stieltjesPowerIntegrand μ₀ (k + 1) hwImPos
        dsimp only [μ₀] at hBase
        rw [integrable_withDensity_iff_integrable_smul₀' hMeasDens.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hBase
        exact hBase.norm
      have hPt (u : ℝ) : ‖(ENNReal.ofReal (ρ₀ u)).toReal • stieltjesPowerIntegrand (k + 1) w u‖ ≤
          (3 / 2 * B * w.im⁻¹ ^ (k - 1)) * ((u - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal (hρ₀NN u),
          stieltjesPowerIntegrand, norm_pow, norm_inv]
        have hIm : w.im ≤ ‖(u : ℂ) - w‖ := by
          simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hwImPos] using
            Complex.abs_im_le_norm ((u : ℂ) - w)
        have hSq : ‖(u : ℂ) - w‖ ^ 2 = (u - w.re) ^ 2 + w.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub,
            neg_mul_neg, sq]
        have hExp : k + 1 = (k - 1) + 2 := by omega
        rw [hExp, pow_add, show (‖(u : ℂ) - w‖⁻¹) ^ 2 = (‖(u : ℂ) - w‖ ^ 2)⁻¹ from inv_pow _ 2, hSq]
        have h1 : (‖(u : ℂ) - w‖⁻¹) ^ (k - 1) ≤ w.im⁻¹ ^ (k - 1) :=
          pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
            ((inv_le_inv₀ (hwImPos.trans_le hIm) hwImPos).mpr hIm) _
        have h2 : ρ₀ u * (‖(u : ℂ) - w‖⁻¹) ^ (k - 1) ≤ 3 / 2 * B * w.im⁻¹ ^ (k - 1) :=
          mul_le_mul (hUpper u) h1 (by positivity) (by positivity)
        calc ρ₀ u * ((‖(u : ℂ) - w‖⁻¹) ^ (k - 1) * ((u - w.re) ^ 2 + w.im ^ 2)⁻¹)
            = (ρ₀ u * (‖(u : ℂ) - w‖⁻¹) ^ (k - 1)) * ((u - w.re) ^ 2 + w.im ^ 2)⁻¹ := by ring
          _ ≤ (3 / 2 * B * w.im⁻¹ ^ (k - 1)) * ((u - w.re) ^ 2 + w.im ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
      calc ∫ u : ℝ, ‖(ENNReal.ofReal (ρ₀ u)).toReal • stieltjesPowerIntegrand (k + 1) w u‖
          ≤ ∫ u : ℝ, (3 / 2 * B * w.im⁻¹ ^ (k - 1)) * ((u - w.re) ^ 2 + w.im ^ 2)⁻¹ :=
            integral_mono hIntNorm (hCauchyInt.const_mul _) hPt
        _ = (3 / 2 * B * w.im⁻¹ ^ (k - 1)) * (Real.pi / w.im) := by
            rw [integral_const_mul, lintegral_cauchy_kernel_eq hwImPos]
        _ = (3 / 2 * B) * Real.pi * w.im⁻¹ ^ k := by
            have hPowK : w.im⁻¹ ^ (k - 1) * w.im⁻¹ = w.im⁻¹ ^ k := by
              rw [← pow_succ]; congr 1; omega
            rw [div_eq_mul_inv]
            linear_combination (3 / 2 * B * Real.pi) * hPowK
    have hImInv : w.im⁻¹ ^ k ≤ 2 ^ k * η⁻¹ ^ k := by
      have h1 : w.im⁻¹ ≤ 2 * η⁻¹ := by
        rw [show 2 * η⁻¹ = (η / 2)⁻¹ by ring]
        exact (inv_le_inv₀ hwImPos (half_pos hηPos)).mpr hwImGe.le
      calc w.im⁻¹ ^ k ≤ (2 * η⁻¹) ^ k := pow_le_pow_left₀ (inv_nonneg.mpr hwImPos.le) h1 k
        _ = 2 ^ k * η⁻¹ ^ k := mul_pow 2 η⁻¹ k
    have hFacLe : (k.factorial : ℝ) ≤ ((K + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hkHi
    have h2Le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (K + 2) := pow_le_pow_right₀ (by norm_num) hkHi
    calc (k.factorial : ℝ) * ‖stieltjesPowerIntegral μ₀ (k + 1) w‖
        ≤ (k.factorial : ℝ) * ((3 / 2 * B) * Real.pi * w.im⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left hPowerBd (by positivity)
      _ ≤ ((K + 2).factorial : ℝ) * ((3 / 2 * B) * Real.pi * (2 ^ (K + 2) * η⁻¹ ^ k)) := by
          gcongr
          exact hImInv.trans (mul_le_mul_of_nonneg_right h2Le (by positivity))
      _ = C_deriv * η⁻¹ ^ k := by dsimp only [C_deriv]; ring

end

end AggarwalHuang
