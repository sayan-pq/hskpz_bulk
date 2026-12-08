import SixVertexJams.GeometricLPPBoundaryLaw
import SixVertexJams.GeometricRainsAsymptotic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The Brownian boundary scales in geometric last passage
-/

namespace SixVertexJams.GeometricLPP

open Set Filter Probe
open scoped Topology

noncomputable section

def geometricBoundaryMean (p : ℝ) : ℝ := p / (1 - p)

def geometricBoundaryVariance (p : ℝ) : ℝ := p / (1 - p) ^ 2

def geometricHorizontalScale (q : ℝ) : ℝ :=
  (geometricCubicScale q) ^ 2 / geometricBoundaryVariance q

theorem geometricBoundaryVariance_pos {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    0 < geometricBoundaryVariance q := div_pos hq (sq_pos_of_pos (sub_pos.mpr h₁))

theorem geometricHorizontalScale_pos {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    0 < geometricHorizontalScale q :=
  div_pos (sq_pos_of_pos (geometricCubicScale_pos hq h₁)) (geometricBoundaryVariance_pos hq h₁)

theorem geometricHorizontalScale_mul_variance {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    geometricHorizontalScale q * geometricBoundaryVariance q = (geometricCubicScale q) ^ 2 :=
  div_mul_cancel₀ _ (geometricBoundaryVariance_pos hq h₁).ne'

/-- The curvature of the bulk shape matches the boundary variance scale. -/
theorem geometricHorizontalScale_sq {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    (geometricHorizontalScale q) ^ 2 = geometricCubicScale q * (1 - q ^ 2) / q := by
  let X := geometricCubicScale q
  have H : X ^ 3 = q * (1 + q) / (1 - q) ^ 3 := geometricCubicScale_cube hq h₁
  have Hd : 1 - q ≠ 0 := (sub_pos.mpr h₁).ne'
  have He : X ^ 3 * (1 - q) ^ 3 = q * (1 + q) :=
    (eq_div_iff (pow_ne_zero _ Hd)).mp H
  change (X ^ 2 / (q / (1 - q) ^ 2)) ^ 2 = X * (1 - q ^ 2) / q
  field_simp [Hd, hq.ne']
  calc
    _ = X * (1 - q) * (X ^ 3 * (1 - q) ^ 3) := by ring
    _ = _ := by rw [He]; ring

theorem hasDerivAt_geometricBoundaryMean_exp {q : ℝ} (h₁ : q < 1) :
    HasDerivAt (fun k => geometricBoundaryMean (q * Real.exp k))
      (geometricBoundaryVariance q) 0 := by
  let E (k : ℝ) := q * Real.exp k
  have hE : HasDerivAt E q 0 := by simpa [E] using (Real.hasDerivAt_exp 0).const_mul q
  have hD : HasDerivAt (fun k => 1 - E k) (-q) 0 := hE.const_sub 1
  have hne : 1 - E 0 ≠ 0 := by simpa [E] using (sub_pos.mpr h₁).ne'
  apply (hE.div hD hne).congr_deriv
  dsimp only [geometricBoundaryVariance, E]
  rw [Real.exp_zero, mul_one]
  congr 1
  ring

theorem stepMean_eq_geometricBoundaryMean (W : Weights) (hW : W.c = W.b) {lam : ℝ} (hlam : 0 < lam) :
    stepMean W lam = geometricBoundaryMean (Real.exp (-lam)) := by
  have h : Real.exp lam - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)).ne'
  rw [stepMean_eq_rowSlope, rowSlope, hW, div_self W.b_pos.ne', one_pow, one_mul,
    show Real.exp lam - 1 + 1 = Real.exp lam by ring, geometricBoundaryMean, Real.exp_neg]
  field_simp [h, Real.exp_ne_zero]
  <;> ring

theorem rowVariance_eq_geometricBoundaryVariance (W : Weights) (hW : W.c = W.b)
    {lam : ℝ} (hlam : 0 < lam) :
    rowVariance ((W.c / W.b) ^ 2) lam = geometricBoundaryVariance (Real.exp (-lam)) := by
  have h : Real.exp lam - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)).ne'
  rw [rowVariance, hW, div_self W.b_pos.ne', one_pow, one_mul,
    show Real.exp lam - 1 + 1 = Real.exp lam by ring, geometricBoundaryVariance, Real.exp_neg]
  field_simp [h, Real.exp_ne_zero]
  <;> ring

/-- The centering gap of a varied boundary parameter equals the target
linear drift per unit of horizontal rescaled time. -/
theorem tendsto_geometricBoundaryDrift {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ) :
    Tendsto (fun n : ℕ =>
      (geometricBoundaryMean (q * Real.exp (r / geometricCubicScale q * (n : ℝ) ^ (-(1/3 : ℝ)))) -
        geometricBoundaryMean q) *
        ((2 * geometricHorizontalScale q) / geometricCubicScale q) * (n : ℝ) ^ (1/3 : ℝ))
      atTop (𝓝 (2 * r)) := by
  let X := geometricCubicScale q
  let C := geometricHorizontalScale q
  let a (n : ℕ) := (n : ℝ) ^ (-(1/3 : ℝ))
  let k (n : ℕ) := r / X * a n
  have hX : 0 < X := geometricCubicScale_pos hq h₁
  by_cases hr : r = 0
  · subst r
    simp
  have ha : Tendsto a atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hk : Tendsto k atTop (𝓝 0) := by simpa only [k, mul_zero] using ha.const_mul (r / X)
  have hka : Tendsto k atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hk, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
    exact mul_ne_zero (div_ne_zero hr hX.ne') (Real.rpow_pos_of_pos hN _).ne'
  have hD := (hasDerivAt_geometricBoundaryMean_exp (q := q) h₁).tendsto_slope_zero
  have hSl := hD.comp hka
  simp only [Real.exp_zero, mul_one, zero_add, smul_eq_mul] at hSl
  have hCoeff : geometricBoundaryVariance q * (2 * C / X * (r / X)) = 2 * r := by
    have H := geometricHorizontalScale_mul_variance hq h₁
    change C * geometricBoundaryVariance q = X ^ 2 at H
    calc
      _ = (2 * r * (C * geometricBoundaryVariance q)) / X ^ 2 := by ring
      _ = _ := by rw [H, mul_div_cancel_right₀ _ (pow_ne_zero _ hX.ne')]
  have hTarget : Tendsto (fun n : ℕ => ((geometricBoundaryMean (q * Real.exp (k n)) -
      geometricBoundaryMean q) / k n) * (2 * C / X * (r / X))) atTop (𝓝 (2 * r)) := by
    simpa only [Function.comp_apply, hCoeff, ← div_eq_inv_mul] using
      hSl.mul_const (2 * C / X * (r / X))
  apply hTarget.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
  have he : a n = ((n : ℝ) ^ (1/3 : ℝ))⁻¹ := Real.rpow_neg hN.le _
  change _ = (geometricBoundaryMean (q * Real.exp (k n)) - geometricBoundaryMean q) *
    (2 * C / X) * (n : ℝ) ^ (1/3 : ℝ)
  dsimp only [k]
  rw [he]
  field_simp [hr, hX.ne', (Real.rpow_pos_of_pos hN _).ne']
  <;> ring

end

end SixVertexJams.GeometricLPP
