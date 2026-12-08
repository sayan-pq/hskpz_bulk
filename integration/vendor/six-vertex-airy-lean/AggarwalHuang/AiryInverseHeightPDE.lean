import AggarwalHuang.CriticalCurvatureInput
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 17.1: the reference Airy inverse height

The reference profile on the normalized spatial strip has slope
between `-2` and `-1/2` and solves the same elliptic equation as
the bridge-limit inverse heights.
-/

namespace AggarwalHuang

open Set
open scoped Topology

noncomputable section

def normalizedCurvatureProfile (t x : ℝ) : ℝ :=
  curvatureBoundaryProfile t (x+1)

def normalizedCurvatureProfileSpatialDeriv (x : ℝ) : ℝ :=
  -(2*airyRankConstant/3)*(x+1)^(-(1/3:ℝ))

def normalizedCurvatureProfileSpatialSecond (x : ℝ) : ℝ :=
  (2*airyRankConstant/9)*(x+1)^(-(4/3:ℝ))

theorem airyRankConstant_cube : airyRankConstant^3 = 9*Real.pi^2/(8*Real.sqrt 2) := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  unfold airyRankConstant
  rw [mul_pow,← Real.rpow_mul_natCast h2,← Real.rpow_mul_natCast (by positivity : 0 ≤ 3*Real.pi),
    Nat.cast_ofNat,show -(7/6:ℝ)*(3:ℝ) = -(3+1/2:ℝ) by norm_num,
    show (2/3:ℝ)*(3:ℝ) = 2 by norm_num,Real.rpow_two,
    Real.rpow_neg h2, Real.rpow_add (by norm_num : (0:ℝ)<2),
    show (2:ℝ)^(3:ℝ) = 8 by rw [Real.rpow_ofNat]; norm_num,
    ← Real.sqrt_eq_rpow]
  ring

theorem normalizedCurvatureProfile_hasDerivAt_space (t : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (normalizedCurvatureProfile t) (normalizedCurvatureProfileSpatialDeriv x) x := by
  have hx' : 0 < x+1 := by linarith
  have hR := (((hasDerivAt_id x).add_const 1).rpow_const (p := (2/3:ℝ))
    (Or.inl (show x+1 ≠ 0 from hx'.ne')))
  have h := (hasDerivAt_const x (-(t^2/Real.sqrt 2))).sub (hR.const_mul airyRankConstant)
  convert h using 1
  · rfl
  simp only [normalizedCurvatureProfileSpatialDeriv,id_eq,one_mul,zero_sub]
  rw [show (2/3:ℝ)-1 = -(1/3:ℝ) by norm_num]
  ring

theorem normalizedCurvatureProfile_hasDerivAt_space_second {x : ℝ} (hx : -1 < x) :
    HasDerivAt normalizedCurvatureProfileSpatialDeriv (normalizedCurvatureProfileSpatialSecond x) x := by
  have hx' : 0 < x+1 := by linarith
  have hR := (((hasDerivAt_id x).add_const 1).rpow_const (p := -(1/3:ℝ))
    (Or.inl (show x+1 ≠ 0 from hx'.ne'))).const_mul (-(2*airyRankConstant/3))
  convert hR using 1
  · rfl
  simp only [normalizedCurvatureProfileSpatialSecond,id_eq,one_mul]
  rw [show -(1/3:ℝ)-1 = -(4/3:ℝ) by norm_num]
  ring

theorem normalizedCurvatureProfile_hasDerivAt_time (t x : ℝ) :
    HasDerivAt (fun t => normalizedCurvatureProfile t x) (-Real.sqrt 2*t) t := by
  have h := ((((hasDerivAt_id t).pow 2).div_const (Real.sqrt 2)).neg).sub_const
    (airyRankConstant*(x+1)^(2/3:ℝ))
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  convert h using 1
  · rfl
  norm_num only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,one_mul,mul_one,id_eq]
  have hs : 0 < Real.sqrt 2 := by positivity
  apply mul_right_cancel₀ hs.ne'
  simp only [neg_mul,div_mul_cancel₀ _ hs.ne']
  nlinarith only [congrArg (fun r : ℝ => r*t) h2]

private theorem normalizedCurvature_slope_cube {x : ℝ} (hx : -1 < x) :
    (-normalizedCurvatureProfileSpatialDeriv x)^3 = Real.pi^2/(3*Real.sqrt 2*(x+1)) := by
  have hx' : 0 < x+1 := by linarith
  have hs : 0 < Real.sqrt 2 := by positivity
  unfold normalizedCurvatureProfileSpatialDeriv
  rw [neg_mul,neg_neg,mul_pow,div_pow,mul_pow,airyRankConstant_cube,
    ← Real.rpow_mul_natCast hx'.le,Nat.cast_ofNat,
    show (-(1/3:ℝ))*(3:ℝ) = -1 by norm_num,Real.rpow_neg_one]
  field_simp
  norm_num

/-- The `Adm_{1/2}` slope bound in Lemma 17.1. -/
theorem normalizedCurvatureProfile_spatial_slope {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    normalizedCurvatureProfileSpatialDeriv x ∈ Icc (-2:ℝ) (-1/2) := by
  have hx₁ : -1 < x := by linarith [hx.1]
  have hx0 : 0 < x+1 := by linarith [hx.1]
  let A := -normalizedCurvatureProfileSpatialDeriv x
  have hA : 0 < A := by
    unfold A normalizedCurvatureProfileSpatialDeriv
    rw [neg_mul,neg_neg]
    exact mul_pos (by have := airyRankConstant_pos; positivity) (Real.rpow_pos_of_pos hx0 _)
  have hS : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hS₂ : Real.sqrt 2 ≤ 2 := by
    have he : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
    exact (Real.sqrt_le_sqrt (show (2:ℝ) ≤ 4 by norm_num)).trans_eq he
  have hQ : 0 < 3*Real.sqrt 2*(x+1) := by positivity
  have hCube : A^3 = Real.pi^2/(3*Real.sqrt 2*(x+1)) := normalizedCurvature_slope_cube hx₁
  have hLo : (1/2:ℝ)^3 ≤ A^3 := by
    rw [hCube]
    apply (le_div_iff₀ hQ).mpr
    have hm := mul_le_mul hS₂ (show x+1 ≤ 2 by linarith [hx.2]) hx0.le (by norm_num)
    have hπ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) Real.pi_gt_three.le 2
    nlinarith only [hm,hπ]
  have hHi : A^3 ≤ (2:ℝ)^3 := by
    rw [hCube]
    apply (div_le_iff₀ hQ).mpr
    have hm := mul_le_mul hS (show 1 ≤ x+1 by linarith [hx.1]) zero_le_one (by positivity)
    have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
    nlinarith only [hm,hπ]
  have hu := (pow_le_pow_iff_left₀ hA.le (by norm_num : (0:ℝ)≤2) (by decide : (3:ℕ)≠0)).mp hHi
  have hl := (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ)≤1/2) hA.le (by decide : (3:ℕ)≠0)).mp hLo
  exact ⟨by linarith only [show A = -normalizedCurvatureProfileSpatialDeriv x from rfl,hu],
    by linarith only [show A = -normalizedCurvatureProfileSpatialDeriv x from rfl,hl]⟩

/-- The explicit reference satisfies (8.15) in normalized coordinates. -/
theorem normalizedCurvatureProfile_elliptic {x : ℝ} (hx : -1 < x) :
    -Real.sqrt 2 + Real.pi^2*(normalizedCurvatureProfileSpatialDeriv x)⁻¹^4*
      normalizedCurvatureProfileSpatialSecond x = 0 := by
  have hx' : 0 < x+1 := by linarith
  let C := airyRankConstant
  have hC : 0 < C := airyRankConstant_pos
  let y := (x+1)^(-(1/3:ℝ))
  have hy : 0 < y := Real.rpow_pos_of_pos hx' _
  have hy4 : y^4 = (x+1)^(-(4/3:ℝ)) := by
    unfold y
    rw [← Real.rpow_mul_natCast hx'.le]
    norm_num
  have hD : 0 < Real.sqrt 2 := by positivity
  have hC3 : C^3 = 9*Real.pi^2/(8*Real.sqrt 2) := airyRankConstant_cube
  rw [normalizedCurvatureProfileSpatialDeriv,normalizedCurvatureProfileSpatialSecond]
  change -Real.sqrt 2 + Real.pi^2*(-(2*C/3)*y)⁻¹^4*((2*C/9)*((x+1)^(-(4/3:ℝ)))) = 0
  rw [← hy4,inv_pow,mul_pow,neg_pow]
  norm_num
  field_simp
  have hId := (eq_div_iff (by positivity : (8*Real.sqrt 2) ≠ 0)).mp hC3
  linear_combination -9*hId

end

end AggarwalHuang
