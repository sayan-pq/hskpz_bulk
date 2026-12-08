import AggarwalHuang.SmallSupportDysonCountMeanBound
import AggarwalHuang.SquareRootQuantileWindows

/-!
# The near-edge saddle scale at deterministic density quantiles
-/

namespace AggarwalHuang

open Set MeasureTheory Complex
open scoped Interval

noncomputable section

theorem edgeMass_le_dysonHeight_cube {f : ℝ → ℝ} (hf : Continuous f)
    {L E y a b v : ℝ} (hv : 0 ≤ v) (hb : b ≤ 1)
    (hBounds : ∀ z ∈ Icc L E, a*Real.sqrt (E-z) ≤ f z ∧
      f z ≤ b*Real.sqrt (E-z))
    (hy : y ∈ Icc L E) (hHeight : (E-y)/30 ≤ v^2) :
    (∫ z in y..E, f z) ≤ 200*v^3 := by
  have hDepth : 0 ≤ E-y := sub_nonneg.mpr hy.2
  have hRoot : Real.sqrt (E-y) ≤ 6*v := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤6) hv)).mp
    rw [Real.sq_sqrt hDepth]
    nlinarith only [hHeight,sq_nonneg v]
  have hDepth' : E-y ≤ 30*v^2 := by linarith only [hHeight]
  have hProduct := mul_le_mul hDepth' hRoot (Real.sqrt_nonneg _) (by positivity : 0 ≤ 30*v^2)
  have hPower' : (E-y)^(3/2:ℝ) ≤ 180*v^3 := by
    rcases hDepth.eq_or_lt with hZero | hPositive
    · rw [← hZero,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
      positivity
    · have hEq : (E-y)^(3/2:ℝ) = (E-y)*Real.sqrt (E-y) := by
        rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hPositive,
          Real.rpow_one,← Real.sqrt_eq_rpow]
      rw [hEq]
      nlinarith only [hProduct]
  have hMass := (edgeMass_bounds_of_squareRootDensity hf hBounds hy).2
  have hCoefficient := mul_le_mul_of_nonneg_right hb
    (Real.rpow_nonneg hDepth (3/2:ℝ))
  have hvCube : 0 ≤ v^3 := pow_nonneg hv _
  nlinarith only [hMass,hCoefficient,hPower',hvCube]

theorem smallSupport_quantile_saddle_conditions {m : ℕ} {x : Fin (m+1) → ℝ}
    (hX : ∀ i, |x i| ≤ (1/100:ℝ)) {b u v E y : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hu : u ∈ Icc (-(3/4:ℝ)) b) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = criticalCount m)
    (hEdgeMass : dysonHeightMass x b 0 = criticalCount m)
    (hEdge : E = dysonGraphEdge (criticalCount m)⁻¹ x b 0)
    (hy : y = dysonGraphEdge (criticalCount m)⁻¹ x u v)
    (hNear : E-y < (1/768:ℝ)) :
    0 ≤ u ∧ v < (1/16:ℝ) ∧ (E-y)/30 ≤ v^2 := by
  have hD (i : Fin (m+1)) : 0 < dysonDistanceSq (u-x i) v :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hHeight := smallSupport_dysonHeightSq_bounds hX hb hu hD hMass hEdgeMass
  rw [← hEdge,← hy] at hHeight
  have hvSmall : v < (1/16:ℝ) := by nlinarith only [hHeight.2,hNear,hv]
  have hRadius := smallSupport_dysonSaddle_norm_bounds hX hv hMass
  have hNorm : ‖(u:ℂ)+(v:ℂ)*I‖^2 = u^2+v^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,sub_zero,add_zero,zero_add]
    ring
  have hLower := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) hRadius.1 2
  rw [hNorm] at hLower
  refine ⟨?_,hvSmall,hHeight.1⟩
  by_contra! hNegative
  have huAbs : |u| ≤ (3/4:ℝ) := abs_le.mpr ⟨hu.1,by linarith only [hNegative]⟩
  have huSquare := sq_le_sq₀ (abs_nonneg u) (by norm_num : (0:ℝ)≤3/4) |>.mpr huAbs
  rw [sq_abs] at huSquare
  nlinarith only [huSquare,hLower,hv,hvSmall]

end

end AggarwalHuang
