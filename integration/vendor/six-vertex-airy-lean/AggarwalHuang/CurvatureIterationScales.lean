import AggarwalHuang.CurvatureMeshRounding
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The decreasing rectangles in Section 17.3
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

def curvatureIterationHeight (k : ℕ) : ℝ := ((4:ℝ)^(k+1))⁻¹

def curvatureIterationAspect (δ₀ : ℝ) (k : ℕ) : ℝ := δ₀^(-Real.sqrt ((k:ℝ)+1))

def curvatureIterationWidth (δ₀ : ℝ) (k : ℕ) : ℝ :=
  curvatureIterationHeight k/curvatureIterationAspect δ₀ k

def curvatureIterationRank (n k : ℕ) : ℕ := ⌊curvatureIterationHeight k*(n:ℝ)⌋₊

def curvatureIterationBoundaryError (c₀ C₀ δ₀ : ℝ) (k : ℕ) : ℝ :=
  5*C₀*Real.exp (-(c₀/2)*(curvatureIterationAspect δ₀ k)^(1/80:ℝ))

def curvatureIterationError (c₀ C₀ δ₀ : ℝ) (n k : ℕ) : ℝ :=
  curvatureIterationBoundaryError c₀ C₀ δ₀ k+(n:ℝ)^(-(13/15:ℝ))

def curvatureIterationTotalError (c₀ C₀ δ₀ : ℝ) (n k : ℕ) : ℝ :=
  δ₀^(3/4:ℝ)+∑ j ∈ Finset.range (k+1),
    (curvatureIterationHeight j)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n j)^(3/4:ℝ)

theorem curvatureIterationHeight_pos (k : ℕ) : 0 < curvatureIterationHeight k := by
  unfold curvatureIterationHeight
  positivity

theorem curvatureIterationHeight_succ (k : ℕ) :
    curvatureIterationHeight (k+1) = curvatureIterationHeight k/4 := by
  simp only [curvatureIterationHeight,pow_succ,mul_inv_rev]
  ring

theorem curvatureIterationHeight_le_quarter (k : ℕ) : curvatureIterationHeight k ≤ 1/4 := by
  unfold curvatureIterationHeight
  have hPow : (4:ℝ) ≤ (4:ℝ)^(k+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 1 ≤ k+1)
  simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<4) hPow

theorem curvatureIterationAspect_one_le {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1) (k : ℕ) :
    1 ≤ curvatureIterationAspect δ₀ k :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ' (neg_nonpos.mpr (Real.sqrt_nonneg _))

theorem monotone_curvatureIterationAspect {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1) :
    Monotone (curvatureIterationAspect δ₀) := by
  intro i j hij
  apply Real.rpow_le_rpow_of_exponent_ge hδ hδ'
  exact neg_le_neg (Real.sqrt_le_sqrt (by exact_mod_cast (show i+1 ≤ j+1 by omega)))

theorem curvatureIterationWidth_pos {δ₀ : ℝ} (hδ : 0 < δ₀) (k : ℕ) :
    0 < curvatureIterationWidth δ₀ k :=
  div_pos (curvatureIterationHeight_pos k) (Real.rpow_pos_of_pos hδ _)

theorem antitone_curvatureIterationWidth {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1) :
    Antitone (curvatureIterationWidth δ₀) := by
  intro i j hij
  apply div_le_div₀ (curvatureIterationHeight_pos i).le
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (Nat.add_le_add_right hij 1)))
    (Real.rpow_pos_of_pos hδ _) (monotone_curvatureIterationAspect hδ hδ' hij)

theorem log_curvatureIterationHeight (k : ℕ) :
    Real.log (curvatureIterationHeight k) = -((k:ℝ)+1)*Real.log 4 := by
  rw [curvatureIterationHeight,Real.log_inv,Real.log_pow]
  push_cast
  ring

theorem curvatureIteration_index_le_sqrt_log {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1)
    {n k : ℕ} (hWidth : 3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k) :
    (k:ℝ) ≤ Real.sqrt (Real.log (n:ℝ)) := by
  have hAspect := curvatureIterationAspect_one_le hδ hδ' k
  have hWidthHeight : curvatureIterationWidth δ₀ k ≤ curvatureIterationHeight k :=
    div_le_self (curvatureIterationHeight_pos k).le hAspect
  have hη : curvatureMeshScale n ≤ curvatureIterationHeight k := by
    have h := hWidth.trans hWidthHeight
    linarith only [h,curvatureMeshScale_pos n]
  have hLog := Real.log_le_log (curvatureMeshScale_pos n) hη
  rw [curvatureMeshScale,Real.log_exp,log_curvatureIterationHeight] at hLog
  have hLog4 : 1 ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<4)).mpr
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hMul := mul_le_mul_of_nonneg_left hLog4 (show 0 ≤ (k:ℝ)+1 by positivity)
  linarith only [hLog,hMul]

end

end AggarwalHuang
