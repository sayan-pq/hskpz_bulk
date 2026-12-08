import AggarwalHuang.CurvatureBoundaryGeometricBudget
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Splitting and summing the curvature errors
-/

namespace AggarwalHuang

open Finset

noncomputable section

theorem curvatureIterationError_rpow_le {c₀ C₀ δ₀ : ℝ} (hC : 0 ≤ C₀) (n j : ℕ) :
    (curvatureIterationError c₀ C₀ δ₀ n j)^(3/4:ℝ) ≤
      (curvatureIterationBoundaryError c₀ C₀ δ₀ j)^(3/4:ℝ)+(n:ℝ)^(-(13/20:ℝ)) := by
  have hBoundary : 0 ≤ curvatureIterationBoundaryError c₀ C₀ δ₀ j := by
    unfold curvatureIterationBoundaryError
    positivity
  have hNoise : 0 ≤ (n:ℝ)^(-(13/15:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := NNReal.coe_le_coe.mpr
    (NNReal.rpow_add_le_add_rpow ⟨_,hBoundary⟩ ⟨_,hNoise⟩
      (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)≤1))
  change (curvatureIterationError c₀ C₀ δ₀ n j)^(3/4:ℝ) ≤
    (curvatureIterationBoundaryError c₀ C₀ δ₀ j)^(3/4:ℝ)+((n:ℝ)^(-(13/15:ℝ)))^(3/4:ℝ) at h
  rw [← Real.rpow_mul (Nat.cast_nonneg n)] at h
  norm_num at h ⊢
  exact h

theorem sum_curvatureIterationHeight_identity (k : ℕ) :
    (∑ j ∈ range (k+1), curvatureIterationHeight j)+curvatureIterationHeight k/3 = 1/3 := by
  induction k with
  | zero => norm_num [curvatureIterationHeight]
  | succ k ih =>
    rw [sum_range_succ,curvatureIterationHeight_succ]
    linear_combination ih

theorem sum_curvatureIterationHeight_le (k : ℕ) :
    (∑ j ∈ range (k+1), curvatureIterationHeight j) ≤ 1/3 := by
  have h := sum_curvatureIterationHeight_identity k
  have hPos := (curvatureIterationHeight_pos k).le
  linarith only [h,hPos]

theorem sum_inverse_curvatureIterationHeight_le (k : ℕ) :
    (∑ j ∈ range (k+1), (curvatureIterationHeight j)⁻¹) ≤ (4:ℝ)^(k+2) := by
  induction k with
  | zero => norm_num [curvatureIterationHeight]
  | succ k ih =>
    rw [sum_range_succ]
    have hTerm : (curvatureIterationHeight (k+1))⁻¹ = (4:ℝ)^(k+2) := by
      simp only [curvatureIterationHeight,inv_inv]
    rw [hTerm]
    have hPow : (4:ℝ)^(k+1+2) = 4*(4:ℝ)^(k+2) := by
      rw [show k+1+2 = (k+2)+1 by omega,pow_succ]
      ring
    rw [hPow]
    nlinarith only [ih,pow_nonneg (by norm_num : (0:ℝ)≤4) (k+2)]

theorem curvatureIterationHeight_weighted_geometric (j : ℕ) (δ₀ : ℝ) :
    (curvatureIterationHeight j)⁻¹*(δ₀*((16:ℝ)^(j+1))⁻¹) = δ₀*curvatureIterationHeight j := by
  unfold curvatureIterationHeight
  rw [inv_inv,show (16:ℝ)=4*4 by norm_num,mul_pow,mul_inv]
  have hNe : (4:ℝ)^(j+1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hNe]

theorem curvatureIterationTotalError_split {c₀ C₀ δ₀ : ℝ} (hC : 0 ≤ C₀) (hδ : 0 ≤ δ₀)
    (n k : ℕ)
    (hBoundary : ∀ j ≤ k, (curvatureIterationBoundaryError c₀ C₀ δ₀ j)^(3/4:ℝ) ≤
      δ₀*((16:ℝ)^(j+1))⁻¹) :
    curvatureIterationTotalError c₀ C₀ δ₀ n k ≤
      δ₀^(3/4:ℝ)+δ₀/3+(4:ℝ)^(k+2)*(n:ℝ)^(-(13/20:ℝ)) := by
  unfold curvatureIterationTotalError
  rw [add_assoc]
  apply add_le_add_right
  have hTerms (j : ℕ) (hj : j ∈ range (k+1)) :
      (curvatureIterationHeight j)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n j)^(3/4:ℝ) ≤
        δ₀*curvatureIterationHeight j+(curvatureIterationHeight j)⁻¹*(n:ℝ)^(-(13/20:ℝ)) := by
    calc
      _ ≤ (curvatureIterationHeight j)⁻¹*((curvatureIterationBoundaryError c₀ C₀ δ₀ j)^(3/4:ℝ)+
          (n:ℝ)^(-(13/20:ℝ))) := mul_le_mul_of_nonneg_left
            (curvatureIterationError_rpow_le hC n j) (inv_nonneg.mpr (curvatureIterationHeight_pos j).le)
      _ ≤ (curvatureIterationHeight j)⁻¹*(δ₀*((16:ℝ)^(j+1))⁻¹+(n:ℝ)^(-(13/20:ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (hBoundary j (by have h := mem_range.mp hj; omega)) _)
          (inv_nonneg.mpr (curvatureIterationHeight_pos j).le)
      _ = _ := by rw [mul_add,curvatureIterationHeight_weighted_geometric]
  refine (sum_le_sum hTerms).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  have hFirst := mul_le_mul_of_nonneg_left (sum_curvatureIterationHeight_le k) hδ
  have hSecond := mul_le_mul_of_nonneg_right (sum_inverse_curvatureIterationHeight_le k)
    (Real.rpow_nonneg (Nat.cast_nonneg n) (-(13/20:ℝ)))
  simpa only [div_eq_mul_inv,one_mul] using add_le_add hFirst hSecond

end

end AggarwalHuang
