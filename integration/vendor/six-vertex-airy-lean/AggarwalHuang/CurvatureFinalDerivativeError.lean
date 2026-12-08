import AggarwalHuang.CurvatureLemma175

/-!
# The reciprocal-scale error in the final curvature estimate
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_curvatureIterationLast_previousHeight_lower :
    ∀ᶠ n : ℕ in atTop, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ 1 →
      3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ 0 →
      1 ≤ curvatureIterationLast δ₀ n →
      4*(n:ℝ)^(-(1/25000:ℝ)) ≤ curvatureIterationHeight (curvatureIterationLast δ₀ n-1) := by
  filter_upwards [eventually_curvatureIterationHeight_lower
    (by norm_num : (0:ℝ)<1/25000)] with n hn
  intro δ₀ hδ hδ₁ hStart hK
  have hHeight := hn (curvatureIterationLast δ₀ n)
    (curvatureIterationLast_le_sqrt_log hδ hδ₁ hStart)
  have hRec := curvatureIterationHeight_succ (curvatureIterationLast δ₀ n-1)
  rw [Nat.sub_add_cancel hK] at hRec
  have hNonneg := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/25000:ℝ))
  linarith only [hHeight,hRec,hNonneg]

theorem eventually_curvatureFinal_reciprocal_error {C₀ : ℝ} (hC : 0 ≤ C₀) :
    ∀ᶠ n : ℕ in atTop, ∀ {w θ : ℝ}, (n:ℝ)^(-(1/25000:ℝ)) ≤ w →
      0 ≤ θ → θ ≤ 2*(n:ℝ)^(-(13/15:ℝ)) →
      4*C₀*w⁻¹*θ^(3/4:ℝ) ≤ (n:ℝ)^(-(1/2:ℝ)) := by
  have hPower := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3749/25000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hPower.eventually_ge_atTop (8*C₀),eventually_gt_atTop (0:ℕ)] with n hn hn₀
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn₀
  intro w θ hw hθ hθBound
  have hInv : w⁻¹ ≤ (n:ℝ)^(1/25000:ℝ) := by
    have h := inv_anti₀ (Real.rpow_pos_of_pos hN (-(1/25000:ℝ))) hw
    rw [Real.rpow_neg hN.le,inv_inv] at h
    exact h
  have hPow : θ^(3/4:ℝ) ≤ 2*(n:ℝ)^(-(13/20:ℝ)) := by
    calc
      _ ≤ (2*(n:ℝ)^(-(13/15:ℝ)))^(3/4:ℝ) :=
        Real.rpow_le_rpow hθ hθBound (by norm_num)
      _ = (2:ℝ)^(3/4:ℝ)*(n:ℝ)^(-(13/20:ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hN.le _),
          ← Real.rpow_mul hN.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤2) (by norm_num : (3/4:ℝ)≤1))
        (Real.rpow_nonneg hN.le _)
  have hProduct := mul_le_mul hInv hPow (Real.rpow_nonneg hθ _)
    (Real.rpow_nonneg hN.le (1/25000:ℝ))
  have hWeighted := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ 4*C₀ by positivity)
  have hExp : (n:ℝ)^(1/25000:ℝ)*(n:ℝ)^(-(13/20:ℝ)) = (n:ℝ)^(-(16249/25000:ℝ)) := by
    rw [← Real.rpow_add hN]
    norm_num
  calc
    _ ≤ 8*C₀*(n:ℝ)^(-(16249/25000:ℝ)) := by
      calc
        _ ≤ (4*C₀)*((n:ℝ)^(1/25000:ℝ)*(2*(n:ℝ)^(-(13/20:ℝ)))) := by
          simpa only [mul_assoc] using hWeighted
        _ = _ := by rw [show (4*C₀)*((n:ℝ)^(1/25000:ℝ)*(2*(n:ℝ)^(-(13/20:ℝ)))) =
          (8*C₀)*((n:ℝ)^(1/25000:ℝ)*(n:ℝ)^(-(13/20:ℝ))) by ring,hExp]
    _ ≤ (n:ℝ)^(3749/25000:ℝ)*(n:ℝ)^(-(16249/25000:ℝ)) :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hN.le _)
    _ = _ := by rw [← Real.rpow_add hN]; norm_num

end

end AggarwalHuang
