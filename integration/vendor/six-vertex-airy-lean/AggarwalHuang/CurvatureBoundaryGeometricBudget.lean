import AggarwalHuang.CurvatureBoundaryLogBudget

/-!
# Geometric summability of the curvature boundary error
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem exists_curvatureBoundary_geometric_bound {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ δ₀ ∈ Ioo (0:ℝ) c, ∀ j : ℕ,
      (curvatureIterationBoundaryError c₀ C₀ δ₀ j)^(3/4:ℝ) ≤ δ₀*((16:ℝ)^(j+1))⁻¹ := by
  obtain ⟨A₀,hA₀,hBudget⟩ := exists_curvatureBoundary_log_budget hc C₀
  let c := Real.exp (-80*A₀)
  have hcPos : 0 < c := Real.exp_pos _
  have hcOne : c < 1 := by
    rw [show (1:ℝ)=Real.exp 0 by simp,Real.exp_lt_exp]
    linarith only [hA₀]
  refine ⟨c,hcPos,hcOne,fun δ₀ hδ j => ?_⟩
  let A := -Real.log δ₀/80
  have hA : A₀ ≤ A := by
    have h := Real.log_le_log hδ.1 hδ.2.le
    change Real.log δ₀ ≤ Real.log (Real.exp (-80*A₀)) at h
    rw [Real.log_exp] at h
    dsimp only [A]
    linarith only [h]
  have hLogδ : Real.log δ₀ = -80*A := by dsimp only [A]; ring
  have hAspect : (curvatureIterationAspect δ₀ j)^(1/80:ℝ) =
      Real.exp (A*Real.sqrt ((j:ℝ)+1)) := by
    rw [curvatureIterationAspect,Real.rpow_def_of_pos hδ.1,← Real.exp_mul]
    congr 1
    dsimp only [A]
    ring
  have hB := hBudget A hA ((j:ℝ)+1) (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  have h5C : 0 < 5*C₀ := by positivity
  have hError : 0 < curvatureIterationBoundaryError c₀ C₀ δ₀ j := by
    unfold curvatureIterationBoundaryError
    positivity
  have hLogError : Real.log (curvatureIterationBoundaryError c₀ C₀ δ₀ j)*(3/4:ℝ) ≤
      Real.log δ₀-((j:ℝ)+1)*Real.log 16 := by
    rw [curvatureIterationBoundaryError,Real.log_mul h5C.ne' (Real.exp_ne_zero _),
      Real.log_exp,hAspect,hLogδ]
    nlinarith only [hB]
  rw [Real.rpow_def_of_pos hError]
  calc
    _ ≤ Real.exp (Real.log δ₀-((j:ℝ)+1)*Real.log 16) := Real.exp_le_exp.mpr hLogError
    _ = δ₀*((16:ℝ)^(j+1))⁻¹ := by
      rw [Real.exp_sub,Real.exp_log hδ.1]
      have hPow : Real.exp (((j:ℝ)+1)*Real.log 16) = (16:ℝ)^(j+1) := by
        rw [show ((j:ℝ)+1) = ((j+1:ℕ):ℝ) by simp,Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0:ℝ)<16)]
      rw [hPow,div_eq_mul_inv]

end

end AggarwalHuang
