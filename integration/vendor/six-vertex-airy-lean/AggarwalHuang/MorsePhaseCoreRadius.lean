import AggarwalHuang.DysonMorseRayRegularityBounds

namespace AggarwalHuang

theorem ten_radius_le_of_phase_core_budget {κ r ε ρ : ℝ} (hκ : 0 < κ)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hScale : κ*r^2=ε) (hBudget : 100*ε ≤ κ*ρ^2) :
    10*r ≤ ρ := by
  have hSq : (10*r)^2 ≤ ρ^2 := by
    apply (mul_le_mul_iff_left₀ hκ).mp
    nlinarith only [hScale,hBudget]
  exact (sq_le_sq₀ (by positivity : 0 ≤ 10*r) hρ).mp hSq

end AggarwalHuang
