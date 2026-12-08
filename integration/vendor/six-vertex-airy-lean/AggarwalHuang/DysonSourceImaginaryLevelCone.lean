import AggarwalHuang.DysonSourceGaussianFactor
import AggarwalHuang.RealZeroImaginaryLevelCone

/-!
# Actual half-phase curves approach source nodes non-tangentially

The finite-source Gaussian-polynomial factorization has a real nonzero
remaining coefficient at every source, including repeated nodes. Its
pure-imaginary level therefore lies in a positive-height cone there.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dysonSource_imaginary_level_cone {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) :
    ∃ δ K : ℝ,0 < δ ∧ 0 < K ∧ ∀ w : ℂ,0 < w.im →
      0 < ‖w-(x i:ℂ)‖ → ‖w-(x i:ℂ)‖ < δ →
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w).re=0 →
      ‖w-(x i:ℂ)‖ ≤ K*w.im := by
  classical
  exact exists_real_zero_imaginary_level_cone
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E)
    (dysonSourceGaussianFactor x t E i) (x i) (Finset.univ.filter (fun j => x j=x i)).card
    (Eventually.of_forall (gaussianInverseHeatIntegrand_eq_source_factor x t E i))
    (continuous_dysonSourceGaussianFactor x t E i).continuousAt
    (dysonSourceGaussianFactor_at_source_ne_zero x t E i)
    (dysonSourceGaussianFactor_at_source_im x t E i)

theorem eventually_dysonSource_halfPhase_cone {A : Type*} {l : Filter A}
    {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) (k : ℕ)
    (W : A → ℂ) (hUpper : ∀ᶠ q in l,0 < (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=Real.pi*((k:ℝ)+1/2))
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ᶠ q in l,‖W q-(x i:ℂ)‖ ≤ K*(W q).im := by
  obtain ⟨δ,K,hδ,hK,hCone⟩ := exists_dysonSource_imaginary_level_cone x t E i
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  have hNear : ∀ᶠ q in l,‖W q-(x i:ℂ)‖ < δ := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hEnd δ hδ
  filter_upwards [hUpper,hPhase,hNear] with q hq hP hN
  have hNZ : W q-(x i:ℂ) ≠ 0 := by
    intro he
    have hEq := sub_eq_zero.mp he
    exact hq.ne' (by rw [hEq]; simp)
  exact (hCone (W q) hq (norm_pos_iff.mpr hNZ) hN
    (re_gaussianInverseHeatIntegrand_eq_zero_of_halfPhase x t E k hq hP)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)

end
end AggarwalHuang
