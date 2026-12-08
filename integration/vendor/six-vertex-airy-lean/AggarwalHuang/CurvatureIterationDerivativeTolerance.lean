import AggarwalHuang.CurvatureDerivativeAccumulation
import AggarwalHuang.CurvatureFinalTolerance

/-!
# The local curvature tolerance after summing all derivative perturbations
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem exists_curvatureIteration_secondDeriv_tolerance {c₀ C₀ C : ℝ}
    (hc : 0 < c₀) (hC₀ : 0 < C₀) (hC : 0 ≤ C) :
    ∃ c > 0, c < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Ioo (0:ℝ) c,
      let δ₀ := curvatureInitialTolerance δ n
      let K := curvatureIterationLast δ₀ n
      ∀ f : ℕ → ℝ → ℝ,
        (∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ 0/3 →
          |deriv (deriv (f 0)) s+Real.sqrt 2| ≤ δ) →
        (∀ k < K, ∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ (k+1)/3 →
          |deriv (deriv (f (k+1))) s-deriv (deriv (f k)) s| ≤
            4*C*(curvatureIterationHeight k)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n k)^(3/4:ℝ)) →
        ∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ K/3 →
          |deriv (deriv (f K)) s+Real.sqrt 2| ≤
            δ^(1/6:ℝ)+(Real.log (n:ℝ))^(-(1/3:ℝ)) := by
  obtain ⟨c₁,hc₁,hc₁One,hBounds⟩ := curvature_iteration_lemma175 hc hC₀
  obtain ⟨c₂,hc₂,hc₂One,hTolerance⟩ := exists_curvatureFinal_tolerance_budget hC
  let c := min (1/64:ℝ) (min c₁ c₂)
  have hcPos : 0 < c := lt_min (by norm_num) (lt_min hc₁ hc₂)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨c,hcPos,(min_le_left _ _).trans_lt (by norm_num : (1/64:ℝ)<1),?_⟩
  filter_upwards [hBounds,hTolerance,eventually_curvatureInitialTolerance_bounds,
    hLog.eventually_ge_atTop 1] with n hBounds hTolerance hInit hLog₁
  intro δ hδ δ₀ K f hBase hStep s hs
  have hδ₁ : δ ∈ Ioo (0:ℝ) c₁ :=
    ⟨hδ.1,hδ.2.trans_le ((min_le_right (1/64:ℝ) (min c₁ c₂)).trans (min_le_left c₁ c₂))⟩
  have hδ₂ : δ ∈ Ioo (0:ℝ) c₂ :=
    ⟨hδ.1,hδ.2.trans_le ((min_le_right (1/64:ℝ) (min c₁ c₂)).trans (min_le_right c₁ c₂))⟩
  have hδQuarter := hInit δ ⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩
  have hδ₀ : 0 < δ₀ :=
    (inv_pos.mpr (zero_lt_one.trans_le hLog₁)).trans_le hδQuarter.1
  have hδ₀One : δ₀ ≤ 1 := hδQuarter.2.trans (by norm_num)
  have hPaper := hBounds δ hδ₁
  have hIndex : ((K-1:ℕ):ℝ) ≤ (Real.log (n:ℝ))^(3/4:ℝ) := by
    calc
      _ ≤ (K:ℝ) := by exact_mod_cast Nat.sub_le K 1
      _ ≤ Real.sqrt (Real.log (n:ℝ)) := hPaper.scale_bounds.index_upper
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hLog₁ (by norm_num)
  have hTotal := (hPaper.total_bounds (K-1) hIndex).2
  have hFinal := curvatureIteration_secondDeriv_total_bound hδ₀ hδ₀One hC n K
    hPaper.scale_bounds.last_pos f hBase hStep s hs
  have hWeighted := mul_le_mul_of_nonneg_left hTotal (by positivity : 0 ≤ 4*C)
  have hTolerance := hTolerance δ hδ₂
  have hNoise : 0 ≤ (n:ℝ)^(-(1/2:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hRoot : 0 ≤ C*Real.sqrt δ₀ := mul_nonneg hC (Real.sqrt_nonneg δ₀)
  nlinarith only [hFinal,hWeighted,hTolerance,hNoise,hRoot]

end

end AggarwalHuang
