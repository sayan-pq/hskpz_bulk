import AggarwalHuang.DysonMorsePatchRightDerivative
import AggarwalHuang.RightDerivativeVelocity
import AggarwalHuang.DysonContourArcs

/-!
# Native contour arcs after the actual global Morse patches

The right derivative is selected measurably using finite differences.
Its norm bound transfers interval integrability from the original
velocity, so the resulting curve is an actual `DysonContourArc`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable section

theorem exists_dysonContourArc_map_of_right_derivatives {a b : ℝ} (hab : a ≤ b)
    (γ : DysonContourArc a b) (φ : ℂ → ℂ) {K : ℝ} (hK : 0 ≤ K) (hφ : Continuous φ)
    (hRight : ∀ q ∈ Ioo a b,∃ e : ℂ,HasDerivWithinAt (φ ∘ γ.path) e (Ioi q) q ∧
      ‖e‖ ≤ K*‖γ.velocity q‖) :
    ∃ Γ : DysonContourArc a b,Γ.path=φ ∘ γ.path ∧ ∀ q,‖Γ.velocity q‖ ≤ K*‖γ.velocity q‖ := by
  have hCont : ContinuousOn (φ ∘ γ.path) (Icc a b) := hφ.comp_continuousOn γ.continuousOn_path
  obtain ⟨v,hMeas,hDerivative,hOut⟩ := exists_measurable_right_velocity hab hCont
    (fun q => K*‖γ.velocity q‖) hRight
  have hNorm (q : ℝ) : ‖v q‖ ≤ K*‖γ.velocity q‖ := by
    by_cases hq : q ∈ Ioo a b
    · exact (hDerivative q hq).2
    · rw [hOut q hq,norm_zero]
      exact mul_nonneg hK (norm_nonneg _)
  have hSource := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp
    γ.intervalIntegrable_velocity
  have hDom := hSource.norm.const_mul K
  have hIntegrable : IntegrableOn v (Icc a b) := hDom.mono' hMeas.aestronglyMeasurable
    (ae_of_all _ hNorm)
  refine ⟨⟨φ ∘ γ.path,v,hCont,(fun q hq => (hDerivative q hq).1),?_⟩,rfl,hNorm⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr hIntegrable

theorem exists_dysonGlobalMorse_descent_arc {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b)
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1) :
    ∃ Γ : DysonContourArc a b,
      Γ.path=dysonGlobalMorsePatch x t u v G c quadraticDescentCompression ∘ γ.path ∧
      ∀ q,‖Γ.velocity q‖ ≤ 16*‖γ.velocity q‖ := by
  apply exists_dysonContourArc_map_of_right_derivatives hab γ _ (by norm_num : (0:ℝ) ≤ 16)
    (lipschitzWith_dysonGlobalMorse_descent x ht hv hMass G hG hSrc hTarget c hc).continuous
  intro q hq
  exact exists_hasDerivWithinAt_dysonGlobalMorse_descent_right x ht hv hMass G hG hSrc hTarget c hc
    (γ.hasDerivWithinAt_path q hq)

theorem exists_dysonGlobalMorse_ascent_arc {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b)
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1) :
    ∃ Γ : DysonContourArc a b,
      Γ.path=dysonGlobalMorsePatch x t u v G c quadraticAscentCompression ∘ γ.path ∧
      ∀ q,‖Γ.velocity q‖ ≤ 16*‖γ.velocity q‖ := by
  apply exists_dysonContourArc_map_of_right_derivatives hab γ _ (by norm_num : (0:ℝ) ≤ 16)
    (lipschitzWith_dysonGlobalMorse_ascent x ht hv hMass G hG hSrc hTarget c hc).continuous
  intro q hq
  exact exists_hasDerivWithinAt_dysonGlobalMorse_ascent_right x ht hv hMass G hG hSrc hTarget c hc
    (γ.hasDerivWithinAt_path q hq)

end
end AggarwalHuang
