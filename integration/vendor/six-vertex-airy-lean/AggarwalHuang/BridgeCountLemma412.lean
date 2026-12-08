import AggarwalHuang.BridgeCountPoissonMGF
import AggarwalHuang.CountMedianConcentration

/-!
# Lemma 4.12 for the actual arbitrary-endpoint free bridge marginal
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

/-- The count concentration bound in (4.2), with its literal constants,
for the actual arbitrary-endpoint unbounded-wall bridge marginal. -/
theorem exists_dysonBridge_count_median_concentration_bounded
    {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s : ℝ) :
    let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
    ∃ Y : ℝ,Y ∈ Icc 0 (n:ℝ) ∧ ∀ B : ℝ,1 ≤ B → ∀ r : ℝ,1 ≤ r →
      μ.real {z | r*Real.sqrt B ≤ |(gueCountAbove s z:ℝ)-Y|} ≤
        4*Real.exp (-r^2/4)+2*μ.real {z | B < (gueCountAbove s z:ℝ)} := by
  intro μ
  haveI : IsProbabilityMeasure μ := dysonBridgeMarginalMeasure_isProbabilityMeasure ht hu _ _
  exact exists_count_median_concentration_of_poisson_mgf_bounded μ (gueCountAbove s)
    (measurable_gueCountAbove s) n (fun z => by simpa using gueCountAbove_le_card s z)
    ((heatPairCountCompression t u x y s).trace)
    (fun θ => integrable_exp_gueCountAbove_bridge ht hu _ _ s θ)
    (fun θ => mgf_gueCountAbove_bridge_poisson_bound ht hu hx hy s θ)

/-- The same count bound with only nonnegativity retained for the center. -/
theorem exists_dysonBridge_count_median_concentration
    {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s : ℝ) :
    let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
    ∃ Y : ℝ,0 ≤ Y ∧ ∀ B : ℝ,1 ≤ B → ∀ r : ℝ,1 ≤ r →
      μ.real {z | r*Real.sqrt B ≤ |(gueCountAbove s z:ℝ)-Y|} ≤
        4*Real.exp (-r^2/4)+2*μ.real {z | B < (gueCountAbove s z:ℝ)} := by
  obtain ⟨Y,hY,hTail⟩ := exists_dysonBridge_count_median_concentration_bounded ht hu hx hy s
  exact ⟨Y,hY.1,hTail⟩

end
end AggarwalHuang
