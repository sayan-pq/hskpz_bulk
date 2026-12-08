import SixVertexJams.ArcticFreeBridgeUniform
import SixVertexJams.ArcticBrownianGibbsLimit

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble RowBridge MeasureTheory
open scoped Topology

noncomputable section

theorem arcticFreeMiddleBound_modulus_of_standardLimit (P : Parameters)
    {m : ℕ} (hLimit : StandardFreeBridgeLimit P m) (j : Fin (m + 1))
    {A T ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) :
    ArcticFreeMiddleBound P m A (arcticFreeModulusBad j T ρ) := by
  apply arcticFreeMiddleBound_of_standardFreeBridgeLimit P hA _ (fun δ l r =>
    (isOpen_arcticFreeModulusBad j T ρ δ l r).measurableSet) hLimit
  intro μs μ hμ hOrder l r δ hl hr hδ
  exact tendsto_arcticFreeModulus_measure_zero hμ hA hρ hl hr hδ j

theorem arcticFreeMiddleBound_gap_of_standardLimit (P : Parameters)
    {m : ℕ} (hLimit : StandardFreeBridgeLimit P m) {j k : Fin (m + 1)} (hjk : j < k)
    {A T : ℝ} (hT : 0 ≤ T) (hA : T < A) :
    ArcticFreeMiddleBound P m A (arcticFreeGapBad j k T) := by
  apply arcticFreeMiddleBound_of_standardFreeBridgeLimit P (hT.trans_lt hA) _ (fun δ l r =>
    (isOpen_arcticFreeGapBad j k T δ l r).measurableSet) hLimit
  intro μs μ hμ hOrder l r δ hl hr hδ
  exact tendsto_arcticFreeGap_measure_zero hμ hT hA hl hr hδ j k
    (hOrder.mono fun L hL t ht₀ ht₁ => hL t ht₀ ht₁ hjk)

/-- Tightness in Proposition 6.5 reduces to the limit for free lattice
bridges, with the wall, collar, and compact-height estimates discharged. -/
theorem isTight_arcticEnsembleLaw_of_standardFreeBridgeLimit (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {v : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v))
    (hFree : ∀ m : ℕ, StandardFreeBridgeLimit P m) :
    IsTightMeasureSet (range fun i => (arcticEnsembleLaw P (N i) (u i) : Measure Ensemble)) := by
  have hRange : v / 2 ≤ 2 * v := by linarith only [hv]
  have huS : ∀ᶠ i in atTop, u i ∈ Icc (v / 2) (2 * v) := hU (Icc_mem_nhds (by linarith) (by linarith))
  apply isTight_arcticEnsembleLaw_of_height_modulus P hN huS
    (arcticRankHeightTight P (half_pos hv) hRange)
  intro j T ε ρ hε hρ
  exact exists_arcticModulus_bound_of_free P hN hu hv hU j T hε
    (arcticFreeMiddleBound_modulus_of_standardLimit P (hFree j) (Fin.last j) (by positivity) hρ)

/-- Every weak limit is strictly ordered and Brownian Gibbs when the
standard free lattice bridge weak limit has its strict interior ordering. -/
theorem arcticEnsembleLimit_ordered_Gibbs_of_standardFreeBridgeLimit (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {v : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v))
    (hFree : ∀ m : ℕ, StandardFreeBridgeLimit P m)
    {μ : ProbabilityMeasure Ensemble} (hμ : Tendsto (fun i => arcticEnsembleLaw P (N i) (u i)) atTop (𝓝 μ)) :
    (∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L) ∧ HasBrownianGibbs 2 (μ : Measure Ensemble) := by
  have hOrd := arcticEnsembleLimit_strictlyOrdered_of_gap_bounds P hμ
    (fun j T ε hε => exists_arcticGap_bound_of_free P hN hu hv hU j T hε
      (arcticFreeMiddleBound_gap_of_standardLimit P (hFree (j + 1)) (Fin.castSucc_lt_succ (i := Fin.last j))
        (Nat.cast_nonneg T) (by linarith)))
  exact ⟨hOrd, arcticEnsembleLimit_hasBrownianGibbs_of_strictOrder P hN hu hv hU hμ hOrd⟩

end

end SixVertexJams.WindowLowerTail
