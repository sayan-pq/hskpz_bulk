import AggarwalHuang.BridgeQuantileMeanBand
import AggarwalHuang.BridgeQuantileLogPadding

/-!
# The logarithmic bridge rank band

The deterministic count-mean comparison in Corollary 11.3 implies the
simultaneous classical-location brackets with the stated logarithmic
padding. Only that genuine count-mean comparison remains as a premise.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

/-- A fixed polynomial aspect exponent and positive padding coefficient
give one cutoff, uniform over the bridge endpoints, time and deterministic
profile. The count-mean error is the literal cubic-log-squared error used
for Corollary 11.3, and all out-of-range brackets are vacuous. -/
theorem exists_bridgeQuantileLogBand_cutoff {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ n : ℕ,k ≤ n → (n:ℝ) ≤ (k:ℝ)^D →
      ∀ {t u : ℝ},0 < t → 0 < u →
      ∀ {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y),
      ∀ Γ : ℕ → ℝ,
      (∀ j < n,|(heatPairCountCompression t u x y (Γ j)).trace-((j:ℝ)+1/2)| ≤
        3*Real.log (n:ℝ)^6) →
      let d (i : Fin n) := ⌈C*Real.log (n:ℝ)*Real.sqrt (max ((i.val:ℝ)+1) (k:ℝ))⌉₊
      (dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩).real
        {z | ¬ ∀ i : Fin n,
          (d i ≤ i.val → z i.rev ≤ Γ (i.val-d i)) ∧
          (i.val+d i < n → Γ (i.val+d i) ≤ z i.rev)} ≤
        Real.exp (-(C^2/96)*Real.log (n:ℝ)^2) := by
  obtain ⟨K,hK,hPadding⟩ := exists_bridgeQuantileLogPadding_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk n hkn hn t u ht hu x y hx hy Γ hMean d
  obtain ⟨hn₂,hRound,hFailure⟩ := hPadding k hk n hkn hn
  have hk₁ : 1 ≤ k := by omega
  have hnOne : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hℓ : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hnOne
  have hError : 0 ≤ 3*Real.log (n:ℝ)^6 := by positivity
  have hBand := bridge_rank_band_failure_of_quantile_mean_control hn₂ ht hu hx hy Γ hError
    hMean k hk₁ d hC.le hℓ (fun i => (hRound i).1)
    (fun i => (hRound i).2.1) (fun i => (hRound i).2.2)
  exact hBand.trans hFailure

end
end AggarwalHuang
