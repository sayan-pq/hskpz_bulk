import AggarwalHuang.ConditionalProfileCountMean
import AggarwalHuang.ProfileMidrankCountMean
import AggarwalHuang.BridgeQuantileLogBand

/-!
# Deterministic profile bands from the actual random bridge profiles

This follows the averaging argument of Corollary 11.3. Its remaining
input is the measurable random profile construction in Proposition 11.2,
expressed as its uniform good-event count approximation.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open SixVertexJams.Dyson

noncomputable section

/-- The deterministic-profile part of Corollary 11.3 follows from the
actual measurable random profiles on their good event. The count
concentration and its union over all ranks have no additional hypothesis. -/
theorem exists_bridgeDeterministicProfileBand_cutoff
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ n : ℕ,k ≤ n → (n:ℝ) ≤ (k:ℝ)^D →
      ∀ {t u : ℝ},0 < t → 0 < u →
      ∀ {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y),
      let P := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
      ∀ {G : Set (Fin n → ℝ)},MeasurableSet G → 0 < P G →
      ∀ (ρ : (Fin n → ℝ) → ℝ → ℝ),Measurable (uncurry ρ) →
      ∀ {a b R scale : ℝ},0 ≤ R →
      (∀ z ∈ G,Integrable (ρ z) volume) →
      (∀ z ∈ G,(∫ w,ρ z w)=(n:ℝ)/(k:ℝ)) →
      (∀ z ∈ G,∀ w,0 ≤ ρ z w ∧ ρ z w ≤ R*(max 1 (-w))^(3/4:ℝ)) →
      (∀ z ∈ G,∀ w ∉ Icc a b,ρ z w=0) →
      (∀ q,∀ z ∈ G,|(gueCountAbove (q/scale) z:ℝ)-(k:ℝ)*(∫ w in Ici q,ρ z w)| ≤
        2*Real.log (n:ℝ)^6) →
      (n:ℝ)*P.real Gᶜ ≤ Real.log (n:ℝ)^6 →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=(n:ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc a b,r q=0) ∧
        let Γ (j : ℕ) := upperTailQuantile (fun q => ν.real (Ici q)) (((j:ℝ)+1/2)/(k:ℝ))
        let d (i : Fin n) := ⌈C*Real.log (n:ℝ)*Real.sqrt (max ((i.val:ℝ)+1) (k:ℝ))⌉₊
        P.real {z | ¬ ∀ i : Fin n,
          (d i ≤ i.val → z i.rev ≤ Γ (i.val-d i)/scale) ∧
          (i.val+d i < n → Γ (i.val+d i)/scale ≤ z i.rev)} ≤
          Real.exp (-(C^2/96)*Real.log (n:ℝ)^2) := by
  obtain ⟨K,hK,hBand⟩ := exists_bridgeQuantileLogBand_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk n hkn hn t u ht hu x y hx hy P G hG hPos ρ hMeas a b R scale hR
    hInt hMass hρ hSupp hNear hBad
  haveI : IsProbabilityMeasure P := dysonBridgeMarginalMeasure_isProbabilityMeasure ht hu _ _
  have hkPos : 0 < k := by omega
  have hnPos : 0 < n := hkPos.trans_le hkn
  have hHMeas (q : ℝ) : Measurable (fun z : Fin n → ℝ => (gueCountAbove (q/scale) z:ℝ)) :=
    (show Measurable (fun j : ℕ => (j:ℝ)) from Measurable.of_discrete).comp
      (measurable_gueCountAbove (q/scale))
  have hHBound (q : ℝ) (z : Fin n → ℝ) : (gueCountAbove (q/scale) z:ℝ) ∈ Icc (0:ℝ) (n:ℝ) :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast (show gueCountAbove (q/scale) z ≤ n by
      simpa using gueCountAbove_le_card (q/scale) z)⟩
  obtain ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hTail,hMean⟩ :=
    exists_conditional_profile_with_countMean P hG hPos ρ hMeas (Nat.cast_nonneg n)
      (by exact_mod_cast hkPos) (show 0 ≤ 2*Real.log (n:ℝ)^6 by positivity)
      hInt hMass (fun q => R*(max 1 (-q))^(3/4:ℝ)) (fun q => by positivity)
      hρ hSupp (fun q z => (gueCountAbove (q/scale) z:ℝ)) hHMeas hHBound hNear
  letI : IsFiniteMeasure ν := hνFinite
  have hMean' (q : ℝ) : |(heatPairCountCompression t u x y (q/scale)).trace-
      (k:ℝ)*ν.real (Ici q)| ≤ 3*Real.log (n:ℝ)^6 := by
    have h := hMean q
    rw [integral_gueCountAbove_bridge_eq_trace ht hu hx hy (q/scale)] at h
    exact h.trans (by linarith only [hBad])
  let B := R*(max 1 (-a))^(3/4:ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBound (q : ℝ) : r q ≤ B := by
    by_cases hq : q ∈ Icc a b
    · exact (hrBound q).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (le_max_left ..))
          (max_le_max le_rfl (neg_le_neg hq.1)) (by norm_num)) hR)
    · rw [hrSupp q hq]
      exact hB
  have hSupport : ν (Icc a b)ᶜ=0 := density_support_zero hν hrSupp
  have hContinuous : Continuous (fun q => ν.real (Ici q)) :=
    boundedDensity_tail_continuous hν hB hBound
  have hAt := midrank_countMean_control hnPos hkPos hνMass hSupport hContinuous
    (fun q => (heatPairCountCompression t u x y (q/scale)).trace) hMean'
  refine ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,?_⟩
  exact hBand k hk n hkn hn ht hu hx hy
    (fun j => upperTailQuantile (fun q => ν.real (Ici q)) (((j:ℝ)+1/2)/(k:ℝ))/scale) hAt

end
end AggarwalHuang
