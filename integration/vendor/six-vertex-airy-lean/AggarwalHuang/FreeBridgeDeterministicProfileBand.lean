import AggarwalHuang.ConditionalProfileCountMean
import AggarwalHuang.ProfileMidrankCountMean
import AggarwalHuang.FreeBridgeQuantileLogBand

/-!
# Corollary 11.3 from the random profiles on the free bridge path space

Conditioning the profiles on their measurable good event gives one
deterministic density. Its tail approximates the actual expected bridge
count, so count concentration gives its simultaneous quantile brackets.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The reversed snapshot count on the free bridge path law has the true
native bridge compression trace as its expectation. -/
theorem integral_freeBridge_gueCountAbove_eq_trace
    {m : ℕ} {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (τ : UnitTime) (hτ : 0 < (τ:ℝ)) (hτ' : (τ:ℝ) < 1) (q : ℝ) :
    (∫ p,(gueCountAbove q (bridgeIncreasingSnapshot τ p):ℝ)
      ∂freeOrderedBridgeMeasure x y)=
      (heatPairCountCompression (τ:ℝ) (1-(τ:ℝ))
        (x ∘ Fin.rev) (y ∘ Fin.rev) q).trace := by
  let P := freeOrderedBridgeMeasure x y
  have hx' : StrictMono (x ∘ Fin.rev) := fun _ _ h => hx (Fin.rev_lt_rev.mpr h)
  have hy' : StrictMono (y ∘ Fin.rev) := fun _ _ h => hy (Fin.rev_lt_rev.mpr h)
  have hMap : P.map (bridgeIncreasingSnapshot τ)=
      dysonBridgeMarginalMeasure (τ:ℝ) (1-(τ:ℝ))
        (blockReversedEndpoint x hx) (blockReversedEndpoint y hy) := by
    dsimp only [P]
    rw [freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx hy]
    exact freeBrownianBlockLaw_map_increasingSnapshot hx hy hτ hτ'
  have hCount : Measurable (fun z : Fin (m+1) → ℝ => (gueCountAbove q z:ℝ)) :=
    (show Measurable (fun j : ℕ => (j:ℝ)) from Measurable.of_discrete).comp
      (measurable_gueCountAbove q)
  have h := integral_gueCountAbove_bridge_eq_trace hτ (sub_pos.mpr hτ') hx' hy' q
  change (∫ z,(gueCountAbove q z:ℝ)
    ∂dysonBridgeMarginalMeasure (τ:ℝ) (1-(τ:ℝ))
      (blockReversedEndpoint x hx) (blockReversedEndpoint y hy))=_ at h
  rw [← hMap,integral_map (continuous_bridgeIncreasingSnapshot τ).measurable.aemeasurable
    hCount.aestronglyMeasurable] at h
  exact h

/-- The deterministic profile and its quantile band for the actual free
bridge path measure. The random-profile assumptions are precisely the
good-event approximation needed from Proposition 11.2. -/
theorem exists_freeBridgeDeterministicProfileBand_cutoff
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {G : Set (Block m)},MeasurableSet G → 0 < P G →
      ∀ (ρ : Block m → ℝ → ℝ),Measurable (uncurry ρ) →
      ∀ {a b R : ℝ},0 ≤ R →
      (∀ p ∈ G,Integrable (ρ p) volume) →
      (∀ p ∈ G,(∫ q,ρ p q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ p ∈ G,∀ q,0 ≤ ρ p q ∧ ρ p q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ p ∈ G,∀ q ∉ Icc a b,ρ p q=0) →
      (∀ q,∀ p ∈ G,|(gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ p):ℝ)-
        (k:ℝ)*(∫ w in Ici q,ρ p w)| ≤ 2*Real.log ((m+1:ℕ):ℝ)^6) →
      ((m+1:ℕ):ℝ)*P.real Gᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc a b,r q=0) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        P (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K,hK,hBand⟩ := exists_freeBridgeQuantileLogBand_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm x y hx hy τ hτ hτ' scale hScale P G hG hPos ρ hMeas
    a b R hR hInt hMass hρ hSupp hNear hBad
  haveI : IsProbabilityMeasure P := freeOrderedBridgeMeasure_isProbability hx hy
  have hkPos : 0 < k := by omega
  have hnPos : 0 < m+1 := Nat.succ_pos m
  have hHMeas (q : ℝ) : Measurable (fun p : Block m =>
      (gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ p):ℝ)) :=
    ((show Measurable (fun j : ℕ => (j:ℝ)) from Measurable.of_discrete).comp
      (measurable_gueCountAbove (q/scale))).comp
        (continuous_bridgeIncreasingSnapshot τ).measurable
  have hHBound (q : ℝ) (p : Block m) :
      (gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ p):ℝ) ∈ Icc (0:ℝ) ((m+1:ℕ):ℝ) :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast
      (show gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ p) ≤ m+1 by
        simpa using gueCountAbove_le_card (q/scale) (bridgeIncreasingSnapshot τ p))⟩
  obtain ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hTail,hMean⟩ :=
    exists_conditional_profile_with_countMean P hG hPos ρ hMeas (Nat.cast_nonneg (m+1))
      (by exact_mod_cast hkPos) (show 0 ≤ 2*Real.log ((m+1:ℕ):ℝ)^6 by positivity)
      hInt hMass (fun q => R*(max 1 (-q))^(3/4:ℝ)) (fun q => by positivity)
      hρ hSupp (fun q p => (gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ p):ℝ))
      hHMeas hHBound hNear
  letI : IsFiniteMeasure ν := hνFinite
  have hMean' (q : ℝ) :
      |(heatPairCountCompression (τ:ℝ) (1-(τ:ℝ)) (x ∘ Fin.rev) (y ∘ Fin.rev) (q/scale)).trace-
        (k:ℝ)*ν.real (Ici q)| ≤ 3*Real.log ((m+1:ℕ):ℝ)^6 := by
    have h := hMean q
    rw [integral_freeBridge_gueCountAbove_eq_trace hx hy τ hτ hτ' (q/scale)] at h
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
    (fun q => (heatPairCountCompression (τ:ℝ) (1-(τ:ℝ))
      (x ∘ Fin.rev) (y ∘ Fin.rev) (q/scale)).trace) hMean'
  have hnReal : (((m+1:ℕ):ℝ)) ≠ 0 := by exact_mod_cast hnPos.ne'
  have hkReal : (k:ℝ) ≠ 0 := by exact_mod_cast hkPos.ne'
  have hLevel (j : ℕ) : ν.real univ*(2*((j:ℝ)+1)-1)/(2*((m+1:ℕ):ℝ))=
      ((j:ℝ)+1/2)/(k:ℝ) := by
    rw [hνMass]
    field_simp
    ring
  refine ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,?_⟩
  apply hBand k hk m hkm hm hx hy τ hτ hτ' scale hScale ν
  intro j hj
  dsimp only
  rw [hLevel j]
  exact hAt j hj

end
end AggarwalHuang
