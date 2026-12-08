import AggarwalHuang.FreeBridgeDeterministicProfileBand

/-!
# Deterministic profiles from the coupled random profiles

The Proposition 11.2 density may use the auxiliary randomness in the
coupling of Lemma 11.5. Conditional averaging therefore takes place on
that probability space. Its observed path marginal is the actual free
bridge measure, which is the law in the resulting quantile estimate.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The deterministic profile argument of Corollary 11.3 on an arbitrary
coupling space with the actual free bridge law as its observed marginal. -/
theorem exists_freeBridgeCoupledProfileBand_with_tail_cutoff
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Obs : Ω → Block m),Measurable Obs → Q.map Obs=freeOrderedBridgeMeasure x y →
      ∀ {G : Set Ω},MeasurableSet G → 0 < Q G →
      ∀ (ρ : Ω → ℝ → ℝ),Measurable (uncurry ρ) →
      ∀ {a b R : ℝ},0 ≤ R →
      (∀ ω ∈ G,Integrable (ρ ω) volume) →
      (∀ ω ∈ G,(∫ q,ρ ω q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ ω ∈ G,∀ q,0 ≤ ρ ω q ∧ ρ ω q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ ω ∈ G,∀ q ∉ Icc a b,ρ ω q=0) →
      (∀ q,∀ ω ∈ G,|(gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs ω)):ℝ)-
        (k:ℝ)*(∫ w in Ici q,ρ ω w)| ≤ 2*Real.log ((m+1:ℕ):ℝ)^6) →
      ((m+1:ℕ):ℝ)*Q.real Gᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc a b,r q=0) ∧
        (∀ q,ν.real (Ici q)=∫ ω,(∫ z in Ici q,ρ ω z) ∂normalizedRestriction Q G) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        freeOrderedBridgeMeasure x y
          (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K,hK,hBand⟩ := exists_freeBridgeQuantileLogBand_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm x y hx hy τ hτ hτ' scale hScale Ω _ Q _ Obs hObs hLaw
    G hG hPos ρ hMeas a b R hR hInt hMass hρ hSupp hNear hBad
  have hkPos : 0 < k := by omega
  have hnPos : 0 < m+1 := Nat.succ_pos m
  have hPathCountMeas (q : ℝ) : Measurable (fun p : Block m =>
      (gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ p):ℝ)) :=
    ((show Measurable (fun j : ℕ => (j:ℝ)) from Measurable.of_discrete).comp
      (measurable_gueCountAbove (q/scale))).comp
        (continuous_bridgeIncreasingSnapshot τ).measurable
  have hHMeas (q : ℝ) : Measurable (fun ω : Ω =>
      (gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs ω)):ℝ)) :=
    (hPathCountMeas q).comp hObs
  have hHBound (q : ℝ) (ω : Ω) :
      (gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs ω)):ℝ) ∈ Icc (0:ℝ) ((m+1:ℕ):ℝ) :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast
      (show gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs ω)) ≤ m+1 by
        simpa using gueCountAbove_le_card (q/scale) (bridgeIncreasingSnapshot τ (Obs ω)))⟩
  have hExpectation (q : ℝ) :
      (∫ ω,(gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs ω)):ℝ) ∂Q)=
        (heatPairCountCompression (τ:ℝ) (1-(τ:ℝ))
          (x ∘ Fin.rev) (y ∘ Fin.rev) (q/scale)).trace := by
    have h := integral_map (μ := Q) hObs.aemeasurable (hPathCountMeas q).aestronglyMeasurable
    rw [hLaw,integral_freeBridge_gueCountAbove_eq_trace hx hy τ hτ hτ' (q/scale)] at h
    exact h.symm
  obtain ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hTail,hMean⟩ :=
    exists_conditional_profile_with_countMean Q hG hPos ρ hMeas (Nat.cast_nonneg (m+1))
      (by exact_mod_cast hkPos) (show 0 ≤ 2*Real.log ((m+1:ℕ):ℝ)^6 by positivity)
      hInt hMass (fun q => R*(max 1 (-q))^(3/4:ℝ)) (fun q => by positivity)
      hρ hSupp (fun q ω => (gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs ω)):ℝ))
      hHMeas hHBound hNear
  letI : IsFiniteMeasure ν := hνFinite
  have hMean' (q : ℝ) :
      |(heatPairCountCompression (τ:ℝ) (1-(τ:ℝ)) (x ∘ Fin.rev) (y ∘ Fin.rev) (q/scale)).trace-
        (k:ℝ)*ν.real (Ici q)| ≤ 3*Real.log ((m+1:ℕ):ℝ)^6 := by
    have h := hMean q
    rw [hExpectation] at h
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
  refine ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hTail,?_⟩
  apply hBand k hk m hkm hm hx hy τ hτ hτ' scale hScale ν
  intro j hj
  dsimp only
  rw [hLevel j]
  exact hAt j hj

/-- The coupled profile theorem with only its density and quantile-band
conclusions retained. -/
theorem exists_freeBridgeCoupledProfileBand_cutoff
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Obs : Ω → Block m),Measurable Obs → Q.map Obs=freeOrderedBridgeMeasure x y →
      ∀ {G : Set Ω},MeasurableSet G → 0 < Q G →
      ∀ (ρ : Ω → ℝ → ℝ),Measurable (uncurry ρ) →
      ∀ {a b R : ℝ},0 ≤ R →
      (∀ ω ∈ G,Integrable (ρ ω) volume) →
      (∀ ω ∈ G,(∫ q,ρ ω q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ ω ∈ G,∀ q,0 ≤ ρ ω q ∧ ρ ω q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ ω ∈ G,∀ q ∉ Icc a b,ρ ω q=0) →
      (∀ q,∀ ω ∈ G,|(gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs ω)):ℝ)-
        (k:ℝ)*(∫ w in Ici q,ρ ω w)| ≤ 2*Real.log ((m+1:ℕ):ℝ)^6) →
      ((m+1:ℕ):ℝ)*Q.real Gᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc a b,r q=0) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        freeOrderedBridgeMeasure x y
          (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K,hK,hProfile⟩ := exists_freeBridgeCoupledProfileBand_with_tail_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm x y hx hy τ hτ hτ' scale hScale Ω _ Q _ Obs hObs hLaw
    G hG hPos ρ hMeas a b R hR hInt hMass hρ hSupp hNear hBad
  obtain ⟨ν,r,hRI,hν,hFinite,hMass',hBound,hSupp',hTail,hBand⟩ :=
    hProfile k hk m hkm hm hx hy τ hτ hτ' scale hScale Q Obs hObs hLaw hG hPos ρ hMeas
      hR hInt hMass hρ hSupp hNear hBad
  exact ⟨ν,r,hRI,hν,hFinite,hMass',hBound,hSupp',hBand⟩

end
end AggarwalHuang
