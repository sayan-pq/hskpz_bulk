import AggarwalHuang.FreeBridgeCoupledProfileBand
import AggarwalHuang.DensityProfileCountApproximation

/-!
# Coupled random rank profiles in Corollary 11.3

The random profile may depend on additional randomness in the coupling
of Lemma 11.5. Its observed path has the actual free bridge law. The good
event is refined by the almost sure ordering event without changing its
probability.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble

noncomputable section

/-- The actual random density rank brackets imply the deterministic
profile of Corollary 11.3. The explicit error budget records the rank
rounding and the density cost of the height tolerance. -/
theorem exists_freeBridgeCoupledProfileBand_of_rankProfiles_with_tail_cutoff
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Obs : Ω → Block m),Measurable Obs → Q.map Obs=P →
      ∀ {G : Set Ω},MeasurableSet G → 0 < Q G →
      ∀ (ρ : Ω → ℝ → ℝ),Measurable (uncurry ρ) →
      ∀ {a b R δ : ℝ},0 ≤ R → 0 ≤ δ → ∀ padding : ℕ,
      (∀ p ∈ G,Integrable (ρ p) volume) →
      (∀ p ∈ G,(∫ q,ρ p q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ p ∈ G,∀ q,0 ≤ ρ p q ∧ ρ p q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ p ∈ G,∀ q ∉ Icc a b,ρ p q=0) →
      (∀ p ∈ G,∀ i : Fin (m+1),
        let μ := volume.withDensity (fun q => ENNReal.ofReal (ρ p q))
        finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*(Obs p) i τ:ℝ):EReal) ∧
        ((scale*(Obs p) i τ:ℝ):EReal) ≤
          finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) →
      (padding:ℝ)+1/2+(k:ℝ)*(R*(max 1 (-a))^(3/4:ℝ))*δ ≤
        2*Real.log ((m+1:ℕ):ℝ)^6 →
      ((m+1:ℕ):ℝ)*Q.real Gᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc a b,r q=0) ∧
        (∀ q,ν.real (Ici q)=∫ ω,(∫ z in Ici q,ρ ω z) ∂normalizedRestriction Q G) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        P (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K,hK,hMain⟩ := exists_freeBridgeCoupledProfileBand_with_tail_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm x y hx hy τ hτ hτ' scale hScale P Ω _ Q _ Obs hObs hLaw G hG hPos ρ hMeas
    a b R δ hR hδ padding hInt hMass hρ hSupp hBand hBudget hBad
  haveI : IsProbabilityMeasure P := freeOrderedBridgeMeasure_isProbability hx hy
  have hkPos : 0 < k := by omega
  have hkReal : 0 < (k:ℝ) := by exact_mod_cast hkPos
  let G' := G ∩ Obs ⁻¹' freeBridgeOrdered (m+1)
  have hG' : MeasurableSet G' := hG.inter ((measurableSet_freeBridgeOrdered _).preimage hObs)
  have hOrderedAE : ∀ᵐ ω ∂Q,Obs ω ∈ freeBridgeOrdered (m+1) := by
    have hPath : ∀ᵐ p ∂P,p ∈ freeBridgeOrdered (m+1) := by
      dsimp only [P,freeOrderedBridgeMeasure]
      exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_freeBridgeOrdered _)) _
    have hMap : ∀ᵐ p ∂Q.map Obs,p ∈ freeBridgeOrdered (m+1) := by rw [hLaw]; exact hPath
    exact (ae_map_iff hObs.aemeasurable (measurableSet_freeBridgeOrdered _)).mp hMap
  have hSets : G'=ᵐ[Q] G := hOrderedAE.mono fun p hp =>
    ⟨fun h => h.1,fun h => ⟨h,hp⟩⟩
  have hQG' : Q G'=Q G := measure_congr hSets
  have hNorm : normalizedRestriction Q G'=normalizedRestriction Q G := by
    rw [normalizedRestriction,normalizedRestriction,hQG',Measure.restrict_congr_set hSets]
  have hPos' : 0 < Q G' := by rw [hQG']; exact hPos
  have hCompl : Q.real G'ᶜ=Q.real Gᶜ := by
    apply congrArg ENNReal.toReal
    exact measure_congr (hOrderedAE.mono fun p hp =>
      ⟨fun h hG => h ⟨hG,hp⟩,fun h hG => h hG.1⟩)
  have hBad' : ((m+1:ℕ):ℝ)*Q.real G'ᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 := by
    rw [hCompl]
    exact hBad
  have hNear (q : ℝ) (p : Ω) (hp : p ∈ G') :
      |(gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs p)):ℝ)-
        (k:ℝ)*(∫ w in Ici q,ρ p w)| ≤ 2*Real.log ((m+1:ℕ):ℝ)^6 := by
    let μ := volume.withDensity (fun w => ENNReal.ofReal (ρ p w))
    have hμU : μ univ=ENNReal.ofReal (((m+1:ℕ):ℝ)/(k:ℝ)) := by
      rw [show μ=volume.withDensity (fun w => ENNReal.ofReal (ρ p w)) from rfl,
        withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hInt p hp.1)
          (ae_of_all _ fun w => (hρ p hp.1 w).1),hMass p hp.1]
    haveI : IsFiniteMeasure μ := ⟨by rw [hμU]; exact ENNReal.ofReal_lt_top⟩
    have hμMass : μ.real univ=((m+1:ℕ):ℝ)/(k:ℝ) := by
      rw [measureReal_def,hμU,ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hkReal.le)]
    let B := R*(max 1 (-a))^(3/4:ℝ)
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hBound (w : ℝ) : ρ p w ≤ B := by
      by_cases hw : w ∈ Icc a b
      · exact (hρ p hp.1 w).2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (zero_le_one.trans (le_max_left ..))
            (max_le_max le_rfl (neg_le_neg hw.1)) (by norm_num)) hR)
      · rw [hSupp p hp.1 w hw]
        exact hB
    have hAnti : Antitone (fun i : Fin (m+1) => (Obs p) i τ) :=
      (show StrictAnti (fun i : Fin (m+1) => (Obs p) i τ) from
        fun _ _ hij => (mem_freeBridgeOrdered.mp hp.2) τ _ _ hij).antitone
    have hCount := boundedDensity_count_error_of_scaled_classical_brackets
      (Nat.succ_pos m) hkPos hμMass rfl (hSupp p hp.1) hB hBound hδ hScale
      (fun i => (Obs p) i τ) hAnti padding (hBand p hp.1) q
    have hTail : μ.real (Ici q)=∫ w in Ici q,ρ p w := by
      rw [measureReal_def,show μ=volume.withDensity (fun w => ENNReal.ofReal (ρ p w)) from rfl,
        withDensity_apply _ measurableSet_Ici,
        ← ofReal_integral_eq_lintegral_ofReal (hInt p hp.1).integrableOn
          (ae_of_all _ fun w => (hρ p hp.1 w).1),
        ENNReal.toReal_ofReal (integral_nonneg fun w => (hρ p hp.1 w).1)]
    have hReindex : gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ (Obs p))=
        gueCountAbove (q/scale) (fun i => (Obs p) i τ) :=
      gueCountAbove_reindex Fin.revPerm (q/scale) (fun i => (Obs p) i τ)
    rw [hReindex,← hTail]
    exact hCount.trans hBudget
  obtain ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hTail,hGood⟩ :=
    hMain k hk m hkm hm hx hy τ hτ hτ' scale hScale Q Obs hObs hLaw hG' hPos' ρ hMeas hR
      (fun p hp => hInt p hp.1) (fun p hp => hMass p hp.1)
      (fun p hp => hρ p hp.1) (fun p hp => hSupp p hp.1) hNear hBad'
  refine ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,?_,hGood⟩
  intro q
  rw [← hNorm]
  exact hTail q

/-- The coupled profile bound with the conditional-tail identity omitted. -/
theorem exists_freeBridgeCoupledProfileBand_of_rankProfiles_cutoff
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Obs : Ω → Block m),Measurable Obs → Q.map Obs=P →
      ∀ {G : Set Ω},MeasurableSet G → 0 < Q G →
      ∀ (ρ : Ω → ℝ → ℝ),Measurable (uncurry ρ) →
      ∀ {a b R δ : ℝ},0 ≤ R → 0 ≤ δ → ∀ padding : ℕ,
      (∀ p ∈ G,Integrable (ρ p) volume) →
      (∀ p ∈ G,(∫ q,ρ p q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ p ∈ G,∀ q,0 ≤ ρ p q ∧ ρ p q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ p ∈ G,∀ q ∉ Icc a b,ρ p q=0) →
      (∀ p ∈ G,∀ i : Fin (m+1),
        let μ := volume.withDensity (fun q => ENNReal.ofReal (ρ p q))
        finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*(Obs p) i τ:ℝ):EReal) ∧
        ((scale*(Obs p) i τ:ℝ):EReal) ≤
          finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) →
      (padding:ℝ)+1/2+(k:ℝ)*(R*(max 1 (-a))^(3/4:ℝ))*δ ≤
        2*Real.log ((m+1:ℕ):ℝ)^6 →
      ((m+1:ℕ):ℝ)*Q.real Gᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc a b,r q=0) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        P (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K,hK,hMain⟩ := exists_freeBridgeCoupledProfileBand_of_rankProfiles_with_tail_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm x y hx hy τ hτ hτ' scale hScale P Ω _ Q _ Obs hObs hLaw G hG hPos ρ hMeas
    a b R δ hR hδ padding hInt hMass hρ hSupp hBand hBudget hBad
  obtain ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hTail,hGood⟩ :=
    hMain k hk m hkm hm hx hy τ hτ hτ' scale hScale Q Obs hObs hLaw hG hPos ρ hMeas
      hR hδ padding hInt hMass hρ hSupp hBand hBudget hBad
  exact ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hGood⟩

end
end AggarwalHuang
