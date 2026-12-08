import AggarwalHuang.FreeBridgeCoupledRankProfileReduction
import AggarwalHuang.FreeBridgeCorollary113Reduction

/-!
# Corollary 11.3 from profiles on the actual extended coupling

The source of the random profile may carry the additional HCIZ and
Dyson randomness in Lemma 11.5. Only the observed path's exact free
bridge law is used in the count concentration step.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Function
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The original rank/height/probability content of the measurable
Proposition 11.2 profiles implies the deterministic density and actual
free-path quantile event of Corollary 11.3. All auxiliary arithmetic
budgets and positivity of the conditioning event are discharged. -/
theorem exists_freeBridgeCoupledCorollary113_with_tail_cutoff
    {Dpoly C R M c : ℝ} (hDpoly : 0 < Dpoly) (hC : 0 < C)
    (hR : 1 ≤ R) (hM : 0 < M) (hc : 0 < c) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^Dpoly →
      ∀ L : ℝ,1 ≤ L → L ≤ ((m+1:ℕ):ℝ) → ∀ Dheight : ℝ,3 ≤ Dheight →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Obs : Ω → Block m),Measurable Obs → Q.map Obs=P →
      ∀ {G : Set Ω},MeasurableSet G →
      ∀ (ρ : Ω → ℝ → ℝ),Measurable (uncurry ρ) →
      (∀ p ∈ G,Integrable (ρ p) volume) →
      (∀ p ∈ G,(∫ q,ρ p q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ p ∈ G,∀ q,0 ≤ ρ p q ∧ ρ p q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ p ∈ G,∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),ρ p q=0) →
      (∀ p ∈ G,∀ i : Fin (m+1),
        let μ := volume.withDensity (fun q => ENNReal.ofReal (ρ p q))
        let padding := ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
        let δ := ((m+1:ℕ):ℝ)^(-Dheight)
        finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*(Obs p) i τ:ℝ):EReal) ∧
        ((scale*(Obs p) i τ:ℝ):EReal) ≤
          finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) →
      Q.real Gᶜ ≤ M*Real.exp (-c*Real.log ((m+1:ℕ):ℝ)^2) →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),r q=0) ∧
        (∀ q,ν.real (Ici q)=∫ ω,(∫ z in Ici q,ρ ω z) ∂normalizedRestriction Q G) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        P (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K₁,hK₁,hProfile⟩ :=
    exists_freeBridgeCoupledProfileBand_of_rankProfiles_with_tail_cutoff hDpoly hC
  obtain ⟨K₂,hK₂,hBudget⟩ := exists_randomProfileErrorBudget_cutoff hR hM hc
  obtain ⟨K₃,hK₃⟩ := eventually_atTop.mp (eventually_randomProfile_badProbability_lt_one hM hc)
  let K := max K₁ (max K₂ K₃)
  have hKOne : K₁ ≤ K := le_max_left _ _
  have hKTwo : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKThree : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK₁.trans hKOne,?_⟩
  intro k hk m hkm hm L hL hLn Dheight hDheight x y hx hy τ hτ hτ' scale hScale P
    Ω _ Q _ Obs hObs hLaw G hG ρ hMeas hInt hMass hρ hSupp hBand hBad
  haveI : IsProbabilityMeasure P := freeOrderedBridgeMeasure_isProbability hx hy
  have hnK : K ≤ m+1 := hk.trans hkm
  have hPos : 0 < Q G := probability_goodEvent_pos_of_real_compl_lt_one Q hG
    (hBad.trans_lt (hK₃ (m+1) (hKThree.trans hnK)))
  have hDelta : 0 ≤ ((m+1:ℕ):ℝ)^(-Dheight) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hBudgets := hBudget (m+1) (hKTwo.trans hnK)
  have hFloor : (⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊:ℝ) ≤
      (⌈Real.log ((m+1:ℕ):ℝ)^6⌉₊:ℝ) := by exact_mod_cast Nat.floor_le_ceil _
  have hCountBudget : (⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊:ℝ)+1/2+
      (k:ℝ)*(R*(max 1 (-(-R*L)))^(3/4:ℝ))*((m+1:ℕ):ℝ)^(-Dheight) ≤
        2*Real.log ((m+1:ℕ):ℝ)^6 := by
    have h := hBudgets.1 k hkm L hL hLn Dheight hDheight
    exact (add_le_add_left (add_le_add_left hFloor (1/2:ℝ)) _).trans h
  have hBadBudget : ((m+1:ℕ):ℝ)*Q.real Gᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 := by
    have h := mul_le_mul_of_nonneg_left hBad (Nat.cast_nonneg (m+1) : (0:ℝ) ≤ (m+1:ℕ))
    exact h.trans (by simpa only [mul_assoc] using hBudgets.2)
  exact hProfile k (hKOne.trans hk) m hkm hm hx hy τ hτ hτ' scale hScale Q Obs hObs hLaw hG hPos ρ hMeas
    (zero_le_one.trans hR) hDelta ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
    hInt hMass hρ hSupp hBand hCountBudget hBadBudget

/-- The Corollary 11.3 reduction with the conditional-tail identity omitted. -/
theorem exists_freeBridgeCoupledCorollary113_cutoff
    {Dpoly C R M c : ℝ} (hDpoly : 0 < Dpoly) (hC : 0 < C)
    (hR : 1 ≤ R) (hM : 0 < M) (hc : 0 < c) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^Dpoly →
      ∀ L : ℝ,1 ≤ L → L ≤ ((m+1:ℕ):ℝ) → ∀ Dheight : ℝ,3 ≤ Dheight →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Obs : Ω → Block m),Measurable Obs → Q.map Obs=P →
      ∀ {G : Set Ω},MeasurableSet G →
      ∀ (ρ : Ω → ℝ → ℝ),Measurable (uncurry ρ) →
      (∀ p ∈ G,Integrable (ρ p) volume) →
      (∀ p ∈ G,(∫ q,ρ p q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ p ∈ G,∀ q,0 ≤ ρ p q ∧ ρ p q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ p ∈ G,∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),ρ p q=0) →
      (∀ p ∈ G,∀ i : Fin (m+1),
        let μ := volume.withDensity (fun q => ENNReal.ofReal (ρ p q))
        let padding := ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
        let δ := ((m+1:ℕ):ℝ)^(-Dheight)
        finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*(Obs p) i τ:ℝ):EReal) ∧
        ((scale*(Obs p) i τ:ℝ):EReal) ≤
          finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) →
      Q.real Gᶜ ≤ M*Real.exp (-c*Real.log ((m+1:ℕ):ℝ)^2) →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),r q=0) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        P (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K,hK,hMain⟩ := exists_freeBridgeCoupledCorollary113_with_tail_cutoff hDpoly hC hR hM hc
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm L hL hLn Dheight hDheight x y hx hy τ hτ hτ' scale hScale P
    Ω _ Q _ Obs hObs hLaw G hG ρ hMeas hInt hMass hρ hSupp hBand hBad
  obtain ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hTail,hGood⟩ :=
    hMain k hk m hkm hm L hL hLn Dheight hDheight hx hy τ hτ hτ' scale hScale
      Q Obs hObs hLaw hG ρ hMeas hInt hMass hρ hSupp hBand hBad
  exact ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hGood⟩

end
end AggarwalHuang
