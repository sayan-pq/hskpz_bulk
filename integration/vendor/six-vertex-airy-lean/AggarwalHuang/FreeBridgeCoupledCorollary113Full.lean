import AggarwalHuang.FreeBridgeCoupledCorollary113
import AggarwalHuang.ConditionalCorollary113ProfileBounds

/-!
# All deterministic profile conclusions of Corollary 11.3

The original random profile may live on an auxiliary coupling carrying
the additional source randomness of Lemma 11.5. Conditional averaging
retains the depth, tail, mass, support and density bounds, and the actual
free bridge law satisfies the simultaneous logarithmic rank brackets.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Function
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- All profile and concentration conclusions of Corollary 11.3 follow
from the original measurable Proposition 11.2 profile content on its
actual coupling. Every auxiliary count and arithmetic estimate is proved. -/
theorem exists_freeBridgeCoupledCorollary113_full_cutoff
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
      (∀ ω ∈ G,Integrable (ρ ω) volume) →
      (∀ ω ∈ G,(∫ q,ρ ω q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ ω ∈ G,∀ q,0 ≤ ρ ω q ∧ ρ ω q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ ω ∈ G,∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),ρ ω q=0) →
      (∀ ω ∈ G,∀ i : Fin (m+1),
        let μ := volume.withDensity (fun q => ENNReal.ofReal (ρ ω q))
        let padding := ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
        let δ := ((m+1:ℕ):ℝ)^(-Dheight)
        finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*(Obs ω) i τ:ℝ):EReal) ∧
        ((scale*(Obs ω) i τ:ℝ):EReal) ≤
          finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) →
      ∀ j₀ : ℤ,1 ≤ j₀ →
      (∀ ω ∈ G,∀ j : ℤ,j₀ ≤ j → j ≤ m+1 →
        finiteClassicalLocation (volume.withDensity (fun q => ENNReal.ofReal (ρ ω q))) (m+1) j ∈
          Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
            ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) →
      (∀ q : ℝ,q ≤ -1 → ∀ ω ∈ G,(∫ z in Ici q,ρ ω z) ≤ R*|q|^(3/2:ℝ)) →
      (∀ ω ∈ G,(∫ z in Ici R,ρ ω z) ≤ R/(k:ℝ)*Real.log ((m+1:ℕ):ℝ)^6) →
      Q.real Gᶜ ≤ M*Real.exp (-c*Real.log ((m+1:ℕ):ℝ)^2) →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),r q=0) ∧
        (∀ j : ℤ,j₀ ≤ j → j ≤ m+1 → finiteClassicalLocation ν (m+1) j ∈
          Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
            ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) ∧
        (∀ q : ℝ,q ≤ -1 → ν.real (Ici q) ≤ R*|q|^(3/2:ℝ)) ∧
        ν.real (Ici R) ≤ R/(k:ℝ)*Real.log ((m+1:ℕ):ℝ)^6 ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        P (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K₁,hK₁,hProfile⟩ := exists_freeBridgeCoupledCorollary113_with_tail_cutoff hDpoly hC hR hM hc
  obtain ⟨K₂,hK₂⟩ := eventually_atTop.mp (eventually_randomProfile_badProbability_lt_one hM hc)
  let K := max K₁ K₂
  refine ⟨K,hK₁.trans (le_max_left _ _),?_⟩
  intro k hk m hkm hm L hL hLn Dheight hDheight x y hx hy τ hτ hτ' scale hScale P
    Ω _ Q _ Obs hObs hLaw G hG ρ hMeas hInt hMass hρ hSupp hBand
    j₀ hj₀ hQuantile hTail hTopTail hBad
  have hkPos : 0 < k := by omega
  have hPos : 0 < Q G := probability_goodEvent_pos_of_real_compl_lt_one Q hG
    (hBad.trans_lt (hK₂ (m+1) ((le_max_right _ _).trans (hk.trans hkm))))
  obtain ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hAverage,hGood⟩ :=
    hProfile k ((le_max_left _ _).trans hk) m hkm hm L hL hLn Dheight hDheight
      hx hy τ hτ hτ' scale hScale Q Obs hObs hLaw hG ρ hMeas hInt hMass hρ hSupp hBand hBad
  letI : IsFiniteMeasure ν := hνFinite
  have hBounds := conditional_average_corollary113_profile_bounds Q hG hPos ρ hMeas
    (Nat.succ_pos m) hkPos hνMass (zero_le_one.trans hR) hj₀ hInt hMass hρ hSupp
    (density_support_zero hν hrSupp) hAverage hQuantile hTail hTopTail
  exact ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hBounds.1,hBounds.2.1,hBounds.2.2,hGood⟩

end
end AggarwalHuang
