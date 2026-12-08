import AHMeasureCompat
import AggarwalHuang.FreeBridgeRankProfileReduction
import AggarwalHuang.RandomProfileErrorBudget

/-!
# Corollary 11.3 from the original Proposition 11.2 profile content

The floor of the sixth logarithmic power and every height exponent at
least three satisfy the count-error budget. The stated Gaussian
logarithmic failure estimate also makes the conditioning event positive.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Function
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The fixed Gaussian logarithmic probability bound is eventually
strictly below one. -/
theorem eventually_randomProfile_badProbability_lt_one {M c : ℝ}
    (hM : 0 < M) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,M*Real.exp (-c*Real.log (n:ℝ)^2) < 1 := by
  have hLogAt : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLogAt.eventually_ge_atTop (max 1 (max (2/c) (Real.log M+1)))] with n hn
  let ℓ := Real.log (n:ℝ)
  have hℓ : 1 ≤ ℓ := (le_max_left _ _).trans hn
  have hThreshold : 2/c ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hLogM : Real.log M+1 ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hTwo : 2 ≤ c*ℓ := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hThreshold
  have hTwoMul := mul_le_mul_of_nonneg_right hTwo (zero_le_one.trans hℓ)
  have hExponent : Real.log M-c*ℓ^2 < 0 := by nlinarith only [hLogM,hTwoMul,hℓ]
  calc
    _ = Real.exp (Real.log M-c*ℓ^2) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hM]
      simp only [ℓ,neg_mul]
    _ < 1 := Real.exp_lt_one_iff.mpr hExponent

/-- A measurable good event has positive probability when the real
probability of its complement is strictly less than one. -/
theorem probability_goodEvent_pos_of_real_compl_lt_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) (hBad : P.real Gᶜ < 1) : 0 < P G := by
  have hSum : P.real G+P.real Gᶜ=1 := by
    rw [measureReal_add_measureReal_compl hG,measureReal_univ_eq_one]
  have hPos : 0 < P.real G := by linarith only [hSum,hBad]
  exact (ENNReal.toReal_pos_iff.mp hPos).1

/-- The original rank/height/probability content of the measurable
Proposition 11.2 profiles implies the deterministic density and actual
free-path quantile event of Corollary 11.3. All auxiliary arithmetic
budgets and positivity of the conditioning event are discharged. -/
theorem exists_freeBridgeCorollary113_cutoff
    {Dpoly C R M c : ℝ} (hDpoly : 0 < Dpoly) (hC : 0 < C)
    (hR : 1 ≤ R) (hM : 0 < M) (hc : 0 < c) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^Dpoly →
      ∀ L : ℝ,1 ≤ L → L ≤ ((m+1:ℕ):ℝ) → ∀ Dheight : ℝ,3 ≤ Dheight →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {G : Set (Block m)},MeasurableSet G →
      ∀ (ρ : Block m → ℝ → ℝ),Measurable (uncurry ρ) →
      (∀ p ∈ G,Integrable (ρ p) volume) →
      (∀ p ∈ G,(∫ q,ρ p q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ p ∈ G,∀ q,0 ≤ ρ p q ∧ ρ p q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ p ∈ G,∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),ρ p q=0) →
      (∀ p ∈ G,∀ i : Fin (m+1),
        let μ := volume.withDensity (fun q => ENNReal.ofReal (ρ p q))
        let padding := ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
        let δ := ((m+1:ℕ):ℝ)^(-Dheight)
        finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*p i τ:ℝ):EReal) ∧
        ((scale*p i τ:ℝ):EReal) ≤
          finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) →
      P.real Gᶜ ≤ M*Real.exp (-c*Real.log ((m+1:ℕ):ℝ)^2) →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),r q=0) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        P (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K₁,hK₁,hProfile⟩ :=
    exists_freeBridgeDeterministicProfileBand_of_rankProfiles_cutoff hDpoly hC
  obtain ⟨K₂,hK₂,hBudget⟩ := exists_randomProfileErrorBudget_cutoff hR hM hc
  obtain ⟨K₃,hK₃⟩ := eventually_atTop.mp (eventually_randomProfile_badProbability_lt_one hM hc)
  let K := max K₁ (max K₂ K₃)
  have hKOne : K₁ ≤ K := le_max_left _ _
  have hKTwo : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKThree : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK₁.trans hKOne,?_⟩
  intro k hk m hkm hm L hL hLn Dheight hDheight x y hx hy τ hτ hτ' scale hScale P
    G hG ρ hMeas hInt hMass hρ hSupp hBand hBad
  haveI : IsProbabilityMeasure P := freeOrderedBridgeMeasure_isProbability hx hy
  have hnK : K ≤ m+1 := hk.trans hkm
  have hPos : 0 < P G := probability_goodEvent_pos_of_real_compl_lt_one P hG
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
  have hBadBudget : ((m+1:ℕ):ℝ)*P.real Gᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 := by
    have h := mul_le_mul_of_nonneg_left hBad (Nat.cast_nonneg (m+1) : (0:ℝ) ≤ (m+1:ℕ))
    exact h.trans (by simpa only [mul_assoc] using hBudgets.2)
  exact hProfile k (hKOne.trans hk) m hkm hm hx hy τ hτ hτ' scale hScale hG hPos ρ hMeas
    (zero_le_one.trans hR) hDelta ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
    hInt hMass hρ hSupp hBand hCountBudget hBadBudget

end
end AggarwalHuang
