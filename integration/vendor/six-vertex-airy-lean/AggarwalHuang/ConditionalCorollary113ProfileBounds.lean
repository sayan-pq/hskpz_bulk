import AggarwalHuang.ConditionalDensityProfileQuantiles
import AggarwalHuang.ConditionalDensityTailBounds

/-!
# Preservation of the profile bounds in Corollary 11.3

The deterministic conditional average retains the source depth bounds
(11.4) and both tail bounds (11.5). Its density cap and support are
already preserved by the averaging construction.
-/

namespace AggarwalHuang

open Set MeasureTheory Function

noncomputable section

/-- The original good-profile depth and tail bounds pass to the same
conditional averaged measure used for the deterministic rank brackets. -/
theorem conditional_average_corollary113_profile_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) (hPos : 0 < P G)
    (ρ : Ω → ℝ → ℝ) (hMeas : Measurable (uncurry ρ))
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    {a b R : ℝ} (hR : 0 ≤ R) {j₀ : ℤ} (hj₀ : 1 ≤ j₀)
    (hInt : ∀ ω ∈ G,Integrable (ρ ω) volume)
    (hSourceMass : ∀ ω ∈ G,(∫ q,ρ ω q)=(n:ℝ)/(k:ℝ))
    (hρ : ∀ ω ∈ G,∀ q,0 ≤ ρ ω q ∧ ρ ω q ≤ R*(max 1 (-q))^(3/4:ℝ))
    (hSupp : ∀ ω ∈ G,∀ q ∉ Icc a b,ρ ω q=0)
    (hAverageSupport : ν (Icc a b)ᶜ=0)
    (hTailAverage : ∀ q,ν.real (Ici q)=∫ ω,(∫ z in Ici q,ρ ω z) ∂normalizedRestriction P G)
    (hQuantile : ∀ ω ∈ G,∀ j : ℤ,j₀ ≤ j → j ≤ n →
      finiteClassicalLocation (volume.withDensity (fun q => ENNReal.ofReal (ρ ω q))) n j ∈
        Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
          ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal))
    (hTail : ∀ q : ℝ,q ≤ -1 → ∀ ω ∈ G,(∫ z in Ici q,ρ ω z) ≤ R*|q|^(3/2:ℝ))
    (hTopTail : ∀ ω ∈ G,(∫ z in Ici R,ρ ω z) ≤ R/(k:ℝ)*Real.log (n:ℝ)^6) :
    (∀ j : ℤ,j₀ ≤ j → j ≤ n → finiteClassicalLocation ν n j ∈
      Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
        ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) ∧
    (∀ q : ℝ,q ≤ -1 → ν.real (Ici q) ≤ R*|q|^(3/2:ℝ)) ∧
    ν.real (Ici R) ≤ R/(k:ℝ)*Real.log (n:ℝ)^6 := by
  have hMassPos : 0 < ν.real univ := by
    rw [hMass]
    exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hk)
  refine ⟨?_,?_,?_⟩
  · intro j hj hjn
    exact finiteClassicalLocation_conditional_density_average_mem_Icc P hG hPos ρ hMeas ν
      hn (hj₀.trans hj) hjn hR hMassPos hInt
      (fun ω hω => (hSourceMass ω hω).trans hMass.symm) hρ hSupp hAverageSupport
      hTailAverage (fun ω hω => hQuantile ω hω j hj hjn)
  · intro q hq
    exact conditional_density_average_tail_le P hG hPos ρ hMeas hInt hSourceMass
      (fun ω hω z => (hρ ω hω z).1) (hTailAverage q) (hTail q hq)
  · exact conditional_density_average_tail_le P hG hPos ρ hMeas hInt hSourceMass
      (fun ω hω z => (hρ ω hω z).1) (hTailAverage R) hTopTail

end
end AggarwalHuang
