import AggarwalHuang.ConditionalDensityProfileAverage

/-!
# The averaged profile and the actual expected particle count

The construction and the estimate in (11.18)--(11.20) are joined here.
The random profile remains needed only on its measurable good event.
-/

namespace AggarwalHuang

open Set MeasureTheory Function

noncomputable section

/-- A uniformly accurate random profile on the good event gives one
deterministic averaged profile with the same density bounds and a
uniform approximation to the true count mean. -/
theorem exists_conditional_profile_with_countMean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) (hPos : 0 < P G)
    (ρ : Ω → ℝ → ℝ) (hMeas : Measurable (uncurry ρ))
    {n k ε a b : ℝ} (hn : 0 ≤ n) (hk : 0 < k) (hε : 0 ≤ ε)
    (hInt : ∀ ω ∈ G,Integrable (ρ ω) volume)
    (hMass : ∀ ω ∈ G,(∫ z,ρ ω z)=n/k) (C : ℝ → ℝ) (hC : ∀ z,0 ≤ C z)
    (hρ : ∀ ω ∈ G,∀ z,0 ≤ ρ ω z ∧ ρ ω z ≤ C z)
    (hSupp : ∀ ω ∈ G,∀ z ∉ Icc a b,ρ ω z=0)
    (H : ℝ → Ω → ℝ) (hHM : ∀ s,Measurable (H s))
    (hH : ∀ s ω,H s ω ∈ Icc (0:ℝ) n)
    (hNear : ∀ s,∀ ω ∈ G,|H s ω-k*(∫ z in Ici s,ρ ω z)| ≤ ε) :
    ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
      Integrable r volume ∧ ν=volume.withDensity (fun z => ENNReal.ofReal (r z)) ∧
      IsFiniteMeasure ν ∧ ν.real univ=n/k ∧
      (∀ z,0 ≤ r z ∧ r z ≤ C z) ∧ (∀ z ∉ Icc a b,r z=0) ∧
      (∀ s,ν.real (Ici s)=∫ ω,(∫ z in Ici s,ρ ω z) ∂normalizedRestriction P G) ∧
      ∀ s,|(∫ ω,H s ω ∂P)-k*ν.real (Ici s)| ≤ ε+n*P.real Gᶜ := by
  obtain ⟨ν,r,hr,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,hTail⟩ :=
    exists_conditional_averaged_finiteDensity P hG hPos ρ hMeas hInt hMass C hC hρ hSupp
  refine ⟨ν,r,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,
    fun s => hTail (Ici s) measurableSet_Ici,?_⟩
  intro s
  have hTM : Measurable (fun ω => k*(∫ z in Ici s,ρ ω z)) :=
    (hMeas.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ici s))).measurable.const_mul k
  have hT (ω : Ω) (hω : ω ∈ G) : k*(∫ z in Ici s,ρ ω z) ∈ Icc (0:ℝ) n := by
    constructor
    · exact mul_nonneg hk.le (integral_nonneg fun z => (hρ ω hω z).1)
    · have hLe := setIntegral_le_integral (s := Ici s) (hInt ω hω)
        (ae_of_all _ fun z => (hρ ω hω z).1)
      have hScaled := mul_le_mul_of_nonneg_left hLe hk.le
      rw [hMass ω hω,mul_div_cancel₀ n hk.ne'] at hScaled
      exact hScaled
  have hMean := conditional_profile_tail_average_mean_bound P hG hPos (hHM s)
    hTM hn hε (hH s) hT (hNear s)
  have hEq : (∫ ω,k*(∫ z in Ici s,ρ ω z) ∂normalizedRestriction P G)=k*ν.real (Ici s) := by
    rw [integral_const_mul,← hTail (Ici s) measurableSet_Ici]
  simpa only [hEq] using hMean.2

end
end AggarwalHuang
