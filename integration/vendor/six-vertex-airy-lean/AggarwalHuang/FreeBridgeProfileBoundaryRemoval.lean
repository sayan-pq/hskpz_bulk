import AggarwalHuang.FreeBridgeDeterministicProfileBand

/-!
# Deterministic free profiles under boundary removal

The deterministic profile from Corollary 11.3 works for each retained
rank range in the two coupling comparison of Corollary 12.11. The
free-law profile is chosen before the wall law or its couplings.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The band for the full finite bridge family implies the band for any
retained range, including ranges larger than the number of paths. -/
theorem finiteBridgeQuantileEvent_full_subset {m : ℕ} (retained : ℕ)
    (τ : UnitTime) (s : ℝ) (γ : ℤ → EReal) (d : ℕ → ℕ) (e : ℝ) :
    finiteBridgeQuantileEvent m (m+1) τ s γ d e ⊆
      finiteBridgeQuantileEvent m retained τ s γ d e := by
  intro p hp
  exact ⟨fun i _ => hp.1 i i.isLt,fun i _ => hp.2 i i.isLt⟩

/-- The full free-law band and the two actual couplings give the wall-law
band with its spatially scaled near-order error. -/
theorem finiteBridgeQuantile_failure_of_full_free_band
    {m retained : ℕ} {μ P : Measure (Block m)} {τ : UnitTime} {s e : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ e) (γ : ℤ → EReal) (d : ℕ → ℕ) {δ : ℝ≥0∞}
    (hFree : P (finiteBridgeQuantileEvent m (m+1) τ s γ d 0)ᶜ ≤ δ)
    (π : ProbabilityMeasure (Block m × Block m))
    (hπL : π.toMeasure.fst=μ) (hπR : π.toMeasure.snd=P)
    (ρ : ProbabilityMeasure (Block m × Block m))
    (hρL : ρ.toMeasure.fst=P) (hρR : ρ.toMeasure.snd=μ)
    (hρ : ∀ᵐ p ∂ρ.toMeasure,∀ i : Fin (m+1),∀ u : UnitTime,p.1 i u ≤ p.2 i u) :
    μ (finiteBridgeQuantileEvent m retained τ s γ d (s*e))ᶜ ≤
      π.toMeasure (finiteBridgeNearOrder (m+1) retained e)ᶜ+2*δ := by
  have hFree' : P (finiteBridgeQuantileEvent m retained τ s γ d 0)ᶜ ≤ δ :=
    (measure_mono (compl_subset_compl.mpr
      (finiteBridgeQuantileEvent_full_subset retained τ s γ d 0))).trans hFree
  exact (finiteBridgeQuantile_failure_of_two_couplings hs he γ d π hπL hπR ρ hρL hρR hρ).trans
    (add_le_add le_rfl (mul_le_mul_right hFree' 2))

/-- Conditional averaging of the actual random free-bridge profiles
produces one deterministic density usable with every wall law and every
pair of the boundary-removal couplings. -/
theorem exists_freeBridgeProfileBoundaryRemoval_cutoff
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {G : Set (Block m)},MeasurableSet G → 0 < P G →
      ∀ (dens : Block m → ℝ → ℝ),Measurable (uncurry dens) →
      ∀ {a b R : ℝ},0 ≤ R →
      (∀ p ∈ G,Integrable (dens p) volume) →
      (∀ p ∈ G,(∫ q,dens p q)=((m+1:ℕ):ℝ)/(k:ℝ)) →
      (∀ p ∈ G,∀ q,0 ≤ dens p q ∧ dens p q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ p ∈ G,∀ q ∉ Icc a b,dens p q=0) →
      (∀ q,∀ p ∈ G,|(gueCountAbove (q/scale) (bridgeIncreasingSnapshot τ p):ℝ)-
        (k:ℝ)*(∫ w in Ici q,dens p w)| ≤ 2*Real.log ((m+1:ℕ):ℝ)^6) →
      ((m+1:ℕ):ℝ)*P.real Gᶜ ≤ Real.log ((m+1:ℕ):ℝ)^6 →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc a b,r q=0) ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        ∀ (μ : Measure (Block m)) (retained : ℕ) (e : ℝ),0 ≤ e →
        ∀ π : ProbabilityMeasure (Block m × Block m),
        π.toMeasure.fst=μ → π.toMeasure.snd=P →
        ∀ ρ : ProbabilityMeasure (Block m × Block m),
        ρ.toMeasure.fst=P → ρ.toMeasure.snd=μ →
        (∀ᵐ p ∂ρ.toMeasure,∀ i : Fin (m+1),∀ u : UnitTime,p.1 i u ≤ p.2 i u) →
        μ (finiteBridgeQuantileEvent m retained τ scale (finiteClassicalLocation ν (m+1))
          d (scale*e))ᶜ ≤ π.toMeasure (finiteBridgeNearOrder (m+1) retained e)ᶜ+
            2*ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K,hK,hProfile⟩ := exists_freeBridgeDeterministicProfileBand_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm x y hx hy τ hτ hτ' scale hScale P G hG hPos dens hMeas
    a b R hR hInt hMass hDens hSupp hNear hBad
  obtain ⟨ν,r,hRI,hν,hFinite,hνMass,hrBound,hrSupp,hFree⟩ :=
    hProfile k hk m hkm hm hx hy τ hτ hτ' scale hScale hG hPos dens hMeas hR
      hInt hMass hDens hSupp hNear hBad
  refine ⟨ν,r,hRI,hν,hFinite,hνMass,hrBound,hrSupp,?_⟩
  intro d μ retained e he π hπL hπR ρ hρL hρR hρ
  exact finiteBridgeQuantile_failure_of_full_free_band hScale.le he
    (finiteClassicalLocation ν (m+1)) d hFree π hπL hπR ρ hρL hρR hρ

end
end AggarwalHuang
