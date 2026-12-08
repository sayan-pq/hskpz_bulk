import AggarwalHuang.FreeBridgeCoupledCorollary113Full
import AggarwalHuang.RandomEmpiricalConvolutionProfile

/-!
# Corollary 11.3 for the concrete coupled empirical source

The random measure is the actual semicircle convolution of the finite
source configuration from the coupling. Joint measurability, positivity,
integrability and total mass of its density are proved by the concrete
constructor. The remaining premises are its quantitative profile and
rigidity estimates from Proposition 11.2.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal

noncomputable section

/-- Full deterministic-profile and rank-band conclusions of Corollary
11.3 for a measurable coupled empirical source. The source profile is
the actual mass-scaled semicircle convolution, with no density-selection
or density-measurability assumption. -/
theorem exists_freeBridgeCorollary113_randomSource_cutoff
    {Dpoly C R B c : ℝ} (hDpoly : 0 < Dpoly) (hC : 0 < C)
    (hR : 1 ≤ R) (hB : 0 < B) (hc : 0 < c) :
    ∃ (K : ℕ) (hK : 2 ≤ K),∀ (k : ℕ) (hk : K ≤ k),
      ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^Dpoly →
      ∀ L : ℝ,1 ≤ L → L ≤ ((m+1:ℕ):ℝ) → ∀ Dheight : ℝ,3 ≤ Dheight →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Obs : Ω → Block m),Measurable Obs → Q.map Obs=P →
      ∀ {G : Set Ω},MeasurableSet G →
      ∀ (A : Ω → Fin (m+1) → ℝ),Measurable A →
      ∀ (τsource : ℝ) (hτsource : 0 < τsource),
      let hMassPos : 0 < ((m+1:ℕ):ℝ)/(k:ℝ) :=
        div_pos (by positivity) (by exact_mod_cast (show 0 < k by omega))
      let ρ := randomEmpiricalConvolutionProfile A hMassPos hτsource
      let μ (ω : Ω) := semicircleFreeConvolutionMeasure
        ((((m+1:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hMassPos) hτsource
      (∀ ω ∈ G,∀ q,ρ ω q ≤ R*(max 1 (-q))^(3/4:ℝ)) →
      (∀ ω ∈ G,∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),ρ ω q=0) →
      (∀ ω ∈ G,∀ i : Fin (m+1),
        let padding := ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
        let δ := ((m+1:ℕ):ℝ)^(-Dheight)
        finiteClassicalLocation (μ ω) (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*(Obs ω) i τ:ℝ):EReal) ∧
        ((scale*(Obs ω) i τ:ℝ):EReal) ≤
          finiteClassicalLocation (μ ω) (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) →
      ∀ j₀ : ℤ,1 ≤ j₀ →
      (∀ ω ∈ G,∀ j : ℤ,j₀ ≤ j → j ≤ m+1 → finiteClassicalLocation (μ ω) (m+1) j ∈
        Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
          ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) →
      (∀ q : ℝ,q ≤ -1 → ∀ ω ∈ G,(∫ z in Ici q,ρ ω z) ≤ R*|q|^(3/2:ℝ)) →
      (∀ ω ∈ G,(∫ z in Ici R,ρ ω z) ≤ R/(k:ℝ)*Real.log ((m+1:ℕ):ℝ)^6) →
      Q.real Gᶜ ≤ B*Real.exp (-c*Real.log ((m+1:ℕ):ℝ)^2) →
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
  obtain ⟨K,hK,hFull⟩ := exists_freeBridgeCoupledCorollary113_full_cutoff hDpoly hC hR hB hc
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm L hL hLn Dheight hDheight x y hx hy τ hτ hτ' scale hScale P
    Ω _ Q _ Obs hObs hLaw G hG A hA τsource hτsource hMassPos ρ μ hCap hSupp hBand
    j₀ hj₀ hDepth hTail hTopTail hBad
  have hBand' (ω : Ω) (hω : ω ∈ G) (i : Fin (m+1)) :
      let μ' := volume.withDensity (fun q => ENNReal.ofReal (ρ ω q))
      let padding := ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
      let δ := ((m+1:ℕ):ℝ)^(-Dheight)
      finiteClassicalLocation μ' (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
        ((scale*(Obs ω) i τ:ℝ):EReal) ∧
      ((scale*(Obs ω) i τ:ℝ):EReal) ≤
        finiteClassicalLocation μ' (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal) := by
    have h := hBand ω hω i
    dsimp only [μ] at h
    rw [← randomEmpiricalConvolutionProfile_measure_eq A hMassPos hτsource ω] at h
    exact h
  have hDepth' (ω : Ω) (hω : ω ∈ G) (j : ℤ) (hj : j₀ ≤ j) (hjn : j ≤ m+1) :
      finiteClassicalLocation (volume.withDensity (fun q => ENNReal.ofReal (ρ ω q))) (m+1) j ∈
        Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
          ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal) := by
    have h := hDepth ω hω j hj hjn
    dsimp only [μ] at h
    rw [← randomEmpiricalConvolutionProfile_measure_eq A hMassPos hτsource ω] at h
    exact h
  exact hFull k hk m hkm hm L hL hLn Dheight hDheight hx hy τ hτ hτ' scale hScale
    Q Obs hObs hLaw hG ρ (measurable_randomEmpiricalConvolutionProfile A hA hMassPos hτsource)
    (fun ω _ => integrable_randomEmpiricalConvolutionProfile A hMassPos hτsource ω)
    (fun ω _ => integral_randomEmpiricalConvolutionProfile A hMassPos hτsource ω)
    (fun ω hω q => ⟨randomEmpiricalConvolutionProfile_nonneg A hMassPos hτsource ω q,hCap ω hω q⟩)
    hSupp hBand' j₀ hj₀ hDepth' hTail hTopTail hBad

end
end AggarwalHuang
