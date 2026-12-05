module

public import HalfSpaceKPZ.Polymer.LandscapeCompactOpenTightness
public import HalfSpaceKPZ.Polymer.LandscapeTightIdentification

/-! # Full-space landscape convergence from the one-point and sheet inputs -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The scalar crossover law gives compact-open tightness, so the
unit-time Airy sheet limit and the characterization of the target field
suffice to identify the full-space landscape limit. -/
theorem tendstoInDistribution_landscapeSHEHeight_of_crossoverLaw_and_unitSheet
    {Ω' ΩS : Type*} [MeasurableSpace Ω'] [MeasurableSpace ΩS]
    {μ : Measure Ω'} {νS : Measure ΩS}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure νS]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (A : ΩS → C(ℝ × ℝ,ℝ))
    (hUnit : ∀ (S : ℕ → ℝ) (hS : ∀ N, 0 < S N), Tendsto S atTop atTop →
      ∀ (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)),
        (∀ N, Measurable (Y N)) →
        (∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y N ω w =
          landscapeSHEHeight Z (hS N) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) →
        TendstoInDistribution Y atTop A (fun _ => whiteNoiseLaw) νS)
    (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X N ω e = landscapeSHEHeight Z (hT N) e ω)
    (mX : ∀ N, Measurable (X N))
    (R : Ω' → C(SHEEndpointDomain univ,ℝ)) (mR : AEMeasurable R μ)
    (hRC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂μ, BddAbove (range (landscapeCutSlice (R ω) u)) ∧
      R ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (R ω) u)))
    (hRI : ∀ {n : ℕ} (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ),
      iIndepFun (fun i : Fin n => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ R) μ)
    (hRMarg : ∀ (s t : ℝ) (hst : s < t),
      μ.map (landscapeTimeSheet hst ∘ R) = νS.map (landscapeSheetDurationRescale (t-s) ∘ A)) :
    TendstoInDistribution X atTop R (fun _ => whiteNoiseLaw) μ := by
  have hTight := isTightMeasureSet_landscapeSHEHeight_of_crossoverLaw Z mZ hLaw T hT hScale X mX hX
  exact tendstoInDistribution_landscapeSHEHeight_of_tight Z mZ hLaw A hUnit T hT hScale
    X hX mX hTight R mR hRC hRI hRMarg

end HalfSpaceKPZ.Polymer
