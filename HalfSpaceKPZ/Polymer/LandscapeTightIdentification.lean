module

public import HalfSpaceKPZ.Polymer.LandscapeIdentification
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Full-space landscape convergence from compact-open tightness -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem firstCountable_landscapeFieldLaws :
    FirstCountableTopology (ProbabilityMeasure C(SHEEndpointDomain univ,ℝ)) := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  infer_instance

/-- Tightness upgrades the identification of subsequential laws to convergence.
The unit-time sheet limit, scalar crossover law and canonical landscape
characterization remain explicit hypotheses. -/
theorem tendstoInDistribution_landscapeSHEHeight_of_tight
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
    (hTight : IsTightMeasureSet (range fun N => whiteNoiseLaw.map (X N)))
    (R : Ω' → C(SHEEndpointDomain univ,ℝ)) (mR : AEMeasurable R μ)
    (hRC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂μ, BddAbove (range (landscapeCutSlice (R ω) u)) ∧
      R ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (R ω) u)))
    (hRI : ∀ {n : ℕ} (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ),
      iIndepFun (fun i : Fin n => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ R) μ)
    (hRMarg : ∀ (s t : ℝ) (hst : s < t),
      μ.map (landscapeTimeSheet hst ∘ R) = νS.map (landscapeSheetDurationRescale (t-s) ∘ A)) :
    TendstoInDistribution X atTop R (fun _ => whiteNoiseLaw) μ := by
  let : FirstCountableTopology (ProbabilityMeasure C(SHEEndpointDomain univ,ℝ)) :=
    firstCountable_landscapeFieldLaws
  have (N : ℕ) : IsProbabilityMeasure (whiteNoiseLaw.map (X N)) :=
    (Measure.isProbabilityMeasure_map_iff (mX N).aemeasurable).mpr inferInstance
  let p (N : ℕ) : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ) := (whiteNoiseLaw.map (X N)).toProbabilityMeasure
  have hCompact : IsCompact (closure (range p)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext ρ
    constructor
    · rintro ⟨q, ⟨N, rfl⟩, rfl⟩
      exact ⟨N, Measure.coe_toProbabilityMeasure _⟩
    · rintro ⟨N, rfl⟩
      exact ⟨p N, mem_range_self N, Measure.coe_toProbabilityMeasure _⟩
  refine ⟨fun N => (mX N).aemeasurable, mR, tendsto_of_subseq_tendsto ?_⟩
  intro ns hns
  obtain ⟨q, -, ms, hms, hq⟩ :=
    hCompact.tendsto_subseq (x := p ∘ ns) (fun k => subset_closure (mem_range_self (ns k)))
  have hsub : TendstoInDistribution (fun k => X (ns (ms k))) atTop (id : C(SHEEndpointDomain univ,ℝ) → C(SHEEndpointDomain univ,ℝ))
      (fun _ => whiteNoiseLaw) (q : Measure C(SHEEndpointDomain univ,ℝ)) := by
    refine ⟨fun k => (mX _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    simpa [p, Function.comp_def, Measure.map_id] using hq
  have heq := map_landscapeLimit_eq_of_unitSheetLimit Z mZ hLaw A hUnit
    (fun k => T (ns (ms k))) (fun k => hT (ns (ms k)))
    (hScale.comp (hns.comp hms.tendsto_atTop)) (fun k => X (ns (ms k)))
    (fun k => hX (ns (ms k))) id hsub R mR hRC hRI hRMarg
  have hqR : q = (μ.map R).toProbabilityMeasure := Subtype.ext (by simpa [Measure.map_id] using heq)
  exact ⟨ms, by simpa only [← hqR, p, Function.comp_def] using hq⟩

end HalfSpaceKPZ.Polymer
