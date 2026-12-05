module

public import HalfSpaceKPZ.Polymer.KPZPhaseTheorems
public import HalfSpaceKPZ.Polymer.LandscapeFullLimit
public import HalfSpaceKPZ.Polymer.LandscapeAllCuts
public import HalfSpaceKPZ.Polymer.UnboundPhaseSoftResampling
public import HalfSpaceKPZ.Polymer.LandscapeSheetIdentification
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Bulk landscape convergence in Theorem 1.3 -/

public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Theorem 1.3 over positive real physical times, with the unresolved
one-point, wall, and landscape inputs explicit. The continuous extension
is eventually identical to the manuscript endpoints on every compact. -/
theorem theorem1_3_of_crossoverLaw_upper_and_unitSheet
    {ΩL ΩS : Type*} [MeasurableSpace ΩL] [MeasurableSpace ΩS]
    {νL : Measure ΩL} {νS : Measure ΩS} [IsProbabilityMeasure νL] [IsProbabilityMeasure νS]
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : ∀ α, Measurable (Function.uncurry (R α).kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (hUpper : RobinWallUpperTightness)
    (A : ΩS → C(ℝ × ℝ,ℝ))
    (hUnit : ∀ (S : ℕ → ℝ) (hS : ∀ N, 0 < S N), Tendsto S atTop atTop →
      ∀ (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)),
        (∀ N, Measurable (Y N)) →
        (∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y N ω w =
          landscapeSHEHeight F (hS N) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) →
        TendstoInDistribution Y atTop A (fun _ ↦ whiteNoiseLaw) νS)
    (L : ΩL → C(SHEEndpointDomain univ,ℝ)) (mL : AEMeasurable L νL)
    (hLC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂νL, BddAbove (range (landscapeCutSlice (L ω) u)) ∧
      L ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (L ω) u)))
    (hLI : ∀ {n : ℕ} (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ),
      iIndepFun (fun i : Fin n ↦ landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ L) νL)
    (hLMarg : ∀ (s t : ℝ) (hst : s < t),
      νL.map (landscapeTimeSheet hst ∘ L) = νS.map (landscapeSheetDurationRescale (t-s) ∘ A))
    (β μ : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    let α (T : Ioi (0 : ℝ)) := μ T/(T : ℝ)^(1/3:ℝ)
    ∃ X : Ioi (0 : ℝ) → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ),
      (∀ T, Measurable (X T)) ∧
      (∀ T, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
        X T ω e = 2^(1/3:ℝ)/(T : ℝ)^(1/3:ℝ)*
          (log ((R (α T)).kernel (bulkClippedEndpoints T.property (β T) e) ω)
            + (T : ℝ)*(e.val.2.2-e.val.1.2)/24)) ∧
      (∀ K : Set (SHEEndpointDomain univ), IsCompact K → ∀ᶠ T : Ioi (0 : ℝ) in atTop, ∀ e ∈ K,
        fullSHEEndpointOfHalfLine (bulkClippedEndpoints T.property (β T) e) = bulkRescaledEndpoints T.property (β T) e) ∧
      TendstoInDistribution X atTop L (fun _ ↦ whiteNoiseLaw) νL := by
  intro α
  choose X mX hX using fun T : Ioi (0 : ℝ) ↦ exists_measurable_bulkRobinField T.property (β T) (R (α T)) (mR (α T))
  refine ⟨X,mX,hX,?_,?_⟩
  · intro K hK
    obtain ⟨_,_,h⟩ := eventually_bulkRescaledEndpoints_in_chamber
      (T := fun T : Ioi (0 : ℝ) ↦ (T : ℝ)) (fun T ↦ T.property) hβ hK
    filter_upwards [h] with T hT e he
    obtain ⟨v,hv,hvw⟩ := hT e he
    rwa [← hv]
  · refine tendstoInDistribution_of_sequences (fun T ↦ (mX T).aemeasurable) mL ?_
    intro s hs
    let : ∀ n : ℕ, IsProbabilityMeasure (((fun _ : Ioi (0 : ℝ) ↦ whiteNoiseLaw) ∘ s) n) :=
      fun _ ↦ inferInstanceAs (IsProbabilityMeasure whiteNoiseLaw)
    let T (N : ℕ) := (s N : ℝ)
    let B := β ∘ s
    let M := μ ∘ s
    have hT₀ (N : ℕ) : 0 < T N := (s N).property
    have hT : Tendsto T atTop atTop := tendsto_positivePhysicalTime_atTop.comp hs
    have hB₀ (N : ℕ) : 0 < B N := hβ₀ (s N)
    have hB : Tendsto B atTop atTop := hβ.comp hs
    have hM : Tendsto (fun N ↦ max (-M N) 0/B N) atTop (𝓝 0) := hμ.comp hs
    choose Y mY hY using fun N ↦ exists_measurable_landscapeSHEHeight F mF (hT₀ N)
    have hY₀ (N : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
        Y N ω e = 2^(1/3:ℝ)/(T N)^(1/3:ℝ)*
          (log (F.kernel (bulkRescaledEndpoints (hT₀ N) 0 e) ω)+T N*(e.val.2.2-e.val.1.2)/24) := by
      filter_upwards [hY N] with ω hy e
      rw [hy e,landscapeSHEHeight,landscapeSHEInverseTemperature]
      field_simp [(rpow_pos_of_pos (hT₀ N) (1/3:ℝ)).ne',(rpow_pos_of_pos two_pos (1/3:ℝ)).ne']
    have hFull := tendstoInDistribution_landscapeSHEHeight_of_crossoverLaw_and_unitSheet F mF hLaw
      A hUnit T hT₀ hT Y hY mY L mL hLC hLI hLMarg
    obtain ⟨X',_,hX',limX'⟩ := exists_tendstoInDistribution_bulk_of_reference_limits
      L T B M hT₀ hT hB₀ hB D F (fun N ↦ R (α (s N))) mD mF (fun N ↦ mR (α (s N))) Y hY₀ hFull
      (fun C hC ↦ exists_bulkReferenceLimits_of_crossoverLaw_and_upper
        T B M C hT₀ hT hB₀ hB hC hM F mF D mD hLaw hUpper (fun N ↦ R (α (s N))))
    refine limX'.congr (fun N ↦ ?_) (EventuallyEq.rfl)
    filter_upwards [hX (s N),hX' N] with ω hx hx'
    exact ContinuousMap.ext fun e ↦ (hx' e).trans (hx e).symm

/-- Theorem 1.3 with the directed landscape law constructed from the
unit-time parabolic Airy sheet and the Robin upper tightness estimate. -/
theorem theorem1_3_of_crossoverLaw_upper_and_rationalSheet
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : ∀ α, Measurable (Function.uncurry (R α).kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (hUpper : RobinWallUpperTightness)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) (hRat : LandscapeUnitSheetRationalLimit F σ)
    (β μ : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ),
      LandscapeMetricLaw (ν : Measure C(SHEEndpointDomain univ,ℝ)) (σ : Measure C(ℝ × ℝ,ℝ)) ∧
      let α (T : Ioi (0 : ℝ)) := μ T/(T : ℝ)^(1/3:ℝ)
      ∃ X : Ioi (0 : ℝ) → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ),
        (∀ T, Measurable (X T)) ∧
        (∀ T, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
          X T ω e = 2^(1/3:ℝ)/(T : ℝ)^(1/3:ℝ)*
            (log ((R (α T)).kernel (bulkClippedEndpoints T.property (β T) e) ω)
              + (T : ℝ)*(e.val.2.2-e.val.1.2)/24)) ∧
        (∀ K : Set (SHEEndpointDomain univ), IsCompact K → ∀ᶠ T : Ioi (0 : ℝ) in atTop, ∀ e ∈ K,
          fullSHEEndpointOfHalfLine (bulkClippedEndpoints T.property (β T) e) = bulkRescaledEndpoints T.property (β T) e) ∧
        TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw) (ν : Measure C(SHEEndpointDomain univ,ℝ)) := by
  have hUnit := landscapeUnitSheetLimit_of_crossoverLaw_and_rationalLimit F mF hLaw σ hRat
  obtain ⟨ν,hν,_⟩ := existsUnique_landscapeMetricLaw_of_unitSheetLimit F mF hLaw σ hUnit
  let : IsProbabilityMeasure (ν : Measure C(SHEEndpointDomain univ,ℝ)) := ν.property
  let : IsProbabilityMeasure (σ : Measure C(ℝ × ℝ,ℝ)) := σ.property
  refine ⟨ν,hν,?_⟩
  exact theorem1_3_of_crossoverLaw_upper_and_unitSheet D F R mD mF mR hLaw
    hUpper id hUnit id aemeasurable_id hν.fixedCut.composition
    (fun τ hτ ↦ adjacent_landscapeSheets_independent hν.fixedCut τ hτ) hν.fixedCut.sheet β μ hβ₀ hβ hμ

/-- Theorem 1.3 with the directed landscape law constructed from the
unit-time parabolic Airy sheet. The other inputs are the scalar crossover,
the integrated wall law, and the stopping-domain resampling bound. -/
theorem theorem1_3_of_crossoverLaw_wallLaw_stoppedGibbs_and_rationalSheet
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : ∀ α, Measurable (Function.uncurry (R α).kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (hWall : ∀ {b t : ℝ}, 1 ≤ t → ∀ (ht : 0 < t) (W : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)),
      Measurable (Function.uncurry W.kernel) → ∀ z ≥ 0, IntegratedRobinWallLaw ht W F z)
    (hGibbs : RobinUnboundStoppedSoftResampling)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) (hRat : LandscapeUnitSheetRationalLimit F σ)
    (β μ : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ),
      LandscapeMetricLaw (ν : Measure C(SHEEndpointDomain univ,ℝ)) (σ : Measure C(ℝ × ℝ,ℝ)) ∧
      let α (T : Ioi (0 : ℝ)) := μ T/(T : ℝ)^(1/3:ℝ)
      ∃ X : Ioi (0 : ℝ) → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ),
        (∀ T, Measurable (X T)) ∧
        (∀ T, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
          X T ω e = 2^(1/3:ℝ)/(T : ℝ)^(1/3:ℝ)*
            (log ((R (α T)).kernel (bulkClippedEndpoints T.property (β T) e) ω)
              + (T : ℝ)*(e.val.2.2-e.val.1.2)/24)) ∧
        (∀ K : Set (SHEEndpointDomain univ), IsCompact K → ∀ᶠ T : Ioi (0 : ℝ) in atTop, ∀ e ∈ K,
          fullSHEEndpointOfHalfLine (bulkClippedEndpoints T.property (β T) e) = bulkRescaledEndpoints T.property (β T) e) ∧
        TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw) (ν : Measure C(SHEEndpointDomain univ,ℝ)) :=
  theorem1_3_of_crossoverLaw_upper_and_rationalSheet D F R mD mF mR hLaw
    (robinWallUpperTightness_of_stoppedBridgeDomination F mF hLaw hWall
      (robinUnboundStoppedBridgeDomination_of_softResampling hGibbs))
    σ hRat β μ hβ₀ hβ hμ

/-- The compact-open weak limit is independent of the continuous extension
outside the expanding admissible sets, when the extensions agree almost
surely on each compact at sufficiently large physical times. -/
theorem tendstoInDistribution_bulk_of_eventually_agree_on_compacts
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {L : Ω → C(SHEEndpointDomain univ,ℝ)}
    {X Y : Ioi (0 : ℝ) → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ)}
    (hY : TendstoInDistribution Y atTop L (fun _ ↦ whiteNoiseLaw) ν)
    (mX : ∀ T, Measurable (X T)) (mY : ∀ T, Measurable (Y T))
    (hAgree : ∀ K : Set (SHEEndpointDomain univ), IsCompact K →
      ∀ᶠ T in atTop, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e ∈ K, X T ω e = Y T ω e) :
    TendstoInDistribution X atTop L (fun _ ↦ whiteNoiseLaw) ν := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  refine tendstoInDistribution_of_sequences (fun T ↦ (mX T).aemeasurable) hY.aemeasurable_limit ?_
  intro s hs
  let : ∀ n : ℕ, IsProbabilityMeasure (((fun _ : Ioi (0 : ℝ) ↦ whiteNoiseLaw) ∘ s) n) :=
    fun _ ↦ inferInstanceAs (IsProbabilityMeasure whiteNoiseLaw)
  have hY' : TendstoInDistribution (Y ∘ s) atTop L (fun _ ↦ whiteNoiseLaw) ν :=
    ⟨fun n ↦ (mY (s n)).aemeasurable,hY.aemeasurable_limit,hY.tendsto.comp hs⟩
  refine tendstoInDistribution_of_compactOpen_close hY' (fun n ↦ mX (s n)) (fun n ↦ mY (s n)) ?_
  intro K hK ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [hs.eventually (hAgree K hK)] with n hn
  symm
  refine measure_mono_null ?_ (ae_iff.mp hn)
  rintro ω ⟨e,he,hε'⟩ hEq
  have heq : (X ∘ s) n ω e = (Y ∘ s) n ω e := hEq e he
  rw [heq,sub_self,abs_zero] at hε'
  exact (not_le_of_gt hε) hε' 

end HalfSpaceKPZ.Polymer
