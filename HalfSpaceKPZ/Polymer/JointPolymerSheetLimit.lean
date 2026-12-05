module

public import HalfSpaceKPZ.Polymer.JointPolymerInterpolation
public import HalfSpaceKPZ.Polymer.CompactOpenChartLawTightness
public import HalfSpaceKPZ.Probability.PathProductLaws
import HalfSpaceKPZ.Probability.SHEContinuousComposition

/-! # Reduction of the mixed sheet limit to individual tightness -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The allowed endpoint positions for a polymer on the line or half-line. -/
@[expose] def polymerSheetSpatialDomain (kind : WalkKind) : Set ℝ :=
  match kind with
  | .full => univ
  | .killed | .reflected => Ici 0

theorem mem_polymerSheetSpatialDomain {kind : WalkKind} {x : ℝ}
    (hx : x ∈ polymerSheetSpatialDomain kind) : walkSpatialDomain kind x := by
  cases kind
  · exact Or.inl rfl
  · exact Or.inr hx
  · exact Or.inr hx

abbrev PolymerSheetEndpoint (kind : WalkKind) :=
  SHEEndpointDomain (polymerSheetSpatialDomain kind)

instance (kind : WalkKind) : LocallyCompactSpace (PolymerSheetEndpoint kind) := by
  have hS : IsClosed (polymerSheetSpatialDomain kind) := by
    cases kind
    · exact isClosed_univ
    · exact isClosed_Ici
    · exact isClosed_Ici
  apply IsLocallyClosed.locallyCompactSpace
  have hEq : PolymerSheetEndpoint kind =
    ((fun p : SpaceTime × SpaceTime ↦ p.1.1) ⁻¹' polymerSheetSpatialDomain kind ∩
      (fun p : SpaceTime × SpaceTime ↦ p.2.1) ⁻¹' polymerSheetSpatialDomain kind) ∩
      {p | p.1.2 < p.2.2} := by ext p; exact and_assoc.symm
  rw [hEq]
  exact ((hS.preimage continuous_fst.fst).isLocallyClosed.inter
    (hS.preimage continuous_snd.fst).isLocallyClosed).inter
    (isOpen_lt continuous_fst.snd continuous_snd.snd).isLocallyClosed

/-- The interpolated lattice partition as a continuous sheet. -/
@[expose] noncomputable def logGammaPolymerSheet (N : ℕ) (kind : WalkKind) (α : ℝ)
    (ω : Environment) : C(PolymerSheetEndpoint kind,ℝ) :=
  ⟨fun e ↦ interpolatedLogGammaPartition N kind α e.val.1 e.val.2 ω,
    (continuous_interpolatedLogGammaPartition N kind α ω).comp continuous_subtypeVal⟩

theorem measurable_logGammaPolymerSheet (N : ℕ) (kind : WalkKind) (α : ℝ) :
    Measurable (logGammaPolymerSheet N kind α) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro e
  change Measurable (fun ω ↦ interpolatedLogGammaPartition N kind α e.val.1 e.val.2 ω)
  unfold interpolatedLogGammaPartition
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    (measurable_normalizedLogGammaPartition N kind α _ _)

@[expose] noncomputable def polymerSheetEvaluationInput (kind : WalkKind) (α : ℝ)
    (e : PolymerSheetEndpoint kind) : WalkLimitInput where
  kind := kind
  alpha := α
  p N := approximateEvenSite N e.val.1
  q N := approximateEvenSite N e.val.2
  a := e.val.1
  b := e.val.2
  time_lt := e.property.2.2
  start_limit := tendsto_scaled_approximateEvenSite _
  end_limit := tendsto_scaled_approximateEvenSite _
  start_domain := mem_polymerSheetSpatialDomain e.property.1
  end_domain := mem_polymerSheetSpatialDomain e.property.2.1
  lattice_domain := by
    have step (a : ℝ × ℝ) (ha : a.1 ∈ polymerSheetSpatialDomain kind) (N : ℕ) :
        walkSpatialDomain kind (position (approximateEvenSite N a)) := by
      rcases mem_polymerSheetSpatialDomain ha with h|h
      · exact Or.inl h
      · exact Or.inr (position_approximateEvenSite_nonneg N h)
    exact Eventually.of_forall fun N ↦ ⟨step _ e.property.1 N,step _ e.property.2.1 N⟩

/-- Given tightness of each interpolated marginal law, the joint compact-open
limit in (2.8) follows with the same driving white noise in every component.
The tightening estimates for the actual lattice fields are a separate premise. -/
theorem tendstoInDistribution_jointLogGammaPolymerSheet_of_tight
    {I : Type*} [Fintype I] (kind : I → WalkKind) (α : I → ℝ)
    (R : ∀ i, ContinuousSHEVersion (walkModelKernelBound (kind i) (α i))
      (polymerSheetSpatialDomain (kind i)))
    (mR : ∀ i, Measurable (Function.uncurry (R i).kernel))
    (cR : ∀ i ω, Continuous (fun e ↦ (R i).kernel e ω))
    (hTight : ∀ i, IsTightMeasureSet (range fun N : ℕ ↦
      (environmentLaw (latticeTheta N)).map (logGammaPolymerSheet N (kind i) (α i)))) :
    TendstoInDistribution (fun N ω i ↦ logGammaPolymerSheet N (kind i) (α i) ω) atTop
      (fun ω i ↦ (⟨fun e ↦ (R i).kernel e ω,cR i ω⟩ : C(PolymerSheetEndpoint (kind i),ℝ)))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  classical
  let X N (ω : Environment) i := logGammaPolymerSheet N (kind i) (α i) ω
  let Y (ω : NoiseTests → ℝ) (i : I) : C(PolymerSheetEndpoint (kind i),ℝ) := ⟨_,cR i ω⟩
  have mX (N : ℕ) : Measurable (X N) := Measurable.of_eval fun i ↦ measurable_logGammaPolymerSheet _ _ _
  have mY : Measurable Y := Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun e ↦
    (mR i).comp (measurable_const.prodMk measurable_id)
  let μ (N : ℕ) := ((environmentLaw (latticeTheta N)).map (X N)).toProbabilityMeasure
  let ν := (whiteNoiseLaw.map Y).toProbabilityMeasure
  refine ⟨fun N ↦ (mX N).aemeasurable,mY.aemeasurable,?_⟩
  change Tendsto μ atTop (𝓝 ν)
  apply tendsto_pathProductLaw_of_isTightMeasureSet_of_map_finset_tendsto
  · apply isTightMeasureSet_pi_of_coordinate (fun N ↦ (environmentLaw (latticeTheta N)).map (X N))
    intro i
    simpa only [Measure.map_map (measurable_pi_apply i) (mX _),Function.comp_def,X] using hTight i
  · intro s
    let d (e : s) := polymerSheetEvaluationInput (kind e.val.1) (α e.val.1) e.val.2
    let E := s.restrict ∘ pathProductEvaluation (D := fun i ↦ PolymerSheetEndpoint (kind i))
    have mE : Measurable E := s.measurable_restrict.comp measurable_pathProductEvaluation
    have he (e : s) : ∀ᵐ ω ∂whiteNoiseLaw, (d e).she ω = E (Y ω) e :=
      (R e.val.1).ae_eq e.val.2
    have hY : (fun ω i ↦ (d i).she ω) =ᵐ[whiteNoiseLaw] E ∘ Y :=
      (ae_all_iff.mpr he).mono fun _ hω ↦ funext hω
    have h := (tendstoInDistribution_jointInterpolatedLogGammaPolymer d).congr
      (Y := fun N ↦ E ∘ X N) (fun N ↦ ae_eq_refl _) hY
    convert h.tendsto using 2
    · rename_i N
      apply Subtype.ext
      change ((environmentLaw (latticeTheta N)).map (X N)).map E = _
      exact Measure.map_map mE (mX N)
    · apply Subtype.ext
      change (whiteNoiseLaw.map Y).map E = _
      exact Measure.map_map mE mY

/-- Marginal tightness alone yields the mixed sheet limit. The continuous
versions can be chosen on the common white-noise probability space. -/
theorem exists_jointLogGammaPolymerSheetLimit_of_tight
    {I : Type*} [Fintype I] (kind : I → WalkKind) (α : I → ℝ)
    (hTight : ∀ i, IsTightMeasureSet (range fun N : ℕ ↦
      (environmentLaw (latticeTheta N)).map (logGammaPolymerSheet N (kind i) (α i)))) :
    ∃ (R : ∀ i, ContinuousSHEVersion (walkModelKernelBound (kind i) (α i))
        (polymerSheetSpatialDomain (kind i)))
      (cR : ∀ i ω, Continuous (fun e ↦ (R i).kernel e ω)),
      TendstoInDistribution (fun N ω i ↦ logGammaPolymerSheet N (kind i) (α i) ω) atTop
        (fun ω i ↦ (⟨fun e ↦ (R i).kernel e ω,cR i ω⟩ : C(PolymerSheetEndpoint (kind i),ℝ)))
        (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  have h (k : WalkKind) (a : ℝ) : Nonempty
      (ContinuousSHEVersion (walkModelKernelBound k a) (polymerSheetSpatialDomain k)) := by
    cases k
    · exact nonempty_continuousSHEVersion_full
    · exact nonempty_continuousSHEVersion_dirichlet
    · exact nonempty_continuousSHEVersion_robin a
  choose R mR cR _ using fun i ↦ (h (kind i) (α i)).some.exists_jointlyMeasurable
  exact ⟨R,cR,tendstoInDistribution_jointLogGammaPolymerSheet_of_tight kind α R mR cR hTight⟩

end HalfSpaceKPZ.Polymer
