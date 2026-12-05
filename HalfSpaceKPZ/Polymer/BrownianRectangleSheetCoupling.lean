module

public import HalfSpaceKPZ.Polymer.BrownianRectangleSheetTightness
import HalfSpaceKPZ.Polymer.AiryEntranceDirectionalGrowth
import HalfSpaceKPZ.Polymer.AiryTopLineNormalization
import HalfSpaceKPZ.Probability.PathLaws
public import HalfSpaceKPZ.Polymer.BrownianRectangleNeighborBrackets
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # A same-environment Brownian rectangle limit with a canonical Airy marginal -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

abbrev RectangleRankedPaths := ℕ → C(ℝ,ℝ)
abbrev RectangleSheetPaths := C(ℝ×ℝ,ℝ)

@[expose] def standardBrownianRectanglePair (n : ℕ) (p : ℕ → C(ℝ≥0,ℝ)) :
    RectangleRankedPaths × RectangleSheetPaths :=
  (standardBrownianRectangleRanked n p,standardBrownianRectangleSheet n p)

theorem measurable_standardBrownianRectanglePair (n : ℕ) :
    Measurable (standardBrownianRectanglePair n) :=
  (measurable_standardBrownianRectangleRanked n).prodMk
    (measurable_standardBrownianRectangleSheet n)

/-- The actual ranked melon and full two-variable rectangle computed using
a common family of Brownian drivers. -/
@[expose] def standardBrownianRectangleJointLaw (n : ℕ) :
    ProbabilityMeasure (RectangleRankedPaths × RectangleSheetPaths) :=
  ⟨brownianMelonDriverLaw.map (standardBrownianRectanglePair n),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_standardBrownianRectanglePair n).aemeasurable).mpr inferInstance⟩

theorem standardBrownianRectangleJointLaw_fst (n : ℕ) :
    (standardBrownianRectangleJointLaw n).map Prod.fst = standardAiryEdgeBrownianMelonLaw n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (brownianMelonDriverLaw.map (standardBrownianRectanglePair n)).map Prod.fst = _
  rw [Measure.map_map measurable_fst (measurable_standardBrownianRectanglePair n)]
  exact map_standardBrownianRectangleRanked n

theorem standardBrownianRectangleJointLaw_snd (n : ℕ) :
    (standardBrownianRectangleJointLaw n).map Prod.snd = standardBrownianRectangleSheetLaw n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (brownianMelonDriverLaw.map (standardBrownianRectanglePair n)).map Prod.snd =
    brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)
  rw [Measure.map_map measurable_snd (measurable_standardBrownianRectanglePair n)]
  rfl

theorem ae_standardBrownianRectangleJointLaw_row (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∀ᵐ p ∂(standardBrownianRectangleJointLaw n).toMeasure,
      ∀ y ≥ standardAiryEdgeBrownianSource x n,
        p.2 (x,y) = standardBrownianRectangleEndpointPath x n p.1 y := by
  change ∀ᵐ q ∂brownianMelonDriverLaw.map (standardBrownianRectanglePair n), _
  let A : Set (RectangleRankedPaths × RectangleSheetPaths) := {p | ∀ y ≥ standardAiryEdgeBrownianSource x n,
    p.2 (x,y) = standardBrownianRectangleEndpointPath x n p.1 y}
  have cA : IsClosed A := by
    have he : A = ⋂ y : {y : ℝ // standardAiryEdgeBrownianSource x n ≤ y},
        {p : RectangleRankedPaths × RectangleSheetPaths |
          p.2 (x,y.val) = standardBrownianRectangleEndpointPath x n p.1 y.val} := by
      ext p
      exact ⟨fun h ↦ mem_iInter.mpr fun y ↦ h y.val y.property,
        fun h y hy ↦ mem_iInter.mp h ⟨y,hy⟩⟩
    rw [he]
    apply isClosed_iInter
    intro y
    exact isClosed_eq ((continuous_eval_const _).comp continuous_snd)
      ((continuous_eval_const _).comp ((continuous_standardBrownianRectangleEndpointPath x n).comp continuous_fst))
  refine (ae_map_iff (p := fun p ↦ p ∈ A) (measurable_standardBrownianRectanglePair n).aemeasurable
    cA.measurableSet).mpr ?_
  exact Eventually.of_forall fun p y hy ↦ standardBrownianRectangleSheet_apply_of_posSource n p hx hy

theorem isTightMeasureSet_standardBrownianRectangleJointLaw :
    IsTightMeasureSet (range fun n ↦ (standardBrownianRectangleJointLaw n).toMeasure) := by
  apply IsTightMeasureSet.prodMk
  · rw [← range_comp]
    change IsTightMeasureSet (range fun n ↦ ((standardBrownianRectangleJointLaw n).map Prod.fst).toMeasure)
    simp_rw [standardBrownianRectangleJointLaw_fst]
    have h := tendsto_standardAiryEdgeBrownianMelonLaw.isCompact_insert_range
    have hCpt : IsCompact (closure (range standardAiryEdgeBrownianMelonLaw)) :=
      h.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) h.isClosed)
    let := TopologicalSpace.upgradeIsCompletelyMetrizable RectangleRankedPaths
    convert isTightMeasureSet_of_isCompact_closure hCpt using 1
    ext p
    exact ⟨fun ⟨n,h⟩ ↦ ⟨standardAiryEdgeBrownianMelonLaw n,mem_range_self n,h⟩,
      fun ⟨_,⟨n,rfl⟩,h⟩ ↦ ⟨n,h⟩⟩
  · rw [← range_comp]
    change IsTightMeasureSet (range fun n ↦ ((standardBrownianRectangleJointLaw n).map Prod.snd).toMeasure)
    simp_rw [standardBrownianRectangleJointLaw_snd]
    exact isTightMeasureSet_standardBrownianRectangleSheetLaw

private theorem map_parabolicAiryRankedPathLaw_topAtZero :
    parabolicAiryRankedPathLaw.map (fun f : RectangleRankedPaths ↦ f 0 0) =
      gueTracyWidomMeasure := by
  let E (f : ℝ → ℝ) := f 0
  have mE : Measurable E := measurable_pi_apply 0
  have mS : Measurable stationaryTopLineOfParabolicEnsemble := Measurable.of_eval fun y ↦
    ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply (0:ℕ))).add_const _
  have hEq : E ∘ stationaryTopLineOfParabolicEnsemble = fun f ↦ f 0 0 := by
    funext f
    simp [E,stationaryTopLineOfParabolicEnsemble]
  rw [← hEq,← Measure.map_map mE mS,parabolicAiryRankedPathLaw_map_stationaryTopLine]
  exact airyTopLineProcessLaw_map_eval_single 0

/-- A joint weak limit exists for the actual Brownian melon and rectangle
field. Its ranked marginal is canonical, its parabolically centered
one-point distributions are GUE Tracy–Widom, and its increments satisfy the hard neighbor-gap bracket. -/
theorem exists_subseq_standardBrownianRectangleJointLaw :
    ∃ (u : ℕ → ℕ) (π : ProbabilityMeasure (RectangleRankedPaths × RectangleSheetPaths)),
      StrictMono u ∧ Tendsto (standardBrownianRectangleJointLaw ∘ u) atTop (𝓝 π) ∧
      π.map Prod.fst = parabolicAiryRankedPathLaw.toProbabilityMeasure ∧
      (∀ x y : ℝ, π.toMeasure.map (fun p ↦ p.2 (x,y)+(y-x)^2) = gueTracyWidomMeasure) ∧
      LandscapeNeighborGapBracketLaw π.toMeasure Prod.fst Prod.snd := by
  have hCompact : IsCompact (closure (range standardBrownianRectangleJointLaw)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert isTightMeasureSet_standardBrownianRectangleJointLaw using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨standardBrownianRectangleJointLaw n,mem_range_self n,rfl⟩
  obtain ⟨π,_,u,hu,hπ⟩ := hCompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨u,π,hu,hπ,?_,?_,?_⟩
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π hπ continuous_fst
    simp_rw [Function.comp_apply,standardBrownianRectangleJointLaw_fst] at h
    exact tendsto_nhds_unique h (tendsto_standardAiryEdgeBrownianMelonLaw.comp hu.tendsto_atTop)
  · intro x y
    let E (f : RectangleSheetPaths) := f (x,y)
    let E' (p : RectangleRankedPaths × RectangleSheetPaths) := E p.2
    let G (z : ℝ) := z+(y-x)^2
    have cE : Continuous E := continuous_eval_const _
    have cE' : Continuous E' := cE.comp continuous_snd
    have cG : Continuous G := continuous_id.add continuous_const
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π hπ cE'
    have hEq (n : ℕ) : (standardBrownianRectangleJointLaw n).map E' =
        (standardBrownianRectangleSheetLaw n).map E := by
      rw [← standardBrownianRectangleJointLaw_snd]
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map cE.measurable measurable_snd]
      rfl
    simp_rw [Function.comp_apply, hEq] at h
    have he := tendsto_nhds_unique h
      ((tendsto_standardBrownianRectangleSheetLaw_point x y).comp hu.tendsto_atTop)
    have hm := congrArg (fun ν : ProbabilityMeasure ℝ ↦ ν.toMeasure.map G) he
    have cA : Continuous (fun f : RectangleRankedPaths ↦ f 0 (y-x)) :=
      (continuous_eval_const _).comp (continuous_apply _)
    simp only [ProbabilityMeasure.toMeasure_map] at hm
    rw [Measure.map_map cG.measurable cE'.measurable,Measure.map_map cG.measurable cA.measurable] at hm
    exact hm.trans ((map_parabolicAiryRankedPathLaw_add_square_eq_at_zero 0 (y-x)).trans
      map_parabolicAiryRankedPathLaw_topAtZero)

  · exact landscapeNeighborGapBracketLaw_of_brownianRectangle_weakLimit hu.tendsto_atTop hπ
      (fun n x hx ↦ ae_standardBrownianRectangleJointLaw_row (u n) x hx)

/-- Every joint Brownian rectangle cluster puts the zero-source sheet row
on the top curve of the same limiting ranked ensemble. -/
theorem ae_standardBrownianRectangleJointLaw_limit_zeroSource
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {π : ProbabilityMeasure (RectangleRankedPaths × RectangleSheetPaths)}
    (hπ : Tendsto (standardBrownianRectangleJointLaw ∘ u) atTop (𝓝 π)) :
    ∀ᵐ p ∂π.toMeasure, ∀ y : ℝ, p.2 (0,y) = p.1 0 y := by
  let E (y : ℝ) : Set (RectangleRankedPaths × RectangleSheetPaths) :=
    {p | p.2 (0,y) = p.1 0 y}
  have cE (y : ℝ) : IsClosed (E y) :=
    isClosed_eq ((continuous_eval_const _).comp continuous_snd)
      ((continuous_eval_const _).comp ((continuous_apply 0).comp continuous_fst))
  have hZero (y : ℝ) : ∀ᶠ n in atTop, (standardBrownianRectangleJointLaw (u n)).toMeasure (E y)ᶜ = 0 := by
    filter_upwards [((tendsto_standardAiryEdgeBrownianSource 0).comp hu).eventually_le_atBot y] with n hn
    change (brownianMelonDriverLaw.map (standardBrownianRectanglePair (u n))) (E y)ᶜ = 0
    rw [Measure.map_apply (measurable_standardBrownianRectanglePair _) (cE y).measurableSet.compl]
    exact ae_iff.mp (ae_of_all _ fun p ↦ standardBrownianRectangleSheet_zeroSource _ p hn)
  have hAE (q : ℚ) : ∀ᵐ p ∂π.toMeasure, p ∈ E q := by
    refine ae_iff.mpr (le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      hπ (cE q).isOpen_compl).trans ?_) zero_le)
    exact liminf_le_of_frequently_le' ((hZero q).mono fun _ h ↦ h.le).frequently
  filter_upwards [ae_all_iff.mpr hAE] with p hp y
  have c₁ : Continuous (fun z : ℝ ↦ p.2 (0,z)) :=
    p.2.continuous.comp (continuous_const.prodMk continuous_id)
  exact Rat.denseRange_cast.induction_on y (isClosed_eq c₁ (p.1 0).continuous) hp

/-- Every compact-open limit of the actual Brownian rectangle sheets is
invariant under diagonal endpoint translation. -/
theorem map_airySheetDiagonalShift_of_standardBrownianRectangleSheetLaw_tendsto
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {σ : ProbabilityMeasure RectangleSheetPaths}
    (hσ : Tendsto (standardBrownianRectangleSheetLaw ∘ u) atTop (𝓝 σ)) (a : ℝ) :
    σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure := by
  apply measure_eq_of_map_finset_eval_eq
  intro s
  let E (f : RectangleSheetPaths) (i : s) := f i.val
  let H := E ∘ airySheetDiagonalShift a
  have cE : Continuous E := continuous_pi fun _ ↦ continuous_eval_const _
  have cH : Continuous H := cE.comp (continuous_airySheetDiagonalShift a)
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ σ hσ cH
  have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ σ hσ cE
  have hEq : ∀ᶠ n in atTop, (standardBrownianRectangleSheetLaw (u n)).map H =
      (standardBrownianRectangleSheetLaw (u n)).map E :=
    hu.eventually (eventually_map_standardBrownianRectangleSheetLaw_grid_shift (fun i : s ↦ i.val) a)
  have h := tendsto_nhds_unique (h₁.congr' hEq) h₂
  have hM := congrArg ProbabilityMeasure.toMeasure h
  simp only [ProbabilityMeasure.toMeasure_map] at hM
  change (σ.toMeasure.map (airySheetDiagonalShift a)).map E = σ.toMeasure.map E
  rw [Measure.map_map cE.measurable (continuous_airySheetDiagonalShift a).measurable]
  exact hM

/-- The sheet marginal of every same-environment joint limit is
invariant under diagonal translation. -/
theorem map_airySheetDiagonalShift_of_standardBrownianRectangleJointLaw_tendsto
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {π : ProbabilityMeasure (RectangleRankedPaths × RectangleSheetPaths)}
    (hπ : Tendsto (standardBrownianRectangleJointLaw ∘ u) atTop (𝓝 π)) (a : ℝ) :
    (π.toMeasure.map Prod.snd).map (airySheetDiagonalShift a) =
      π.toMeasure.map Prod.snd := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π hπ continuous_snd
  simp_rw [Function.comp_apply,standardBrownianRectangleJointLaw_snd] at h
  simpa only [ProbabilityMeasure.toMeasure_map] using
    map_airySheetDiagonalShift_of_standardBrownianRectangleSheetLaw_tendsto hu h a

/-- Reverse the two endpoint coordinates of a rectangle sheet. -/
@[expose] def brownianRectangleSheetReverse (A : RectangleSheetPaths) : RectangleSheetPaths :=
  A.comp ⟨fun w ↦ (-w.2,-w.1),by fun_prop⟩

theorem continuous_brownianRectangleSheetReverse : Continuous brownianRectangleSheetReverse :=
  ContinuousMap.continuous_precomp _

/-- Brownian rectangle sheet limits retain time-reversal symmetry. -/
theorem map_brownianRectangleSheetReverse_of_standardBrownianRectangleSheetLaw_tendsto
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {σ : ProbabilityMeasure RectangleSheetPaths}
    (hσ : Tendsto (standardBrownianRectangleSheetLaw ∘ u) atTop (𝓝 σ)) :
    σ.toMeasure.map brownianRectangleSheetReverse = σ.toMeasure := by
  apply measure_eq_of_map_finset_eval_eq
  intro s
  let E (f : RectangleSheetPaths) (i : s) := f i.val
  let H := E ∘ brownianRectangleSheetReverse
  have cE : Continuous E := continuous_pi fun _ ↦ continuous_eval_const _
  have cH : Continuous H := cE.comp continuous_brownianRectangleSheetReverse
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ σ hσ cH
  have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ σ hσ cE
  have hEq : ∀ᶠ n in atTop, (standardBrownianRectangleSheetLaw (u n)).map H =
      (standardBrownianRectangleSheetLaw (u n)).map E :=
    hu.eventually (eventually_map_standardBrownianRectangleSheetLaw_grid_reverse (fun i : s ↦ i.val))
  have h := tendsto_nhds_unique (h₁.congr' hEq) h₂
  have hM := congrArg ProbabilityMeasure.toMeasure h
  simp only [ProbabilityMeasure.toMeasure_map] at hM
  change (σ.toMeasure.map brownianRectangleSheetReverse).map E = σ.toMeasure.map E
  rw [Measure.map_map cE.measurable continuous_brownianRectangleSheetReverse.measurable]
  exact hM

end HalfSpaceKPZ.Polymer
