module

public import HalfSpaceKPZ.Polymer.LandscapeFullLimit
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # A path-space landscape law from a unit-time sheet limit -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The exact unit-time compact-open sheet convergence input. -/
@[expose] def LandscapeUnitSheetLimit (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) : Prop :=
  ∀ (T : ℕ → ℝ) (hT : ∀ n, 0 < T n), Tendsto T atTop atTop →
    ∀ (X : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)),
      (∀ n, Measurable (X n)) →
      (∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, X n ω w =
        landscapeSHEHeight Z (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) →
      TendstoInDistribution X atTop id (fun _ => whiteNoiseLaw) (σ : Measure C(ℝ × ℝ,ℝ))

/-- The three path-space law properties with composition at each fixed
deterministic cut. The supremum is finite at every such cut almost surely. -/
structure LandscapeFixedCutLaw (ν : Measure C(SHEEndpointDomain univ,ℝ))
    (σ : Measure C(ℝ × ℝ,ℝ)) : Prop where
  composition : ∀ u : SHECutDomain univ, ∀ᵐ L ∂ν, BddAbove (range (landscapeCutSlice L u)) ∧
    L (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice L u))
  independent : ∀ {n : ℕ} (s t : Fin n → ℝ) (hst : ∀ i, s i < t i),
    Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) →
    iIndepFun (fun i L => landscapeTimeSheet (hst i) L) ν
  sheet : ∀ (s t : ℝ) (hst : s < t),
    ν.map (landscapeTimeSheet hst) = σ.map (landscapeSheetDurationRescale (t-s))

theorem adjacent_landscapeSheets_independent
    {ν : Measure C(SHEEndpointDomain univ,ℝ)} {σ : Measure C(ℝ × ℝ,ℝ)}
    (h : LandscapeFixedCutLaw ν σ) {n : ℕ} (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ) :
    iIndepFun (fun i => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i)))) ν := by
  apply h.independent (fun i => τ i.castSucc) (fun i => τ i.succ) (fun _ => hτ Fin.castSucc_lt_succ)
  intro i j hij
  refine disjoint_left.mpr fun z hi hj => ?_
  rcases lt_or_gt_of_ne hij with hij | hij
  · have hle : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; omega
    exact (not_lt_of_ge (hτ.monotone hle)) (hj.1.trans hi.2)
  · have hle : j.succ ≤ i.castSucc := by change j.val+1 ≤ i.val; omega
    exact (not_lt_of_ge (hτ.monotone hle)) (hi.1.trans hj.2)

/-- The fixed-cut properties determine the entire law on continuous
four-parameter fields. -/
theorem LandscapeFixedCutLaw.measure_eq
    {ν₁ ν₂ : Measure C(SHEEndpointDomain univ,ℝ)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {σ : Measure C(ℝ × ℝ,ℝ)} (h₁ : LandscapeFixedCutLaw ν₁ σ) (h₂ : LandscapeFixedCutLaw ν₂ σ) :
    ν₁ = ν₂ := by
  have h := map_eq_of_landscapeGridComposition id id measurable_id.aemeasurable measurable_id.aemeasurable
    h₁.composition h₂.composition (adjacent_landscapeSheets_independent h₁)
    (adjacent_landscapeSheets_independent h₂)
    (fun s t hst => (h₁.sheet s t hst).trans (h₂.sheet s t hst).symm)
  simpa only [Measure.map_id] using h

/-- A compact-open subsequential limit of the full-space SHE gives a
path-space probability law with the fixed-cut properties. -/
theorem landscapeFixedCutLaw_of_tendstoInDistribution
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hUnit : LandscapeUnitSheetLimit Z σ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ))
    (hLim : TendstoInDistribution X atTop id (fun _ => whiteNoiseLaw)
      (ν : Measure C(SHEEndpointDomain univ,ℝ))) :
    LandscapeFixedCutLaw (ν : Measure C(SHEEndpointDomain univ,ℝ)) (σ : Measure C(ℝ × ℝ,ℝ)) := by
  refine ⟨?_,?_,?_⟩
  · intro u
    exact ae_landscapeMaxComposition_of_tendstoInDistribution Z mZ hLaw T hT hScale X hX id hLim u
  · intro n s t hst hd
    exact iIndepFun_landscapeTimeSheet_of_tendstoInDistribution s t hst hd T hT Z X hX id hLim
  · intro s t hst
    let S (n : ℕ) := T n*(t-s)
    have hS (n : ℕ) : 0 < S n := mul_pos (hT n) (sub_pos.mpr hst)
    have hSgrow : Tendsto S atTop atTop := hScale.atTop_mul_const (sub_pos.mpr hst)
    choose Y mY hY using fun n => exists_measurable_landscapeSHEHeight Z mZ (hS n)
    let Y₀ (n : ℕ) := landscapeTimeSheet (zero_lt_one : (0:ℝ)<1) ∘ Y n
    have mY₀ (n : ℕ) : Measurable (Y₀ n) :=
      (continuous_landscapeTimeSheet zero_lt_one).measurable.comp (mY n)
    have hY₀ (n : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y₀ n ω w =
        landscapeSHEHeight Z (hS n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω :=
      (hY n).mono fun _ h w => h _
    exact map_landscapeTimeSheet_limit_eq_durationRescale Z hst T hT X Y₀ hX hY₀ id hLim id
      (hUnit S hS hSgrow Y₀ mY₀ hY₀)

/-- Conditional on the scalar crossover identity and the unit-time sheet
limit, there exists a unique path-space probability law with the
deterministic-cut landscape characterization. -/
theorem existsUnique_landscapeFixedCutLaw_of_unitSheetLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hUnit : LandscapeUnitSheetLimit Z σ) :
    ∃! ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ),
      LandscapeFixedCutLaw (ν : Measure C(SHEEndpointDomain univ,ℝ)) (σ : Measure C(ℝ × ℝ,ℝ)) := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  let T (n : ℕ) : ℝ := (n:ℝ)+1
  have hT (n : ℕ) : 0 < T n := by unfold T; positivity
  have hScale : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  choose X mX hX using fun n => exists_measurable_landscapeSHEHeight Z mZ (hT n)
  have hTight := isTightMeasureSet_landscapeSHEHeight_of_crossoverLaw Z mZ hLaw T hT hScale X mX hX
  have (n : ℕ) : IsProbabilityMeasure (whiteNoiseLaw.map (X n)) :=
    (Measure.isProbabilityMeasure_map_iff (mX n).aemeasurable).mpr inferInstance
  let ν (n : ℕ) := (whiteNoiseLaw.map (X n)).toProbabilityMeasure
  have hCompact : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext μ
    constructor
    · rintro ⟨v,⟨n,rfl⟩,rfl⟩
      exact ⟨n,Measure.coe_toProbabilityMeasure _⟩
    · rintro ⟨n,rfl⟩
      exact ⟨ν n,mem_range_self n,Measure.coe_toProbabilityMeasure _⟩
  obtain ⟨v,_,ns,hns,hv⟩ := hCompact.tendsto_subseq (x := ν) (fun n => subset_closure (mem_range_self n))
  have : IsProbabilityMeasure (v : Measure C(SHEEndpointDomain univ,ℝ)) := v.property
  have hXd : TendstoInDistribution (fun n => X (ns n)) atTop (id : C(SHEEndpointDomain univ,ℝ) → _)
      (fun _ => whiteNoiseLaw) (v : Measure C(SHEEndpointDomain univ,ℝ)) := by
    refine ⟨fun n => (mX (ns n)).aemeasurable,measurable_id.aemeasurable,?_⟩
    simpa only [ν,Function.comp_def,Measure.map_id,ProbabilityMeasure.toProbabilityMeasure_coe] using hv
  have h := landscapeFixedCutLaw_of_tendstoInDistribution Z mZ hLaw σ hUnit
    (fun n => T (ns n)) (fun n => hT (ns n)) (hScale.comp hns.tendsto_atTop)
    (fun n => X (ns n)) (fun n => hX (ns n)) v hXd
  refine ⟨v,h,?_⟩
  intro v' hv'
  apply Subtype.ext
  exact @LandscapeFixedCutLaw.measure_eq (v' : Measure C(SHEEndpointDomain univ,ℝ))
    (v : Measure C(SHEEndpointDomain univ,ℝ)) v'.property v.property _ hv' h

/-- The full-space scaled heights converge to the uniquely determined
fixed-cut law without a separate target-field hypothesis. -/
theorem exists_tendstoInDistribution_landscapeSHEHeight_fixedCutLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hUnit : LandscapeUnitSheetLimit Z σ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (mX : ∀ n, Measurable (X n)) :
    ∃ ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ),
      LandscapeFixedCutLaw (ν : Measure C(SHEEndpointDomain univ,ℝ)) (σ : Measure C(ℝ × ℝ,ℝ)) ∧
      TendstoInDistribution X atTop id (fun _ => whiteNoiseLaw) (ν : Measure C(SHEEndpointDomain univ,ℝ)) := by
  obtain ⟨ν,hν,_⟩ := existsUnique_landscapeFixedCutLaw_of_unitSheetLimit Z mZ hLaw σ hUnit
  refine ⟨ν,hν,?_⟩
  exact tendstoInDistribution_landscapeSHEHeight_of_crossoverLaw_and_unitSheet Z mZ hLaw id hUnit
    T hT hScale X hX mX id measurable_id.aemeasurable hν.composition
    (adjacent_landscapeSheets_independent hν) hν.sheet

end HalfSpaceKPZ.Polymer
