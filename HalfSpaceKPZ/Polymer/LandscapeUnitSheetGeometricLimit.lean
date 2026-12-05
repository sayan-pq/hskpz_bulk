module

public import HalfSpaceKPZ.Polymer.AirySheetEmpiricalUniqueness
public import HalfSpaceKPZ.Polymer.LandscapeSheetIdentification
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetShift
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Limits identified by geometric couplings with the Airy ensemble -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_measurable_landscapeUnitSHE
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) {T : ℝ} (hT : 0 < T) :
    ∃ Y : (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ), Measurable Y ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y ω w =
        landscapeSHEHeight Z hT ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω := by
  obtain ⟨X,mX,hX⟩ := exists_measurable_landscapeSHEHeight Z mZ hT
  refine ⟨landscapeTimeSheet (zero_lt_one : (0:ℝ)<1) ∘ X,
    (continuous_landscapeTimeSheet _).measurable.comp mX,?_⟩
  filter_upwards [hX] with ω hω
  exact fun w ↦ hω ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩

/-- The stochastic coupling input for the geometric identification of
unit-time limits. The diagonal stationarity of the limit is automatic. -/
@[expose] def LandscapeUnitSheetGeometricCouplings (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (ν : Measure (ℕ → C(ℝ,ℝ))) : Prop :=
  ∀ (T : ℕ → ℝ) (hT : ∀ n, 0 < T n), Tendsto T atTop atTop →
    ∀ (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)), (∀ n, Measurable (Y n)) →
      (∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
        landscapeSHEHeight Z (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) →
      ∀ σ : ProbabilityMeasure C(ℝ × ℝ,ℝ),
        TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) σ.toMeasure →
        ∃ π : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)),
          π.toMeasure.map Prod.fst = ν ∧ π.toMeasure.map Prod.snd = σ.toMeasure ∧
          ∀ᵐ p ∂π.toMeasure, IsAirySheetLastPassagePair p.1 p.2

private noncomputable def unitSHEProbabilityLaw
    (Y : (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : Measurable Y) : ProbabilityMeasure C(ℝ × ℝ,ℝ) :=
  ⟨whiteNoiseLaw.map Y,(Measure.isProbabilityMeasure_map_iff mY.aemeasurable).mpr inferInstance⟩

private theorem unitSHE_tendstoInDistribution_of_laws
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (h : Tendsto (fun n ↦ unitSHEProbabilityLaw (Y n) (mY n)) atTop (𝓝 σ)) :
    TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) σ.toMeasure := by
  refine ⟨fun n ↦ (mY n).aemeasurable,measurable_id.aemeasurable,?_⟩
  have hσ : (σ.toMeasure.map id).toProbabilityMeasure = σ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  rw [hσ]
  simpa only [unitSHEProbabilityLaw,Measure.toProbabilityMeasure] using h

private theorem isCompact_closure_unitSHELaws
    {Z : ContinuousSHEVersion fullSHEKernelBound univ}
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight Z (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) :
    IsCompact (closure (range fun n ↦ unitSHEProbabilityLaw (Y n) (mY n))) := by
  apply isCompact_closure_of_isTightMeasureSet
  convert isTightMeasureSet_landscapeUnitSheet_of_crossoverLaw Z mZ hLaw T hT hScale Y hY using 1
  ext ρ
  constructor
  · rintro ⟨q,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    exact ⟨unitSHEProbabilityLaw (Y n) (mY n),mem_range_self n,rfl⟩

/-- If every unit-time scaling limit admits the geometric coupling with
the same Airy ensemble, one subsequential limit constructs the canonical
sheet law and empirical uniqueness identifies every other limit. -/
theorem exists_landscapeUnitSheetLimit_of_geometricCouplings
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    {ν : Measure (ℕ → C(ℝ,ℝ))}
    (hTop : ν.map stationaryTopLineOfParabolicEnsemble = airyTopLineProcessLaw)
    (hJoint : LandscapeUnitSheetGeometricCouplings Z ν) :
    ∃ σ : ProbabilityMeasure C(ℝ × ℝ,ℝ),
      IsParabolicAirySheetLawRelativeTo ν σ.toMeasure ∧ LandscapeUnitSheetLimit Z σ := by
  have hSubsequence (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
      (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
      (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
        landscapeSHEHeight Z (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
      (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (h : Tendsto (fun n ↦ unitSHEProbabilityLaw (Y (φ n)) (mY (φ n))) atTop (𝓝 σ)) :
      IsParabolicAirySheetLawRelativeTo ν σ.toMeasure := by
    let hConv := unitSHE_tendstoInDistribution_of_laws (Y ∘ φ) (fun n ↦ mY (φ n)) σ h
    refine ⟨map_airySheetDiagonalShift_of_unitSHE_tendsto Z (T ∘ φ) (fun n ↦ hT (φ n))
      (Y ∘ φ) (fun n ↦ mY (φ n)) (fun n ↦ hY (φ n)) σ hConv,
      hJoint (T ∘ φ) (fun n ↦ hT (φ n)) (hScale.comp hφ.tendsto_atTop)
        (Y ∘ φ) (fun n ↦ mY (φ n)) (fun n ↦ hY (φ n)) σ hConv⟩
  let T₀ (n : ℕ) := (n:ℝ)+1
  have hT₀ (n : ℕ) : 0 < T₀ n := by unfold T₀; positivity
  have hScale₀ : Tendsto T₀ atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose Y₀ mY₀ hY₀ using fun n ↦ exists_measurable_landscapeUnitSHE Z mZ (hT₀ n)
  obtain ⟨σ,_,φ,hφ,hσ⟩ := (isCompact_closure_unitSHELaws mZ hLaw T₀ hT₀ hScale₀ Y₀ mY₀ hY₀).tendsto_subseq
    (fun n ↦ subset_closure (mem_range_self n))
  have hσGeo := hSubsequence T₀ hT₀ hScale₀ Y₀ mY₀ hY₀ σ φ hφ hσ
  refine ⟨σ,hσGeo,?_⟩
  intro T hT hScale Y mY hY
  apply unitSHE_tendstoInDistribution_of_laws Y mY σ
  apply (isCompact_closure_unitSHELaws mZ hLaw T hT hScale Y mY hY).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n))
  intro τ _ hτ
  obtain ⟨ψ,hψ,hConv⟩ := hτ.tendsto_subseq
  exact parabolicAirySheetLaw_unique_of_topLineLaw
    (hSubsequence T hT hScale Y mY hY τ ψ hψ hConv) hσGeo hTop

/-- Compact-open convergence of the actual sheet supplies the exact
joint evaluation convergence at every rational grid. -/
theorem landscapeUnitSheetRationalLimit_of_sheetLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (h : LandscapeUnitSheetLimit Z σ) : LandscapeUnitSheetRationalLimit Z σ := by
  unfold LandscapeUnitSheetRationalLimit
  intro T hT hScale k q
  choose Y mY hY using fun n ↦ exists_measurable_landscapeUnitSHE Z mZ (hT n)
  apply ((h T hT hScale Y mY hY).continuous_comp (continuous_landscapeVectorEval (landscapeRationalPoint ∘ q))).congr
    _ EventuallyEq.rfl
  intro n
  filter_upwards [hY n] with ω hω
  exact funext fun i ↦ hω (landscapeRationalPoint (q i))

end HalfSpaceKPZ.Polymer
