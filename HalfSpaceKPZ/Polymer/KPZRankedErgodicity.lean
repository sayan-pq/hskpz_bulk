module

public import HalfSpaceKPZ.Polymer.KPZRankedShiftExterior
public import HalfSpaceKPZ.Polymer.KPZRankedClusterTopErgodicity
public import Mathlib.Analysis.Convex.Extreme
import HalfSpaceKPZ.Polymer.KPZHardRankedRecognition
import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromInitialProfiles
import Mathlib.Dynamics.Ergodic.Extreme

/-! # The full rank path is ergodic when its restored top is ergodic -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

private theorem restrict_compProd_fst_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
    {U : Set X} (mU : MeasurableSet U) :
    (μ.compProd K).restrict (Prod.fst ⁻¹' U) = (μ.restrict U).compProd K := by
  ext V mV
  rw [Measure.restrict_apply mV,Measure.compProd_apply (mV.inter (measurable_fst mU)),
    Measure.compProd_apply mV,← lintegral_indicator mU]
  congr 1
  funext x
  by_cases hx : x ∈ U
  · have hE : Prod.mk x ⁻¹' (V ∩ Prod.fst ⁻¹' U) = Prod.mk x ⁻¹' V := by
      ext y
      simp [hx]
    rw [hE,indicator_of_mem hx]
  · have hE : Prod.mk x ⁻¹' (V ∩ Prod.fst ⁻¹' U) = ∅ := by
      ext y
      simp [hx]
    rw [hE,measure_empty,indicator_of_notMem hx]

/-- Conditioning on an event read from the full exterior preserves
a window's hard Gibbs resampling law. -/
theorem kpzHardGibbs_window_cond_of_exterior_ae (μ : Measure (ℕ → C(ℝ,ℝ))) [IsProbabilityMeasure μ]
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    {S : Set (ℕ → C(ℝ,ℝ))} {U : Set (OYSpatialTopBlockExterior m a T)}
    (mU : MeasurableSet U)
    (hU : oySpatialTopBlockExterior m a T ⁻¹' U =ᵐ[μ] S)
    (h : let E := oySpatialTopBlockExterior m a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.map E).compProd (kpzHardKernel m a hT)) :
    let E := oySpatialTopBlockExterior m a T
    (μ[|S]).map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
      ((μ[|S]).map E).compProd (kpzHardKernel m a hT) := by
  intro E
  let I := oySpatialTopBlockWindow m a T
  let J (f : Paths) := (E f,I f)
  let K := kpzHardKernel m a hT
  change (μ[|S]).map J = ((μ[|S]).map E).compProd K
  have mE := measurable_oySpatialTopBlockExterior m a T
  have mI := (continuous_oySpatialTopBlockWindow m a T).measurable
  have mJ : Measurable J := mE.prodMk mI
  have hJ : (μ.restrict S).map J = (μ.map J).restrict (Prod.fst ⁻¹' U) := by
    rw [Measure.restrict_map mJ (measurable_fst mU)]
    change (μ.restrict S).map J = (μ.restrict (E ⁻¹' U)).map J
    rw [Measure.restrict_congr_set hU]
  have hE : (μ.restrict S).map E = (μ.map E).restrict U := by
    rw [Measure.restrict_map mE mU,Measure.restrict_congr_set hU]
  rw [ProbabilityTheory.cond,Measure.map_smul _ mJ.aemeasurable,Measure.map_smul _ mE.aemeasurable,
    Measure.compProd_smul_left,hJ,hE,h,
    restrict_compProd_fst_preimage (μ.map E) K mU]

private theorem cond_measurePreserving_of_invariant {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {P : X → X} (hPres : MeasurePreserving P μ μ)
    {S : Set X} (mS : MeasurableSet S) (hInv : P ⁻¹' S = S) :
    MeasurePreserving P μ[|S] μ[|S] := by
  refine ⟨hPres.measurable,?_⟩
  have h := (hPres.restrict_preimage mS).map_eq
  rw [hInv] at h
  rw [ProbabilityTheory.cond,Measure.map_smul _ hPres.measurable.aemeasurable,h]

private theorem kpzRankedRestoredTopCurve_parabolicShift (b : ℝ) :
    spatialPathShift b ∘ kpzRankedRestoredTopCurve 0 =
      kpzRankedRestoredTopCurve 0 ∘ kpzRankedParabolicShift b := by
  funext f
  ext x
  change f 0 (x+b+0)+(x+b+0)^2 =
    f 0 (x+0+b)+(x+0+b)^2-(x+0)^2+(x+0)^2
  rw [add_zero,add_zero,sub_add_cancel]

/-- A strictly ordered hard Gibbs law with stationary restoration is
ergodic at all ranks if its restored top law is ergodic. -/
theorem ergodic_kpzRankedParabolicShift_of_top_ergodic
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {b : ℝ} (hb : b ≠ 0)
    (hPres : MeasurePreserving (kpzRankedParabolicShift b) μ.toMeasure μ.toMeasure)
    (hOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hTop : Ergodic (spatialPathShift b) (μ.map (kpzRankedRestoredTopCurve 0)).toMeasure) :
    Ergodic (kpzRankedParabolicShift b) μ.toMeasure := by
  refine Ergodic.of_preimage_eq hPres ?_
  intro S mS hInv
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hS : μ.toMeasure S = 0
  · exact Or.inr (by simpa [ae_iff] using hS)
  let ν₀ := μ.toMeasure[|S]
  let hν : IsProbabilityMeasure ν₀ := cond_isProbabilityMeasure hS
  let ν : ProbabilityMeasure Paths := @Measure.toProbabilityMeasure _ _ ν₀ hν
  have hνpres : MeasurePreserving (kpzRankedParabolicShift b) ν.toMeasure ν.toMeasure :=
    cond_measurePreserving_of_invariant hPres mS hInv
  have hνac : ν.toMeasure ≪ μ.toMeasure :=
    Measure.absolutelyContinuous_restrict.smul_left _
  have hνOrd (x : ℝ) : ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i x) := hνac.ae_le (hOrder x)
  have hνGibbs (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
      let E := oySpatialTopBlockExterior m a T
      ν.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (ν.toMeasure.map E).compProd (kpzHardKernel m a hT) := by
    obtain ⟨U,mU,hU⟩ := exists_exterior_preimage_ae_eq_of_kpzRankedParabolicShift_invariant
      μ hb hPres mS hInv m a T
    exact kpzHardGibbs_window_cond_of_exterior_ae μ.toMeasure m a hT mU hU (hGibbs m a T hT)
  let R := kpzRankedRestoredTopCurve 0
  let P := kpzRankedParabolicShift b
  let W := spatialPathShift b
  let νR := ν.toMeasure.map R
  let μR := μ.toMeasure.map R
  have mR : Measurable R := (continuous_kpzRankedRestoredTopCurve 0).measurable
  have mW : Measurable W := (continuous_spatialPathShift b).measurable
  let _ : IsProbabilityMeasure νR := (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure μR := (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).2 inferInstance
  have hW : MeasurePreserving W νR νR := by
    refine ⟨mW,?_⟩
    change (ν.toMeasure.map R).map W = _
    rw [Measure.map_map mW mR,kpzRankedRestoredTopCurve_parabolicShift,
      ← Measure.map_map mR (measurable_kpzRankedParabolicShift b),hνpres.map_eq]
  have hDom : νR ≤ (μ.toMeasure S)⁻¹ • μR := by
    change ((μ.toMeasure[|S]).map R) ≤ (μ.toMeasure S)⁻¹ • μ.toMeasure.map R
    rw [ProbabilityTheory.cond,Measure.map_smul _ mR.aemeasurable]
    intro A
    simp only [smul_apply,smul_eq_mul]
    exact mul_le_mul' le_rfl ((Measure.map_mono Measure.restrict_le_self mR) A)
  have hAc : νR ≪ μR := (Measure.absolutelyContinuous_of_le hDom).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hTop' : Ergodic W μR := by
    simpa only [ProbabilityMeasure.toMeasure_map] using hTop
  have hREq := hTop'.eq_of_absolutelyContinuous hW hAc
  let D (g : C(ℝ,ℝ)) : C(ℝ,ℝ) := ⟨fun x ↦ g x-x^2,by fun_prop⟩
  have mD : Measurable D := ContinuousMap.measurable_iff_eval.mpr fun x ↦
    (ContinuousMap.measurable_eval x).sub_const (x^2)
  have hDR : D ∘ R = fun f : Paths ↦ f 0 := by
    funext f
    ext x
    change f 0 (x+0)+(x+0)^2-x^2 = f 0 x
    simp
  have he := congrArg (fun ξ : Measure C(ℝ,ℝ) ↦ ξ.map D) hREq
  change (ν.toMeasure.map R).map D = (μ.toMeasure.map R).map D at he
  rw [Measure.map_map mD mR,Measure.map_map mD mR,hDR] at he
  have hEqual := eq_of_topCurveLaw_of_kpzHardGibbs hνOrd hOrder hνGibbs hGibbs he
  exact Or.inl (hEqual ▸ ae_cond_mem mS)

/-- Every nonzero shift of the full ranked parabolic cluster law is
ergodic, equivalently every nonzero shift of its restored ensemble is. -/
theorem ergodic_kpzRankedParabolicShift_cluster
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (hOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    {b : ℝ} (hb : b ≠ 0) : Ergodic (kpzRankedParabolicShift b) μ.toMeasure :=
  ergodic_kpzRankedParabolicShift_of_top_ergodic μ hb
    (measurePreserving_kpzRankedParabolicShift_of_restoredStationary μ
      (map_oyLargeDurationRankedProbabilityLaw_cluster_spatial_shift τ hτ G hμ b))
    hOrder hGibbs (ergodic_spatialPathShift_cluster_top F mF hLaw τ hτ hScale G hμ hb)


/-- Spatial translation acting on all curves in stationary coordinates. -/
def rankedSpatialShift (b : ℝ) (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  spatialPathShift b (f i)

/-- The full countable restored law of every actual ranked cluster is
ergodic under each nonzero spatial translation. -/
theorem ergodic_rankedSpatialShift_cluster
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    {b : ℝ} (hb : b ≠ 0) :
    Ergodic (rankedSpatialShift b) (μ.map (kpzRestoredRankedPathShift 0)).toMeasure := by
  obtain ⟨hOrd,hGibbs⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  have hP := ergodic_kpzRankedParabolicShift_cluster F mF (fullSHEAiryCrossoverLaw F)
    τ hτ hScale G hμ (fun x ↦ hOrd.mono fun _ h ↦ h x) hGibbs hb
  let R := kpzRestoredRankedPathShift 0
  have mR : Measurable R := (continuous_kpzRestoredRankedPathShift 0).measurable
  have mW : Measurable (rankedSpatialShift b) := Measurable.of_eval fun i ↦
    (continuous_spatialPathShift b).measurable.comp
      (measurable_pi_apply (X := fun _ : ℕ ↦ C(ℝ,ℝ)) i)
  have hSemi : Function.Semiconj R (kpzRankedParabolicShift b) (rankedSpatialShift b) := by
    intro f
    funext i
    ext x
    change f i (x+0+b)+(x+0+b)^2-(x+0)^2+(x+0)^2 =
      f i ((x+b)+0)+((x+b)+0)^2
    simp
  rw [ProbabilityMeasure.toMeasure_map]
  exact (mR.measurePreserving μ.toMeasure).ergodic_of_ergodic_semiconj hP mW hSemi


/-- No actual restored cluster admits a nontrivial stationary mixture
for any prescribed nonzero spatial translation. -/
theorem mem_extremePoints_cluster_restored_of_shift
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    {b : ℝ} (hb : b ≠ 0) :
    (μ.map (kpzRestoredRankedPathShift 0)).toMeasure ∈ extremePoints ℝ≥0∞
      {ν | MeasurePreserving (rankedSpatialShift b) ν ν ∧ IsProbabilityMeasure ν} :=
  (ergodic_rankedSpatialShift_cluster F mF τ hτ hScale G hμ hb).mem_extremePoints

end HalfSpaceKPZ.Polymer
