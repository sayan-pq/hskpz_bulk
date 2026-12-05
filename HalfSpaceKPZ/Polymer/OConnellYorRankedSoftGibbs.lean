module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedPaths
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeWindowKernel
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The finite ranked OY Toda bridge input to top-block Gibbs resampling -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Positive observation times outside the open resampling interval. -/
abbrev OYRankedOutsideTime (a : ℝ) (T : ℝ≥0) :=
  {t : Ioi (0:ℝ) | (t:ℝ) ≤ a ∨ a+(T:ℝ) ≤ (t:ℝ)}

abbrev OYRankedOutside (n : ℕ) (a : ℝ) (T : ℝ≥0) :=
  Fin (n+1) → C(OYRankedOutsideTime a T,ℝ)

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

private instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

private instance outsideLocallyCompact (a : ℝ) (T : ℝ≥0) :
    LocallyCompactSpace (OYRankedOutsideTime a T) :=
  ((isClosed_le continuous_subtypeVal continuous_const).union
    (isClosed_le continuous_const continuous_subtypeVal)).locallyCompactSpace

/-- Read every ranked path outside the open resampling interval. -/
@[expose] def oyRankedOutside (n : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) : OYRankedOutside n a T :=
  fun i ↦ (f i).restrict {t : Ioi (0:ℝ) | (t:ℝ) ≤ a ∨ a+(T:ℝ) ≤ (t:ℝ)}

theorem measurable_oyRankedOutside (n : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (oyRankedOutside n a T) := by
  refine Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  exact (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply i)

/-- Read the same paths on the closed window, translated to start at zero. -/
@[expose] def oyRankedWindow (n : ℕ) {a : ℝ} (ha : 0 < a) (T : ℝ≥0)
    (f : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) : Fin (n+1) → C(Iic T,ℝ) :=
  fun i ↦ (f i).comp ⟨fun t ↦ ⟨a+((t.val:ℝ≥0):ℝ),add_pos_of_pos_of_nonneg ha (by positivity)⟩,by
    fun_prop⟩

theorem measurable_oyRankedWindow (n : ℕ) {a : ℝ} (ha : 0 < a) (T : ℝ≥0) :
    Measurable (oyRankedWindow n ha T) := by
  refine Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  exact (ContinuousMap.measurable_eval (⟨a+((t.val:ℝ≥0):ℝ),
    add_pos_of_pos_of_nonneg ha (by positivity)⟩ : Ioi (0:ℝ))).comp (measurable_pi_apply i)

/-- The endpoint vectors are measurable functions of the exterior state. -/
@[expose] def oyRankedWindowEndpoints (n : ℕ) {a : ℝ} (ha : 0 < a) (T : ℝ≥0)
    (w : OYRankedOutside n a T) : BrownianBridgeEndpointPair (n+1) :=
  (fun i ↦ w i ⟨⟨a,ha⟩,Or.inl le_rfl⟩,
    fun i ↦ w i ⟨⟨a+(T:ℝ),add_pos_of_pos_of_nonneg ha (by positivity)⟩,Or.inr le_rfl⟩)

theorem measurable_oyRankedWindowEndpoints (n : ℕ) {a : ℝ} (ha : 0 < a) (T : ℝ≥0) :
    Measurable (oyRankedWindowEndpoints n ha T) :=
  (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))

/-- The Toda interaction for the unit-temperature OY model. -/
@[expose] def oyTodaHamiltonian : C(ℝ,ℝ) := ⟨Real.exp,Real.continuous_exp⟩

/-- The exact pinned bridge input for the actual ranked OY shape
process. It is the bridge form of the Whittaker transform of the
Brownian Feynman–Kac semigroup with exponential Toda potential. -/
@[expose] def ActualOYRankedTodaBridgeLaw : Prop :=
  ∀ (n : ℕ) (a : ℝ) (ha : 0 < a) (T : ℝ≥0) (hT : 0 < T),
    let μ := oyRankedPathLaw n 1
    let O := oyRankedOutside n a T
    let K := ((brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian).comap
      (oyRankedWindowEndpoints n ha T) (measurable_oyRankedWindowEndpoints n ha T)).map
        (brownianBridgeWindowRestrict T)
    μ.map (fun f ↦ (O f,oyRankedWindow n ha T f)) = (μ.map O).compProd K

/-- A pinned Toda window law gives the finite top-block resampling law,
conditioning on the exterior paths and the lower paths in the window. -/
theorem oyRankedLaw_topBlockSoftGibbs_of_todaWindow
    (m l : ℕ) {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T)
    (μ : Measure (Fin (((m+1)+l)+1) → C(Ioi (0:ℝ),ℝ))) [IsProbabilityMeasure μ]
    (hToda : let n := (m+1)+l
      let O := oyRankedOutside n a T
      let K := ((brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian).comap
        (oyRankedWindowEndpoints n ha T) (measurable_oyRankedWindowEndpoints n ha T)).map
          (brownianBridgeWindowRestrict T)
      μ.map (fun f ↦ (O f,oyRankedWindow n ha T f)) = (μ.map O).compProd K) :
    let n := (m+1)+l
    let O := oyRankedOutside n a T
    let W := oyRankedWindow n ha T
    let X := fun f ↦ (O f,fun i : Fin (l+1) ↦ W f (Fin.natAdd (m+1) i))
    let Y := fun f (i : Fin (m+1)) ↦ W f (Fin.castAdd (l+1) i)
    let K := brownianSoftTopBlockCompactKernel m l 1 hT oyTodaHamiltonian
      (oyRankedWindowEndpoints n ha T) (measurable_oyRankedWindowEndpoints n ha T)
    μ.map (fun f ↦ (X f,Y f)) = (μ.map X).compProd K := by
  let n := (m+1)+l
  let O := oyRankedOutside n a T
  let W := oyRankedWindow n ha T
  let ν := μ.map O
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_oyRankedOutside n a T).aemeasurable).2 inferInstance
  let J : OYRankedOutside n a T × (Fin (n+1) → C(Iic T,ℝ)) →
      (OYRankedOutside n a T × (Fin (l+1) → C(Iic T,ℝ))) × (Fin (m+1) → C(Iic T,ℝ)) :=
    fun p ↦ ((p.1,fun i ↦ p.2 (Fin.natAdd (m+1) i)),fun j ↦ p.2 (Fin.castAdd (l+1) j))
  have mJ : Measurable J :=
    (measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.natAdd (m+1) i)).comp
      measurable_snd)).prodMk
        (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castAdd (l+1) i)).comp measurable_snd)
  let r := oyRankedWindowEndpoints n ha T
  let mr := measurable_oyRankedWindowEndpoints n ha T
  let F := ((brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian).comap r mr).map
    (brownianBridgeWindowRestrict T)
  let K := brownianSoftTopBlockCompactKernel m l 1 hT oyTodaHamiltonian r mr
  have hs := brownianSoftBridgeWindowKernel_nested_topBlock_compact ν m l 1 hT oyTodaHamiltonian
    (fun x ↦ (Real.exp_pos x).le) r mr
  change (ν ⊗ₘ F).map J = ((ν ⊗ₘ F).map J).fst ⊗ₘ K at hs
  change μ.map (fun f ↦ (O f,W f)) = ν ⊗ₘ F at hToda
  have mOW : Measurable (fun f ↦ (O f,W f)) :=
    (measurable_oyRankedOutside n a T).prodMk (measurable_oyRankedWindow n ha T)
  rw [← hToda,Measure.map_map mJ mOW,Measure.fst,Measure.map_map measurable_fst (mJ.comp mOW)] at hs
  exact hs

end HalfSpaceKPZ.Polymer
