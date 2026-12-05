module

public import HalfSpaceKPZ.Polymer.OConnellYorMovingGibbs
public import HalfSpaceKPZ.Probability.BrownianSoftNearestLower
public import HalfSpaceKPZ.Probability.ResamplingLawLimit

/-! # Finite exterior projections of soft Gibbs resampling -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The lower exterior curves on both parts of the spatial line, and the
top-block exterior curves outside the open window. -/
abbrev OYSpatialTopBlockPrefixExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0) :=
  (Fin (k+1) → C(OYSpatialOutsideTime a T,ℝ) × C(Iic T,ℝ)) × OYSpatialOutside m a T

/-- Read the exterior for a finite prefix of the lower ranks. -/
@[expose] def oySpatialTopBlockPrefixExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : OYSpatialTopBlockPrefixExterior m k a T :=
  (fun i ↦ ((f (m+1+i.val)).restrict _,(f (m+1+i.val)).comp ⟨fun s ↦ a+(s.val:ℝ),by fun_prop⟩),
    fun i ↦ (f i.val).restrict _)

theorem continuous_oySpatialTopBlockPrefixExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (oySpatialTopBlockPrefixExterior m k a T) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact ((ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).comp
      (continuous_apply (m+1+i.val))).prodMk
        ((ContinuousMap.continuous_precomp (⟨fun s : Iic T ↦ a+(s.val:ℝ),by fun_prop⟩ : C(Iic T,ℝ))).comp
          (continuous_apply (m+1+i.val)))
  · exact continuous_pi fun i ↦ (ContinuousMap.continuous_precomp
      ⟨Subtype.val,continuous_subtypeVal⟩).comp (continuous_apply i.val)

/-- The compact window of the first `m+1` curves. -/
@[expose] def oySpatialTopBlockWindow (m : ℕ) (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) :
    Fin (m+1) → C(Iic T,ℝ) := oySpatialWindow m a T (fun i ↦ f i.val)

theorem continuous_oySpatialTopBlockWindow (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (oySpatialTopBlockWindow m a T) :=
  (continuous_oySpatialWindow m a T).comp (continuous_pi fun i ↦ continuous_apply i.val)

/-- Read the endpoint vectors and nearest lower compact path from a finite exterior. -/
@[expose] def oySpatialPrefixParameters (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (p : OYSpatialTopBlockPrefixExterior m k a T) : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ) :=
  (oySpatialWindowEndpoints m a T p.2,(p.1 0).2)

theorem continuous_oySpatialPrefixParameters (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (oySpatialPrefixParameters m k a T) :=
  ((continuous_oySpatialWindowEndpoints m a T).comp continuous_snd).prodMk
    (continuous_snd.comp ((continuous_apply 0).comp continuous_fst))

/-- The law of a soft top-block redraw depends continuously on its exterior. -/
def oySpatialPrefixSoftKernel (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (OYSpatialTopBlockPrefixExterior m k a T) (Fin (m+1) → C(Iic T,ℝ)) :=
  (brownianSoftNearestLowerCompactKernel m 1 hT oyTodaHamiltonian).comap
    (oySpatialPrefixParameters m k a T) (continuous_oySpatialPrefixParameters m k a T).measurable

theorem oySpatialPrefixSoftKernel_apply (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : OYSpatialTopBlockPrefixExterior m k a T) : oySpatialPrefixSoftKernel m k a hT p =
      brownianSoftNearestLowerCompactKernel m 1 hT oyTodaHamiltonian
        (oySpatialWindowEndpoints m a T p.2,(p.1 0).2) := by
  rw [oySpatialPrefixSoftKernel,Kernel.comap_apply]
  rfl

instance (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (oySpatialPrefixSoftKernel m k a hT) := by
  let _ := isMarkovKernel_brownianSoftNearestLowerCompactKernel m 1 hT oyTodaHamiltonian
    (fun x ↦ (Real.exp_pos x).le)
  unfold oySpatialPrefixSoftKernel
  infer_instance

theorem continuous_probability_oySpatialPrefixSoftKernel (m k : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) : Continuous (fun p ↦ (oySpatialPrefixSoftKernel m k a hT p).toProbabilityMeasure) := by
  have h := (continuous_probability_brownianSoftNearestLowerCompactKernel m 1 hT oyTodaHamiltonian
    (fun x ↦ (Real.exp_pos x).le)).comp (continuous_oySpatialPrefixParameters m k a T)
  convert h using 1
  funext p
  apply ProbabilityMeasure.toMeasure_injective
  change oySpatialPrefixSoftKernel m k a hT p =
    brownianSoftNearestLowerCompactKernel m 1 hT oyTodaHamiltonian (oySpatialPrefixParameters m k a T p)
  rw [oySpatialPrefixSoftKernel,Kernel.comap_apply]

private def oySplitSpatialExterior (m k l : ℕ) (hkl : k ≤ l) (a : ℝ) (T : ℝ≥0)
    (p : OYSpatialOutside ((m+1)+l) a T × (Fin (l+1) → C(Iic T,ℝ))) :
    OYSpatialTopBlockPrefixExterior m k a T :=
  (fun i ↦ (p.1 (Fin.natAdd (m+1) (Fin.castLE (Nat.succ_le_succ hkl) i)),
    p.2 (Fin.castLE (Nat.succ_le_succ hkl) i)),fun i ↦ p.1 (Fin.castAdd (l+1) i))

private theorem measurable_oySplitSpatialExterior (m k l : ℕ) (hkl : k ≤ l) (a : ℝ) (T : ℝ≥0) :
    Measurable (oySplitSpatialExterior m k l hkl a T) :=
  (Measurable.of_eval fun _ ↦ ((measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd)).prodMk
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst)

/-- Project the actual finite Gibbs identity to any lower-rank prefix
contained in its ambient system. The projected kernel is independent of the
number of discarded lower curves. -/
theorem oyMovingCenteredRankedPath_prefixSoftGibbs_of_todaBridge
    (hToda : ActualOYRankedTodaBridgeLaw) (m k l : ℕ) (hkl : k ≤ l) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (a : ℝ) (ha : t/2 ≤ t+a/√(N:ℝ)) {T : ℝ≥0} (hT : 0 < T) :
    let n := (m+1)+l
    let μ := whiteNoiseLaw.map (fun ω m ↦ oyMovingCenteredRankedPath m n N ht ω)
    let E := oySpatialTopBlockPrefixExterior m k a T
    let I := oySpatialTopBlockWindow m a T
    μ.map (fun f ↦ (E f,I f)) = (μ.map E).compProd (oySpatialPrefixSoftKernel m k a hT) := by
  let n := (m+1)+l
  let A (ω : NoiseTests → ℝ) (i : ℕ) := oyMovingCenteredRankedPath i n N ht ω
  let A₀ (ω : NoiseTests → ℝ) (i : Fin (n+1)) := A ω i.val
  let μ₀ := whiteNoiseLaw.map A₀
  let O := oySpatialOutside n a T
  let W := oySpatialWindow n a T
  let X := fun f ↦ (O f,fun i : Fin (l+1) ↦ W f (Fin.natAdd (m+1) i))
  let Y := fun f (i : Fin (m+1)) ↦ W f (Fin.castAdd (l+1) i)
  let r := oySpatialWindowEndpoints n a T
  let mr := (continuous_oySpatialWindowEndpoints n a T).measurable
  let K := brownianSoftTopBlockCompactKernel m l 1 hT oyTodaHamiltonian r mr
  let P := oySplitSpatialExterior m k l hkl a T
  let K' := oySpatialPrefixSoftKernel m k a hT
  have mP := measurable_oySplitSpatialExterior m k l hkl a T
  have mA : Measurable A := Measurable.of_eval fun i ↦ measurable_oyMovingCenteredRankedPath i n N ht
  have mA₀ : Measurable A₀ := Measurable.of_eval fun i ↦ measurable_oyMovingCenteredRankedPath i.val n N ht
  have mO := (continuous_oySpatialOutside n a T).measurable
  have mW := (continuous_oySpatialWindow n a T).measurable
  have mX : Measurable X := mO.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.natAdd (m+1) i)).comp mW)
  have mY : Measurable Y := Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castAdd (l+1) i)).comp mW
  let _ : IsProbabilityMeasure μ₀ := (Measure.isProbabilityMeasure_map_iff mA₀.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (μ₀.map X) := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftTopBlockCompactKernel m l 1 hT _ (fun x ↦ (Real.exp_pos x).le) r mr
  have hK (p : OYSpatialOutside n a T × (Fin (l+1) → C(Iic T,ℝ))) : K p = K' (P p) := by
    unfold K K' oySpatialPrefixSoftKernel
    rw [Kernel.comap_apply,brownianSoftTopBlockCompactKernel_eq_nearestLower]
    rfl
  have hMove := map_compProd_keep_interior_of_factor (μ₀.map X) mP K K' hK
  have hFinite := oyMovingCenteredRankedPath_topBlockSoftGibbs_of_todaBridge hToda m l hN ht a ha hT
  change μ₀.map (fun f ↦ (X f,Y f)) = (μ₀.map X).compProd K at hFinite
  rw [← hFinite] at hMove
  let E := oySpatialTopBlockPrefixExterior m k a T
  let I := oySpatialTopBlockWindow m a T
  have mE := (continuous_oySpatialTopBlockPrefixExterior m k a T).measurable
  have mI := (continuous_oySpatialTopBlockWindow m a T).measurable
  have hE : E ∘ A = P ∘ X ∘ A₀ := rfl
  have hI : I ∘ A = Y ∘ A₀ := rfl
  have hPair : (fun f ↦ (E f,I f)) ∘ A =
      (fun p ↦ (P p.1,p.2)) ∘ ((fun f ↦ (X f,Y f)) ∘ A₀) :=
    funext fun ω ↦ Prod.ext (congrFun hE ω) (congrFun hI ω)
  have mJoin : Measurable (fun p : (OYSpatialOutside n a T × (Fin (l+1) → C(Iic T,ℝ))) × (Fin (m+1) → C(Iic T,ℝ)) ↦
      (P p.1,p.2)) := (mP.comp measurable_fst).prodMk measurable_snd
  change (whiteNoiseLaw.map A).map (fun f ↦ (E f,I f)) = ((whiteNoiseLaw.map A).map E).compProd K'
  rw [Measure.map_map (mE.prodMk mI) mA,Measure.map_map mE mA,hPair,hE,
    ← Measure.map_map mJoin ((mX.prodMk mY).comp mA₀),← Measure.map_map (mX.prodMk mY) mA₀,
    ← Measure.map_map mP (mX.comp mA₀),← Measure.map_map mX mA₀]
  exact hMove

end HalfSpaceKPZ.Polymer
