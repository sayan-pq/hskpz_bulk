module

public import HalfSpaceKPZ.Probability.BrownianSoftTopBlockContinuity

/-! # The soft Gibbs kernel depends only on the top-block endpoints and nearest lower curve -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def appendZeroBridgeEndpoint (m : ℕ) (p : BrownianBridgeEndpointPair (m+1)) :
    BrownianBridgeEndpointPair ((m+1)+1) :=
  (Fin.append p.1 (fun _ ↦ 0),Fin.append p.2 (fun _ ↦ 0))

private theorem continuous_appendZeroBridgeEndpoint (m : ℕ) : Continuous (appendZeroBridgeEndpoint m) := by
  unfold appendZeroBridgeEndpoint
  refine (continuous_pi fun i ↦ ?_).prodMk (continuous_pi fun i ↦ ?_)
  · refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.append_left,Function.comp_def] using (continuous_apply j).comp continuous_fst
    · intro j
      simpa only [Fin.append_right] using (continuous_const : Continuous (fun _ : BrownianBridgeEndpointPair (m+1) ↦ (0:ℝ)))
  · refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.append_left,Function.comp_def] using (continuous_apply j).comp continuous_snd
    · intro j
      simpa only [Fin.append_right] using (continuous_const : Continuous (fun _ : BrownianBridgeEndpointPair (m+1) ↦ (0:ℝ)))

/-- A compact top-block kernel with only the data used in the interaction. -/
def brownianSoftNearestLowerCompactKernel (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) :
    Kernel (BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) (Fin (m+1) → C(Iic T,ℝ)) :=
  (brownianSoftTopBlockCompactKernel m 0 σ hT H (appendZeroBridgeEndpoint m)
    (continuous_appendZeroBridgeEndpoint m).measurable).comap
      (fun p ↦ (p.1,fun _ : Fin 1 ↦ p.2))
      (measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd))

theorem isMarkovKernel_brownianSoftNearestLowerCompactKernel (m : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    IsMarkovKernel (brownianSoftNearestLowerCompactKernel m σ hT H) := by
  let _ := isMarkovKernel_brownianSoftTopBlockCompactKernel m 0 σ hT H hH
    (appendZeroBridgeEndpoint m) (continuous_appendZeroBridgeEndpoint m).measurable
  unfold brownianSoftNearestLowerCompactKernel
  infer_instance

/-- The weak continuity of the kernel survives forgetting all unused data. -/
theorem continuous_probability_brownianSoftNearestLowerCompactKernel (m : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    letI := isMarkovKernel_brownianSoftNearestLowerCompactKernel m σ hT H hH
    Continuous (fun p ↦ ((brownianSoftNearestLowerCompactKernel m σ hT H) p).toProbabilityMeasure) := by
  let _ := isMarkovKernel_brownianSoftNearestLowerCompactKernel m σ hT H hH
  let R := appendZeroBridgeEndpoint m
  have h := (continuous_probability_brownianSoftTopBlockCompactKernel m 0 σ hT H hH R
    (continuous_appendZeroBridgeEndpoint m)).comp
      (continuous_fst.prodMk (continuous_pi fun _ : Fin 1 ↦ continuous_snd))
  convert h using 1
  funext p
  apply ProbabilityMeasure.toMeasure_injective
  change brownianSoftNearestLowerCompactKernel m σ hT H p =
    brownianSoftTopBlockCompactKernel m 0 σ hT H R (continuous_appendZeroBridgeEndpoint m).measurable
      (p.1,fun _ ↦ p.2)
  rw [brownianSoftNearestLowerCompactKernel,Kernel.comap_apply]

/-- Every finite exterior law uses the same kernel after retaining the
top-block endpoints and the nearest lower path on the window. -/
theorem brownianSoftTopBlockCompactKernel_eq_nearestLower {X : Type*} [MeasurableSpace X]
    (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (r : X → BrownianBridgeEndpointPair ((m+1)+(l+1))) (mr : Measurable r)
    (p : X × (Fin (l+1) → C(Iic T,ℝ))) :
    brownianSoftTopBlockCompactKernel m l σ hT H r mr p =
      brownianSoftNearestLowerCompactKernel m σ hT H
        ((fun i ↦ (r p.1).1 (Fin.castAdd (l+1) i),fun i ↦ (r p.1).2 (Fin.castAdd (l+1) i)),p.2 0) := by
  rw [brownianSoftNearestLowerCompactKernel,Kernel.comap_apply,
    brownianSoftTopBlockCompactKernel_apply,brownianSoftTopBlockCompactKernel_apply,
    brownianSoftTopBlockStateKernel_apply,brownianSoftTopBlockStateKernel_apply]
  congr 1
  unfold brownianSoftBridgeTopBlockKernel
  rw [normalizedWeightedSectionKernel_apply _ (measurable_brownianSoftBridgeTopBlockWeight T H),
    normalizedWeightedSectionKernel_apply _ (measurable_brownianSoftBridgeTopBlockWeight T H)]
  simp only [appendZeroBridgeEndpoint,Fin.append_left,weightedSectionMass,brownianSoftBridgeTopBlockWeight,
    brownianBridgeWindowExtend]

end HalfSpaceKPZ
