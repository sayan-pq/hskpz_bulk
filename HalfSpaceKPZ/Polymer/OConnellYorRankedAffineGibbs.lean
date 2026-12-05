module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedSoftGibbs
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAffineShift
import HalfSpaceKPZ.Probability.MultiCutBridgeProjective

/-! # The finite Toda bridge law after a common affine centering -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

private instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

private instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYRankedOutsideTime a T) :=
  ((isClosed_le continuous_subtypeVal continuous_const).union
    (isClosed_le continuous_const continuous_subtypeVal)).locallyCompactSpace

/-- Add a common continuous function to a finite family of paths. -/
@[expose] def affineRankedShift {X : Type*} [TopologicalSpace X]
    [MeasurableSpace C(X,ℝ)] [BorelSpace C(X,ℝ)] (n : ℕ) (g : C(X,ℝ)) :
    (Fin (n+1) → C(X,ℝ)) ≃ᵐ (Fin (n+1) → C(X,ℝ)) where
  toFun f i := f i+g
  invFun f i := f i-g
  left_inv _ := funext fun _ ↦ add_sub_cancel_right _ _
  right_inv _ := funext fun _ ↦ sub_add_cancel _ _
  measurable_toFun := Measurable.of_eval fun i ↦
    ((continuous_id.add continuous_const).measurable).comp (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i ↦
    ((continuous_id.sub continuous_const).measurable).comp (measurable_pi_apply i)

/-- Add an affine function of the unit-temperature time to all ranks. -/
@[expose] def oyRankedAffineShift (n : ℕ) (d e : ℝ) :
    (Fin (n+1) → C(Ioi (0:ℝ),ℝ)) ≃ᵐ (Fin (n+1) → C(Ioi (0:ℝ),ℝ)) :=
  affineRankedShift n ⟨fun t ↦ d+e*t.val,by fun_prop⟩

private def oyRankedOutsideAffineShift (n : ℕ) (a : ℝ) (T : ℝ≥0) (d e : ℝ) :
    OYRankedOutside n a T ≃ᵐ OYRankedOutside n a T :=
  affineRankedShift n ⟨fun t ↦ d+e*t.val.val,by fun_prop⟩

private def oyRankedWindowAffineShift (n : ℕ) (T : ℝ≥0) (d e : ℝ) :
    (Fin (n+1) → C(Iic T,ℝ)) ≃ᵐ (Fin (n+1) → C(Iic T,ℝ)) :=
  affineRankedShift n ⟨fun t ↦ d+e*(t.val:ℝ),by fun_prop⟩

theorem oyRankedAffineShift_apply (n : ℕ) (d e : ℝ)
    (f : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) (i : Fin (n+1)) (t : Ioi (0:ℝ)) :
    oyRankedAffineShift n d e f i t = f i t+(d+e*t.val) := rfl

/-- The actual ranked law after a common affine shift has the same pinned
Toda window kernel, evaluated at its shifted exterior endpoint values. -/
theorem oyRankedPathLaw_affine_todaBridge_of_todaBridge
    (hToda : ActualOYRankedTodaBridgeLaw) (n : ℕ) (d e : ℝ)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    let μ := (oyRankedPathLaw n 1).map (oyRankedAffineShift n d e)
    let O := oyRankedOutside n a T
    let K := ((brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian).comap
      (oyRankedWindowEndpoints n ha T) (measurable_oyRankedWindowEndpoints n ha T)).map
        (brownianBridgeWindowRestrict T)
    μ.map (fun f ↦ (O f,oyRankedWindow n ha T f)) = (μ.map O).compProd K := by
  let μ := oyRankedPathLaw n 1
  let S := oyRankedAffineShift n d e
  let O := oyRankedOutside n a T
  let W := oyRankedWindow n ha T
  let U := oyRankedOutsideAffineShift n a T d e
  let V := oyRankedWindowAffineShift n T (d+e*a) e
  let R := oyRankedWindowEndpoints n ha T
  let K₀ := brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian
  let K := (K₀.comap R (measurable_oyRankedWindowEndpoints n ha T)).map (brownianBridgeWindowRestrict T)
  have hO : O ∘ S = U ∘ O := rfl
  have hW : W ∘ S = V ∘ W := by
    funext f i
    apply ContinuousMap.ext
    intro t
    change f i _ + (d+e*(a+(t.val:ℝ))) = f i _ + (d+e*a+e*(t.val:ℝ))
    ring
  have hR (p : OYRankedOutside n a T) :
      R (U p) = (fun i ↦ (R p).1 i+(d+e*a),fun i ↦ (R p).2 i+(d+e*a)+e*(T:ℝ)) := by
    apply Prod.ext
    · rfl
    · funext i
      change (R p).2 i+(d+e*(a+(T:ℝ))) = _
      ring
  have hRestrict : V ∘ brownianBridgeWindowRestrict (ι := Fin (n+1)) T =
      brownianBridgeWindowRestrict T ∘ affineBrownianBridgeFamily (n+1) (d+e*a) e := by
    funext f i
    apply ContinuousMap.ext
    intro t
    change f i t.val+(d+e*a+e*(t.val:ℝ)) = scaledAffineBridgePath 1 (d+e*a) e (f i) t.val
    rw [scaledAffineBridgePath_one_apply]
    ring
  have hKernel (p : OYRankedOutside n a T) : (K p).map V = K (U p) := by
    simp only [K,Kernel.map_apply _ (measurable_brownianBridgeWindowRestrict T),Kernel.comap_apply]
    rw [Measure.map_map V.measurable (measurable_brownianBridgeWindowRestrict T),hRestrict,
      ← Measure.map_map (measurable_brownianBridgeWindowRestrict T) (measurable_affineBrownianBridgeFamily _ _ _),
      brownianSoftBridgeWindowKernel_apply,brownianSoftBridgeWindowKernel_apply,
      map_affineBrownianBridgeFamily_brownianSoftBridgeWindowLaw hT,hR]
  have mO : Measurable O := measurable_oyRankedOutside n a T
  have mW : Measurable W := measurable_oyRankedWindow n ha T
  let _ : IsProbabilityMeasure (μ.map O) :=
    (Measure.isProbabilityMeasure_map_iff mO.aemeasurable).2 inferInstance
  let _ : IsMarkovKernel K₀ := isMarkovKernel_brownianSoftBridgeWindowKernel n 1 hT _
    (fun x ↦ (Real.exp_pos x).le)
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (measurable_brownianBridgeWindowRestrict T)
  have hTransport := BridgeTimeGrid.map_compProd_equiv_left (μ.map O) K U V V.measurable
  have hK : ((K.comap U.symm U.symm.measurable).map V) = K := by
    ext p A hA
    rw [Kernel.map_apply _ V.measurable,Kernel.comap_apply,hKernel,U.apply_symm_apply]
  rw [hK] at hTransport
  have hBase := hToda n a ha T hT
  change μ.map (fun f ↦ (O f,W f)) = (μ.map O).compProd K at hBase
  have hJoin : (fun f ↦ (O f,W f)) ∘ S = (Prod.map U V) ∘ (fun f ↦ (O f,W f)) :=
    funext fun f ↦ Prod.ext (congrFun hO f) (congrFun hW f)
  change (μ.map S).map (fun f ↦ (O f,W f)) = ((μ.map S).map O).compProd K
  rw [Measure.map_map (mO.prodMk mW) S.measurable,Measure.map_map mO S.measurable,hJoin,hO,
    ← Measure.map_map (U.measurable.prodMap V.measurable) (mO.prodMk mW),
    ← Measure.map_map U.measurable mO,hBase]
  exact hTransport

/-- After the common affine centering, an actual OY top block still obeys
the same soft Gibbs kernel conditional on its shifted exterior. -/
theorem oyRankedPathLaw_affine_topBlockSoftGibbs_of_todaBridge
    (hToda : ActualOYRankedTodaBridgeLaw) (m l : ℕ) (d e : ℝ)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    let n := (m+1)+l
    let μ := (oyRankedPathLaw n 1).map (oyRankedAffineShift n d e)
    let O := oyRankedOutside n a T
    let W := oyRankedWindow n ha T
    let X := fun f ↦ (O f,fun i : Fin (l+1) ↦ W f (Fin.natAdd (m+1) i))
    let Y := fun f (i : Fin (m+1)) ↦ W f (Fin.castAdd (l+1) i)
    let K := brownianSoftTopBlockCompactKernel m l 1 hT oyTodaHamiltonian
      (oyRankedWindowEndpoints n ha T) (measurable_oyRankedWindowEndpoints n ha T)
    μ.map (fun f ↦ (X f,Y f)) = (μ.map X).compProd K := by
  let n := (m+1)+l
  let μ := (oyRankedPathLaw n 1).map (oyRankedAffineShift n d e)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (oyRankedAffineShift n d e).measurable.aemeasurable).2 inferInstance
  exact oyRankedLaw_topBlockSoftGibbs_of_todaWindow m l ha hT μ
    (oyRankedPathLaw_affine_todaBridge_of_todaBridge hToda n d e ha hT)

end HalfSpaceKPZ.Polymer
