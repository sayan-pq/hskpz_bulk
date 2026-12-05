module

public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeKernel
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The compact-window Brownian Gibbs statement for top-ranked Airy paths -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

abbrev AiryTopBlockExterior (m : ℕ) (a : ℝ) (T : ℝ≥0) :=
  (ℕ → C(ℝ,ℝ)) × (Fin (m+1) → C((Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ),ℝ))

abbrev AiryTopBlockWindow (m : ℕ) (T : ℝ≥0) := Fin (m+1) → C(Iic T,ℝ)

/-- Remove the open time window from the upper block. The remaining
lines are observed over their entire domains, including inside the window. -/
@[expose] def airyTopBlockExterior (m : ℕ) (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) : AiryTopBlockExterior m a T :=
  (fun i ↦ f (m+1+i),fun i ↦ (f i.val).restrict (Iic a ∪ Ici (a+(T:ℝ))))

theorem continuous_airyTopBlockExterior (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (airyTopBlockExterior m a T) := by
  exact (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦
    (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).comp (continuous_apply _))

/-- Read the upper block on its closed time window, translated to start at zero. -/
@[expose] def airyTopBlockWindow (m : ℕ) (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) : AiryTopBlockWindow m T :=
  fun i ↦ (f i.val).comp ⟨fun t ↦ a+((t.val:ℝ≥0):ℝ),by fun_prop⟩

theorem continuous_airyTopBlockWindow (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (airyTopBlockWindow m a T) := by
  exact continuous_pi fun _ ↦ (ContinuousMap.continuous_precomp _).comp (continuous_apply _)

/-- The exterior of the top block determines both endpoint vectors and
its nearest lower neighbor. There is no upper barrier. -/
@[expose] def airyTopBlockBridgeParameters (m : ℕ) (a : ℝ) (T : ℝ≥0) (v : AiryTopBlockExterior m a T) :
    BrownianBridgeBandParameters (m+1) 1 0 :=
  (fun i ↦ v.2 i ⟨a,Or.inl le_rfl⟩,
    fun i ↦ v.2 i ⟨a+(T:ℝ),Or.inr le_rfl⟩,
    fun _ ↦ (v.1 0).comp ⟨fun t : ℝ≥0 ↦ a+(t:ℝ),by fun_prop⟩,
    Fin.elim0)

theorem continuous_airyTopBlockBridgeParameters (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (airyTopBlockBridgeParameters m a T) := by
  refine (continuous_pi (fun i ↦ ((continuous_apply i).comp continuous_snd).eval_const _)).prodMk
    ((continuous_pi (fun i ↦ ((continuous_apply i).comp continuous_snd).eval_const _)).prodMk ?_)
  let d : C(ℝ≥0,ℝ) := ⟨fun t ↦ a+(t:ℝ),by fun_prop⟩
  have hLower : Continuous (fun v : AiryTopBlockExterior m a T ↦ (v.1 0).comp d) :=
    (ContinuousMap.continuous_precomp d).comp ((continuous_apply (0:ℕ)).comp continuous_fst)
  exact (continuous_pi fun _ ↦ hLower).prodMk continuous_const

/-- Independent diffusion-two Brownian bridges on the window, conditioned
on strict ordering and avoidance of the next Airy curve below the block. -/
@[expose] def airyTopBlockBridgeKernel (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (AiryTopBlockExterior m a T) (AiryTopBlockWindow m T) := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  exact ((brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT).comap (airyTopBlockBridgeParameters m a T)
    (continuous_airyTopBlockBridgeParameters m a T).measurable).map
      (fun p i ↦ (p i).restrict (Iic T))

/-- The exact deterministic-window Gibbs identity for every initial
block of the parabolic Airy ensemble, stated with its full exterior law. -/
@[expose] def ParabolicAiryTopBlockBrownianGibbs : Prop :=
  ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
    parabolicAiryRankedPathLaw.map (fun f ↦ (airyTopBlockExterior m a T f,airyTopBlockWindow m a T f)) =
      (parabolicAiryRankedPathLaw.map (airyTopBlockExterior m a T)).compProd (airyTopBlockBridgeKernel m a hT)

end HalfSpaceKPZ.Polymer
