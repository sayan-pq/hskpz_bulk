module

public import HalfSpaceKPZ.Polymer.AiryTopBlockBridgeRegularity
public import HalfSpaceKPZ.Polymer.HermiteEdgeAvoidingBridgeKernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # The actual finite Hermite top-block identity implies Airy Brownian Gibbs -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

/-- Resample the finite Hermite top block using the exact independent OU
bridge reference conditioned on the ordering and the nearest lower path. -/
def hermiteTopBlockPrefixBridgeKernel (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    Kernel (AiryTopBlockPrefixExterior m k a T) (AiryTopBlockWindow m T) := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  exact (hermiteEdgeAvoidingBridgeIicKernel a hT n).comap (airyTopBlockPrefixBridgeParameters m k a T)
    (continuous_airyTopBlockPrefixBridgeParameters m k a T).measurable

instance (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    IsMarkovKernel (hermiteTopBlockPrefixBridgeKernel m k a T hT n) := by
  unfold hermiteTopBlockPrefixBridgeKernel
  infer_instance

theorem hermiteTopBlockPrefixBridgeKernel_apply (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (n : ℕ) (v : AiryTopBlockPrefixExterior m k a T) :
    hermiteTopBlockPrefixBridgeKernel m k a T hT n v =
      hermiteEdgeAvoidingBridgeIicKernel a hT n (airyTopBlockPrefixBridgeParameters m k a T v) := by
  unfold hermiteTopBlockPrefixBridgeKernel
  rw [Kernel.comap_apply]

/-- The remaining finite conditional law, using the exact continuous
Hermite edge law, its exterior observation and its OU resampling kernel. -/
@[expose] def ParabolicHermiteTopBlockPrefixGibbs : Prop :=
  ∀ (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
    let E := finiteRankTopBlockExterior m k a T
    let I := finiteRankTopBlockWindow m k a T
    ∀ᶠ n in atTop, (parabolicHermiteFiniteRankPathLaw (m+1+k) n).toMeasure.map (fun f ↦ (E f,I f)) =
      ((parabolicHermiteFiniteRankPathLaw (m+1+k) n).toMeasure.map E).compProd
        (hermiteTopBlockPrefixBridgeKernel m k a T hT n)

/-- The resampling kernels converge jointly in the particle count and
exterior at almost every limiting Airy path configuration. -/
theorem ae_tendsto_hermiteTopBlockPrefixBridgeKernel (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let E := finiteRankTopBlockExterior m k a T
    ∀ᵐ f ∂(parabolicAiryFiniteRankPathLaw (m+1+k)).toMeasure,
      Tendsto (fun p : ℕ × C(Fin (m+1+k+1) × ℝ,ℝ) ↦
        (hermiteTopBlockPrefixBridgeKernel m k a T hT p.1 (E p.2)).toProbabilityMeasure)
        (atTop ×ˢ 𝓝 f) (𝓝 ((airyTopBlockPrefixBridgeKernel m k a hT (E f)).toProbabilityMeasure)) := by
  intro E
  filter_upwards [ae_finiteRankTopBlockExterior_strictParameters m k a T] with f hf
  let A := airyTopBlockPrefixBridgeParameters m k a T ∘ E
  have cA : Continuous A := (continuous_airyTopBlockPrefixBridgeParameters m k a T).comp
    (continuous_finiteRankTopBlockExterior m k a T)
  obtain ⟨hAccept,hReg⟩ := strictTopBlockBridgeParameters_regular (σ := Real.sqrt 2)
    (by positivity) hT hf
  have h := (tendsto_hermiteEdgeAvoidingBridgeIicKernel_atTop_prod_nhds a hT (A f) hAccept hReg).comp
    (tendsto_fst.prodMk (cA.continuousAt.tendsto.comp tendsto_snd))
  have hLimit : ((brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT (A f)).toProbabilityMeasure.map
      (fun q i ↦ (q i).restrict (Iic T))) = (airyTopBlockPrefixBridgeKernel m k a hT (E f)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact (airyTopBlockPrefixBridgeKernel_apply m k a hT (E f)).symm
  rw [← hLimit]
  exact h.congr fun p ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    exact (hermiteTopBlockPrefixBridgeKernel_apply m k a T hT p.1 (E p.2)).symm

/-- The only remaining Airy top-block resampling input is the finite
continuous Hermite conditional identity. -/
theorem parabolicAiryTopBlockBrownianGibbs_of_hermiteTopBlockPrefixGibbs
    (h : ParabolicHermiteTopBlockPrefixGibbs) : ParabolicAiryTopBlockBrownianGibbs :=
  parabolicAiryTopBlockBrownianGibbs_of_finiteHermite hermiteTopBlockPrefixBridgeKernel h
    ae_tendsto_hermiteTopBlockPrefixBridgeKernel

end HalfSpaceKPZ.Polymer
