module

public import HalfSpaceKPZ.Polymer.AiryTopBlockGibbsFiniteLimit
public import HalfSpaceKPZ.Polymer.AiryRankedPathStrictness
public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeContinuity
import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeEndpointContinuity
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity

/-! # Strict endpoint data for the Airy Gibbs kernels -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Both endpoint vectors are strictly ranked and strictly above the lower wall. -/
@[expose] def StrictTopBlockBridgeParameters {n : ℕ} (T : ℝ≥0)
    (p : BrownianBridgeBandParameters n 1 0) : Prop :=
  StrictAnti p.1 ∧ StrictAnti p.2.1 ∧ (∀ i j, p.2.2.1 j 0 < p.1 i) ∧
    (∀ i j, p.2.2.1 j T < p.2.1 i)

private theorem measurableSet_strictTopBlockBridgeParameters (n : ℕ) (T : ℝ≥0) :
    MeasurableSet {p : BrownianBridgeBandParameters n 1 0 | StrictTopBlockBridgeParameters T p} := by
  let P := BrownianBridgeBandParameters n 1 0
  let X (i : Fin n) (p : P) := p.1 i
  let Y (i : Fin n) (p : P) := p.2.1 i
  let G (j : Fin 1) (t : ℝ≥0) (p : P) := p.2.2.1 j t
  have mX (i : Fin n) : Measurable (X i) := (measurable_pi_apply i).comp measurable_fst
  have mY (i : Fin n) : Measurable (Y i) := (measurable_pi_apply i).comp measurable_snd.fst
  have mG (j : Fin 1) (t : ℝ≥0) : Measurable (G j t) :=
    (ContinuousMap.measurable_eval t).comp ((measurable_pi_apply j).comp measurable_snd.snd.fst)
  have hEq : {p : P | StrictTopBlockBridgeParameters T p} =
      (⋂ i, ⋂ j, ⋂ _ : i < j, {p | X j p < X i p}) ∩
      ((⋂ i, ⋂ j, ⋂ _ : i < j, {p | Y j p < Y i p}) ∩
      ((⋂ i, ⋂ j, {p | G j 0 p < X i p}) ∩ (⋂ i, ⋂ j, {p | G j T p < Y i p}))) := by
    ext p
    simp only [StrictTopBlockBridgeParameters,StrictAnti,mem_ofPred_eq,mem_inter_iff,mem_iInter,X,Y,G]
  rw [hEq]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (mX j) (mX i)).inter
    ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (mY j) (mY i)).inter
      ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_lt (mG j 0) (mX i)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_lt (mG j T) (mY i))))

/-- Strictly ordered actual Airy paths give compatible bridge endpoint
parameters for every fixed block and time window. -/
theorem ae_finiteRankTopBlockExterior_strictParameters (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ f ∂(parabolicAiryFiniteRankPathLaw (m+1+k)).toMeasure,
      StrictTopBlockBridgeParameters T
        (airyTopBlockPrefixBridgeParameters m k a T (finiteRankTopBlockExterior m k a T f)) := by
  let F := airyTopBlockPrefixBridgeParameters m k a T ∘ finiteRankTopBlockExterior m k a T
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  have mF : Measurable F := ((continuous_airyTopBlockPrefixBridgeParameters m k a T).comp
    (continuous_finiteRankTopBlockExterior m k a T)).measurable
  have mP : MeasurableSet {f | StrictTopBlockBridgeParameters T (F f)} :=
    (measurableSet_strictTopBlockBridgeParameters (m+1) T).preimage mF
  change ∀ᵐ f ∂(parabolicAiryFiniteRankPathLaw (m+1+k)).toMeasure, StrictTopBlockBridgeParameters T (F f)
  rw [parabolicAiryFiniteRankPathLaw,ProbabilityMeasure.toMeasure_map,
    ae_map_iff (measurable_restrictRankedPaths _).aemeasurable mP]
  filter_upwards [ae_parabolicAiryRankedPathLaw_strict_order] with f hf
  unfold F
  rw [Function.comp_apply,finiteRankTopBlockExterior_restrictRankedPaths,
    airyTopBlockPrefixBridgeParameters_prefix]
  have hBelow (i : Fin (m+1)) : i.val < m+1+0 := by simpa only [add_zero] using i.isLt
  refine ⟨fun i j hij ↦ hf a hij,fun i j hij ↦ hf (a+(T:ℝ)) hij,?_,?_⟩
  · intro i j
    change f (m+1+0) (a+((0:ℝ≥0):ℝ)) < f i.val a
    simpa only [NNReal.coe_zero,add_zero] using hf a (hBelow i)
  · intro i j
    exact hf (a+(T:ℝ)) (hBelow i)

/-- The endpoint condition implies both positive acceptance and almost-sure
agreement of weak and strict avoidance for the independent bridge reference. -/
theorem strictTopBlockBridgeParameters_regular {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) {p : BrownianBridgeBandParameters n 1 0}
    (hp : StrictTopBlockBridgeParameters T p) :
    (0 < brownianBridgeFamilyReferenceKernel σ hT p (brownianBridgeBandEvent T p.2.2.1 p.2.2.2)) ∧
      ∀ᵐ f ∂brownianBridgeFamilyReferenceKernel σ hT p,
        f ∈ brownianBridgeWeakBandEvent T p.2.2.1 p.2.2.2 →
          f ∈ brownianBridgeBandEvent T p.2.2.1 p.2.2.2 := by
  obtain ⟨hx,hy,h₀,h₁⟩ := hp
  refine ⟨brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT p hx hy h₀ h₁,
    ae_brownianBridgeFamilyReference_weak_imp_strict_of_wall hσ hT p hx hy ?_ (fun _ j ↦ Fin.elim0 j)⟩
  intro i j
  exact (ae_scaledBrownianBridge_strictLower_iff_weak hσ hT (p.2.2.1 j) (h₀ i j) (h₁ i j)).mono
    fun _ h ↦ h.mp

end HalfSpaceKPZ.Polymer
