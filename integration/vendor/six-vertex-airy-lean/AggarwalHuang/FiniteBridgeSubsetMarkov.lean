import AggarwalHuang.ConditionedResamplingKernel
import AggarwalHuang.FiniteBridgeSubsetResample
import AggarwalHuang.BridgeUnitTransforms

/-!
# Invariant resampling of any subset of finite conditioned bridges
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def splitBridgeSubsetExteriorFirst {m n : ℕ} (pick : Fin (m+1) ↪ Fin n) :
    BridgeFamily n ≃ᵐ ((((Set.range pick)ᶜ : Set (Fin n)) → UnitPath) × Block m) :=
  (splitBridgeSubset pick).trans MeasurableEquiv.prodComm

theorem splitBridgeSubsetExteriorFirst_measurePreserving {m n : ℕ}
    (pick : Fin (m+1) ↪ Fin n) (μ : Fin n → Measure UnitPath) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (splitBridgeSubsetExteriorFirst pick) (Measure.pi μ)
      ((Measure.pi fun i : ((Set.range pick)ᶜ : Set (Fin n)) => μ i.val).prod
        (Measure.pi fun i => μ (pick i))) := by
  exact Measure.measurePreserving_swap.comp (splitBridgeSubset_measurePreserving pick μ)

/-- A completed Markov kernel that resamples the selected paths and
keeps the remaining paths fixed. -/
def bridgeSubsetResamplingKernel {m n : ℕ} (pick : Fin (m+1) ↪ Fin n)
    (μ : Fin n → Measure UnitPath) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Set (BridgeFamily n)} (hE : MeasurableSet E) : Kernel (BridgeFamily n) (BridgeFamily n) :=
  let e := splitBridgeSubsetExteriorFirst pick
  conditionedEquivResamplingKernel e (Measure.pi fun i => μ (pick i))
    (e.symm.measurable hE) 0

instance bridgeSubsetResamplingKernel_isMarkov {m n : ℕ} (pick : Fin (m+1) ↪ Fin n)
    (μ : Fin n → Measure UnitPath) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Set (BridgeFamily n)} (hE : MeasurableSet E) :
    IsMarkovKernel (bridgeSubsetResamplingKernel pick μ hE) := by
  unfold bridgeSubsetResamplingKernel
  infer_instance

/-- On a positive section this kernel samples the selected independent
bridges conditioned on precisely the original acceptance event. -/
theorem bridgeSubsetResamplingKernel_apply {m n : ℕ} (pick : Fin (m+1) ↪ Fin n)
    (μ : Fin n → Measure UnitPath) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Set (BridgeFamily n)} (hE : MeasurableSet E) (p : BridgeFamily n)
    (hPos : (Measure.pi fun i => μ (pick i)) ((replaceBridgeSubset pick p) ⁻¹' E) ≠ 0) :
    bridgeSubsetResamplingKernel pick μ hE p =
      (normalizedRestriction (Measure.pi fun i => μ (pick i))
        ((replaceBridgeSubset pick p) ⁻¹' E)).map (replaceBridgeSubset pick p) := by
  let e := splitBridgeSubsetExteriorFirst pick
  have hId (z : Block m) : e.symm ((e p).1,z)=replaceBridgeSubset pick p z := rfl
  have hPre : Prod.mk (e p).1 ⁻¹' (e.symm ⁻¹' E) = (replaceBridgeSubset pick p) ⁻¹' E := by
    ext z
    exact Iff.rfl
  unfold bridgeSubsetResamplingKernel
  have hh := conditionedEquivResamplingKernel_apply e (Measure.pi fun i => μ (pick i))
    (e.symm.measurable hE) 0 p (hPre ▸ hPos)
  rw [hPre] at hh
  exact hh

/-- The complete conditioned finite bridge family is invariant under
resampling any fixed subset of ranks. -/
theorem bridgeSubsetResamplingKernel_invariant {m n : ℕ} (pick : Fin (m+1) ↪ Fin n)
    (μ : Fin n → Measure UnitPath) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Set (BridgeFamily n)} (hE : MeasurableSet E) :
    bridgeSubsetResamplingKernel pick μ hE ∘ₘ normalizedRestriction (Measure.pi μ) E =
      normalizedRestriction (Measure.pi μ) E := by
  let e := splitBridgeSubsetExteriorFirst pick
  let ν := Measure.pi fun i => μ (pick i)
  let ρ := Measure.pi fun i : ((Set.range pick)ᶜ : Set (Fin n)) => μ i.val
  let W := e.symm ⁻¹' E
  have hW : MeasurableSet W := e.symm.measurable hE
  have hM := (splitBridgeSubsetExteriorFirst_measurePreserving pick μ).map_eq
  change (Measure.pi μ).map e = ρ.prod ν at hM
  have hBack : (normalizedRestriction (ρ.prod ν) W).map e.symm =
      normalizedRestriction (Measure.pi μ) E := by
    rw [normalizedRestriction_map e.symm.measurable _ hE,← hM,
      Measure.map_map e.symm.measurable e.measurable,
      show (e.symm : _ → BridgeFamily n) ∘ e=id from funext e.symm_apply_apply,Measure.map_id]
  change conditionedEquivResamplingKernel e ν hW 0 ∘ₘ normalizedRestriction (Measure.pi μ) E = _
  rw [← hBack]
  exact conditionedEquivResamplingKernel_invariant e ρ ν hW 0

end
end AggarwalHuang
