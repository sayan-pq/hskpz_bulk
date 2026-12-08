import AggarwalHuang.ConditionedProductResampling
import SixVertexJams.BrownianBridgeFamilyCut
import SixVertexJams.BrownianGibbs

/-!
# Resampling any selection of paths in a conditioned finite product
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped ENNReal

noncomputable section

private def pickedIndexEquiv {ι κ : Type*} (pick : ι ↪ κ) :
    ι ⊕ ((Set.range pick)ᶜ : Set κ) ≃ κ := by
  classical
  exact ((Equiv.ofInjective pick pick.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range pick))

def splitBridgeSubset {m n : ℕ} (pick : Fin (m+1) ↪ Fin n) :
    BridgeFamily n ≃ᵐ (Block m × (((Set.range pick)ᶜ : Set (Fin n)) → UnitPath)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => UnitPath) (pickedIndexEquiv pick)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitPath))

theorem splitBridgeSubset_apply_fst {m n : ℕ} (pick : Fin (m+1) ↪ Fin n)
    (p : BridgeFamily n) (i : Fin (m+1)) : (splitBridgeSubset pick p).1 i = p (pick i) := rfl

theorem splitBridgeSubset_apply_snd {m n : ℕ} (pick : Fin (m+1) ↪ Fin n)
    (p : BridgeFamily n) (i : ((Set.range pick)ᶜ : Set (Fin n))) :
    (splitBridgeSubset pick p).2 i = p i.val := rfl

theorem splitBridgeSubset_measurePreserving {m n : ℕ} (pick : Fin (m+1) ↪ Fin n)
    (μ : Fin n → Measure UnitPath) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (splitBridgeSubset pick) (Measure.pi μ)
      ((Measure.pi fun i => μ (pick i)).prod
        (Measure.pi fun i : ((Set.range pick)ᶜ : Set (Fin n)) => μ i.val)) := by
  let e := pickedIndexEquiv pick
  let ν (i : Fin (m+1) ⊕ ((Set.range pick)ᶜ : Set (Fin n))) := μ (e i)
  have h₁ := measurePreserving_piCongrLeft μ e
  have h₂ := measurePreserving_sumPiEquivProdPi ν
  exact h₂.comp h₁.symm

def replaceBridgeSubset {m n : ℕ} (pick : Fin (m+1) ↪ Fin n) (p : BridgeFamily n) (z : Block m) :
    BridgeFamily n := (splitBridgeSubset pick).symm (z,(splitBridgeSubset pick p).2)

theorem measurable_replaceBridgeSubset {m n : ℕ} (pick : Fin (m+1) ↪ Fin n) :
    Measurable (fun q : BridgeFamily n × Block m => replaceBridgeSubset pick q.1 q.2) :=
  (splitBridgeSubset pick).symm.measurable.comp
    (measurable_snd.prodMk (measurable_snd.comp ((splitBridgeSubset pick).measurable.comp measurable_fst)))

theorem replaceBridgeSubset_at_pick {m n : ℕ} (pick : Fin (m+1) ↪ Fin n) (p : BridgeFamily n)
    (z : Block m) (i : Fin (m+1)) : replaceBridgeSubset pick p z (pick i) = z i := by
  change (splitBridgeSubset pick).symm (z,(splitBridgeSubset pick p).2) (pick i) = z i
  rw [← splitBridgeSubset_apply_fst pick ((splitBridgeSubset pick).symm (z,(splitBridgeSubset pick p).2)) i,
    MeasurableEquiv.apply_symm_apply]

theorem replaceBridgeSubset_off_pick {m n : ℕ} (pick : Fin (m+1) ↪ Fin n) (p : BridgeFamily n)
    (z : Block m) {i : Fin n} (hi : i ∉ Set.range pick) : replaceBridgeSubset pick p z i = p i := by
  let l : ((Set.range pick)ᶜ : Set (Fin n)) := ⟨i,hi⟩
  change (splitBridgeSubset pick).symm (z,(splitBridgeSubset pick p).2) l.val = p l.val
  rw [← splitBridgeSubset_apply_snd pick ((splitBridgeSubset pick).symm (z,(splitBridgeSubset pick p).2)) l,
    MeasurableEquiv.apply_symm_apply,splitBridgeSubset_apply_snd]

theorem integral_normalizedPi_replaceBridgeSubset
    {m n : ℕ} (pick : Fin (m+1) ↪ Fin n)
    (μ : Fin n → Measure UnitPath) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Set (BridgeFamily n)} (hE : MeasurableSet E)
    {F : BridgeFamily n → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ p, ‖F p‖ ≤ C) :
    (∫ p,F p ∂normalizedRestriction (Measure.pi μ) E) =
      ∫ p,(∫ z,F (replaceBridgeSubset pick p z) ∂
        normalizedRestriction (Measure.pi fun i => μ (pick i)) ((replaceBridgeSubset pick p) ⁻¹' E))
        ∂normalizedRestriction (Measure.pi μ) E := by
  let U := Block m × (((Set.range pick)ᶜ : Set (Fin n)) → UnitPath)
  let e := splitBridgeSubset pick
  let μ₁ := Measure.pi fun i => μ (pick i)
  let μ₂ := Measure.pi fun i : ((Set.range pick)ᶜ : Set (Fin n)) => μ i.val
  letI : IsProbabilityMeasure μ₁ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i => μ (pick i)))
  letI : IsProbabilityMeasure μ₂ := inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun i : ((Set.range pick)ᶜ : Set (Fin n)) => μ i.val))
  let A := e.symm ⁻¹' E
  let Q := normalizedRestriction (μ₁.prod μ₂) A
  have hA : MeasurableSet A := e.symm.measurable hE
  have hMeasure : Q.map e.symm = normalizedRestriction (Measure.pi μ) E := by
    have he : MeasurePreserving e.symm (μ₁.prod μ₂) (Measure.pi μ) :=
      (splitBridgeSubset_measurePreserving pick μ).symm
    rw [← he.map_eq]
    change (((μ₁.prod μ₂) A)⁻¹ • (μ₁.prod μ₂).restrict A).map e.symm =
      (((μ₁.prod μ₂).map e.symm E)⁻¹ • ((μ₁.prod μ₂).map e.symm).restrict E)
    rw [Measure.map_apply e.symm.measurable hE,
      Measure.restrict_map e.symm.measurable hE, Measure.map_smul _ e.symm.measurable.aemeasurable]
  let G (p : BridgeFamily n) := ∫ z,F (replaceBridgeSubset pick p z) ∂
    normalizedRestriction μ₁ ((replaceBridgeSubset pick p) ⁻¹' E)
  have hG : Measurable G := (measurable_normalizedRestriction_section_integral μ₁ hA
    (hF.comp e.symm.measurable)).comp (measurable_snd.comp e.measurable)
  change (∫ p,F p ∂normalizedRestriction (Measure.pi μ) E) =
    ∫ p,G p ∂normalizedRestriction (Measure.pi μ) E
  rw [← hMeasure,integral_map e.symm.measurable.aemeasurable hF.aestronglyMeasurable,
    integral_map e.symm.measurable.aemeasurable hG.aestronglyMeasurable]
  refine (normalizedRestriction_prod_integral_joint μ₁ μ₂ hA (hF.comp e.symm.measurable) hC
    (fun x => hB (e.symm x))).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change _ = ∫ x,F (e.symm (x,(e (e.symm p)).2)) ∂
      normalizedRestriction μ₁ ((fun x => e.symm (x,(e (e.symm p)).2)) ⁻¹' E)
    rw [e.apply_symm_apply]
    rfl

end

end AggarwalHuang
