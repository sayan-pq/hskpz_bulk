module

public import HalfSpaceKPZ.Polymer.AiryTopBlockGibbs
public import HalfSpaceKPZ.Polymer.ParabolicHermitePathLimit
public import HalfSpaceKPZ.Probability.PrefixProductLaws
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Finite exterior projections for the top Airy block Gibbs law -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

abbrev AiryTopBlockPrefixExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0) :=
  (Fin (k+1) → C(ℝ,ℝ)) × (Fin (m+1) → C((Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ),ℝ))

/-- Retain a finite prefix of the lower lines, always including the nearest one. -/
@[expose] def airyTopBlockExteriorPrefix (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    AiryTopBlockExterior m a T → AiryTopBlockPrefixExterior m k a T :=
  prefixProductProjection (k+1)

theorem measurable_airyTopBlockExteriorPrefix (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (airyTopBlockExteriorPrefix m k a T) := measurable_prefixProductProjection (k+1)

private def extendExterior {m k : ℕ} {a : ℝ} {T : ℝ≥0} (p : AiryTopBlockPrefixExterior m k a T) :
    AiryTopBlockExterior m a T :=
  (fun i ↦ if hi : i < k+1 then p.1 ⟨i,hi⟩ else p.1 0,p.2)

private theorem continuous_extendExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (extendExterior (m := m) (k := k) (a := a) (T := T)) := by
  apply Continuous.prodMk _ continuous_snd
  apply continuous_pi
  intro i
  change Continuous (fun (p : AiryTopBlockPrefixExterior m k a T) ↦
    if hi : i < k+1 then p.1 ⟨i,hi⟩ else p.1 0)
  split_ifs <;> exact (continuous_apply _).comp continuous_fst

private theorem measurable_extendExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (extendExterior (m := m) (k := k) (a := a) (T := T)) := by
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.of_eval
  intro i
  change Measurable (fun (p : AiryTopBlockPrefixExterior m k a T) ↦
    if hi : i < k+1 then p.1 ⟨i,hi⟩ else p.1 0)
  split_ifs <;> exact (measurable_pi_apply _).comp measurable_fst

/-- The endpoints and nearest surviving lower curve in a finite exterior observation. -/
def airyTopBlockPrefixBridgeParameters (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (p : AiryTopBlockPrefixExterior m k a T) : BrownianBridgeBandParameters (m+1) 1 0 :=
  airyTopBlockBridgeParameters m a T (extendExterior p)

theorem continuous_airyTopBlockPrefixBridgeParameters (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (airyTopBlockPrefixBridgeParameters m k a T) :=
  (continuous_airyTopBlockBridgeParameters m a T).comp (continuous_extendExterior m k a T)

theorem airyTopBlockPrefixBridgeParameters_read (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (p : AiryTopBlockPrefixExterior m k a T) :
    airyTopBlockPrefixBridgeParameters m k a T p =
      (fun i ↦ p.2 i ⟨a,Or.inl le_rfl⟩,
        fun i ↦ p.2 i ⟨a+(T:ℝ),Or.inr le_rfl⟩,
        fun _ ↦ (p.1 0).comp ⟨fun t : ℝ≥0 ↦ a+(t:ℝ),by fun_prop⟩,
        Fin.elim0) := by
  unfold airyTopBlockPrefixBridgeParameters airyTopBlockBridgeParameters extendExterior
  simp

theorem airyTopBlockPrefixBridgeParameters_prefix (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (v : AiryTopBlockExterior m a T) :
    airyTopBlockPrefixBridgeParameters m k a T (airyTopBlockExteriorPrefix m k a T v) =
      airyTopBlockBridgeParameters m a T v := by
  unfold airyTopBlockPrefixBridgeParameters airyTopBlockBridgeParameters extendExterior
    airyTopBlockExteriorPrefix prefixProductProjection
  simp

instance (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (airyTopBlockBridgeKernel m a hT) := by
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  unfold airyTopBlockBridgeKernel
  apply Kernel.IsMarkovKernel.map
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  exact fun t ↦ (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply i)

/-- The Airy bridge law as a kernel on the finite exterior observation. -/
def airyTopBlockPrefixBridgeKernel (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (AiryTopBlockPrefixExterior m k a T) (AiryTopBlockWindow m T) :=
  (airyTopBlockBridgeKernel m a hT).comap extendExterior (measurable_extendExterior m k a T)

theorem airyTopBlockPrefixBridgeKernel_apply (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : AiryTopBlockPrefixExterior m k a T) :
    airyTopBlockPrefixBridgeKernel m k a hT p =
      (brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT (airyTopBlockPrefixBridgeParameters m k a T p)).map
        (fun q i ↦ (q i).restrict (Iic T)) := by
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  have mp : Measurable (fun (q : BrownianBridgeFamily (m+1)) i ↦ (q i).restrict (Iic T)) := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    exact fun t ↦ (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply i)
  rw [airyTopBlockPrefixBridgeKernel,Kernel.comap_apply]
  unfold airyTopBlockBridgeKernel
  rw [Kernel.map_apply _ mp,Kernel.comap_apply]
  rfl

instance (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (airyTopBlockPrefixBridgeKernel m k a hT) := by
  unfold airyTopBlockPrefixBridgeKernel
  infer_instance

theorem airyTopBlockBridgeKernel_apply_eq_prefix (m k : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (v : AiryTopBlockExterior m a T) :
    airyTopBlockBridgeKernel m a hT v =
      airyTopBlockPrefixBridgeKernel m k a hT (airyTopBlockExteriorPrefix m k a T v) := by
  rw [airyTopBlockPrefixBridgeKernel_apply,airyTopBlockPrefixBridgeParameters_prefix]
  unfold airyTopBlockBridgeKernel
  have mp : Measurable (fun (p : BrownianBridgeFamily (m+1)) i ↦ (p i).restrict (Iic T)) :=
    Measurable.of_eval fun i ↦ ((ContinuousMap.continuous_precomp
      ⟨Subtype.val,continuous_subtypeVal⟩).comp (continuous_apply i)).measurable
  rw [Kernel.map_apply _ mp,Kernel.comap_apply]

/-- The joint Gibbs identity tested on all finite exterior projections. -/
@[expose] def ParabolicAiryTopBlockPrefixBrownianGibbs : Prop :=
  ∀ (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
    let E := airyTopBlockExteriorPrefix m k a T ∘ airyTopBlockExterior m a T
    parabolicAiryRankedPathLaw.map (fun f ↦ (E f,airyTopBlockWindow m a T f)) =
      (parabolicAiryRankedPathLaw.map E).compProd (airyTopBlockPrefixBridgeKernel m k a hT)

/-- Finite-prefix Gibbs identities imply the identity with the whole
exterior, since the entire interior stays present in each joint projection. -/
theorem parabolicAiryTopBlockBrownianGibbs_of_prefix
    (h : ParabolicAiryTopBlockPrefixBrownianGibbs) : ParabolicAiryTopBlockBrownianGibbs := by
  intro m a T hT
  let μ := parabolicAiryRankedPathLaw
  let A := airyTopBlockExterior m a T
  let I := airyTopBlockWindow m a T
  let κ := airyTopBlockBridgeKernel m a hT
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  have mA : Measurable A := (continuous_airyTopBlockExterior m a T).measurable
  have mI : Measurable I := (continuous_airyTopBlockWindow m a T).measurable
  let D : AiryTopBlockExterior m a T × AiryTopBlockWindow m T ≃ᵐ _ := MeasurableEquiv.prodAssoc
  let L := μ.map (fun f ↦ (A f,I f))
  let R := (μ.map A).compProd κ
  change L = R
  apply D.map_measurableEquiv_injective
  apply measure_eq_of_map_prefixProductProjection
  intro n
  have hSucc (k : ℕ) : (L.map D).map (prefixProductProjection (k+1)) =
      (R.map D).map (prefixProductProjection (k+1)) := by
    let Q := airyTopBlockExteriorPrefix m k a T
    let D' : AiryTopBlockPrefixExterior m k a T × AiryTopBlockWindow m T ≃ᵐ _ := MeasurableEquiv.prodAssoc
    have mQ := measurable_airyTopBlockExteriorPrefix m k a T
    have hP : prefixProductProjection (k+1) ∘ D =
        D' ∘ (fun p : AiryTopBlockExterior m a T × AiryTopBlockWindow m T ↦ (Q p.1,p.2)) := by
      funext p
      rfl
    have mP : Measurable (fun p : AiryTopBlockExterior m a T × AiryTopBlockWindow m T ↦ (Q p.1,p.2)) :=
      (mQ.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map (measurable_prefixProductProjection (k+1)) D.measurable,
      Measure.map_map (measurable_prefixProductProjection (k+1)) D.measurable,hP,
      ← Measure.map_map D'.measurable mP,← Measure.map_map D'.measurable mP]
    congr 1
    unfold L R
    rw [Measure.map_map mP (mA.prodMk mI),map_compProd_keep_interior_of_factor (μ.map A) mQ κ
      (airyTopBlockPrefixBridgeKernel m k a hT) (airyTopBlockBridgeKernel_apply_eq_prefix m k a hT),
      Measure.map_map mQ mA]
    exact h m k a T hT
  cases n with
  | succ k => exact hSucc k
  | zero =>
    let B := (Fin (m+1) → C((Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ),ℝ)) × AiryTopBlockWindow m T
    let F (p : (Fin 1 → C(ℝ,ℝ)) × B) : (Fin 0 → C(ℝ,ℝ)) × B := (Fin.elim0,p.2)
    have mF : Measurable F := measurable_const.prodMk measurable_snd
    have hF : F ∘ prefixProductProjection 1 = prefixProductProjection 0 := by
      funext p
      exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [← hF,← Measure.map_map mF (measurable_prefixProductProjection 1),
      ← Measure.map_map mF (measurable_prefixProductProjection 1),hSucc 0]

end HalfSpaceKPZ.Polymer
