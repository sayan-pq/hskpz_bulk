import AHPortCompat
import AggarwalHuang.UnitBridgeAvoidancePositivity
import AggarwalHuang.ReferenceBridgeTail
import AggarwalHuang.BridgeUnitTransforms

/-!
# Conditioning a strict watermelon on its lower paths
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

/-- Reassemble a lower block and a top block in descending rank order. -/
def mergeWatermelonBlocks (n m : ℕ) :
    (Block m × Block n) ≃ᵐ BridgeFamily ((n+1)+(m+1)) :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Fin (m+1) => UnitPath)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin ((n+1)+(m+1)) => UnitPath) finSumFinEquiv))

theorem mergeWatermelonBlocks_top {n m : ℕ} (p : Block m × Block n) (i : Fin (n+1)) :
    mergeWatermelonBlocks n m p (Fin.castAdd (m+1) i) = p.2 i := by
  exact Equiv.piCongrLeft_sumInl (fun _ => UnitPath) finSumFinEquiv p.2 p.1 i

theorem mergeWatermelonBlocks_lower {n m : ℕ} (p : Block m × Block n) (i : Fin (m+1)) :
    mergeWatermelonBlocks n m p (Fin.natAdd (n+1) i) = p.1 i := by
  exact Equiv.piCongrLeft_sumInr (fun _ => UnitPath) finSumFinEquiv p.2 p.1 i

/-- In the split law the exterior occupies the first coordinate. -/
def strictWatermelonSplitLaw {n m : ℕ} (x y : Fin ((n+1)+(m+1)) → ℝ)
    (hx : StrictAnti x) (hy : StrictAnti y) : Measure (Block m × Block n) :=
  (freeBrownianBlockLaw x y hx hy).toMeasure.map (mergeWatermelonBlocks n m).symm

set_option synthInstance.maxHeartbeats 100000 in
private theorem mergeWatermelonBlocks_measurePreserving {n m : ℕ}
    (x y : Fin ((n+1)+(m+1)) → ℝ) :
    MeasurePreserving (mergeWatermelonBlocks n m)
      ((independentUnitBridges (fun i : Fin (m+1) => x (Fin.natAdd (n+1) i))
          (fun i : Fin (m+1) => y (Fin.natAdd (n+1) i))).prod
        (independentUnitBridges (fun i : Fin (n+1) => x (Fin.castAdd (m+1) i))
          (fun i : Fin (n+1) => y (Fin.castAdd (m+1) i))))
      (independentUnitBridges x y) := by
  let W (i : Fin ((n+1)+(m+1))) := brownianUnitBridgeFromTo (x i) (y i)
  letI (i : Fin ((n+1)+(m+1))) : SigmaFinite (W i) := by unfold W; infer_instance
  have hPi := measurePreserving_piCongrLeft W
    (finSumFinEquiv : Fin (n+1) ⊕ Fin (m+1) ≃ _)
  have hProduct := measurePreserving_sumPiEquivProdPi_symm (fun i => W (finSumFinEquiv i))
  exact (hPi.comp hProduct).comp Measure.measurePreserving_swap

private theorem mergeWatermelonBlocks_ordered_iff {n m : ℕ} (p : Block m × Block n) :
    mergeWatermelonBlocks n m p ∈ freeBlockOrdered ((n+1)+m) ↔
      p.1 ∈ freeBlockOrdered m ∧ p.2 ∈ unitBridgeAvoidanceEvent (fun t => (p.1 0 t : EReal)) (fun _ => ⊤) := by
  let z := mergeWatermelonBlocks n m p
  have hAnti : z ∈ freeBlockOrdered ((n+1)+m) ↔ ∀ t, StrictAnti (fun i => z i t) := by
    rw [mem_freeBlockOrdered]
    simp only [Fin.strictAnti_iff_succ_lt]
    exact forall_comm
  rw [hAnti,unitBridgeAvoidanceEvent_lowerWall_eq]
  constructor
  · intro hO
    refine ⟨mem_freeBlockOrdered.mpr fun i t => ?_,mem_freeBlockOrdered.mpr fun i t => ?_,?_⟩
    · have hi : Fin.natAdd (n+1) i.castSucc < Fin.natAdd (n+1) i.succ := by
        exact Fin.lt_def.mpr (by simp)
      simpa only [z,mergeWatermelonBlocks_lower] using hO t hi
    · have hi : Fin.castAdd (m+1) i.castSucc < Fin.castAdd (m+1) i.succ := by
        exact Fin.lt_def.mpr (by simp)
      simpa only [z,mergeWatermelonBlocks_top] using hO t hi
    · intro t
      have hi : Fin.castAdd (m+1) (Fin.last n) < Fin.natAdd (n+1) (0 : Fin (m+1)) := by
        exact Fin.lt_def.mpr (by simp)
      exact sub_pos.mpr (by simpa only [z,mergeWatermelonBlocks_top,mergeWatermelonBlocks_lower] using hO t hi)
  · rintro ⟨hLower,hTop,hFloor⟩ t a b hab
    have hL : StrictAnti (fun i => p.1 i t) :=
      Fin.strictAnti_iff_succ_lt.mpr fun i => mem_freeBlockOrdered.mp hLower i t
    have hT : StrictAnti (fun i => p.2 i t) :=
      Fin.strictAnti_iff_succ_lt.mpr fun i => mem_freeBlockOrdered.mp hTop i t
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin (n+1) ⊕ Fin (m+1) ≃ _).surjective a
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (n+1) ⊕ Fin (m+1) ≃ _).surjective b
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change Fin.castAdd (m+1) i < Fin.castAdd (m+1) j at hab
        have hij : i < j := Fin.lt_def.mpr (Fin.lt_def.mp hab)
        change z (Fin.castAdd (m+1) j) t < z (Fin.castAdd (m+1) i) t
        simpa only [z,mergeWatermelonBlocks_top] using hT hij
      | inr j =>
        have hCross : p.1 j t < p.2 i t :=
          (hL.antitone (Fin.zero_le j)).trans_lt
            ((sub_pos.mp (hFloor t)).trans_le (hT.antitone (Fin.le_last i)))
        change z (Fin.natAdd (n+1) j) t < z (Fin.castAdd (m+1) i) t
        simpa only [z,mergeWatermelonBlocks_lower,mergeWatermelonBlocks_top] using hCross
    | inr i =>
      cases j with
      | inl j =>
        change Fin.natAdd (n+1) i < Fin.castAdd (m+1) j at hab
        have hh := Fin.lt_def.mp hab
        have hj := j.isLt
        change (n+1)+i.val < j.val at hh
        omega
      | inr j =>
        change Fin.natAdd (n+1) i < Fin.natAdd (n+1) j at hab
        have hh := Fin.lt_def.mp hab
        change (n+1)+i.val < (n+1)+j.val at hh
        have hij : i < j := Fin.lt_def.mpr (by omega)
        change z (Fin.natAdd (n+1) j) t < z (Fin.natAdd (n+1) i) t
        simpa only [z,mergeWatermelonBlocks_lower] using hL hij

/-- Given the lower curves of a strict watermelon, the upper curves are
independent bridges with the original upper endpoints conditioned on order
and avoidance of the immediately adjacent lower path. -/
theorem strictWatermelon_topConditional {n m : ℕ} {x y : Fin ((n+1)+(m+1)) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    let ω := strictWatermelonSplitLaw (n := n) (m := m) x y hx hy
    let μ := independentUnitBridges (fun i : Fin (n+1) => x (Fin.castAdd (m+1) i))
      (fun i : Fin (n+1) => y (Fin.castAdd (m+1) i))
    ∃ κ : Kernel (Block m) (Block n), IsMarkovKernel κ ∧
      ω = ω.fst ⊗ₘ κ ∧
      ∀ᵐ z ∂ω.fst,
        0 < μ (unitBridgeAvoidanceEvent (fun t => (z 0 t : EReal)) (fun _ => ⊤)) ∧
        κ z = normalizedRestriction μ (unitBridgeAvoidanceEvent (fun t => (z 0 t : EReal)) (fun _ => ⊤)) := by
  dsimp only
  let μ := independentUnitBridges (fun i : Fin (n+1) => x (Fin.castAdd (m+1) i))
    (fun i : Fin (n+1) => y (Fin.castAdd (m+1) i))
  let ν := independentUnitBridges (fun i : Fin (m+1) => x (Fin.natAdd (n+1) i))
    (fun i : Fin (m+1) => y (Fin.natAdd (n+1) i))
  let e := mergeWatermelonBlocks n m
  let A := freeBlockOrdered ((n+1)+m)
  let E := e ⁻¹' A
  let P := (ν.prod μ)[|E]
  let ω := strictWatermelonSplitLaw (n := n) (m := m) x y hx hy
  have he : MeasurePreserving e (ν.prod μ) (independentUnitBridges x y) :=
    mergeWatermelonBlocks_measurePreserving x y
  have hA : MeasurableSet A := (isOpen_freeBlockOrdered _).measurableSet
  have hE : MeasurableSet E := e.measurable hA
  have hP : P.map e = (freeBrownianBlockLaw x y hx hy).toMeasure := by
    change (normalizedRestriction (ν.prod μ) (e ⁻¹' A)).map e = _
    rw [normalizedRestriction_map e.measurable _ hA,he.map_eq,freeBrownianBlockLaw_eq_cond hx hy]
    rfl
  have hω : ω = P := by
    change (freeBrownianBlockLaw x y hx hy).toMeasure.map e.symm = _
    rw [← hP,Measure.map_map e.symm.measurable e.measurable]
    rw [show e.symm ∘ e = id from funext e.symm_apply_apply,Measure.map_id]
  let κ := sectionConditionKernel μ E hE 0
  refine ⟨κ,inferInstance,?_ ,?_⟩
  · change ω = ω.fst ⊗ₘ κ
    rw [hω]
    exact cond_prod_eq_sectionConditionKernel hE _
  · change ∀ᵐ lower ∂ω.fst, _
    rw [hω]
    let S (lower : Block m) := (fun top : Block n => (lower,top)) ⁻¹' E
    have hSupport : ∀ᵐ p ∂P, p ∈ E := Measure.ae_smul_measure (ae_restrict_mem hE) _
    have hTail : ∀ᵐ lower ∂P.fst, lower ∈ freeBlockOrdered m := by
      apply (ae_map_iff measurable_fst.aemeasurable (isOpen_freeBlockOrdered _).measurableSet).mpr
      exact hSupport.mono fun p hp => (mergeWatermelonBlocks_ordered_iff p).mp hp |>.1
    let B : Set (Block m) := {lower | μ (S lower) = 0}
    have hB : MeasurableSet B := (measurable_measure_prodMk_left (ν := μ) hE) (measurableSet_singleton 0)
    have hBP : P.fst B = 0 := by
      rw [Measure.fst_apply hB,cond_apply' (measurable_fst hB),
        Measure.prod_apply (hE.inter (measurable_fst hB))]
      have hSec (lower : Block m) : μ ((Prod.mk lower) ⁻¹' (E ∩ Prod.fst ⁻¹' B)) = 0 := by
        by_cases hL : lower ∈ B
        · have hEq : (Prod.mk lower) ⁻¹' (E ∩ Prod.fst ⁻¹' B) = S lower := by
            ext top
            change (top ∈ S lower ∧ lower ∈ B) ↔ top ∈ S lower
            simp [hL]
          rw [hEq]
          exact hL
        · have hEq : (Prod.mk lower) ⁻¹' (E ∩ Prod.fst ⁻¹' B) = ∅ := by
            ext top
            change (top ∈ S lower ∧ lower ∈ B) ↔ False
            simp [hL]
          rw [hEq,measure_empty]
      simp only [hSec,lintegral_zero,mul_zero]
    have hMass : ∀ᵐ lower ∂P.fst, μ (S lower) ≠ 0 := by
      apply ae_iff.mpr
      simpa only [not_not] using hBP
    filter_upwards [hTail,hMass] with z hz hZ
    have hSec : S z = unitBridgeAvoidanceEvent (fun t => (z 0 t : EReal)) (fun _ => ⊤) := by
      ext p
      change mergeWatermelonBlocks n m (z,p) ∈ A ↔ _
      rw [mergeWatermelonBlocks_ordered_iff]
      exact and_iff_right hz
    have hApply := sectionConditionKernel_apply_of_ne_zero μ (R := E) (hR := hE) 0 hZ
    change κ z = μ[|S z] at hApply
    exact ⟨pos_iff_ne_zero.mpr (hSec ▸ hZ),hApply.trans (congrArg (fun S => μ[|S]) hSec)⟩

theorem splitWatermelon_top {n m : ℕ} (p : BridgeFamily ((n+1)+(m+1))) (i : Fin (n+1)) :
    ((mergeWatermelonBlocks n m).symm p).2 i = p (Fin.castAdd (m+1) i) := by
  rw [← mergeWatermelonBlocks_top ((mergeWatermelonBlocks n m).symm p) i,
    MeasurableEquiv.apply_symm_apply]

theorem splitWatermelon_lower {n m : ℕ} (p : BridgeFamily ((n+1)+(m+1))) (i : Fin (m+1)) :
    ((mergeWatermelonBlocks n m).symm p).1 i = p (Fin.natAdd (n+1) i) := by
  rw [← mergeWatermelonBlocks_lower ((mergeWatermelonBlocks n m).symm p) i,
    MeasurableEquiv.apply_symm_apply]

instance strictWatermelonSplitLaw_isProbability {n m : ℕ} {x y : Fin ((n+1)+(m+1)) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    IsProbabilityMeasure (strictWatermelonSplitLaw (n := n) (m := m) x y hx hy) :=
  Measure.isProbabilityMeasure_map (mergeWatermelonBlocks n m).symm.measurable.aemeasurable

set_option synthInstance.maxHeartbeats 100000 in
/-- Integrate a top-block event while restricting the lower curves to an exterior event. -/
theorem strictWatermelonSplitLaw_rectangle {n m : ℕ} {x y : Fin ((n+1)+(m+1)) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) {F : Set (Block m)} (hF : MeasurableSet F)
    {H : Set (Block n)} (hH : MeasurableSet H) :
    let ω := strictWatermelonSplitLaw (n := n) (m := m) x y hx hy
    let μ := independentUnitBridges (fun i : Fin (n+1) => x (Fin.castAdd (m+1) i))
      (fun i : Fin (n+1) => y (Fin.castAdd (m+1) i))
    ω (F ×ˢ H) = ∫⁻ z in F, normalizedRestriction μ
      (unitBridgeAvoidanceEvent (fun t => (z 0 t : EReal)) (fun _ => ⊤)) H ∂ω.fst := by
  dsimp only
  let ω := strictWatermelonSplitLaw (n := n) (m := m) x y hx hy
  letI : IsProbabilityMeasure ω := strictWatermelonSplitLaw_isProbability hx hy
  let μ := independentUnitBridges (fun i : Fin (n+1) => x (Fin.castAdd (m+1) i))
    (fun i : Fin (n+1) => y (Fin.castAdd (m+1) i))
  obtain ⟨κ,hκ,hJoint,hCond⟩ := strictWatermelon_topConditional hx hy
  letI : IsMarkovKernel κ := hκ
  have hJ : ω = ω.fst ⊗ₘ κ := hJoint
  calc
    ω (F ×ˢ H) = (ω.fst ⊗ₘ κ) (F ×ˢ H) := congrArg (fun ξ : Measure (Block m × Block n) => ξ (F ×ˢ H)) hJ
    _ = ∫⁻ z in F, κ z H ∂ω.fst := Measure.compProd_apply_prod hF hH
    _ = _ := by
      have hEq := hCond.mono fun z hz => congrArg (fun P : Measure (Block n) => P H) hz.2
      exact lintegral_congr_ae (hEq.filter_mono (ae_mono Measure.restrict_le_self))

end
end AggarwalHuang
