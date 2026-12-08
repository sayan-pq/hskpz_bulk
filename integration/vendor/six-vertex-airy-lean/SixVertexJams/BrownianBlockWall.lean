import AHPortCompat
import SixVertexJams.BrownianGibbs
import SixVertexJams.BrownianBridgeWall
import Mathlib.Probability.Independence.Basic

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory ProbabilityTheory Brownian

noncomputable section

/-- The closure inequalities for a block. -/
def WeaklyAcceptsBlock (a b : ℝ) (k m : ℕ) (L : Ensemble) (Z : Block m) : Prop :=
  (∀ (i : Fin m) (t : UnitTime), Z i.succ t ≤ Z i.castSucc t) ∧
  (∀ t : UnitTime, L (k + m + 1) (physicalTime a b t) ≤ Z (Fin.last m) t) ∧
  (0 < k → ∀ t : UnitTime, Z 0 t ≤ L (k - 1) (physicalTime a b t))

/-- At least one strict violation of the block constraints. -/
def CrossingBlock (a b : ℝ) (k m : ℕ) (L : Ensemble) : Set (Block m) :=
  {Z | ¬ WeaklyAcceptsBlock a b k m L Z}

theorem isOpen_crossingBlock (a b : ℝ) (k m : ℕ) (L : Ensemble) :
    IsOpen (CrossingBlock a b k m L) := by
  change IsOpen ({Z : Block m | WeaklyAcceptsBlock a b k m L Z}ᶜ)
  rw [isOpen_compl_iff]
  let A (i : Fin m) (t : UnitTime) : Set (Block m) := {Z | Z i.succ t ≤ Z i.castSucc t}
  let B (t : UnitTime) : Set (Block m) := {Z | L (k + m + 1) (physicalTime a b t) ≤ Z (Fin.last m) t}
  let C (t : UnitTime) : Set (Block m) := {Z | 0 < k → Z 0 t ≤ L (k - 1) (physicalTime a b t)}
  have hE : {Z : Block m | WeaklyAcceptsBlock a b k m L Z} =
      (⋂ i, ⋂ t, A i t) ∩ (⋂ t, B t) ∩ (⋂ t, C t) := by
    ext Z
    simp only [WeaklyAcceptsBlock, A, B, C, mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun t hk => h.2.2 hk t⟩,
      fun h => ⟨h.1.1, h.1.2, fun hk t => h.2 t hk⟩⟩
  have hev (i : Fin (m + 1)) (t : UnitTime) : Continuous (fun Z : Block m => Z i t) :=
    (continuous_eval_const (x := t)).comp (continuous_apply i)
  rw [hE]
  refine ((isClosed_iInter fun i => isClosed_iInter fun t => isClosed_le (hev _ _) (hev _ _)).inter
    (isClosed_iInter fun t => isClosed_le continuous_const (hev _ _))).inter (isClosed_iInter fun t => ?_)
  by_cases hk : 0 < k
  · simpa only [C, hk, true_implies] using isClosed_le (hev 0 t) continuous_const
  · simp [C, hk]

theorem disjoint_acceptsBlock_crossingBlock (a b : ℝ) (k m : ℕ) (L : Ensemble) :
    Disjoint {Z | AcceptsBlock a b k m L Z} (CrossingBlock a b k m L) := by
  refine disjoint_left.mpr fun Z hA hC => hC ?_
  exact ⟨fun i t => (hA.1 i t).le, fun t => (hA.2.1 t).le, fun hk t => (hA.2.2 hk t).le⟩

theorem blockBridgeMeasure_eq_pi (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) :
    blockBridgeMeasure diffusion a b k m L =
      Measure.pi (fun i : Fin (m + 1) =>
        affineUnitBridgeMeasure (Real.sqrt (diffusion * (b - a))) (L (k + i) a) (L (k + i) b)) := by
  let T (i : Fin (m + 1)) (f : UnitPath) :=
    unitChord (L (k + i) a) (L (k + i) b) + Real.sqrt (diffusion * (b - a)) • f
  have hT (i : Fin (m + 1)) : Measurable (T i) := by
    let c := Real.sqrt (diffusion * (b - a))
    have hScale : Continuous (fun f : UnitPath => c • f) :=
      (continuous_id (X := UnitPath)).const_smul c
    exact (continuous_const.add hScale).measurable
  letI (i : Fin (m + 1)) : IsProbabilityMeasure (brownianUnitBridgeMeasure.map (T i)) :=
    Measure.isProbabilityMeasure_map (hT i).aemeasurable
  have hMap := Measure.pi_map_pi (μ := fun _ : Fin (m + 1) => brownianUnitBridgeMeasure)
    (f := T) (fun i => (hT i).aemeasurable)
  exact hMap

private theorem blockBridgeMeasure_map_pair (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    (blockBridgeMeasure diffusion a b k m L).map (fun Z => (Z i, Z j)) =
      (affineUnitBridgeMeasure (Real.sqrt (diffusion * (b - a))) (L (k + i) a) (L (k + i) b)).prod
        (affineUnitBridgeMeasure (Real.sqrt (diffusion * (b - a))) (L (k + j) a) (L (k + j) b)) := by
  let μ (i : Fin (m + 1)) := affineUnitBridgeMeasure (Real.sqrt (diffusion * (b - a)))
    (L (k + i) a) (L (k + i) b)
  have hI : iIndepFun (fun i : Fin (m + 1) => (Function.eval i : Block m → UnitPath)) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hM (i : Fin (m + 1)) : Measurable (Function.eval i : Block m → UnitPath) :=
    measurable_pi_apply i
  have h := (indepFun_iff_map_prod_eq_prod_map_map (hM i).aemeasurable (hM j).aemeasurable).mp
    (hI.indepFun hij)
  rw [blockBridgeMeasure_eq_pi]
  change (Measure.pi μ).map (fun Z => (Z i, Z j)) = (μ i).prod (μ j)
  rw [← (measurePreserving_eval μ i).map_eq, ← (measurePreserving_eval μ j).map_eq]
  exact h

private theorem physicalTime_zero (a b : ℝ) : physicalTime a b unitTimeZero = a := by
  simp [unitTimeZero]

private theorem physicalTime_one (a b : ℝ) : physicalTime a b unitTimeOne = b := by
  simp [unitTimeOne]

/-- Under the independent bridge law, every sampled block either avoids
all constraints strictly or crosses one strictly, almost surely. -/
theorem ae_acceptsBlock_or_crossingBlock {diffusion a b : ℝ} (hd : 0 < diffusion) (hab : a < b)
    (k m : ℕ) (L : Ensemble) (hL : StrictlyOrdered L) :
    ∀ᵐ Z ∂blockBridgeMeasure diffusion a b k m L, AcceptsBlock a b k m L Z ∨ Z ∈ CrossingBlock a b k m L := by
  let μ := blockBridgeMeasure diffusion a b k m L
  let c := Real.sqrt (diffusion * (b - a))
  have hc : 0 < c := Real.sqrt_pos.2 (mul_pos hd (sub_pos.2 hab))
  have hPair (i : Fin m) : ∀ᵐ Z ∂μ, Z i.castSucc - Z i.succ ∉ touchesAbove 0 := by
    rw [ae_iff]
    push_neg
    let E : Set (UnitPath × UnitPath) := {p | p.1 - p.2 ∈ touchesAbove 0}
    have hE : MeasurableSet E :=
      (continuous_fst.sub continuous_snd).measurable (measurableSet_touchesAbove 0)
    have hM : Measurable (fun Z : Block m => (Z i.castSucc, Z i.succ)) :=
      (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
    change μ ((fun Z : Block m => (Z i.castSucc, Z i.succ)) ⁻¹' E) = 0
    have hNe : i.castSucc ≠ i.succ := by
      intro h
      have h' := congrArg Fin.val h
      simp at h'
    rw [← Measure.map_apply hM hE, show μ = blockBridgeMeasure diffusion a b k m L from rfl,
      blockBridgeMeasure_map_pair diffusion a b k m L hNe]
    apply affineUnitBridgeMeasure_sub_touchesAbove hc
    · simpa only [Fin.val_succ, Fin.coe_castSucc, ← Nat.add_assoc] using hL (k + i) a
    · simpa only [Fin.val_succ, Fin.coe_castSucc, ← Nat.add_assoc] using hL (k + i) b
  have hLo : ∀ᵐ Z ∂μ, Z (Fin.last m) ∉ touchesAbove ((L (k + m + 1)).comp (physicalTime a b)) := by
    rw [ae_iff]
    push_neg
    let wall := (L (k + m + 1)).comp (physicalTime a b)
    have hM : Measurable (Function.eval (Fin.last m) : Block m → UnitPath) := measurable_pi_apply _
    change μ (Function.eval (Fin.last m) ⁻¹' touchesAbove wall) = 0
    rw [← Measure.map_apply hM (measurableSet_touchesAbove wall), show μ = blockBridgeMeasure diffusion a b k m L from rfl,
      blockBridgeMeasure_eq_pi,
      (measurePreserving_eval _ (Fin.last m)).map_eq]
    apply affineUnitBridgeMeasure_touchesAbove hc
    · simpa only [wall, ContinuousMap.comp_apply, physicalTime_zero, Fin.val_last] using hL (k + m) a
    · simpa only [wall, ContinuousMap.comp_apply, physicalTime_one, Fin.val_last] using hL (k + m) b
  have hUp : ∀ᵐ Z ∂μ, 0 < k → (L (k - 1)).comp (physicalTime a b) - Z 0 ∉ touchesAbove 0 := by
    by_cases hk : 0 < k
    · rw [ae_iff]
      simp only [hk, true_implies, not_not]
      let wall := (L (k - 1)).comp (physicalTime a b)
      have hM : Measurable (Function.eval (0 : Fin (m + 1)) : Block m → UnitPath) := measurable_pi_apply _
      change μ (Function.eval (0 : Fin (m + 1)) ⁻¹' {f | wall - f ∈ touchesAbove 0}) = 0
      rw [← Measure.map_apply hM (measurableSet_touchesBelow wall), show μ = blockBridgeMeasure diffusion a b k m L from rfl,
        blockBridgeMeasure_eq_pi,
        (measurePreserving_eval _ (0 : Fin (m + 1))).map_eq]
      have he : k - 1 + 1 = k := Nat.sub_add_cancel hk
      apply affineUnitBridgeMeasure_touchesBelow hc
      · simpa only [wall, ContinuousMap.comp_apply, physicalTime_zero, Fin.val_zero, Nat.add_zero, he] using hL (k - 1) a
      · simpa only [wall, ContinuousMap.comp_apply, physicalTime_one, Fin.val_zero, Nat.add_zero, he] using hL (k - 1) b
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [ae_all_iff.mpr hPair, hLo, hUp] with Z hP hB hC
  by_cases hW : WeaklyAcceptsBlock a b k m L Z
  · left
    refine ⟨fun i t => ?_, fun t => ?_, fun hk t => ?_⟩
    · have hLe := hW.1 i t
      refine lt_of_le_of_ne hLe fun he => hP i ⟨?_, t, ?_⟩
      · intro s
        simpa only [ContinuousMap.sub_apply, ContinuousMap.zero_apply, sub_nonneg] using hW.1 i s
      · simpa only [ContinuousMap.sub_apply, ContinuousMap.zero_apply, sub_eq_zero] using he.symm
    · refine lt_of_le_of_ne (hW.2.1 t) fun he => hB ⟨hW.2.1, t, he.symm⟩
    · refine lt_of_le_of_ne (hW.2.2 hk t) fun he => hC hk ⟨?_, t, ?_⟩
      · intro s
        simpa only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.zero_apply, sub_nonneg] using hW.2.2 hk s
      · simpa only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.zero_apply, sub_eq_zero] using he.symm
  · exact Or.inr hW

end

end SixVertexJams.LineEnsemble
