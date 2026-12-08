import AggarwalHuang.CouplingComposition
import AggarwalHuang.GaussianGapParameters
import AggarwalHuang.OrderedMidpointKernel

/-!
# The bottom-rank induction for midpoint gap comparison

Lemma 5.12 first couples the bottom heights, then couples the conditioned
upper vectors. The bottom clearances and the upper gaps together control
every adjacent gap of the reconstructed vector.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

/-- Compare the clearances at both walls and every adjacent gap. -/
def MidpointGapOrder {n : ℕ} (lower upper lower' upper' : ℝ)
    (x y : Fin (n + 1) → ℝ) : Prop :=
  x (Fin.last n) - lower ≤ y (Fin.last n) - lower' ∧
  upper - x 0 ≤ upper' - y 0 ∧ ∀ j, endpointGap x j ≤ endpointGap y j

theorem measurableSet_midpointGapOrder {n : ℕ} (lower upper lower' upper' : ℝ) :
    MeasurableSet {p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) |
      MidpointGapOrder lower upper lower' upper' p.1 p.2} := by
  have hx (i : Fin (n+1)) : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hy (i : Fin (n+1)) : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hEq : {p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) |
      ∀ j, endpointGap p.1 j ≤ endpointGap p.2 j} =
      ⋂ j : Fin n, {p | endpointGap p.1 j ≤ endpointGap p.2 j} := by
    ext p
    simp
  have hGaps : MeasurableSet {p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) |
      ∀ j, endpointGap p.1 j ≤ endpointGap p.2 j} := by
    rw [hEq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((hx j.castSucc).sub (hx j.succ)) ((hy j.castSucc).sub (hy j.succ))
  unfold MidpointGapOrder
  exact (measurableSet_le ((hx _).sub_const _) ((hy _).sub_const _)).inter
    ((measurableSet_le (measurable_const.sub (hx _)) (measurable_const.sub (hy _))).inter hGaps)

/-- Appending the bottom rank transfers the lower clearance of the
upper vectors to the last adjacent gap of the full vectors. -/
theorem midpointGapOrder_of_bottom_and_upper {n : ℕ}
    {lower upper lower' upper' : ℝ} {x y : Fin (n+2) → ℝ}
    (hBottom : x (Fin.last (n+1)) - lower ≤ y (Fin.last (n+1)) - lower')
    (hUpper : MidpointGapOrder (x (Fin.last (n+1))) upper (y (Fin.last (n+1))) upper'
      (fun i => x i.castSucc) (fun i => y i.castSucc)) :
    MidpointGapOrder lower upper lower' upper' x y := by
  refine ⟨hBottom, hUpper.2.1, fun j => ?_⟩
  induction j using Fin.lastCases with
  | last => exact hUpper.1
  | cast j => exact hUpper.2.2 j

/-- Rebuild the two complete midpoint vectors from bottom and upper pairs. -/
def midpointPairRebuild (n : ℕ)
    (z : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) :
    (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) :=
  let split := bottomMidpointSplit n
  (split.symm (z.1.1, z.2.1), split.symm (z.1.2, z.2.2))

theorem measurable_midpointPairRebuild (n : ℕ) : Measurable (midpointPairRebuild n) :=
  ((bottomMidpointSplit n).symm.measurable.comp (measurable_fst.prodMap measurable_fst)).prodMk
    ((bottomMidpointSplit n).symm.measurable.comp (measurable_snd.prodMap measurable_snd))

theorem midpoint_coupling_marginals_of_bottom {n : ℕ}
    {means means' : Fin (n + 2) → ℝ} {variance : NNReal}
    {lower upper lower' upper' : ℝ}
    {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (hBottomL : π.fst =
      ((orderedMidpointLaw means variance lower upper).map (bottomMidpointSplit (n+1))).fst)
    (hBottomR : π.snd =
      ((orderedMidpointLaw means' variance lower' upper').map (bottomMidpointSplit (n+1))).fst)
    {κ : Kernel (ℝ × ℝ) ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ))} [IsMarkovKernel κ]
    (hUpperL : ∀ᵐ p ∂π, (κ p).fst =
      orderedMidpointBottomKernel (fun i => means i.castSucc) variance lower upper p.1)
    (hUpperR : ∀ᵐ p ∂π, (κ p).snd =
      orderedMidpointBottomKernel (fun i => means' i.castSucc) variance lower' upper' p.2) :
    let ξ := (π ⊗ₘ κ).map (midpointPairRebuild (n+1))
    ξ.fst = orderedMidpointLaw means variance lower upper ∧
      ξ.snd = orderedMidpointLaw means' variance lower' upper' := by
  let split := bottomMidpointSplit (n+1)
  let rebuild := midpointPairRebuild (n+1)
  have hmLeft : Measurable (Prod.map (Prod.fst : ℝ × ℝ → ℝ)
      (Prod.fst : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) → _)) :=
    measurable_fst.prodMap measurable_fst
  have hmRight : Measurable (Prod.map (Prod.snd : ℝ × ℝ → ℝ)
      (Prod.snd : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) → _)) :=
    measurable_snd.prodMap measurable_snd
  have hm : Measurable rebuild := measurable_midpointPairRebuild _
  letI : IsMarkovKernel (orderedMidpointBottomKernel
      (fun i => means i.castSucc) variance lower upper) := by
    unfold orderedMidpointBottomKernel
    infer_instance
  letI : IsMarkovKernel (orderedMidpointBottomKernel
      (fun i => means' i.castSucc) variance lower' upper') := by
    unfold orderedMidpointBottomKernel
    infer_instance
  refine ⟨?_, ?_⟩
  · change ((π ⊗ₘ κ).map rebuild).map Prod.fst = _
    rw [Measure.map_map measurable_fst hm]
    change (π ⊗ₘ κ).map (split.symm ∘ Prod.map Prod.fst Prod.fst) = _
    rw [← Measure.map_map split.symm.measurable hmLeft, map_compProd_of_kernel_marginal
      measurable_fst measurable_fst hUpperL]
    change ((π.fst) ⊗ₘ
      orderedMidpointBottomKernel (fun i => means i.castSucc) variance lower upper).map split.symm = _
    rw [hBottomL, ← orderedMidpointLaw_bottom_disintegrate means variance lower upper,
      Measure.map_map split.symm.measurable split.measurable]
    have heq : split.symm ∘ split = id := funext split.symm_apply_apply
    rw [heq, Measure.map_id]
  · change ((π ⊗ₘ κ).map rebuild).map Prod.snd = _
    rw [Measure.map_map measurable_snd hm]
    change (π ⊗ₘ κ).map (split.symm ∘ Prod.map Prod.snd Prod.snd) = _
    rw [← Measure.map_map split.symm.measurable hmRight, map_compProd_of_kernel_marginal
      measurable_snd measurable_snd hUpperR]
    change ((π.snd) ⊗ₘ
      orderedMidpointBottomKernel (fun i => means' i.castSucc) variance lower' upper').map split.symm = _
    rw [hBottomR, ← orderedMidpointLaw_bottom_disintegrate means' variance lower' upper',
      Measure.map_map split.symm.measurable split.measurable]
    have heq : split.symm ∘ split = id := funext split.symm_apply_apply
    rw [heq, Measure.map_id]

/-- Package the bottom-first coupling in Lemma 5.12. Once a measurable
family of couplings for the conditioned upper vectors is available,
composition produces a coupling for the full ordered midpoint laws. -/
theorem midpoint_gap_coupling_of_bottom_couplings {n : ℕ}
    {means means' : Fin (n + 2) → ℝ} {variance : NNReal}
    {lower upper lower' upper' : ℝ}
    {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (hBottomL : π.fst =
      ((orderedMidpointLaw means variance lower upper).map (bottomMidpointSplit (n+1))).fst)
    (hBottomR : π.snd =
      ((orderedMidpointLaw means' variance lower' upper').map (bottomMidpointSplit (n+1))).fst)
    (hBottom : ∀ᵐ p ∂π, p.1 - lower ≤ p.2 - lower')
    {κ : Kernel (ℝ × ℝ) ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ))} [IsMarkovKernel κ]
    (hUpperL : ∀ᵐ p ∂π, (κ p).fst =
      orderedMidpointBottomKernel (fun i => means i.castSucc) variance lower upper p.1)
    (hUpperR : ∀ᵐ p ∂π, (κ p).snd =
      orderedMidpointBottomKernel (fun i => means' i.castSucc) variance lower' upper' p.2)
    (hUpper : ∀ᵐ p ∂π, ∀ᵐ q ∂κ p, MidpointGapOrder p.1 upper p.2 upper' q.1 q.2) :
    let ξ := (π ⊗ₘ κ).map (midpointPairRebuild (n+1))
    ξ.fst = orderedMidpointLaw means variance lower upper ∧
      ξ.snd = orderedMidpointLaw means' variance lower' upper' ∧
      ∀ᵐ p ∂ξ, MidpointGapOrder lower upper lower' upper' p.1 p.2 := by
  let split := bottomMidpointSplit (n+1)
  let rebuild := midpointPairRebuild (n+1)
  have hm : Measurable rebuild := measurable_midpointPairRebuild _
  obtain ⟨hL,hR⟩ := midpoint_coupling_marginals_of_bottom hBottomL hBottomR hUpperL hUpperR
  refine ⟨hL,hR,?_⟩
  · have hMeasRel := measurableSet_midpointGapOrder (n := n+1) lower upper lower' upper'
    apply (ae_map_iff hm.aemeasurable hMeasRel).mpr
    apply (Measure.ae_compProd_iff (hm hMeasRel)).mpr
    filter_upwards [hBottom, hUpper] with p hp hRest
    filter_upwards [hRest] with q hq
    change MidpointGapOrder lower upper lower' upper'
      (split.symm (p.1, q.1)) (split.symm (p.2, q.2))
    have hL := split.apply_symm_apply (p.1, q.1)
    have hR := split.apply_symm_apply (p.2, q.2)
    have hLF : (split.symm (p.1, q.1)) (Fin.last (n+1)) = p.1 := by
      exact (bottomMidpointSplit_fst (split.symm (p.1, q.1))).symm.trans
        (congrArg Prod.fst hL)
    have hRF : (split.symm (p.2, q.2)) (Fin.last (n+1)) = p.2 := by
      exact (bottomMidpointSplit_fst (split.symm (p.2, q.2))).symm.trans
        (congrArg Prod.fst hR)
    have hLS : (fun i => (split.symm (p.1, q.1)) i.castSucc) = q.1 := by
      funext i
      exact (bottomMidpointSplit_snd (split.symm (p.1, q.1)) i).symm.trans
        (congrFun (congrArg Prod.snd hL) i)
    have hRS : (fun i => (split.symm (p.2, q.2)) i.castSucc) = q.2 := by
      funext i
      exact (bottomMidpointSplit_snd (split.symm (p.2, q.2)) i).symm.trans
        (congrFun (congrArg Prod.snd hR) i)
    apply midpointGapOrder_of_bottom_and_upper
    · simpa only [hLF, hRF] using hp
    · simpa only [hLF, hRF, hLS, hRS] using hq

end AggarwalHuang
