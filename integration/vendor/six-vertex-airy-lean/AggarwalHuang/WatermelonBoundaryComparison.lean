import SixVertexJams.ClosedBridgeHermitianLaw
import SixVertexJams.FreeBrownianBlockLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Approximating a zero-endpoint watermelon from above

The reference strict bridges used in Section 6.3 can have positive
distinct endpoints converging to zero. The known zero-endpoint path
identity and portmanteau transfer open norm estimates from Hermitian
bridge paths to these reference bridges.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

theorem norm_bridgeFamilyToDescendingEigenPath_eq {n : ℕ} (p : BridgeFamily n) :
    ‖bridgeFamilyToDescendingEigenPath p‖ = ‖p‖ := by
  refine le_antisymm ?_ ?_
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (norm_le_pi_norm p _)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    let j : Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n).symm i).rev
    have h : bridgeFamilyToDescendingEigenPath p t j = p i t := by
      simp [bridgeFamilyToDescendingEigenPath, j]
    rw [← h]
    exact (norm_le_pi_norm _ _).trans (ContinuousMap.norm_coe_le_norm _ _)

theorem norm_reverseBlock_eq {m : ℕ} (p : Block m) : ‖reverseBlock p‖ = ‖p‖ := by
  have h (p : Block m) : ‖reverseBlock p‖ ≤ ‖p‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm p i.rev
  exact le_antisymm (h p) (by simpa only [reverseBlock_reverseBlock] using h (reverseBlock p))

private def approachingZeroEndpoints (m j : ℕ) : strictChamber (m+1) :=
  ⟨fun i => ((i.val:ℝ)+1)/((j:ℝ)+1), fun i i' h =>
    div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right h 1) (by positivity)⟩

private theorem approachingZeroEndpoints_tendsto (m : ℕ) :
    Tendsto (fun j => (approachingZeroEndpoints m j).val) atTop (𝓝 (zeroChamberPoint (m+1)).val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

/-- The descending path law of a coalesced unit watermelon. -/
def closedWatermelonLaw (m : ℕ) : ProbabilityMeasure (Block m) :=
  (closedNonintersectingUnitBridgeLaw (zeroChamberPoint (m+1)) (zeroChamberPoint (m+1))).map
    reverseBlock

/-- Strict, positive pins arbitrarily close to zero preserve a strict
probability bound for an open event of the coalesced law. -/
theorem exists_smallPositiveReferenceEndpoints_of_closedWatermelonOpen {m : ℕ} {q : ℝ≥0∞}
    {d : ℝ} (hd : 0 < d) {G : Set (Block m)} (hG : IsOpen G)
    (h : q < (closedWatermelonLaw m : Measure (Block m)) G) :
    ∃ (y : Fin (m+1) → ℝ) (hy : StrictAnti y), (∀ i, y i ∈ Ico 0 d) ∧
      q < (freeBrownianBlockLaw y y hy hy : Measure (Block m)) G := by
  let X := approachingZeroEndpoints m
  let Y (j : ℕ) := (X j).val ∘ Fin.rev
  have hY (j : ℕ) : StrictAnti (Y j) :=
    fun i i' h => (X j).property (Fin.rev_lt_rev.mpr h)
  let L (j : ℕ) := freeBrownianBlockLaw (Y j) (Y j) (hY j) (hY j)
  let c := zeroChamberPoint (m+1)
  let P := closedNonintersectingUnitBridgeLaw c c
  have hP := tendsto_nonintersectingUnitBridgeLaw_of_tendsto_closed
    (x := c) (y := c) (xs := X) (ys := X)
    (approachingZeroEndpoints_tendsto m) (approachingZeroEndpoints_tendsto m)
  have hMap : Tendsto L atTop (𝓝 (P.map reverseBlock)) := by
    refine ((ProbabilityMeasure.continuous_map (continuous_reverseBlock m)).tendsto P |>.comp hP).congr ?_
    intro j
    apply Subtype.ext
    change (nonintersectingUnitBridgeMeasure (X j).val (X j).val).map reverseBlock =
      (freeBrownianBlockLaw (Y j) (Y j) (hY j) (hY j) : Measure (Block m))
    have he : Y j ∘ Fin.rev = (X j).val := by funext i; simp [Y]
    rw [freeBrownianBlockLaw_eq_reverse (hY j) (hY j), he]
  have hMap' : Tendsto L atTop (𝓝 (closedWatermelonLaw m)) := hMap
  have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hMap' hG
  have hEv := eventually_lt_of_lt_liminf (h.trans_le hb)
  have hY₀ : Tendsto (fun j => Y j 0) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  obtain ⟨j,hj,hj'⟩ := (hEv.and (hY₀.eventually (gt_mem_nhds hd))).exists
  exact ⟨Y j,hY j,fun i => ⟨div_nonneg (by positivity) (by positivity),
    ((hY j).antitone (Fin.zero_le i)).trans_lt hj'⟩,hj⟩


/-- A strict probability lower bound for an open event of zero-endpoint
Hermitian bridges persists for arbitrarily small strict endpoints. -/
theorem exists_smallPositiveReferenceEndpoints_open_prob {m : ℕ} {q : ℝ≥0∞}
    {d : ℝ} (hd : 0 < d) {G : Set (Block m)} (hG : IsOpen G)
    {E : Set (HermitianEigenPath (m+1))} (hE : MeasurableSet E)
    (hPreimage : reverseBlock ⁻¹' G = bridgeFamilyToDescendingEigenPath ⁻¹' E)
    (h : q < hermitianBridgeEigenMeasure (m+1) E) :
    ∃ (y : Fin (m+1) → ℝ) (hy : StrictAnti y), (∀ i, y i ∈ Ico 0 d) ∧
      q < (freeBrownianBlockLaw y y hy hy : Measure (Block m)) G := by
  apply exists_smallPositiveReferenceEndpoints_of_closedWatermelonOpen hd hG
  unfold closedWatermelonLaw
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (continuous_reverseBlock m).measurable.aemeasurable hG.measurableSet,
    hPreimage, ← Measure.map_apply continuous_bridgeFamilyToDescendingEigenPath.measurable hE,
    closedNonintersectingUnitBridgeLaw_zero_map_descending]
  exact h

theorem exists_smallPositiveReferenceEndpoints_norm_prob {m : ℕ} (R : ℝ) (q : ℝ≥0∞)
    {d : ℝ} (hd : 0 < d) (h : q < hermitianBridgeEigenMeasure (m+1) {p | ‖p‖ < R}) :
    ∃ (y : Fin (m+1) → ℝ) (hy : StrictAnti y), (∀ i, y i ∈ Ico 0 d) ∧
      q < (freeBrownianBlockLaw y y hy hy : Measure (Block m)) {p | ‖p‖ < R} := by
  apply exists_smallPositiveReferenceEndpoints_open_prob hd
    (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_norm continuous_const).measurableSet _ h
  ext p
  simp only [mem_preimage, mem_setOf_eq, norm_reverseBlock_eq,
    norm_bridgeFamilyToDescendingEigenPath_eq]

/-- Transfer a strict one-site top tail from the largest Hermitian
eigenvalue to ordered Brownian bridges with small positive endpoints. -/
theorem exists_smallPositiveReferenceEndpoints_top_prob {m : ℕ} {q : ℝ≥0∞}
    {d x : ℝ} (hd : 0 < d) (u : UnitTime)
    (h : q < hermitianBridgeEigenMeasure (m+1) {p | x < p u 0}) :
    ∃ (y : Fin (m+1) → ℝ) (hy : StrictAnti y), (∀ i, y i ∈ Ico 0 d) ∧
      q < (freeBrownianBlockLaw y y hy hy : Measure (Block m)) {p | x < p 0 u} := by
  have hEvalBlock : Continuous (fun p : Block m => p 0 u) :=
    (continuous_eval_const u).comp (continuous_apply 0)
  have hEvalEigen : Continuous (fun p : HermitianEigenPath (m+1) => p u 0) :=
    (continuous_apply 0).comp (continuous_eval_const u)
  apply exists_smallPositiveReferenceEndpoints_open_prob hd
    (isOpen_lt continuous_const hEvalBlock)
    (isOpen_lt continuous_const hEvalEigen).measurableSet _ h
  ext p
  change x < p (Fin.rev 0) u ↔ x < p ((0 : Fin (Fintype.card (Fin (m+1)))).rev.cast
    (Fintype.card_fin (m+1))) u
  have he : ((0 : Fin (Fintype.card (Fin (m+1)))).rev.cast
      (Fintype.card_fin (m+1))) = Fin.rev (0 : Fin (m+1)) := by
    apply Fin.ext
    simp [Fin.val_rev]
  rw [he]

theorem exists_positiveReferenceEndpoints_norm_prob {m : ℕ} (R : ℝ) (q : ℝ≥0∞)
    (h : q < hermitianBridgeEigenMeasure (m+1) {p | ‖p‖ < R}) :
    ∃ (y : Fin (m+1) → ℝ) (hy : StrictAnti y), (∀ i, 0 ≤ y i) ∧
      q < (freeBrownianBlockLaw y y hy hy : Measure (Block m)) {p | ‖p‖ < R} := by
  obtain ⟨y,hy,h₁,h₂⟩ := exists_smallPositiveReferenceEndpoints_norm_prob R q zero_lt_one h
  exact ⟨y,hy,fun i => (h₁ i).1,h₂⟩

/-- A strict free-bridge approximation that retains a quantitative
failure bound on an open norm ball. -/
theorem exists_smallPositiveReferenceEndpoints_tail {m : ℕ} {r R ε d : ℝ}
    (hr : r < R) (hε : 0 < ε) (hε' : ε < 1/4) (hd : 0 < d)
    (h : hermitianBridgeEigenMeasure (m+1) {p | r < ‖p‖} ≤ ENNReal.ofReal ε) :
    ∃ (y : Fin (m+1) → ℝ) (hy : StrictAnti y), (∀ i, y i ∈ Ico 0 d) ∧
      ((2 : ℝ≥0∞)⁻¹ < (freeBrownianBlockLaw y y hy hy : Measure (Block m)) {p | ‖p‖ < R}) ∧
      (freeBrownianBlockLaw y y hy hy : Measure (Block m)) {p | ‖p‖ < R}ᶜ ≤ ENNReal.ofReal (2*ε) := by
  let ν := hermitianBridgeEigenMeasure (m+1)
  let E : Set (HermitianEigenPath (m+1)) := {p | r < ‖p‖}
  let G : Set (HermitianEigenPath (m+1)) := {p | ‖p‖ < R}
  have hE : MeasurableSet E := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hsub : Eᶜ ⊆ G := by
    intro p hp
    change ¬ r < ‖p‖ at hp
    exact (le_of_not_gt hp).trans_lt hr
  have hG : ENNReal.ofReal (1-ε) ≤ ν G := by
    rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
    exact (tsub_le_tsub_left h 1).trans ((prob_compl_eq_one_sub hE).ge.trans (measure_mono hsub))
  have hq : ENNReal.ofReal (1-2*ε) < ν G := by
    apply lt_of_lt_of_le _ hG
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith only [hε'] : 0 < 1-ε) |>.mpr (by linarith only [hε])
  obtain ⟨y,hy,hY,hnu⟩ := exists_smallPositiveReferenceEndpoints_norm_prob R
    (ENNReal.ofReal (1-2*ε)) hd hq
  let nu := (freeBrownianBlockLaw y y hy hy : Measure (Block m))
  let W : Set (Block m) := {p | ‖p‖ < R}
  have hW : MeasurableSet W := (isOpen_lt continuous_norm continuous_const).measurableSet
  refine ⟨y,hy,hY,?_ ,?_⟩
  · apply lt_trans ?_ hnu
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, one_div]]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith only [hε'] : 0 < 1-2*ε) |>.mpr
      (by linarith only [hε'])
  · change nu Wᶜ ≤ _
    rw [prob_compl_eq_one_sub hW]
    refine (tsub_le_tsub_left hnu.le 1).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith only [hε'])]
    congr 1
    ring

end

end AggarwalHuang
