import AggarwalHuang.BridgeWallReferenceTail
import AggarwalHuang.StrictWatermelonTopConditional
import AggarwalHuang.WatermelonBoundaryComparison

/-!
# The semifree reference from a strict watermelon approximation
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def watermelonTop {n m : ℕ} (p : Block ((n+1)+m)) : Block n :=
  fun i => p (Fin.castAdd (m+1) i)

def watermelonLowerWall {n m : ℕ} (p : Block ((n+1)+m)) : UnitPath :=
  p (Fin.natAdd (n+1) (0 : Fin (m+1)))

theorem continuous_watermelonTop (n m : ℕ) : Continuous (watermelonTop (n := n) (m := m)) :=
  continuous_pi fun i => continuous_apply (Fin.castAdd (m+1) i)

theorem continuous_watermelonLowerWall (n m : ℕ) :
    Continuous (watermelonLowerWall (n := n) (m := m)) :=
  continuous_apply _

/-- A joint open event of accurate lower wall and large top gaps. -/
def watermelonReferenceOpenEvent {n m k : ℕ} (hk : k ≤ n) (f : UnitPath)
    (ε : ℝ) (u : UnitTime) (scale : ℝ) (r : Fin k → ℝ) : Set (Block ((n+1)+m)) :=
  {p | ‖watermelonLowerWall (n := n) (m := m) p-f‖ < ε ∧
    ∀ j, r j < blockGapObservation scale u hk (watermelonTop (m := m) p) j}

theorem isOpen_watermelonReferenceOpenEvent {n m k : ℕ} (hk : k ≤ n) (f : UnitPath)
    (ε : ℝ) (u : UnitTime) (scale : ℝ) (r : Fin k → ℝ) :
    IsOpen (watermelonReferenceOpenEvent (m := m) hk f ε u scale r) := by
  unfold watermelonReferenceOpenEvent
  simp only [setOf_and,setOf_forall]
  refine (isOpen_lt (((continuous_watermelonLowerWall n m).sub continuous_const).norm)
    continuous_const).inter (isOpen_iInter_of_finite fun j => ?_)
  have hg (i : Fin (n+1)) : Continuous (fun p : Block ((n+1)+m) => watermelonTop (m := m) p i u) :=
    (continuous_eval_const u).comp ((continuous_apply i).comp (continuous_watermelonTop n m))
  exact isOpen_lt continuous_const (continuous_const.mul ((hg _).sub (hg _)))

/-- Conditional wall smoothing transfers the joint probability of a
watermelon event to an upper gap tail for a deterministic floor. -/
theorem exists_smallStrict_referenceGapTail {n m k : ℕ} (hk : k ≤ n)
    (f g : UnitPath) {ε d tol D : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (hTol : 0 < tol) (hD : 0 < D)
    (hClose : ‖f-g‖ ≤ d) (hg₀ : g unitTimeZero < 0) (hg₁ : g unitTimeOne < 0)
    (u : UnitTime) {scale : ℝ} (hScale : 0 < scale) (r : Fin k → ℝ) {q : ℝ≥0∞}
    (hProb : q < (closedWatermelonLaw ((n+1)+m) : Measure (Block ((n+1)+m)))
      (watermelonReferenceOpenEvent (m := m) hk f ε u scale (fun j => r j+2*scale*tol))) :
    ∃ x : Fin (n+1) → ℝ, StrictAnti x ∧ (∀ i, x i ∈ Ico 0 D) ∧
      0 < independentUnitBridges x x (cutFloorEvent g) ∧
      q ≤ normalizedRestriction (independentUnitBridges x x) (cutFloorEvent g)
        (blockGapObservation scale u hk ⁻¹' Ici r)+
        ENNReal.ofReal (2*((k:ℝ)+1)*(ε+d)/tol) := by
  let r' : Fin k → ℝ := fun j => r j+2*scale*tol
  let J := watermelonReferenceOpenEvent (m := m) hk f ε u scale r'
  have hJ : IsOpen J := isOpen_watermelonReferenceOpenEvent hk f ε u scale r'
  obtain ⟨y,hy,hyD,hyP⟩ := exists_smallPositiveReferenceEndpoints_of_closedWatermelonOpen hD hJ hProb
  let x (i : Fin (n+1)) := y (Fin.castAdd (m+1) i)
  have hx : StrictAnti x := fun _ _ h => hy (Fin.lt_def.mpr (Fin.lt_def.mp h))
  have hxD (i : Fin (n+1)) : x i ∈ Ico 0 D := hyD _
  have hAccept : 0 < independentUnitBridges x x (cutFloorEvent g) :=
    unitBridgeAvoidance_pos_of_strictEndpoints hx hx g
      (hg₀.trans_le (hxD _).1) (hg₁.trans_le (hxD _).1)
  refine ⟨x,hx,hxD,hAccept,?_⟩
  let ω := strictWatermelonSplitLaw (n := n) (m := m) y y hy hy
  let μ := independentUnitBridges x x
  let F : Set (Block m) := {p | ‖p 0-f‖ < ε}
  let H := blockGapObservation scale u hk ⁻¹' Ici r'
  let H₀ := blockGapObservation scale u hk ⁻¹' Ici r
  let E := normalizedRestriction μ (cutFloorEvent g) H₀+
    ENNReal.ofReal (2*((k:ℝ)+1)*(ε+d)/tol)
  have hF : MeasurableSet F :=
    (isOpen_lt (((continuous_apply (0 : Fin (m+1))).sub continuous_const).norm)
      continuous_const).measurableSet
  have hH : MeasurableSet H := measurable_blockGapObservation _ _ hk measurableSet_Ici
  have hSub : J ⊆ (mergeWatermelonBlocks n m).symm ⁻¹' (F ×ˢ H) := by
    intro p hp
    change ‖watermelonLowerWall (n := n) (m := m) p-f‖ < ε ∧ _ at hp
    refine ⟨?_,?_⟩
    · change ‖((mergeWatermelonBlocks n m).symm p).1 0-f‖ < ε
      rw [splitWatermelon_lower]
      exact hp.1
    · change r' ≤ blockGapObservation scale u hk ((mergeWatermelonBlocks n m).symm p).2
      intro j
      have hEq : ((mergeWatermelonBlocks n m).symm p).2 = watermelonTop (m := m) p :=
        funext (splitWatermelon_top p)
      rw [hEq]
      exact (hp.2 j).le
  have hJBound : q ≤ ω (F ×ˢ H) := by
    refine hyP.le.trans ((measure_mono hSub).trans_eq ?_)
    change (freeBrownianBlockLaw y y hy hy : Measure (Block ((n+1)+m)))
      ((mergeWatermelonBlocks n m).symm ⁻¹' (F ×ˢ H)) =
        ((freeBrownianBlockLaw y y hy hy : Measure (Block ((n+1)+m))).map
          (mergeWatermelonBlocks n m).symm) (F ×ˢ H)
    exact (Measure.map_apply (mergeWatermelonBlocks n m).symm.measurable (hF.prod hH)).symm
  have hInt := strictWatermelonSplitLaw_rectangle hy hy hF hH
  change ω (F ×ˢ H) = ∫⁻ z in F, normalizedRestriction μ (cutFloorEvent (z 0)) H ∂ω.fst at hInt
  rw [hInt] at hJBound
  have hPoint : ∀ᵐ p ∂(ω.fst.restrict F), normalizedRestriction μ (cutFloorEvent (p 0)) H ≤ E := by
    obtain ⟨κ,hκ,hJoint,hConditional⟩ := strictWatermelon_topConditional (n := n) (m := m) hy hy
    filter_upwards [hConditional.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := ω.fst) hF] with p hp hIn
    have hPath (v : UnitTime) : |g v-p 0 v| ≤ ε+d := by
      rw [abs_sub_comm]
      have hA := ContinuousMap.norm_coe_le_norm (p 0-f) v
      have hB := ContinuousMap.norm_coe_le_norm (f-g) v
      exact (abs_sub_le (p 0 v) (f v) (g v)).trans (add_le_add
        (by simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using hA.trans hIn.le)
        (by simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using hB.trans hClose))
    exact unitWallGapTail_le_of_floor_distance hk hx hx g (p 0) (add_nonneg hε.le hd)
      hPath hAccept hp.1 u hScale hTol r
  refine hJBound.trans ((lintegral_mono_ae hPoint).trans ?_)
  haveI : IsProbabilityMeasure ω := strictWatermelonSplitLaw_isProbability hy hy
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact (mul_le_mul_right (prob_le_one (μ := ω.fst)) _).trans_eq (mul_one _)

end

end AggarwalHuang
