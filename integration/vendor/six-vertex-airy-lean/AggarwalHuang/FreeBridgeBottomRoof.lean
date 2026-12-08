import AggarwalHuang.ScalarBridgeRoofComparison
import AggarwalHuang.FiniteBridgeSubsetResample
import AggarwalHuang.BridgeSectionBottomTail

/-!
# Resampling the bottom curve of a free ordered bridge
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Classical

noncomputable section

private def lastCurvePick (m : ℕ) : Fin 1 ↪ Fin (m+2) :=
  ⟨fun _ => Fin.last (m+1),fun _ _ _ => Subsingleton.elim _ _⟩

def bottomCurveAsBlock {n : ℕ} (p : BridgeFamily (n+1)) : Block 0 :=
  fun _ => p (Fin.last n)

theorem measurable_bottomCurveAsBlock {n : ℕ} :
    Measurable (bottomCurveAsBlock (n := n)) := Measurable.of_eval fun _ => measurable_pi_apply _

private theorem lastCurvePick_off_castSucc {m : ℕ} (i : Fin (m+1)) :
    i.castSucc ∉ range (lastCurvePick m) := by
  rintro ⟨j,hj⟩
  have h : (Fin.last (m+1)).val=i.castSucc.val := congrArg Fin.val hj
  have hi := i.isLt
  change m+1=i.val at h
  omega

private theorem bottom_resample_ordered_preimage {m : ℕ} (p : BridgeFamily (m+2)) :
    (replaceBridgeSubset (lastCurvePick m) p) ⁻¹' freeBridgeOrdered (m+2) =
      if ∀ t : UnitTime, StrictAnti (fun i : Fin (m+1) => p i.castSucc t) then
        scalarBridgeRoofEvent (p (Fin.last m).castSucc)
      else ∅ := by
  classical
  let B := lastCurvePick m
  let S := replaceBridgeSubset B p
  have hLast (z : Block 0) : S z (Fin.last (m+1)) = z 0 :=
    replaceBridgeSubset_at_pick B p z 0
  have hOther (z : Block 0) (i : Fin (m+1)) : S z i.castSucc = p i.castSucc :=
    replaceBridgeSubset_off_pick B p z (lastCurvePick_off_castSucc i)
  let hOrdered := ∀ t : UnitTime, StrictAnti (fun i : Fin (m+1) => p i.castSucc t)
  have hPre : ∀ z : Block 0, S z ∈ freeBridgeOrdered (m+2) →
      hOrdered ∧ z ∈ scalarBridgeRoofEvent (p (Fin.last m).castSucc) := by
    intro z hz
    have hh := mem_freeBridgeOrdered.mp hz
    refine ⟨?_,?_⟩
    · intro t i j hij
      have h := hh t _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)
      rw [hOther,hOther] at h
      exact h
    · intro t
      have h := hh t (Fin.last m).castSucc (Fin.last (m+1)) (Fin.castSucc_lt_last _)
      rw [hLast,hOther] at h
      exact h
  by_cases hO : hOrdered
  · rw [if_pos hO]
    ext z
    refine ⟨fun h => (hPre z h).2,?_⟩
    intro hz
    change S z ∈ freeBridgeOrdered (m+2)
    rw [mem_freeBridgeOrdered]
    intro t i j hij
    have hi : i.val < m+1 := (Fin.lt_iff_val_lt_val.mp hij).trans_le (Nat.le_of_lt_succ j.isLt)
    let i' : Fin (m+1) := ⟨i.val,hi⟩
    have hei : i'.castSucc = i := Fin.ext rfl
    rw [← hei,hOther]
    by_cases hJL : j=Fin.last (m+1)
    · rw [hJL,hLast]
      exact (hz t).trans_le ((hO t).antitone (Fin.le_last i'))
    · have hj : j.val < m+1 := by
        have hLE := Nat.le_of_lt_succ j.isLt
        exact lt_of_le_of_ne hLE (fun h => hJL (Fin.ext h))
      let j' : Fin (m+1) := ⟨j.val,hj⟩
      have hej : j'.castSucc = j := Fin.ext rfl
      rw [← hej,hOther]
      exact hO t (show i' < j' from hij)
  · rw [if_neg hO]
    ext z
    exact ⟨fun hz => (hO (hPre z hz).1).elim,fun hz => hz.elim⟩

/-- The bottom curve of a free ordered family is stochastically
bounded above by the single bridge between its own endpoints. -/
theorem freeOrderedBridgeMeasure_bottom_increasing_le_single {m : ℕ}
    {x y : Fin (m+2) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    {G : Set (Block 0)} (hG : MeasurableSet G)
    (hInc : ∀ ⦃p q : Block 0⦄, (∀ t : UnitTime, p 0 t ≤ q 0 t) → p ∈ G → q ∈ G) :
    freeOrderedBridgeMeasure x y (bottomCurveAsBlock ⁻¹' G) ≤
      independentUnitBridges (fun _ : Fin 1 => x (Fin.last (m+1)))
        (fun _ : Fin 1 => y (Fin.last (m+1))) G := by
  let B := lastCurvePick m
  let μ (i : Fin (m+2)) := brownianUnitBridgeFromTo (x i) (y i)
  let E := freeBridgeOrdered (m+2)
  let Q := normalizedRestriction (Measure.pi μ) E
  let P := independentUnitBridges (fun _ : Fin 1 => x (Fin.last (m+1)))
    (fun _ : Fin 1 => y (Fin.last (m+1)))
  let K : Set (BridgeFamily (m+2)) := bottomCurveAsBlock ⁻¹' G
  let F : BridgeFamily (m+2) → ℝ := K.indicator 1
  have hK : MeasurableSet K := measurable_bottomCurveAsBlock hG
  have hE : MeasurableSet E := measurableSet_freeBridgeOrdered (m+2)
  have hF : Measurable F := measurable_const.indicator hK
  have hBound (p : BridgeFamily (m+2)) : ‖F p‖ ≤ 1 := by
    by_cases hp : p ∈ K
    · simp [F,indicator_of_mem hp]
    · simp [F,indicator_of_notMem hp]
  have hP : 0 < (Measure.pi μ) E := by
    have h := independentUnitBridges_freeBlockOrdered_pos hx hy
    change 0 < independentUnitBridges x y (freeBlockOrdered (m+1)) at h
    change 0 < independentUnitBridges x y (freeBridgeOrdered (m+2))
    rw [freeBridgeOrdered,unitBridgeAvoidance_noWalls_eq]
    exact h
  letI : IsProbabilityMeasure Q := normalizedRestriction_isProbability _ hP
  have hEq : freeOrderedBridgeMeasure x y = Q := by
    simp only [freeOrderedBridgeMeasure,Q,normalizedRestriction,Measure.restrict_apply_univ,
      μ,E,independentUnitBridges]
  have hI := integral_normalizedPi_replaceBridgeSubset B μ hE hF zero_le_one hBound
  have hG' (p : BridgeFamily (m+2)) (z : Block 0) :
      F (replaceBridgeSubset B p z) = (G.indicator (1:Block 0 → ℝ)) z := by
    have hZ : bottomCurveAsBlock (replaceBridgeSubset B p z) = z := by
      funext i
      have hi : i = (0:Fin 1) := Fin.ext (by have h := i.isLt; omega)
      subst i
      exact replaceBridgeSubset_at_pick B p z 0
    have hMem : replaceBridgeSubset B p z ∈ K ↔ z ∈ G := by
      change bottomCurveAsBlock (replaceBridgeSubset B p z) ∈ G ↔ z ∈ G
      rw [hZ]
    by_cases h : z ∈ G
    · simp only [F,indicator_of_mem (hMem.mpr h),indicator_of_mem h,Pi.one_apply]
    · simp only [F,indicator_of_notMem (hMem.not.mpr h),indicator_of_notMem h]
  have hSect (p : BridgeFamily (m+2)) :
      normalizedRestriction P ((replaceBridgeSubset B p) ⁻¹' E) G ≤ P G := by
    rw [show (replaceBridgeSubset B p) ⁻¹' E = _ from bottom_resample_ordered_preimage p]
    split_ifs
    · exact scalarBridgeRoof_increasing_le_free _ _ _ hG hInc
    · rw [normalizedRestriction,Measure.restrict_empty,smul_zero]
      simp
  have hWithin (p : BridgeFamily (m+2)) :
      (∫ z,F (replaceBridgeSubset B p z) ∂normalizedRestriction
        (Measure.pi fun i => μ (B i)) ((replaceBridgeSubset B p) ⁻¹' E)) ≤ P.real G := by
    simp_rw [hG']
    rw [integral_indicator_one hG]
    exact ENNReal.toReal_mono (measure_ne_top P G) (hSect p)
  change freeOrderedBridgeMeasure x y K ≤ P G
  rw [hEq]
  apply (ENNReal.toReal_le_toReal (measure_ne_top Q K) (measure_ne_top P G)).mp
  change Q.real K ≤ P.real G
  have hL : (∫ p,F p ∂Q) = Q.real K := integral_indicator_one hK
  rw [← hL,hI]
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => integral_nonneg fun z => ?_)
    (integrable_const _) (ae_of_all _ hWithin)).trans_eq ?_
  · rw [hG']
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  · simp

end

end AggarwalHuang
