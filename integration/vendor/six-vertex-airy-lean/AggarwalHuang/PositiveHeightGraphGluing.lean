import AggarwalHuang.HeightCurveEndpoint
import Mathlib.Topology.Piecewise

/-!
# Gluing the lower and upper positive-height graphs

Matching endpoint values and true one-sided derivatives give an actual
positive-height graph. The velocity extends constantly to negative
parameters and is continuous, hence locally integrable.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def positiveHeightGluedPath (L H : ℝ → ℂ) (v y : ℝ) : ℂ :=
  if y ≤ v then L y else H y

def positiveHeightGluedVelocity (VL VH : ℝ → ℂ) (v y : ℝ) : ℂ :=
  if y ≤ 0 then VL 0 else if y ≤ v then VL y else VH y

theorem continuousOn_positiveHeightGluedPath {L H : ℝ → ℂ} {v : ℝ} (hv : 0 < v)
    (hL : ContinuousOn L (Icc 0 v)) (hH : ContinuousOn H (Ici v)) (hJoin : L v=H v) :
    ContinuousOn (positiveHeightGluedPath L H v) (Ici 0) := by
  have hLo : ContinuousOn (positiveHeightGluedPath L H v) (Icc 0 v) := hL.congr
    (fun y hy => if_pos hy.2)
  have hHi : ContinuousOn (positiveHeightGluedPath L H v) (Ici v) := hH.congr (by
    intro y hy
    rcases (show v ≤ y from hy).eq_or_lt with he|hLt
    · subst y
      simp only [positiveHeightGluedPath,le_refl,ite_true,hJoin]
    · exact if_neg (not_le_of_gt hLt))
  have hSet : Icc (0:ℝ) v ∪ Ici v=Ici 0 := by
    ext y
    simp only [mem_union,mem_Icc,mem_Ici]
    constructor
    · intro h
      rcases h with h|h <;> linarith
    · intro h
      by_cases hy : y ≤ v
      · exact Or.inl ⟨h,hy⟩
      · exact Or.inr (le_of_not_ge hy)
  rw [←hSet]
  exact hLo.union_of_isClosed hHi isClosed_Icc isClosed_Ici

theorem continuous_positiveHeightGluedVelocity {VL VH : ℝ → ℂ} {v : ℝ} (hv : 0 < v)
    (hL : ContinuousOn VL (Icc 0 v)) (hH : ContinuousOn VH (Ici v)) (hJoin : VL v=VH v) :
    Continuous (positiveHeightGluedVelocity VL VH v) := by
  have hNeg : ContinuousOn (positiveHeightGluedVelocity VL VH v) (Iic 0) := continuousOn_const.congr
    (fun y hy => if_pos hy)
  have hLo : ContinuousOn (positiveHeightGluedVelocity VL VH v) (Icc 0 v) := hL.congr (by
    intro y hy
    by_cases hZero : y ≤ 0
    · have he : y=0 := le_antisymm hZero hy.1
      subst y
      simp only [positiveHeightGluedVelocity,le_refl,ite_true]
    · simp only [positiveHeightGluedVelocity,hZero,ite_false,hy.2,ite_true])
  have hHi : ContinuousOn (positiveHeightGluedVelocity VL VH v) (Ici v) := hH.congr (by
    intro y hy
    have hPos : 0 < y := hv.trans_le hy
    rcases (show v ≤ y from hy).eq_or_lt with he|hLt
    · subst y
      simp only [positiveHeightGluedVelocity,not_le_of_gt hv,ite_false,le_refl,ite_true,hJoin]
    · simp only [positiveHeightGluedVelocity,not_le_of_gt hPos,ite_false,not_le_of_gt hLt])
  have hAll := (hNeg.union_of_isClosed hLo isClosed_Iic isClosed_Icc).union_of_isClosed hHi
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have hSet : (Iic (0:ℝ) ∪ Icc 0 v) ∪ Ici v=univ := by
    ext y
    simp only [mem_union,mem_Iic,mem_Icc,mem_Ici,mem_univ,iff_true]
    by_cases hZero : y ≤ 0
    · exact Or.inl (Or.inl hZero)
    · by_cases hV : y ≤ v
      · exact Or.inl (Or.inr ⟨le_of_not_ge hZero,hV⟩)
      · exact Or.inr (le_of_not_ge hV)
  rw [hSet] at hAll
  exact continuousOn_univ.mp hAll

theorem hasDerivAt_positiveHeightGluedPath_saddle {L H VL VH : ℝ → ℂ} {v : ℝ}
    (hv : 0 < v) (hJoin : L v=H v) (hVel : VL v=VH v)
    (hL : HasDerivWithinAt L (VL v) (Iio v) v)
    (hH : HasDerivWithinAt H (VH v) (Ioi v) v) :
    HasDerivAt (positiveHeightGluedPath L H v) (positiveHeightGluedVelocity VL VH v v) v := by
  have hLeft : HasDerivWithinAt (positiveHeightGluedPath L H v) (VL v) (Iio v) v :=
    hL.congr (fun y hy => if_pos hy.le) (if_pos le_rfl)
  have hRight : HasDerivWithinAt (positiveHeightGluedPath L H v) (VL v) (Ioi v) v := by
    rw [hVel]
    apply hH.congr (fun y hy => if_neg (not_le_of_gt hy))
    simpa only [positiveHeightGluedPath,le_refl,ite_true] using hJoin
  have hBoth := hLeft.Iic_of_Iio.union hRight.Ici_of_Ioi
  rw [Iic_union_Ici,hasDerivWithinAt_univ] at hBoth
  simpa only [positiveHeightGluedVelocity,not_le_of_gt hv,ite_false,le_refl,ite_true] using hBoth

theorem hasDerivAt_positiveHeightGluedPath {L H VL VH : ℝ → ℂ} {v : ℝ}
    (hv : 0 < v) (hJoin : L v=H v) (hVel : VL v=VH v)
    (hL : ∀ y ∈ Ioo (0:ℝ) v,HasDerivAt L (VL y) y)
    (hH : ∀ y ∈ Ioi v,HasDerivAt H (VH y) y)
    (hLV : HasDerivWithinAt L (VL v) (Iio v) v)
    (hHV : HasDerivWithinAt H (VH v) (Ioi v) v)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (positiveHeightGluedPath L H v) (positiveHeightGluedVelocity VL VH v y) y := by
  rcases lt_trichotomy y v with hBelow|he|hAbove
  · have h := (hL y ⟨hy,hBelow⟩).congr_of_eventuallyEq (show
        positiveHeightGluedPath L H v =ᶠ[𝓝 y] L from by
      filter_upwards [isOpen_Iio.mem_nhds hBelow] with z hz
      exact if_pos hz.le)
    simpa only [positiveHeightGluedVelocity,not_le_of_gt hy,ite_false,hBelow.le,ite_true] using h
  · subst y
    exact hasDerivAt_positiveHeightGluedPath_saddle hv hJoin hVel hLV hHV
  · have h := (hH y hAbove).congr_of_eventuallyEq (show
        positiveHeightGluedPath L H v =ᶠ[𝓝 y] H from by
      filter_upwards [isOpen_Ioi.mem_nhds hAbove] with z hz
      exact if_neg (not_le_of_gt hz))
    simpa only [positiveHeightGluedVelocity,not_le_of_gt hy,ite_false,not_le_of_gt hAbove] using h

theorem hasDerivWithinAt_positiveHeightGluedPath_zero {L H VL VH : ℝ → ℂ} {v : ℝ}
    (hv : 0 < v) (hZero : HasDerivWithinAt L (VL 0) (Ioi 0) 0) :
    HasDerivWithinAt (positiveHeightGluedPath L H v)
      (positiveHeightGluedVelocity VL VH v 0) (Ioi 0) 0 := by
  have h := hZero.congr_of_eventuallyEq
    (show positiveHeightGluedPath L H v =ᶠ[𝓝[>] 0] L from by
      filter_upwards [Ioo_mem_nhdsGT hv] with y hy
      exact if_pos hy.2.le)
    (if_pos hv.le)
  simpa only [positiveHeightGluedVelocity,le_refl,ite_true] using h

end
end AggarwalHuang
