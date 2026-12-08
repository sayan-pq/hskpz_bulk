import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.LeftRight

/-!
# Extending a positive-parameter continuous curve to its endpoint

A continuous curve on the positive half-line extends by a prescribed
endpoint on nonpositive parameters.  Its genuine subtype-filter limit
at zero yields right continuity and continuity on the closed half-line.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

def positiveCurveExtension (W : C(Ioi (0:ℝ),X)) (s : X) (q : ℝ) : X :=
  if hq : 0 < q then W ⟨q,hq⟩ else s

@[simp] theorem positiveCurveExtension_of_pos (W : C(Ioi (0:ℝ),X)) (s : X)
    {q : ℝ} (hq : 0 < q) : positiveCurveExtension W s q=W ⟨q,hq⟩ := by
  simp only [positiveCurveExtension,dif_pos hq]

@[simp] theorem positiveCurveExtension_of_nonpos (W : C(Ioi (0:ℝ),X)) (s : X)
    {q : ℝ} (hq : q ≤ 0) : positiveCurveExtension W s q=s := by
  simp only [positiveCurveExtension,dif_neg (not_lt.mpr hq)]

@[simp] theorem positiveCurveExtension_zero (W : C(Ioi (0:ℝ),X)) (s : X) :
    positiveCurveExtension W s 0=s := positiveCurveExtension_of_nonpos W s le_rfl

theorem continuousOn_positiveCurveExtension_Ioi (W : C(Ioi (0:ℝ),X)) (s : X) :
    ContinuousOn (positiveCurveExtension W s) (Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun q : Ioi (0:ℝ) => positiveCurveExtension W s q.val)
  simpa only [positiveCurveExtension_of_pos W s (show 0 < _ from Subtype.property _)] using W.continuous

/-- The endpoint filter is exactly the subtype filter supplied by
actual global phase-section matching. -/
theorem tendsto_positiveCurveExtension_nhdsGT (W : C(Ioi (0:ℝ),X)) (s : X)
    (hLimit : Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) :
    Tendsto (positiveCurveExtension W s) (𝓝[>] 0) (𝓝 s) := by
  have hRestricted : Tendsto (fun q : Ioi (0:ℝ) => positiveCurveExtension W s q.val)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) := by
    simpa only [positiveCurveExtension_of_pos W s (show 0 < _ from Subtype.property _)] using hLimit
  have hMapped : Tendsto (positiveCurveExtension W s)
      (Filter.map (Subtype.val : Ioi (0:ℝ) → ℝ)
        (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))) (𝓝 s) := by
    rw [tendsto_map'_iff]
    exact hRestricted
  simpa only [Filter.map_comap_setCoe_val,nhdsWithin] using hMapped

theorem continuousWithinAt_positiveCurveExtension_zero (W : C(Ioi (0:ℝ),X)) (s : X)
    (hLimit : Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) :
    ContinuousWithinAt (positiveCurveExtension W s) (Ici 0) 0 := by
  apply (continuousWithinAt_Ioi_iff_Ici (a := (0:ℝ)) (f := positiveCurveExtension W s)).mp
  change Tendsto (positiveCurveExtension W s) (𝓝[>] 0) (𝓝 (positiveCurveExtension W s 0))
  rw [positiveCurveExtension_zero]
  exact tendsto_positiveCurveExtension_nhdsGT W s hLimit

theorem continuousOn_positiveCurveExtension_Ici (W : C(Ioi (0:ℝ),X)) (s : X)
    (hLimit : Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) :
    ContinuousOn (positiveCurveExtension W s) (Ici 0) := by
  intro q hq
  by_cases hZero : q=0
  · subst q
    exact continuousWithinAt_positiveCurveExtension_zero W s hLimit
  · have hPos : 0 < q := lt_of_le_of_ne hq (Ne.symm hZero)
    exact ((continuousOn_positiveCurveExtension_Ioi W s).continuousAt
      (isOpen_Ioi.mem_nhds hPos)).continuousWithinAt

theorem continuousOn_positiveCurveExtension_Icc (W : C(Ioi (0:ℝ),X)) (s : X)
    (hLimit : Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) (B : ℝ) :
    ContinuousOn (positiveCurveExtension W s) (Icc 0 B) :=
  (continuousOn_positiveCurveExtension_Ici W s hLimit).mono (fun _ h => h.1)

end
end AggarwalHuang
