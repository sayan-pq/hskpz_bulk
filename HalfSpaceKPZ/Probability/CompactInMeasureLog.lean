module

public import HalfSpaceKPZ.Probability.CompactInMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-! # Taking logarithms of compact-uniform probabilistic limits -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- A common positive lower bound gives an explicit Lipschitz constant for
the logarithm of two real values. -/
theorem abs_log_sub_le_div_of_le {d x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |log x-log y| ≤ |x-y|/d := by
  have h (u v : ℝ) (hu : d ≤ u) (hv : d ≤ v) : log u-log v ≤ |u-v|/d := by
    have hV : 0 < v := hd.trans_le hv
    have hU : 0 < u := hd.trans_le hu
    rw [← log_div hU.ne' hV.ne']
    refine (log_le_sub_one_of_pos (div_pos hU hV)).trans ?_
    rw [div_sub_one hV.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hV.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hd hv)
  rw [abs_le]
  constructor
  · have h' := h y x hy hx
    rw [abs_sub_comm y x] at h'
    linarith
  · exact h x y hx hy

end HalfSpaceKPZ
