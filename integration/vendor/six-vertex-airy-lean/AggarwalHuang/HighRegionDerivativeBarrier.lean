import AggarwalHuang.RightDerivativeMinMax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Lattice

/-! # A height cannot decrease after entering a region of nonnegative derivative -/

namespace AggarwalHuang

open Set

theorem le_endpoint_of_nonneg_right_derivative_above_threshold
    {a b H : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hCont : ContinuousOn f (Icc a b))
    (hDeriv : ∀ q ∈ Ico a b,HasDerivWithinAt f (f' q) (Ioi q) q)
    (hHigh : ∀ q ∈ Ico a b,H < f q → 0 ≤ f' q) (hStart : H < f a) :
    f a ≤ f b := by
  let g (q : ℝ) := max (f q) H
  let D (q : ℝ) := if f q < H then (0:ℝ) else if H < f q then f' q else max (f' q) 0
  have hGD (q : ℝ) (hq : q ∈ Ico a b) :
      HasDerivWithinAt g (D q) (Ioi q) q := by
    exact hasDerivWithinAt_max_right (hDeriv q hq) (hasDerivWithinAt_const q (Ioi q) H)
  have hDNonneg (q : ℝ) (hq : q ∈ Ico a b) : 0 ≤ D q := by
    dsimp only [D]
    split_ifs with hLow hHi
    · exact le_rfl
    · exact hHigh q hq hHi
    · exact le_max_right _ _
  have hGCont : ContinuousOn g (Icc a b) := fun q hq =>
    Filter.Tendsto.max (hCont q hq) tendsto_const_nhds
  have hFence := image_le_of_deriv_right_le_deriv_boundary
    (f := fun q => -g q) (f' := fun q => -D q)
    (B := fun _ => -g a) (B' := fun _ => 0)
    hGCont.neg
    (fun q hq => (hGD q hq).neg.Ici_of_Ioi) le_rfl continuousOn_const
    (fun q _ => hasDerivWithinAt_const q (Ici q) (-g a))
    (fun q hq => neg_nonpos.mpr (hDNonneg q hq))
  have hEnds := hFence (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  have hMax : max (f a) H ≤ max (f b) H := by
    change -(max (f b) H) ≤ -(max (f a) H) at hEnds
    linarith only [hEnds]
  rw [max_eq_left hStart.le] at hMax
  rcases le_max_iff.mp hMax with h|h
  · exact h
  · exact False.elim (hStart.not_ge h)

end AggarwalHuang
