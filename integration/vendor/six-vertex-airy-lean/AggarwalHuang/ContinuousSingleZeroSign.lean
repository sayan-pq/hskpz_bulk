import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The signs of a continuous function whose only possible zero is the origin
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

theorem sign_of_continuous_nonzero_off_origin {g : ℝ → ℝ} (hCont : Continuous g)
    (hNo : ∀ r : ℝ,r ≠ 0 → g r ≠ 0)
    (hRight : ∀ᶠ r in atTop,0 < g r) (hLeft : ∀ᶠ r in atBot,g r < 0) :
    (∀ r : ℝ,0 < r → 0 < g r) ∧ (∀ r : ℝ,r < 0 → g r < 0) := by
  constructor
  · intro r hr
    by_contra hn
    obtain ⟨b,hb,hgb⟩ := ((eventually_gt_atTop r).and hRight).exists
    obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc hb.le hCont.continuousOn
      (show (0:ℝ) ∈ Icc (g r) (g b) from ⟨le_of_not_gt hn,hgb.le⟩)
    exact hNo z (ne_of_gt (hr.trans_le hz.1)) hgz
  · intro r hr
    by_contra hn
    obtain ⟨a,ha,hga⟩ := ((eventually_lt_atBot r).and hLeft).exists
    obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc ha.le hCont.continuousOn
      (show (0:ℝ) ∈ Icc (g a) (g r) from ⟨hga.le,le_of_not_gt hn⟩)
    exact hNo z (ne_of_lt (hz.2.trans_lt hr)) hgz

theorem pos_iff_pos_of_continuous_single_zero {g : ℝ → ℝ} (hCont : Continuous g)
    (hZero : g 0=0) (hNo : ∀ r : ℝ,r ≠ 0 → g r ≠ 0)
    (hRight : ∀ᶠ r in atTop,0 < g r) (hLeft : ∀ᶠ r in atBot,g r < 0) (r : ℝ) :
    0 < g r ↔ 0 < r := by
  obtain ⟨hPos,hNeg⟩ := sign_of_continuous_nonzero_off_origin hCont hNo hRight hLeft
  constructor
  · intro h
    by_contra hn
    rcases (le_of_not_gt hn).eq_or_lt with he|he
    · rw [he,hZero] at h
      exact lt_irrefl _ h
    · exact not_lt_of_ge (hNeg r he).le h
  · exact hPos r

end AggarwalHuang
