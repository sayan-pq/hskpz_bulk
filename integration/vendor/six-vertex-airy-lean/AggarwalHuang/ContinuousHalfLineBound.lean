import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Uniform bounds for a continuous convergent half-line
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

theorem exists_pos_norm_bound_on_halfLine {X : Type*} [NormedAddCommGroup X]
    (f : ℝ → X) (a : ℝ) (L : X) (hCont : ContinuousOn f (Ici a))
    (hLimit : Tendsto f atTop (𝓝 L)) :
    ∃ M : ℝ,0 < M ∧ ∀ y ∈ Ici a,‖f y‖ ≤ M := by
  have hTail : ∀ᶠ y in atTop,‖f y‖ ≤ ‖L‖+1 := by
    filter_upwards [Metric.tendsto_nhds.mp hLimit 1 zero_lt_one] with y hy
    have h := norm_le_norm_sub_add (f y) L
    rw [dist_eq_norm] at hy
    linarith only [h,hy]
  obtain ⟨R,hR⟩ := eventually_atTop.mp hTail
  have hCompact : IsCompact (f '' Icc a (max a R)) := isCompact_Icc.image_of_continuousOn
    (hCont.mono Icc_subset_Ici_self)
  obtain ⟨C,hC⟩ := hCompact.isBounded.exists_norm_le
  refine ⟨max 1 (max C (‖L‖+1)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro y hy
  by_cases hBelow : y ≤ max a R
  · exact (hC (f y) (mem_image_of_mem f ⟨hy,hBelow⟩)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hAbove : R ≤ y := (le_max_right a R).trans (le_of_not_ge hBelow)
    exact (hR y hAbove).trans ((le_max_right _ _).trans (le_max_right _ _))

end AggarwalHuang
