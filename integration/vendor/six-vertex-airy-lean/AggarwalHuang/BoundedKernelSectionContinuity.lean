import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Continuity of bounded kernel sections across one exceptional point

A bounded kernel continuous on a chart square except at the origin
has continuous inner interval integrals.  The section at outer
parameter zero is measurable by deleting the null inner singleton,
and dominated convergence handles both orientations of the interval.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Interval Topology

noncomputable section

theorem aestronglyMeasurable_fst_section_of_continuousOn_off_origin
    {l u a b r : ℝ} {f : ℝ × ℝ → ℂ}
    (hCont : ContinuousOn f (((Icc l u) ×ˢ (Icc l u)) \ {(0,0)}))
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hr : r ∈ Icc l u) :
    AEStronglyMeasurable (fun q : ℝ => f (q,r))
      ((volume : Measure ℝ).restrict (uIoc a b)) := by
  have hSub : uIoc a b ⊆ Icc l u := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  have hSection : ContinuousOn (fun q : ℝ => f (q,r)) ((uIoc a b) \ {0}) := by
    apply hCont.comp (continuous_id.prodMk continuous_const).continuousOn
    intro q hq
    refine ⟨⟨hSub hq.1,hr⟩,?_⟩
    intro hPair
    have hZero : q=0 := congrArg Prod.fst (mem_singleton_iff.mp hPair)
    exact hq.2 (mem_singleton_iff.mpr hZero)
  have hMeasure : ((volume : Measure ℝ).restrict ((uIoc a b) \ {0})) =
      (volume : Measure ℝ).restrict (uIoc a b) :=
    Measure.restrict_congr_set (diff_null_ae_eq_self (by simp))
  rw [← hMeasure]
  exact hSection.aestronglyMeasurable (measurableSet_uIoc.diff (measurableSet_singleton 0))

/-- An isolated possible joint discontinuity at the shared saddle
does not affect continuity of the inner contour integral. -/
theorem continuousOn_intervalIntegral_of_bounded_off_origin
    {l u a b M : ℝ} {f : ℝ × ℝ → ℂ}
    (hCont : ContinuousOn f (((Icc l u) ×ˢ (Icc l u)) \ {(0,0)}))
    (hBound : ∀ p ∈ (Icc l u) ×ˢ (Icc l u), ‖f p‖ ≤ M)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    ContinuousOn (fun r : ℝ => ∫ q in a..b, f (q,r)) (Icc l u) := by
  have hSub : uIoc a b ⊆ Icc l u := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  intro r hr
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ : ℝ => M)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact aestronglyMeasurable_fst_section_of_continuousOn_off_origin hCont ha hb hs
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ fun q hq => hBound (q,s) ⟨hSub hq,hs⟩
  · exact intervalIntegrable_const
  · have hNotZero : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by
      simp only [ae_iff]
      simp
    filter_upwards [hNotZero] with q hqZero
    intro hq
    have hSection : ContinuousOn (fun s : ℝ => f (q,s)) (Icc l u) := by
      apply hCont.comp (continuous_const.prodMk continuous_id).continuousOn
      intro s hs
      refine ⟨⟨hSub hq,hs⟩,?_⟩
      intro hPair
      exact hqZero (congrArg Prod.fst (mem_singleton_iff.mp hPair))
    exact hSection r hr

end
end AggarwalHuang
