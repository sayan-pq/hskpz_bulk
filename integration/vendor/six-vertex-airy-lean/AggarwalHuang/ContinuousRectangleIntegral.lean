import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Parameter integrals of continuous kernels on compact rectangles -/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology

theorem continuousOn_intervalIntegral_of_continuousOn_rectangle
    {a b c d : ℝ} (hcd : c ≤ d) {f : ℝ × ℝ → ℝ}
    (hCont : ContinuousOn f ((Icc a b) ×ˢ Icc c d)) :
    ContinuousOn (fun q : ℝ => ∫ r in c..d,f (q,r)) (Icc a b) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hCont
  intro q hq
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ : ℝ => M)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hSection : ContinuousOn (fun r : ℝ => f (s,r)) (uIoc c d) := by
      apply hCont.comp (continuous_const.prodMk continuous_id).continuousOn
      intro r hr
      rw [uIoc_of_le hcd] at hr
      exact ⟨hs,⟨hr.1.le,hr.2⟩⟩
    exact hSection.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ fun r hr => hM (s,r) ⟨hs,by
      rw [uIoc_of_le hcd] at hr
      exact ⟨hr.1.le,hr.2⟩⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun r hr => by
      have hr' : r ∈ Icc c d := by
        rw [uIoc_of_le hcd] at hr
        exact ⟨hr.1.le,hr.2⟩
      have hSection : ContinuousOn (fun s : ℝ => f (s,r)) (Icc a b) := by
        apply hCont.comp (continuous_id.prodMk continuous_const).continuousOn
        exact fun _ hs => ⟨hs,hr'⟩
      exact hSection q hq

end AggarwalHuang
