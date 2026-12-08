import AggarwalHuang.DysonContourArcs
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Joining two continuously differentiable contour pieces
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

/-- A contour with one corner has its right-hand velocity at the corner. -/
def joinedContourPath (c : ℝ) (L R : ℝ → ℂ) (u : ℝ) : ℂ :=
  if u≤c then L u else R u

def joinedContourVelocity (c : ℝ) (L' R' : ℝ → ℂ) (u : ℝ) : ℂ :=
  if u<c then L' u else R' u

theorem continuous_joinedContourPath (c : ℝ) {L R : ℝ → ℂ}
    (hL : Continuous L) (hR : Continuous R) (hC : L c=R c) :
    Continuous (joinedContourPath c L R) :=
  hL.if_le hR continuous_id continuous_const (fun u hu => by simpa only [hu] using hC)

theorem hasDerivWithinAt_joinedContourPath (c : ℝ) {L R L' R' : ℝ → ℂ}
    (hL : ∀ u, HasDerivAt L (L' u) u) (hR : ∀ u, HasDerivAt R (R' u) u)
    (hC : L c=R c) (u : ℝ) :
    HasDerivWithinAt (joinedContourPath c L R) (joinedContourVelocity c L' R' u) (Ioi u) u := by
  by_cases hu : u<c
  · rw [joinedContourVelocity,if_pos hu]
    have hNear : joinedContourPath c L R =ᶠ[𝓝 u] L := by
      filter_upwards [Iio_mem_nhds hu] with q hq
      simp only [joinedContourPath,if_pos (show q<c from hq).le]
    exact ((hL u).congr_of_eventuallyEq hNear).hasDerivWithinAt
  · rw [joinedContourVelocity,if_neg hu]
    have hLe : c≤u := le_of_not_gt hu
    have hEq : joinedContourPath c L R u=R u := by
      rcases hLe.eq_or_lt with rfl | hc
      · simp [joinedContourPath,hC]
      · simp only [joinedContourPath,if_neg hc.not_ge]
    have hNear : joinedContourPath c L R =ᶠ[𝓝[>] u] R := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact if_neg (not_le.mpr (hLe.trans_lt hq))
    exact (hR u).hasDerivWithinAt.congr_of_eventuallyEq hNear hEq

theorem intervalIntegrable_joinedContourVelocity (a b c : ℝ) {L' R' : ℝ → ℂ}
    (hL : Continuous L') (hR : Continuous R') :
    IntervalIntegrable (joinedContourVelocity c L' R') volume a b := by
  have hLI := hL.intervalIntegrable (μ:=volume) a b
  have hRI := hR.intervalIntegrable (μ:=volume) a b
  rw [intervalIntegrable_iff] at hLI hRI ⊢
  have hI := (hLI.indicator (measurableSet_Iio (a:=c))).add
    (hRI.indicator (measurableSet_Iio (a:=c)).compl)
  apply hI.congr
  exact ae_of_all _ fun u => by
    by_cases hu : u<c <;> simp [Pi.add_apply,joinedContourVelocity,hu,Set.indicator]

def joinedDysonContourArc (a b c : ℝ) {L R L' R' : ℝ → ℂ}
    (hL : Continuous L) (hR : Continuous R) (hL' : Continuous L') (hR' : Continuous R')
    (hDL : ∀ u, HasDerivAt L (L' u) u) (hDR : ∀ u, HasDerivAt R (R' u) u)
    (hC : L c=R c) : DysonContourArc a b where
  path := joinedContourPath c L R
  velocity := joinedContourVelocity c L' R'
  continuousOn_path := (continuous_joinedContourPath c hL hR hC).continuousOn
  hasDerivWithinAt_path := fun u _ => hasDerivWithinAt_joinedContourPath c hDL hDR hC u
  intervalIntegrable_velocity := intervalIntegrable_joinedContourVelocity a b c hL' hR'

end
end AggarwalHuang
