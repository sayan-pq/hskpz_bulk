import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Basic

/-!
# A finite upper-curve core bounded by its right endpoint
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

theorem exists_upper_curve_core_bounded_right {S : ℝ → ℂ} (hCont : Continuous S)
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) (B : ℝ) :
    ∃ a b : ℝ,a < 0 ∧ 0 < b ∧ (S a).re < -|B| ∧ |B| < (S b).re ∧
      ∀ r ∈ Icc a b,(S r).re ≤ (S b).re := by
  have hRe : Continuous (fun r => (S r).re) := Complex.continuous_re.comp hCont
  obtain ⟨a,ha,hALeft⟩ := ((eventually_lt_atBot (0:ℝ)).and
    ((tendsto_atBot.mp hLeft) (-|B|-1))).exists
  obtain ⟨aMax,haMax,hMaxLeft⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ha.le) (hRe.continuousOn : ContinuousOn (fun r => (S r).re) (Icc a 0))
  let M := (S aMax).re
  have hZero : (S 0).re ≤ M := hMaxLeft ⟨ha.le,le_rfl⟩
  obtain ⟨b₀,hb₀,hBRight⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hRight.eventually_ge_atTop (max M |B|+1))).exists
  obtain ⟨b,hb,hMaxRight⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hb₀.le) (hRe.continuousOn : ContinuousOn (fun r => (S r).re) (Icc 0 b₀))
  have hBMax : (S b₀).re ≤ (S b).re := hMaxRight ⟨hb₀.le,le_rfl⟩
  have hMlt : M < (S b).re := by linarith only [le_max_left M |B|,hBRight,hBMax]
  have hBlt : |B| < (S b).re := by linarith only [le_max_right M |B|,hBRight,hBMax]
  have hbPos : 0 < b := by
    by_contra hn
    have he : b=0 := le_antisymm (le_of_not_gt hn) hb.1
    rw [he] at hMlt
    exact (not_lt_of_ge hZero) hMlt
  refine ⟨a,b,ha,hbPos,by linarith only [hALeft],hBlt,?_⟩
  intro r hr
  by_cases hrZero : r ≤ 0
  · exact (hMaxLeft ⟨hr.1,hrZero⟩).trans hMlt.le
  · exact hMaxRight ⟨le_of_not_ge hrZero,hr.2.trans hb.2⟩

end AggarwalHuang
