import AggarwalHuang.RightDerivativeAbs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Right derivatives of finite-valued minimum and maximum cutoffs

At a strict value ordering the selected branch gives the derivative.
At a tie, the right derivative is the minimum or maximum of the two
derivatives, as follows from the absolute-value rule at zero.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

private theorem right_max_formula (a b : ℝ) : max a b=(a+b+|a-b|)/2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem right_min_formula (a b : ℝ) : min a b=(a+b-|a-b|)/2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem eventually_lt_right_of_derivatives {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hfg : f x < g x) : ∀ᶠ y in 𝓝[Ioi x] x,f y < g y := by
  have hLim : Tendsto (fun y => f y-g y) (𝓝[Ioi x] x) (𝓝 (f x-g x)) :=
    hf.continuousWithinAt.sub hg.continuousWithinAt
  exact (hLim.eventually (Iio_mem_nhds (sub_neg.mpr hfg))).mono fun _ hy => sub_neg.mp hy

theorem hasDerivWithinAt_max_right_of_lt {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hfg : f x < g x) : HasDerivWithinAt (fun y => max (f y) (g y)) g' (Ioi x) x := by
  apply hg.congr_of_eventuallyEq
    ((eventually_lt_right_of_derivatives hf hg hfg).mono fun _ hy => max_eq_right hy.le)
  exact max_eq_right hfg.le

theorem hasDerivWithinAt_max_right_of_gt {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hgf : g x < f x) : HasDerivWithinAt (fun y => max (f y) (g y)) f' (Ioi x) x := by
  apply hf.congr_of_eventuallyEq
    ((eventually_lt_right_of_derivatives hg hf hgf).mono fun _ hy => max_eq_left hy.le)
  exact max_eq_left hgf.le

theorem hasDerivWithinAt_min_right_of_lt {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hfg : f x < g x) : HasDerivWithinAt (fun y => min (f y) (g y)) f' (Ioi x) x := by
  apply hf.congr_of_eventuallyEq
    ((eventually_lt_right_of_derivatives hf hg hfg).mono fun _ hy => min_eq_left hy.le)
  exact min_eq_left hfg.le

theorem hasDerivWithinAt_min_right_of_gt {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hgf : g x < f x) : HasDerivWithinAt (fun y => min (f y) (g y)) g' (Ioi x) x := by
  apply hg.congr_of_eventuallyEq
    ((eventually_lt_right_of_derivatives hg hf hgf).mono fun _ hy => min_eq_right hy.le)
  exact min_eq_right hgf.le

theorem hasDerivWithinAt_max_right_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hfg : f x=g x) : HasDerivWithinAt (fun y => max (f y) (g y)) (max f' g') (Ioi x) x := by
  have hAbs := hasDerivWithinAt_abs_right_of_zero (hf.sub hg) (sub_eq_zero.mpr hfg)
  have hFun : (fun y => max (f y) (g y))=(fun y => (f y+g y+|f y-g y|)/2) :=
    funext fun y => right_max_formula _ _
  rw [hFun,right_max_formula f' g']
  exact ((hf.add hg).add hAbs).div_const 2

theorem hasDerivWithinAt_min_right_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hfg : f x=g x) : HasDerivWithinAt (fun y => min (f y) (g y)) (min f' g') (Ioi x) x := by
  have hAbs := hasDerivWithinAt_abs_right_of_zero (hf.sub hg) (sub_eq_zero.mpr hfg)
  have hFun : (fun y => min (f y) (g y))=(fun y => (f y+g y-|f y-g y|)/2) :=
    funext fun y => right_min_formula _ _
  rw [hFun,right_min_formula f' g']
  exact ((hf.add hg).sub hAbs).div_const 2

theorem hasDerivWithinAt_max_right {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x) :
    HasDerivWithinAt (fun y => max (f y) (g y))
      (if f x < g x then g' else if g x < f x then f' else max f' g') (Ioi x) x := by
  split_ifs with hfg hgf
  · exact hasDerivWithinAt_max_right_of_lt hf hg hfg
  · exact hasDerivWithinAt_max_right_of_gt hf hg hgf
  · exact hasDerivWithinAt_max_right_of_eq hf hg
      (le_antisymm (le_of_not_gt hgf) (le_of_not_gt hfg))

theorem hasDerivWithinAt_min_right {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x) :
    HasDerivWithinAt (fun y => min (f y) (g y))
      (if f x < g x then f' else if g x < f x then g' else min f' g') (Ioi x) x := by
  split_ifs with hfg hgf
  · exact hasDerivWithinAt_min_right_of_lt hf hg hfg
  · exact hasDerivWithinAt_min_right_of_gt hf hg hgf
  · exact hasDerivWithinAt_min_right_of_eq hf hg
      (le_antisymm (le_of_not_gt hgf) (le_of_not_gt hfg))

theorem exists_hasDerivWithinAt_max_right_abs_le {f g : ℝ → ℝ} {f' g' x L : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hfBound : |f'| ≤ L) (hgBound : |g'| ≤ L) :
    ∃ d : ℝ,HasDerivWithinAt (fun y => max (f y) (g y)) d (Ioi x) x ∧ |d| ≤ L := by
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · exact ⟨g',hasDerivWithinAt_max_right_of_lt hf hg h,hgBound⟩
  · refine ⟨max f' g',hasDerivWithinAt_max_right_of_eq hf hg h,?_⟩
    rcases le_total f' g' with h' | h'
    · simpa only [max_eq_right h'] using hgBound
    · simpa only [max_eq_left h'] using hfBound
  · exact ⟨f',hasDerivWithinAt_max_right_of_gt hf hg h,hfBound⟩

theorem exists_hasDerivWithinAt_min_right_abs_le {f g : ℝ → ℝ} {f' g' x L : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) (hg : HasDerivWithinAt g g' (Ioi x) x)
    (hfBound : |f'| ≤ L) (hgBound : |g'| ≤ L) :
    ∃ d : ℝ,HasDerivWithinAt (fun y => min (f y) (g y)) d (Ioi x) x ∧ |d| ≤ L := by
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · exact ⟨f',hasDerivWithinAt_min_right_of_lt hf hg h,hfBound⟩
  · refine ⟨min f' g',hasDerivWithinAt_min_right_of_eq hf hg h,?_⟩
    rcases le_total f' g' with h' | h'
    · simpa only [min_eq_left h'] using hfBound
    · simpa only [min_eq_right h'] using hgBound
  · exact ⟨g',hasDerivWithinAt_min_right_of_gt hf hg h,hgBound⟩

end
end AggarwalHuang
