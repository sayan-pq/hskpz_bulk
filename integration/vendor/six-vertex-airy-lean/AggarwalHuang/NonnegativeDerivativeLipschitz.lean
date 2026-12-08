import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Extending a derivative bound across the zero set

A continuous nonnegative function need only be differentiable where it is
positive for a uniform bound on its derivative to imply a global Lipschitz
bound. The proof uses the last zero in a compact interval.
-/

namespace AggarwalHuang

open Set

theorem sub_le_mul_sub_of_nonneg_derivative_on_pos
    {f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hCont : Continuous f)
    (hNonneg : ∀ q,0 ≤ f q)
    (hD : ∀ q,0 < f q → HasDerivAt f (f' q) q)
    (hBound : ∀ q,0 < f q → f' q ≤ C)
    {x y : ℝ} (hxy : x ≤ y) : f y-f x ≤ C*(y-x) := by
  have hSegment {a : ℝ} (hax : x ≤ a) (hay : a ≤ y)
      (hPos : ∀ q ∈ Ioo a y,0 < f q) : f y-f a ≤ C*(y-a) := by
    apply (convex_Icc a y).image_sub_le_mul_sub_of_deriv_le hCont.continuousOn
      (fun q hq => ((hD q (hPos q (by simpa only [interior_Icc] using hq))).differentiableAt).differentiableWithinAt)
    · intro q hq
      have hq' : q ∈ Ioo a y := by simpa only [interior_Icc] using hq
      rw [(hD q (hPos q hq')).deriv]
      exact hBound q (hPos q hq')
    · exact ⟨le_rfl,hay⟩
    · exact ⟨hay,le_rfl⟩
    · exact hay
  by_cases hZero : ∃ q ∈ Icc x y,f q=0
  · let Z := {q : ℝ | q ∈ Icc x y ∧ f q=0}
    have hCompact : IsCompact Z := isCompact_Icc.inter_right
      (isClosed_eq hCont continuous_const)
    obtain ⟨a,ha⟩ := hCompact.exists_isGreatest hZero
    have hPos : ∀ q ∈ Ioo a y,0 < f q := by
      intro q hq
      have hNZ : f q ≠ 0 := by
        intro hqZero
        have hqa : q ≤ a := ha.2 ⟨⟨ha.1.1.1.trans hq.1.le,hq.2.le⟩,hqZero⟩
        exact (not_lt_of_ge hqa) hq.1
      exact lt_of_le_of_ne (hNonneg q) (Ne.symm hNZ)
    have h := hSegment ha.1.1.1 ha.1.1.2 hPos
    rw [ha.1.2,sub_zero] at h
    have hMul := mul_le_mul_of_nonneg_left (sub_le_sub_left ha.1.1.1 y) hC
    linarith only [h,hMul,hNonneg x]
  · have hPos : ∀ q ∈ Ioo x y,0 < f q := by
      intro q hq
      have hNZ : f q ≠ 0 := fun hqZero => hZero ⟨q,⟨hq.1.le,hq.2.le⟩,hqZero⟩
      exact lt_of_le_of_ne (hNonneg q) (Ne.symm hNZ)
    exact hSegment le_rfl hxy hPos

theorem abs_sub_le_mul_abs_sub_of_nonneg_derivative_on_pos
    {f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hCont : Continuous f)
    (hNonneg : ∀ q,0 ≤ f q)
    (hD : ∀ q,0 < f q → HasDerivAt f (f' q) q)
    (hBound : ∀ q,0 < f q → |f' q| ≤ C) (x y : ℝ) :
    |f y-f x| ≤ C*|y-x| := by
  have hUpper {a b : ℝ} (hab : a ≤ b) : f b-f a ≤ C*(b-a) :=
    sub_le_mul_sub_of_nonneg_derivative_on_pos hC hCont hNonneg hD
      (fun q hq => (le_abs_self _).trans (hBound q hq)) hab
  have hLower {a b : ℝ} (hab : a ≤ b) : f a-f b ≤ C*(b-a) := by
    have h := sub_le_mul_sub_of_nonneg_derivative_on_pos hC
      (hCont.comp continuous_neg) (fun q => hNonneg (-q))
      (fun q hq => (hD (-q) hq).comp q (hasDerivAt_neg q))
      (fun q hq => by
        have h := (abs_le.mp (hBound (-q) hq)).1
        simpa only [mul_neg_one] using neg_le_of_neg_le (by linarith only [h] : -C ≤ f' (-q))) (neg_le_neg hab)
    simpa only [Function.comp_def,neg_neg,sub_neg_eq_add,neg_add_eq_sub] using h
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_le.mpr ⟨by linarith only [hLower hxy],hUpper hxy⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
    exact abs_le.mpr ⟨by linarith only [hUpper hyx],by linarith only [hLower hyx]⟩

end AggarwalHuang
