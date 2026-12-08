import AggarwalHuang.DysonSourceWeightedSelfPair

/-! # A finite real-pole self-pair has an exact weighted endpoint-log expression -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1800000

theorem nativeReflected_self_pair_sum_real_poles {n : ℕ}
    (nodes : Fin n → ℝ) (A : Fin n → ℂ) {a b : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) (hUpper : ∀ q ∈ Icc a b,0 < (U.path q).im) :
    nativeReflectedDividedDifferencePair U U (fun z => ∑ i : Fin n,A i/(z-(nodes i:ℂ)))=
      -(∑ i : Fin n,A i*(nativeReflectedPoleIntegral U (nodes i:ℂ))^2) := by
  let S := {z : ℂ | z.im ≠ 0}
  let F := fun (i : Fin n) (z : ℂ) => A i/(z-(nodes i:ℂ))
  have hS : IsOpen S := isOpen_ne.preimage Complex.continuous_im
  have hUP : U.path '' Icc a b ⊆ S := by
    rintro z ⟨q,hq,rfl⟩
    exact (hUpper q hq).ne'
  have hUS : U.conjugate.path '' Icc a b ⊆ S := by
    rintro z ⟨q,hq,rfl⟩
    change -(U.path q).im ≠ 0
    exact neg_ne_zero.mpr (hUpper q hq).ne'
  have hFD (i : Fin n) (_ : i ∈ Finset.univ) : DifferentiableOn ℂ (F i) S := by
    intro z hz
    apply ((differentiableAt_const _).div ((differentiableAt_id).sub_const (nodes i:ℂ)) ?_).differentiableWithinAt
    intro he
    have h := congrArg Complex.im (sub_eq_zero.mp he)
    exact hz (by simpa only [Complex.ofReal_im] using h)
  rw [nativeReflectedDividedDifferencePair_finset_sum_on_open Finset.univ hab hab U U F hS hFD hUP hUP hUS hUS,
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hNo : (nodes i:ℂ) ∉ U.path '' Icc a b := by
    rintro ⟨q,hq,he⟩
    have h := congrArg Complex.im he
    exact (hUpper q hq).ne' (by simpa only [Complex.ofReal_im] using h)
  have hNoS : (nodes i:ℂ) ∉ U.conjugate.path '' Icc a b := by
    rintro ⟨q,hq,he⟩
    have h := congrArg Complex.im he
    change -(U.path q).im=0 at h
    linarith only [h,hUpper q hq]
  rw [show F i=(fun z => A i/(z-(nodes i:ℂ))) from rfl,
    nativeReflectedDividedDifferencePair_simplePole hab hab U U _ _ hNo hNo hNoS hNoS]
  ring

end
end AggarwalHuang
