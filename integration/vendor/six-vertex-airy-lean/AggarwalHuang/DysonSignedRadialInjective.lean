import AggarwalHuang.DysonSignedRadialCurve

/-! # Disjoint injective phase branches give an injective signed radial contour -/
namespace AggarwalHuang
open Set
noncomputable section

theorem injective_dysonSignedRadialCurve (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) {h : ℝ}
    (hh : 0 < h) (hW : Function.Injective W) (hZ : Function.Injective Z)
    (hWOff : ∀ q,W q ≠ s) (hZOff : ∀ q,Z q ≠ s)
    (hDisjoint : ∀ q r,W q ≠ Z r) :
    Function.Injective (dysonSignedRadialCurve W Z s h) := by
  intro r q hEq
  have hNZ (a : ℝ) (ha : a ≠ 0) : dysonSignedRadialCurve W Z s h a ≠ s := by
    have hP := dysonRadialPhaseParameter_pos hh ha
    by_cases hA : a ≤ 0
    · rw [dysonSignedRadialCurve,joinedContourPath,if_pos hA,positiveCurveExtension_of_pos Z s hP]
      exact hZOff _
    · rw [dysonSignedRadialCurve,joinedContourPath,if_neg hA,positiveCurveExtension_of_pos W s hP]
      exact hWOff _
  by_cases hr0 : r=0
  · subst r
    by_contra hq0
    exact hNZ q (Ne.symm hq0) (hEq.symm.trans (dysonSignedRadialCurve_zero W Z s h))
  by_cases hq0 : q=0
  · subst q
    exact False.elim (hNZ r hr0 (hEq.trans (dysonSignedRadialCurve_zero W Z s h)))
  have hR := dysonRadialPhaseParameter_pos hh hr0
  have hQ := dysonRadialPhaseParameter_pos hh hq0
  have hParam (he : dysonRadialPhaseParameter h r=dysonRadialPhaseParameter h q) : r^2=q^2 := by
    dsimp only [dysonRadialPhaseParameter] at he
    nlinarith only [he,hh]
  by_cases hr : r ≤ 0 <;> by_cases hq : q ≤ 0
  · simp only [dysonSignedRadialCurve,joinedContourPath,if_pos hr,if_pos hq,
      positiveCurveExtension_of_pos Z s hR,positiveCurveExtension_of_pos Z s hQ] at hEq
    have he := congrArg Subtype.val (hZ hEq)
    have heSq := hParam he
    nlinarith only [heSq,hr,hq]
  · simp only [dysonSignedRadialCurve,joinedContourPath,if_pos hr,if_neg hq,
      positiveCurveExtension_of_pos Z s hR,positiveCurveExtension_of_pos W s hQ] at hEq
    exact False.elim (hDisjoint _ _ hEq.symm)
  · simp only [dysonSignedRadialCurve,joinedContourPath,if_neg hr,if_pos hq,
      positiveCurveExtension_of_pos W s hR,positiveCurveExtension_of_pos Z s hQ] at hEq
    exact False.elim (hDisjoint _ _ hEq)
  · simp only [dysonSignedRadialCurve,joinedContourPath,if_neg hr,if_neg hq,
      positiveCurveExtension_of_pos W s hR,positiveCurveExtension_of_pos W s hQ] at hEq
    have he := congrArg Subtype.val (hW hEq)
    have heSq := hParam he
    nlinarith only [heSq,lt_of_not_ge hr,lt_of_not_ge hq]

end
end AggarwalHuang
