import AggarwalHuang.DysonHighDescentHeightCount
import AggarwalHuang.DysonLowDescentHeightCount
import AggarwalHuang.DysonFourHeightCountBound
import AggarwalHuang.DysonSymmetricCountConjugation
import AggarwalHuang.DysonDescentGraphPhaseAvoidance
import AggarwalHuang.DysonContourSubarcs

/-!
# A logarithmic count bound on the actual full descent graph

The graph agrees with the constructed high and low sheets. Their
proved phase-coordinate bounds pass to closed height intervals by
actual kernel integrability, then reflection assembles the full graph.
No local or global remainder estimate is a hypothesis.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem abs_re_dyson_full_descent_count_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (WH WL Z : C(Ioi (0:ℝ),ℂ))
    (hHU : ∀ q,0 < (WH q).im)
    (hHP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (WH q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHHeight : Tendsto (fun q => (WH q).im) atTop atTop)
    (hLU : ∀ q,0 < (WL q).im)
    (hLP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (WL q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hLJ : ∀ q,t⁻¹ < dysonHeightMass x (WL q).re (WL q).im)
    (hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0))
    (hZU : ∀ q,0 < (Z q).im)
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (G : VerticalGraph)
    (hReflection : ∀ y : ℝ,G.path (-y)=conj (G.path y))
    (hVel : ∀ y : ℝ,0 < y → G.velocity (-y)= -conj (G.velocity y))
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    {R c d : ℝ} (hR : v < R) (hc : 0 < c) (hcd : c ≤ d) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    let U := dysonGlobalAscentArc x ht hv hMass Z hZU hZP hc hcd
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    |(U.integral (fun z => (G.arc (-R) R).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤
      12*(Real.log 768+6*Real.log P)+156 ∧
    |(U.conjugate.integral (fun z => (G.arc (-R) R).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤
      12*(Real.log 768+6*Real.log P)+156 := by
  intro DH DL s U F hHighPath hLowPath
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let M := Real.log 768+6*Real.log P
  have hUData (r : ℝ) (hr : r ∈ Icc c d) : 0 < (U.path r).im ∧ (Φ s).re < (Φ (U.path r)).re := by
    have hRP : 0 < r := hc.trans_le hr.1
    have hUp : 0 < (U.path r).im := by
      change 0 < (positiveCurveExtension Z s r).im
      simpa only [positiveCurveExtension_of_pos Z s hRP] using hZU ⟨r,hRP⟩
    have hP : Φ (U.path r)=Φ s+(r:ℂ) := by
      change Φ (positiveCurveExtension Z s r)=_
      simpa only [positiveCurveExtension_of_pos Z s hRP] using hZP ⟨r,hRP⟩
    refine ⟨hUp,?_⟩
    rw [hP,Complex.add_re,Complex.ofReal_re]
    linarith only [hRP]
  have hNodes (r : ℝ) (hr : r ∈ Icc c d) (i : Fin (m+1)) : U.path r ≠ (x i:ℂ) := by
    intro he
    exact (hUData r hr).1.ne' (by rw [he];simp)
  have hNodesCross (r : ℝ) (hr : r ∈ Icc c d) (i : Fin (m+1)) : U.conjugate.path r ≠ (x i:ℂ) := by
    intro he
    have hIm := congrArg Complex.im he
    change -(U.path r).im=0 at hIm
    linarith only [hIm,(hUData r hr).1]
  have hAvoid (y r : ℝ) (hr : r ∈ Icc c d) : G.path y ≠ U.path r :=
    G.avoids_upper_of_re_phase_separation Φ (Φ s).re hGraphPhase (hUData r hr).1 (hUData r hr).2 y
  have hAvoidCross (y r : ℝ) (hr : r ∈ Icc c d) : G.path y ≠ U.conjugate.path r :=
    G.avoids_conjugate_upper_of_re_phase_separation Φ (Φ s).re hGraphPhase hReflection
      (hUData r hr).1 (hUData r hr).2 y
  have hOpenHigh (a b : ℝ) (hab : a ≤ b) (ha : v < a) :
      |(U.integral (fun z => (G.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 3*M+48 ∧
      |(U.conjugate.integral (fun z => (G.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 3*M+30 := by
    let δ := dysonHighDescentHeightArc x ht hv hMass WH hHU hHP hHE hHHeight hab ha
    have hPath : EqOn (G.arc a b).path δ.path (Icc a b) := by
      intro y hy
      exact hHighPath (ha.trans_le hy.1)
    have hEq : (fun z => (G.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))=
        (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z))) :=
      funext fun z => δ.integral_eq_of_path_eqOn hab (G.arc a b) hPath _
    rw [hEq]
    exact abs_re_dysonHighDescentHeight_native_count_bounds x ht hv hMass k hHalf hA hX
      hP hN hT hInvT hAP hE WH Z hHU hZU hHP hZP hHE hZE hHHeight hab ha hc hcd
  have hOpenLow (a b : ℝ) (hab : a ≤ b) (ha : 0 < a) (hb : b < v) :
      |(U.integral (fun z => (G.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 3*M+48 ∧
      |(U.conjugate.integral (fun z => (G.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 3*M+30 := by
    let δ := dysonLowDescentHeightArc x ht hv hMass WL hLU hLP hLE hLJ hLHeight hab ha hb
    have hPath : EqOn (G.arc a b).path δ.path (Icc a b) := by
      intro y hy
      exact hLowPath ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
    have hEq : (fun z => (G.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))=
        (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z))) :=
      funext fun z => δ.integral_eq_of_path_eqOn hab (G.arc a b) hPath _
    rw [hEq]
    exact abs_re_dysonLowDescentHeight_native_count_bounds x ht hv hMass k hHalf hA hX
      hP hN hT hInvT hAP hE WL Z hLU hZU hLP hZP hLE hZE hLJ hLHeight hab ha hb hc hcd
  have hLow : |(U.integral (fun z => (G.arc 0 v).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 3*M+48 :=
    abs_re_native_count_le_of_strict_height_subinterval_bounds G hv hcd U x t _ hNodes
      (fun y _ r hr => hAvoid y r hr) (fun a b ha hab hb => (hOpenLow a b hab ha hb).1)
  have hLowCross : |(U.conjugate.integral (fun z => (G.arc 0 v).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 3*M+30 :=
    abs_re_native_count_le_of_strict_height_subinterval_bounds G hv hcd U.conjugate x t _ hNodesCross
      (fun y _ r hr => hAvoidCross y r hr) (fun a b ha hab hb => (hOpenLow a b hab ha hb).2)
  have hHigh : |(U.integral (fun z => (G.arc v R).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 3*M+48 :=
    abs_re_native_count_le_of_strict_height_subinterval_bounds G hR hcd U x t _ hNodes
      (fun y _ r hr => hAvoid y r hr) (fun a b ha hab _ => (hOpenHigh a b hab ha).1)
  have hHighCross : |(U.conjugate.integral (fun z => (G.arc v R).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 3*M+30 :=
    abs_re_native_count_le_of_strict_height_subinterval_bounds G hR hcd U.conjugate x t _ hNodesCross
      (fun y _ r hr => hAvoidCross y r hr) (fun a b ha hab _ => (hOpenHigh a b hab ha).2)
  have hFull := abs_re_full_descent_count_le_of_four_height_bounds G hv hR hcd U x t (dysonGraphEdge t x u v)
    hReflection hVel hNodes (fun y _ r hr => hAvoid y r hr) hLow hHigh hLowCross hHighCross
  have hBound : |(U.integral (fun z => (G.arc (-R) R).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ 12*M+156 := by
    linarith only [hFull]
  have hSymm := abs_re_symmetric_descent_count_conjugate_eq hReflection hVel (R := R) U x t (dysonGraphEdge t x u v)
  exact ⟨hBound,hSymm.symm.trans_le hBound⟩

end
end AggarwalHuang
