import AggarwalHuang.DysonFullDescentCountBound
import AggarwalHuang.DysonWholeGraphCountTransfer

/-! # The logarithmic count bound on the unbounded actual descent graph -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

theorem abs_re_dyson_whole_descent_count_bound {m : ℕ}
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
    {B M c d : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hMeas : AEStronglyMeasurable G.velocity volume) (hVelocity : ∀ y,‖G.velocity y‖ ≤ M)
    (hc : 0 < c) (hcd : c ≤ d) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    let U := dysonGlobalAscentArc x ht hv hMass Z hZU hZP hc hcd
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    |(U.integral (fun z => (F z)⁻¹*∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-z)))).re| ≤
      12*(Real.log 768+6*Real.log P)+156 ∧
    |(U.conjugate.integral (fun z => (F z)⁻¹*∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-z)))).re| ≤
      12*(Real.log 768+6*Real.log P)+156 := by
  intro DH DL s U F hHighPath hLowPath
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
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
  have hFinite (R : ℝ) (hR : v < R) :=
    abs_re_dyson_full_descent_count_bound x ht hv hMass k hHalf hA hX hP hN hT hInvT hAP hE
      WH WL Z hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight hZU hZP hZE G hReflection hVel
      hGraphPhase hR hc hcd hHighPath hLowPath
  constructor
  · exact G.abs_re_arc_dyson_count_le_of_truncations hcd hBound hMeas hVelocity U x ht
      (dysonGraphEdge t x u v) hNodes (fun r hr y => hAvoid y r hr)
      (R₀ := v) (fun R hR => (hFinite R hR).1)
  · exact G.abs_re_arc_dyson_count_le_of_truncations hcd hBound hMeas hVelocity U.conjugate x ht
      (dysonGraphEdge t x u v) hNodesCross (fun r hr y => hAvoidCross y r hr)
      (R₀ := v) (fun R hR => (hFinite R hR).2)

end
end AggarwalHuang
