import AggarwalHuang.DysonPositiveRadialCountBound
import AggarwalHuang.DysonRadialReflection

/-! # The full genuine radial ascent count bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000

theorem abs_re_dyson_radial_count_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (WH WL : C(Ioi (0:ℝ),ℂ))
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
    (G : VerticalGraph)
    (hReflection : ∀ y : ℝ,G.path (-y)=conj (G.path y))
    (hVel : ∀ y : ℝ,0 < y → G.velocity (-y)= -conj (G.velocity y))
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    {B M a b : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hMeas : AEStronglyMeasurable G.velocity volume) (hVelocity : ∀ y,‖G.velocity y‖ ≤ M)
    (hGraphSaddle : G.path v=stieltjesSpectralPoint u v)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (ha : a < 0) (hb : 0 < b) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    |((c1DysonContourArc S hDiff hDeriv a b).integral
      (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G)).re| ≤
      24*(Real.log 768+6*Real.log P)+312 := by
  intro DH DL s hHighPath hLowPath
  let K := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G
  let Sneg (r : ℝ) := S (-r)
  have hNegDiff := differentiable_negParameter S hDiff
  have hNegDeriv := continuous_deriv_negParameter S hDiff hDeriv
  have hNegZero : Sneg 0=s := by simpa only [Sneg,neg_zero] using hZero
  have hNegUpper : ∀ r,0 < (Sneg r).im := fun r => hUpper (-r)
  have hNegPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (Sneg r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x s+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) := by
    intro r
    simpa only [Sneg,neg_sq] using hPhase (-r)
  have hRight := abs_re_dyson_positive_radial_count_bound x ht hv hMass k hHalf hA hX hP hN hT hInvT hAP hE
    WH WL hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight G hReflection hVel hGraphPhase
    hBound hMeas hVelocity hGraphSaddle S hDiff hDeriv hZero hUpper hPhase hb hHighPath hLowPath
  have hNeg := abs_re_dyson_positive_radial_count_bound x ht hv hMass k hHalf hA hX hP hN hT hInvT hAP hE
    WH WL hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight G hReflection hVel hGraphPhase
    hBound hMeas hVelocity hGraphSaddle Sneg hNegDiff hNegDeriv hNegZero hNegUpper hNegPhase
    (neg_pos.mpr ha) hHighPath hLowPath
  have hNegIntegral := integral_negParameter_eq hDiff hDeriv 0 (-a) K
  have hLeft : |((c1DysonContourArc S hDiff hDeriv a 0).integral K).re| ≤
      12*(Real.log 768+6*Real.log P)+156 := by
    change |((c1DysonContourArc Sneg hNegDiff hNegDeriv 0 (-a)).integral K).re| ≤ _ at hNeg
    rw [hNegIntegral,Complex.neg_re,abs_neg] at hNeg
    simpa only [c1DysonContourArc,DysonContourArc.integral,neg_neg,neg_zero] using hNeg
  have hIL := intervalIntegrable_radial_graph_count_outer x ht hv hMass G hBound hMeas hVelocity
    hGraphSaddle hGraphPhase S hDiff hDeriv hZero hUpper hPhase ha.le
  have hIR := intervalIntegrable_radial_graph_count_outer x ht hv hMass G hBound hMeas hVelocity
    hGraphSaddle hGraphPhase S hDiff hDeriv hZero hUpper hPhase hb.le
  have hSplit := intervalIntegral.integral_add_adjacent_intervals hIL hIR
  change |(∫ r in a..b,deriv S r*K (S r)).re| ≤ _
  rw [←hSplit,Complex.add_re]
  have hTri := abs_add_le (∫ r in a..0,deriv S r*K (S r)).re
    (∫ r in 0..b,deriv S r*K (S r)).re
  change |(∫ r in a..0,deriv S r*K (S r)).re| ≤ _ at hLeft
  change |(∫ r in 0..b,deriv S r*K (S r)).re| ≤ _ at hRight
  linarith only [hTri,hLeft,hRight]

end
end AggarwalHuang
