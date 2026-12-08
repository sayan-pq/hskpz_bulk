import AggarwalHuang.DysonWholeDescentCountBound
import AggarwalHuang.DysonRadialPhaseIntegral
import AggarwalHuang.DysonRadialGraphCountIntegrability
import AggarwalHuang.DysonGraphCountIntegrandContinuity
import AggarwalHuang.IntervalIntegralClosedEndpointBound

/-! # The actual positive radial ascent count bound through its saddle endpoint -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000

theorem abs_re_dyson_positive_radial_count_bound {m : ℕ}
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
    {B M b : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hMeas : AEStronglyMeasurable G.velocity volume) (hVelocity : ∀ y,‖G.velocity y‖ ≤ M)
    (hGraphSaddle : G.path v=stieltjesSpectralPoint u v)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (hb : 0 < b) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    |((c1DysonContourArc S hDiff hDeriv 0 b).integral
      (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G)).re| ≤
      12*(Real.log 768+6*Real.log P)+156 := by
  intro DH DL s hHighPath hLowPath
  let H := ‖dysonSaddleHessian x u v‖
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let K := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G
  let Z := dysonRadialPhaseBranch S hDiff.continuous H
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hZ := dysonRadialPhaseBranch_properties x hv S hDiff.continuous hUpper hPhase
  have hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) := by
    simpa only [hZero] using dysonRadialPhaseBranch_endpoint S hDiff.continuous H
  have hIntegral := intervalIntegrable_radial_graph_count_outer x ht hv hMass G hBound hMeas hVelocity
    hGraphSaddle hGraphPhase S hDiff hDeriv hZero hUpper hPhase hb.le
  apply abs_re_integral_le_of_strict_subinterval_bounds hb hIntegral
  intro a d ha had hdb
  let c := H*a^2/2
  let e := H*d^2/2
  have hc : 0 < c := by dsimp only [c];positivity
  have hce : c ≤ e := by
    dsimp only [c,e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ ha.le (ha.le.trans had)).2 had) hH.le) (by norm_num)
  let U := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hc hce
  have hCont : ContinuousOn K (U.path '' Icc c e) := by
    rintro z ⟨r,hr,rfl⟩
    have hRP : 0 < r := hc.trans_le hr.1
    have hU : 0 < (U.path r).im := by
      change 0 < (positiveCurveExtension Z s r).im
      simpa only [positiveCurveExtension_of_pos Z s hRP] using hZ.1 ⟨r,hRP⟩
    have hP : Φ (U.path r)=Φ s+(r:ℂ) := by
      change Φ (positiveCurveExtension Z s r)=_
      simpa only [positiveCurveExtension_of_pos Z s hRP] using hZ.2 ⟨r,hRP⟩
    have hSep : (G.path (U.path r).im).re ≠ (U.path r).re := by
      intro he
      have hEq : G.path (U.path r).im=U.path r := by
        apply Complex.ext he
        exact G.im_path _
      have hGraph := hGraphPhase (U.path r).im hU
      change (Φ (G.path (U.path r).im)).re ≤ (Φ s).re at hGraph
      rw [hEq,hP,Complex.add_re,Complex.ofReal_re] at hGraph
      linarith only [hGraph,hRP]
    exact (continuousAt_dysonGraphCountIntegrand_upper_of_separated x ht (dysonGraphEdge t x u v)
      G hBound hMeas hVelocity hU hSep).continuousWithinAt
  have hEq := dysonRadial_positive_integral_eq_phase x ht hv hMass S hDiff hDeriv hUpper hPhase
    ha had hc hce K hCont
  have hBoundWhole := (abs_re_dyson_whole_descent_count_bound x ht hv hMass k hHalf hA hX
    hP hN hT hInvT hAP hE WH WL Z hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight
    hZ.1 hZ.2 hZE G hReflection hVel hGraphPhase hBound hMeas hVelocity hc hce hHighPath hLowPath).1
  change |((c1DysonContourArc S hDiff hDeriv a d).integral K).re| ≤ _
  rw [hEq]
  exact hBoundWhole

end
end AggarwalHuang
