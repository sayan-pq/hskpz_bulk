import AggarwalHuang.DysonMorseComplementGlobalRectangle

/-! # The conjugate lower ascent contribution on finite steep rectangles -/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem abs_integral_integral_dysonSteep_cross_curvePole_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    let s := stieltjesSpectralPoint u v
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let W₀ := positiveCurveExtension W s
    let Z₀ := positiveCurveExtension Z s
    |∫ q in a..b,∫ r in c..d,Real.exp (-q-r)*
      (star ((deriv Φ (Z₀ r))⁻¹)/(W₀ q-star (Z₀ r))).re| ≤
        3*(Real.log 768+6*Real.log P)+30 := by
  intro s Φ W₀ Z₀
  let V (r : ℝ) := (deriv Φ (Z₀ r))⁻¹
  have hZOne (r : Ioi (0:ℝ)) : Φ (Z r)=Φ s+(r.val:ℂ)*(1:ℂ) := by
    simpa only [mul_one] using hZPhase r
  have hWC : ContinuousOn W₀ (Icc a b) :=
    (continuousOn_positiveCurveExtension_Ioi W s).mono (fun _ hq => lt_of_lt_of_le ha hq.1)
  have hZC : ContinuousOn Z₀ (Icc c d) :=
    (continuousOn_positiveCurveExtension_Ioi Z s).mono (fun _ hr => lt_of_lt_of_le hc hr.1)
  have hVC : ContinuousOn V (Icc c d) := by
    have h := continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass
      (σ := 1) (by norm_num) Z hZUpper hZOne
    simpa only [Complex.ofReal_one,one_mul] using h.mono (fun _ (hr : _ ∈ Icc c d) => lt_of_lt_of_le hc hr.1)
  have hZD (r : ℝ) (hr : r ∈ Ioo c d) : HasDerivAt (fun r => star (Z₀ r)) (star (V r)) r := by
    have h := hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass
      (σ := 1) (by norm_num) Z hZUpper hZOne (lt_trans hc hr.1)
    have hD : HasDerivAt Z₀ (V r) r := by
      simpa only [Complex.ofReal_one,one_mul] using h
    change HasDerivAt (fun r => conj (Z₀ r)) (conj (V r)) r
    simpa only [ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r hD
  have hNo (q : ℝ) (hq : q ∈ Icc a b) (r : ℝ) (hr : r ∈ Icc c d) : W₀ q ≠ star (Z₀ r) := by
    have hq' := lt_of_lt_of_le ha hq.1
    have hr' := lt_of_lt_of_le hc hr.1
    have hWU : 0 < (W₀ q).im := by
      simpa only [W₀,positiveCurveExtension_of_pos W s hq'] using hWUpper ⟨q,hq'⟩
    have hZU : 0 < (Z₀ r).im := by
      simpa only [Z₀,positiveCurveExtension_of_pos Z s hr'] using hZUpper ⟨r,hr'⟩
    intro he
    have hIm := congrArg Complex.im he
    rw [show (star (Z₀ r)).im= -(Z₀ r).im by simp] at hIm
    linarith only [hIm,hWU,hZU]
  have hIBP := abs_integral_integral_exp_curvePole_le_log_norm hab hcd hWC
    (continuous_star.comp_continuousOn hZC) (continuous_star.comp_continuousOn hVC) hZD hNo
  have hSlice (r : ℝ) (hr : 0 ≤ r) :
      Real.exp (-r)*(∫ q in a..b,Real.exp (-q)*|Real.log ‖W₀ q-star (Z₀ r)‖|) ≤
        Real.log 768+6*Real.log P+10 := by
    obtain ⟨-,-,hInt,hBound⟩ := dyson_global_steep_boundary_slice_le_commonCap x ht hv hMass
      k hHalf hA hX hP hN hT hInvT hAP hE W Z hWUpper hZUpper
      hWPhase hZPhase hWEndpoint hZEndpoint hr
    have hSmall := intervalIntegral_le_positive_integral_of_nonneg ha.le hab hInt
      (fun q => by positivity)
    exact (mul_le_mul_of_nonneg_left hSmall (Real.exp_nonneg (-r))).trans hBound
  have hRectangle : (∫ q in a..b,∫ r in c..d,Real.exp (-q-r)*|Real.log ‖W₀ q-star (Z₀ r)‖|) ≤
      Real.log 768+6*Real.log P+10 := by
    obtain ⟨-,-,hInt,hBound⟩ := dyson_global_steep_pair_log_integrals_le_commonCap x ht hv hMass
      k hHalf hA hX hP hN hT hInvT hAP hE W Z hWUpper hZUpper
      hWPhase hZPhase hWEndpoint hZEndpoint
    exact (integral_integral_le_positive_quadrant_of_nonneg ha.le hab hc.le hcd hInt
      (fun q => by positivity)).trans hBound
  have hC := hSlice c hc.le
  have hD := hSlice d (hc.le.trans hcd)
  simp only [Function.comp_apply] at hIBP
  change |∫ q in a..b,∫ r in c..d,Real.exp (-q-r)*(star (V r)/(W₀ q-star (Z₀ r))).re| ≤ _
  linarith only [hIBP,hC,hD,hRectangle]

theorem abs_integral_integral_dysonSteep_cross_count_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    let s := stieltjesSpectralPoint u v
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    let W₀ := positiveCurveExtension W s
    let Z₀ := positiveCurveExtension Z s
    |∫ q in a..b,∫ r in c..d,
      (star ((deriv Φ (Z₀ r))⁻¹)*(-(deriv Φ (W₀ q))⁻¹)*
        ((F (star (Z₀ r)))⁻¹*deriv F (W₀ q)/(W₀ q-star (Z₀ r)))).re| ≤
        3*(Real.log 768+6*Real.log P)+30 := by
  intro s Φ F W₀ Z₀
  have hBound := abs_integral_integral_dysonSteep_cross_curvePole_le_commonCap x ht hv hMass
    k hHalf hA hX hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase
    hWEndpoint hZEndpoint ha hab hc hcd
  have hWNeg (q : Ioi (0:ℝ)) : Φ (W q)=Φ s+(q.val:ℂ)*(-1:ℂ) := by
    simpa only [mul_neg_one,sub_eq_add_neg] using hWPhase q
  have hEq : (∫ q in a..b,∫ r in c..d,
      (star ((deriv Φ (Z₀ r))⁻¹)*(-(deriv Φ (W₀ q))⁻¹)*
        ((F (star (Z₀ r)))⁻¹*deriv F (W₀ q)/(W₀ q-star (Z₀ r)))).re)=
      (∫ q in a..b,∫ r in c..d,Real.exp (-q-r)*
        (star ((deriv Φ (Z₀ r))⁻¹)/(W₀ q-star (Z₀ r))).re) := by
    apply intervalIntegral.integral_congr
    intro q hq
    dsimp only
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hab] at hq
    rw [uIcc_of_le hcd] at hr
    have hq' := lt_of_lt_of_le ha hq.1
    have hr' := lt_of_lt_of_le hc hr.1
    have hWU : 0 < (W₀ q).im := by
      simpa only [W₀,positiveCurveExtension_of_pos W s hq'] using hWUpper ⟨q,hq'⟩
    have hZU : 0 < (Z₀ r).im := by
      simpa only [Z₀,positiveCurveExtension_of_pos Z s hr'] using hZUpper ⟨r,hr'⟩
    have hWP : Φ (W₀ q)=Φ s-(q:ℂ) := by
      simpa only [W₀,positiveCurveExtension_of_pos W s hq'] using hWPhase ⟨q,hq'⟩
    have hZP : Φ (Z₀ r)=Φ s+(r:ℂ) := by
      simpa only [Z₀,positiveCurveExtension_of_pos Z s hr'] using hZPhase ⟨r,hr'⟩
    have hD : deriv Φ (W₀ q) ≠ 0 := deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass hWU
      (steep_positiveCurveExtension_ne_saddle x t (dysonGraphEdge t x u v) (-1)
        (by norm_num) s W (by
          intro z
          simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hWNeg z) hq')
    have hCancel := dysonSteepCount_cross_descent_velocity_cancel x ht (dysonGraphEdge t x u v)
      q r s k hWU hZU hHalf hWP hZP hD
    dsimp only at hCancel ⊢
    change (-(deriv Φ (W₀ q))⁻¹)*((F (star (Z₀ r)))⁻¹*deriv F (W₀ q)/(W₀ q-star (Z₀ r)))=
      (Real.exp (-(q+r)):ℂ)/(W₀ q-star (Z₀ r)) at hCancel
    rw [mul_assoc,hCancel]
    rw [show star ((deriv Φ (Z₀ r))⁻¹)*((Real.exp (-(q+r)):ℂ)/(W₀ q-star (Z₀ r)))=
      (Real.exp (-(q+r)):ℂ)*(star ((deriv Φ (Z₀ r))⁻¹)/(W₀ q-star (Z₀ r))) by ring]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [show -(q+r)= -q-r by ring]
  rw [hEq]
  exact hBound

end
end AggarwalHuang
