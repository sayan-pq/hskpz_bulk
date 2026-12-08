import AggarwalHuang.DysonGeneralHeightContour

/-!
# The unique upper-half-plane critical point of the actual Dyson phase

Complex stationarity is exactly the positive-height mass equation
and the real observation equation.  The actual inverse Stieltjes
characteristic then identifies every upper critical point with the
specified saddle, without assumptions on source support or separation.
-/

namespace AggarwalHuang

noncomputable section

/-- The converse to `dysonHeightGraph_complex_stationarity`. -/
theorem dysonHeightGraph_of_complex_stationarity {n : ℕ} (x : Fin n → ℝ)
    {t E : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 < w.im)
    (hZero : (w-(E:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹=0) :
    dysonHeightMass x w.re w.im=t⁻¹ ∧ dysonGraphEdge t x w.re w.im=E := by
  have hD (i : Fin n) : Complex.normSq (w-(x i:ℂ))=
      dysonDistanceSq (w.re-x i) w.im := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
      Complex.ofReal_im,sub_zero,dysonDistanceSq,pow_two]
  have hRS : (∑ i,(w-(x i:ℂ))⁻¹).re=dysonHeightFirst x w.re w.im := by
    rw [←Complex.reCLM_apply,map_sum]
    simp_rw [Complex.reCLM_apply,Complex.inv_re,hD,Complex.sub_re,Complex.ofReal_re]
    rfl
  have hIS : (∑ i,(w-(x i:ℂ))⁻¹).im= -(w.im*dysonHeightMass x w.re w.im) := by
    rw [←Complex.imCLM_apply,map_sum]
    simp_rw [Complex.imCLM_apply,Complex.inv_im,hD,Complex.sub_im,Complex.ofReal_im,
      sub_zero,div_eq_mul_inv]
    unfold dysonHeightMass
    rw [←Finset.mul_sum,neg_mul]
  have hIm := congrArg Complex.im hZero
  rw [Complex.add_im,Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,
    sub_zero,Complex.zero_im,hIS,div_eq_mul_inv] at hIm
  have hMass : dysonHeightMass x w.re w.im=t⁻¹ := by
    apply (mul_left_cancel₀ hw.ne')
    linarith
  have hRe := congrArg Complex.re hZero
  simp only [Complex.add_re,Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re,
    Complex.zero_re,hRS] at hRe
  refine ⟨hMass,?_⟩
  have h := (div_eq_iff ht.ne').mp (show (w.re-E)/t= -dysonHeightFirst x w.re w.im by linarith)
  unfold dysonGraphEdge
  nlinarith

/-- A fixed positive saddle is the only upper-half-plane zero of the
actual phase derivative. -/
theorem finiteDysonPhaseDeriv_eq_zero_iff_eq_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {w : ℂ} (hw : 0 < w.im) :
    ((w-(dysonGraphEdge t x u v:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹=0) ↔
      w=stieltjesSpectralPoint u v := by
  constructor
  · intro hZero
    obtain ⟨hWM,hWE⟩ := dysonHeightGraph_of_complex_stationarity x ht hw hZero
    have hW := stieltjesSubordination_at_dysonSaddle x ht hw hWM
    rw [hWE] at hW
    calc
      w=stieltjesSpectralPoint w.re w.im := by
        apply Complex.ext <;> simp
      _=stieltjesSubordination (dysonEmpiricalLaw x : MeasureTheory.Measure ℝ)
          (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))
          (dysonGraphEdge t x u v:ℂ) := hW.symm
      _=stieltjesSpectralPoint u v := stieltjesSubordination_at_dysonSaddle x ht hv hMass
  · rintro rfl
    exact dysonHeightGraph_complex_stationarity ht hMass

/-- The holomorphic derivative itself vanishes precisely at the
specified upper saddle. -/
theorem deriv_finiteDysonPhase_eq_zero_iff_eq_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {w : ℂ} (hw : 0 < w.im) :
    deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w=0 ↔
      w=stieltjesSpectralPoint u v := by
  have hSlit (i : Fin (m+1)) : w-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))
  rw [(hasDerivAt_finiteDysonPhase x ht (dysonGraphEdge t x u v) w hSlit).deriv]
  exact finiteDysonPhaseDeriv_eq_zero_iff_eq_saddle x ht hv hMass hw

theorem deriv_finiteDysonPhase_ne_zero_off_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {w : ℂ} (hw : 0 < w.im)
    (hws : w ≠ stieltjesSpectralPoint u v) :
    deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w ≠ 0 :=
  fun h => hws ((deriv_finiteDysonPhase_eq_zero_iff_eq_saddle x ht hv hMass hw).mp h)

end
end AggarwalHuang
