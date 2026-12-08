import AggarwalHuang.DysonAscentSelfCauchyLocalBound

/-! # Reflected Cauchy difference away from the phase diagonal -/

namespace AggarwalHuang

open Complex Set Metric
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem norm_mul_reflected_inverse_difference {w z d : ℂ} (hz : 0 < z.im)
    (hSame : w ≠ z) (hOpp : w ≠ conj z) :
    ‖d*((w-z)⁻¹-(w-conj z)⁻¹)‖ = ‖d‖*(2*z.im)/(‖w-z‖*‖w-conj z‖) := by
  have hEq : (w-z)⁻¹-(w-conj z)⁻¹ = (z-conj z)/((w-z)*(w-conj z)) := by
    field_simp [sub_ne_zero.mpr hSame,sub_ne_zero.mpr hOpp]
    ring
  rw [hEq,norm_mul,norm_div,norm_mul,Complex.sub_conj,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*z.im),Complex.norm_I,mul_one]
  ring

theorem dyson_ascent_self_cauchy_separated_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P p q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (ha : |dysonGraphEdge t x u v| ≤ P)
    (hp : (P^2)⁻¹ ≤ p) (hq : 0 < q) (hGap : dysonBandPhaseInverseRadius p/8 ≤ |p-q|)
    {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u v) x w =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p:ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u v) x z =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let R := dysonBandPhaseInverseRadius p
    ‖(deriv Φ w)⁻¹*((w-z)⁻¹-(w-conj z)⁻¹)‖ ≤
      (16/R)*(2*Real.log 768+14*Real.log P+Real.log 32+10*(p+q)) := by
  intro Φ R
  let r := R/8
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hp' : 0 < p := (show 0 < (P^2)⁻¹ by positivity).trans_le hp
  have hR : 0 < R := dysonBandPhaseInverseRadius_pos hp'
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨L,M,hL,hM,hWL,hZL,hLog⟩ := dyson_same_ascent_phase_geometry x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX ha hp' hq hw hz hW hZ
  have hPhi : ‖Φ w-Φ z‖ = |p-q| := by
    change Φ w=Φ (stieltjesSpectralPoint u v)+(p:ℂ) at hW
    change Φ z=Φ (stieltjesSpectralPoint u v)+(q:ℂ) at hZ
    rw [hW,hZ]
    rw [show Φ (stieltjesSpectralPoint u v)+(p:ℂ)-(Φ (stieltjesSpectralPoint u v)+(q:ℂ))=
      ((p-q:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs]
  have hCrit : r ≤ ‖Φ w-Φ (stieltjesSpectralPoint u v)‖ := by
    change Φ w=Φ (stieltjesSpectralPoint u v)+(p:ℂ) at hW
    rw [hW,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp']
    have h := min_le_left (p/2) (1/4:ℝ)
    change R ≤ p/2 at h
    dsimp only [r]
    linarith only [h,hp']
  have hBand' : r+|(Φ w).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by
    change Φ w=Φ (stieltjesSpectralPoint u v)+(p:ℂ) at hW
    rw [hW,Complex.add_im,Complex.ofReal_im,add_zero]
    change |(Φ (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 at hBand
    have h : R ≤ 1/4 := min_le_right _ _
    dsimp only [r]
    linarith only [h,hBand]
  have hPhaseGap : r ≤ ‖Φ w-Φ z‖ := by rw [hPhi]; exact hGap
  have hSame : w ≠ z := by
    intro he
    rw [he,sub_self,norm_zero] at hPhaseGap
    exact hr.not_ge hPhaseGap
  have hOpp : w ≠ conj z := by
    intro he
    have hi := congrArg Complex.im he
    rw [Complex.conj_im] at hi
    linarith only [hw,hz,hi]
  have hD : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSame)
  have hDC : 0 < ‖w-conj z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hOpp)
  have hL' : r ≤ L*‖w-z‖ := (show r ≤ |p-q| from hGap).trans hWL
  have hRatio : ‖w-conj z‖/‖w-z‖ ≤ L*M/r := by
    apply (div_le_div_iff₀ hD hr).mpr
    calc
      _ ≤ M*r := mul_le_mul_of_nonneg_right hZL hr.le
      _ ≤ M*(L*‖w-z‖) := mul_le_mul_of_nonneg_left hL' hM.le
      _ = _ := by ring
  have hLogRatio := Real.log_le_log (div_pos hDC hD) hRatio
  rw [Real.log_div (mul_ne_zero hL.ne' hM.ne') hr.ne',Real.log_mul hL.ne' hM.ne'] at hLogRatio
  have hRadLog := dyson_ascent_inverse_radius_log_bound hP hp
  change -Real.log R ≤ _ at hRadLog
  have hScaleLog : Real.log r = Real.log R-Real.log 8 := Real.log_div hR.ne' (by norm_num)
  have hLog32 : Real.log 32 = Real.log 4+Real.log 8 := by
    rw [←Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (8:ℝ) ≠ 0)]
    norm_num
  have hLogBound : Real.log (‖w-conj z‖/‖w-z‖) ≤
      2*Real.log 768+14*Real.log P+Real.log 32+10*(p+q) := by
    rw [hScaleLog] at hLogRatio
    linarith only [hLogRatio,hLog,hRadLog,hLog32]
  have h := dyson_inverse_phase_derivative_punctured_bound_of_band_margin x ht hv hMass k
    hw hz hr hBand' hCrit hPhaseGap
  rw [norm_mul_reflected_inverse_difference hz hSame hOpp]
  have hScaled : r*(‖(deriv Φ w)⁻¹‖*(2*z.im)/(‖w-z‖*‖w-conj z‖)) ≤
      2*Real.log (‖w-conj z‖/‖w-z‖) := by
    convert h using 1
    ring
  have hScaled' := hScaled.trans (mul_le_mul_of_nonneg_left hLogBound (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_comm r] at hScaled'
  have hFinal := (le_div_iff₀ hr).mpr hScaled'
  exact hFinal.trans_eq (by dsimp only [r]; ring)

end

end AggarwalHuang
