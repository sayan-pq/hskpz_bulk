import AggarwalHuang.ExponentialCutoffShiftedLogPolynomialMoment

/-! # Shifted logarithmic majorants for cutoff pole-pair integrals -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem cutoff_log_pair_polynomial_majorant {C D q r L M : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hM : 0 ≤ M) :
    (1+(C+11*(q+r))^2)*(D+11*(q+r)+L+M) ≤
      (C+D+30)^3*(1+q)^3*(1+r)^3*(1+L)*(1+M) := by
  let T := C+D+30
  let s := q+r
  have hs : 0 ≤ s := add_nonneg hq hr
  have hT : 1 ≤ T := by dsimp only [T];linarith only [hC,hD]
  have hTMinus : 0 ≤ T-1 := sub_nonneg.mpr hT
  have hLin : C+11*s ≤ (T-1)*(1+s) := by
    have hCs : 0 ≤ C*s := mul_nonneg hC hs
    have hDs : 0 ≤ D*s := mul_nonneg hD hs
    dsimp only [T]
    nlinarith only [hC,hD,hs,hCs,hDs]
  have hLinPos : 0 ≤ C+11*s := by positivity
  have hSq := (sq_le_sq₀ hLinPos (by positivity : 0 ≤ (T-1)*(1+s))).mpr hLin
  have hFirst : 1+(C+11*s)^2 ≤ T^2*(1+s)^2 := by
    have hTGap : (T-1)^2+1 ≤ T^2 := by nlinarith only [hT]
    have hOne : 1 ≤ (1+s)^2 := by nlinarith only [hs,sq_nonneg s]
    have hMul := mul_le_mul_of_nonneg_right hTGap (sq_nonneg (1+s))
    nlinarith only [hSq,hOne,hMul]
  have hSecond : D+11*s+L+M ≤ T*(1+s)*(1+L+M) := by
    have hBase : D+11*s ≤ T*(1+s) := by
      have hCs : 0 ≤ C*s := mul_nonneg hC hs
      have hDs : 0 ≤ D*s := mul_nonneg hD hs
      dsimp only [T]
      nlinarith only [hC,hD,hs,hCs,hDs]
    have hFactor : 1 ≤ T*(1+s) := by nlinarith only [hT,hs,mul_nonneg (sub_nonneg.mpr hT) hs]
    have hLM : L+M ≤ T*(1+s)*(L+M) := by
      nlinarith only [mul_le_mul_of_nonneg_right hFactor (add_nonneg hL hM)]
    nlinarith only [hBase,hLM]
  have hProd := mul_le_mul hFirst hSecond
    (show 0 ≤ D+11*s+L+M by positivity) (show 0 ≤ T^2*(1+s)^2 by positivity)
  have hS : 1+s ≤ (1+q)*(1+r) := by dsimp only [s];nlinarith only [mul_nonneg hq hr]
  have hCube := pow_le_pow_left₀ (by positivity : 0 ≤ 1+s) hS 3
  have hLM : 1+L+M ≤ (1+L)*(1+M) := by nlinarith only [mul_nonneg hL hM]
  have hLast := mul_le_mul hCube hLM
    (show 0 ≤ 1+L+M by positivity) (show 0 ≤ ((1+q)*(1+r))^3 by positivity)
  have hLast' := mul_le_mul_of_nonneg_left hLast (show 0 ≤ T^3 by positivity)
  calc
    _ ≤ (T^2*(1+s)^2)*(T*(1+s)*(1+L+M)) := hProd
    _ = T^3*((1+s)^3*(1+L+M)) := by ring
    _ ≤ T^3*(((1+q)*(1+r))^3*((1+L)*(1+M))) := hLast'
    _ = _ := by dsimp only [T];ring

theorem exponentialCutoff_log_pair_integrable_integral_norm_le {ε a b C D : ℝ}
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : a=0 ∨ (0 < a ∧ ε ≤ a ∧ a ≤ 2000*ε ∧ a ≤ 1))
    (hb : b=0 ∨ (0 < b ∧ ε ≤ b ∧ b ≤ 2000*ε ∧ b ≤ 1))
    (K : ℝ × ℝ → ℂ)
    (hK : AEStronglyMeasurable K
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (hBound : ∀ p ∈ Ioi ε ×ˢ Ioi ε,
      ‖K p‖ ≤ 64*exponentialCutoffPoleWeight p.1*exponentialCutoffPoleWeight p.2*
        (1+(C+11*(p.1+p.2))^2)*
        (D+11*(p.1+p.2)+|Real.log (|p.1-a|)|+|Real.log (|p.2-b|)|)) :
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable K (μ.prod μ) ∧ (∫ p,‖K p‖ ∂μ.prod μ) ≤
      160000000000000000*(C+D+30)^3*(1+|Real.log ε|)^4 := by
  intro μ
  let U := exponentialCutoffShiftedLogCubicWeight a
  let V := exponentialCutoffShiftedLogCubicWeight b
  have hMoment (s : ℝ) (hs : s=0 ∨ (0 < s ∧ ε ≤ s ∧ s ≤ 2000*ε ∧ s ≤ 1)) :
      Integrable (exponentialCutoffShiftedLogCubicWeight s) μ ∧
        (∫ q,exponentialCutoffShiftedLogCubicWeight s q ∂μ) ≤
          50000000*(1+|Real.log ε|)^2 := by
    rcases hs with rfl|⟨hs,hεs,hsScale,hsOne⟩
    · exact exponentialCutoff_log_cubic_integrable_integral_le hε hεOne
    · exact exponentialCutoff_shiftedLog_cubic_integrable_integral_le hε hs hεs hsScale hsOne
  obtain ⟨hU,hUB⟩ := hMoment a ha
  obtain ⟨hV,hVB⟩ := hMoment b hb
  have hUV : Integrable (fun p : ℝ×ℝ => U p.1*V p.2) (μ.prod μ) := hU.mul_prod hV
  let A := 64*(C+D+30)^3
  have hA : 0 ≤ A := by dsimp only [A];positivity
  have hMajor : Integrable (fun p : ℝ×ℝ => A*(U p.1*V p.2)) (μ.prod μ) := hUV.const_mul A
  have hAE : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p ∈ Ioi ε ×ˢ Ioi ε := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hDom (p : ℝ×ℝ) (hp : p ∈ Ioi ε ×ˢ Ioi ε) : ‖K p‖ ≤ A*(U p.1*V p.2) := by
    have hq : 0 ≤ p.1 := (hε.trans hp.1).le
    have hr : 0 ≤ p.2 := (hε.trans hp.2).le
    have hPoly := cutoff_log_pair_polynomial_majorant hC hD hq hr
      (abs_nonneg (Real.log |p.1-a|)) (abs_nonneg (Real.log |p.2-b|))
    have hWeight : 0 ≤ 64*exponentialCutoffPoleWeight p.1*exponentialCutoffPoleWeight p.2 := by
      unfold exponentialCutoffPoleWeight
      positivity
    have hMul := mul_le_mul_of_nonneg_left hPoly hWeight
    calc
      ‖K p‖ ≤ _ := hBound p hp
      _ = (64*exponentialCutoffPoleWeight p.1*exponentialCutoffPoleWeight p.2)*
          ((1+(C+11*(p.1+p.2))^2)*
           (D+11*(p.1+p.2)+|Real.log (|p.1-a|)|+|Real.log (|p.2-b|)|)) := by ring
      _ ≤ _ := hMul
      _ = A*(U p.1*V p.2) := by
        dsimp only [A,U,V,exponentialCutoffShiftedLogCubicWeight]
        ring
  have hI : Integrable K (μ.prod μ) := hMajor.mono' hK (hAE.mono hDom)
  refine ⟨hI,?_⟩
  have hCompare := integral_mono_ae hI.norm hMajor (hAE.mono hDom)
  rw [integral_const_mul,integral_prod_mul U V] at hCompare
  have hUNonneg : 0 ≤ ∫ q,U q ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => exponentialCutoffShiftedLogCubicWeight_nonneg (hε.trans hq).le)
  have hVNonneg : 0 ≤ ∫ q,V q ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => exponentialCutoffShiftedLogCubicWeight_nonneg (hε.trans hq).le)
  have hProd := mul_le_mul hUB hVB hVNonneg (by positivity : 0 ≤ 50000000*(1+|Real.log ε|)^2)
  have hFinal := mul_le_mul_of_nonneg_left hProd hA
  calc
    _ ≤ A*((∫ q,U q ∂μ)*(∫ q,V q ∂μ)) := hCompare
    _ ≤ A*((50000000*(1+|Real.log ε|)^2)*(50000000*(1+|Real.log ε|)^2)) := hFinal
    _ = _ := by dsimp only [A];ring

end
end AggarwalHuang
