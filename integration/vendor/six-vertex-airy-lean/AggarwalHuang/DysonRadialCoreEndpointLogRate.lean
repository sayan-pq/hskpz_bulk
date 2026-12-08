import AggarwalHuang.DysonRadialCoreEndpointLogMass
import AggarwalHuang.DysonLogarithmicCountScale

/-! # The genuine core endpoint logarithm mass is logarithmic in the common source scale -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

private theorem abs_log_le_two_log_of_common_scale {P a : ℝ}
    (hP : 1 ≤ P) (ha : 0 < a) (hLo : (P^2)⁻¹ ≤ a) (hHi : a ≤ P) :
    |Real.log a| ≤ 2*Real.log P := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hLower := Real.log_le_log (by positivity : 0 < (P^2)⁻¹) hLo
  rw [Real.log_inv,Real.log_pow] at hLower
  norm_num only [Nat.cast_ofNat] at hLower
  have hUpper := Real.log_le_log ha hHi
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP
  apply abs_le.mpr
  constructor
  · exact hLower
  · linarith only [hUpper,hLog]

theorem dyson_radial_core_endpoint_log_budget_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P) :
    let r := dysonResidueRadialCutoff x u v P
    160000*(|Real.log (2*r)|+1+Real.log 4+|Real.log (4*r)|+|Real.log v|+Real.log 3+Real.pi) ≤
      4000000*Real.log P := by
  intro r
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hLog := dyson_log_two_le_log_count (show 2 ≤ P by linarith only [hP])
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hκ : ‖dysonSaddleHessian x u v‖ ≤ 2*P :=
    (norm_dysonSaddleHessian_le x ht hv hMass).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ)≤2))
  have hLoR := inverse_square_le_morse_phase_radius hP1 hr.le hκ hScale
  have hHPos := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hSmall := (phase_radius_budget_of_conditioning hP hHPos hv hr.le hScale
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
      (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2)))).1
  have hHeight := dysonSaddle_height_sq_le_count_mul_time x ht hv hMass
  have hN' : ((m+1:ℕ):ℝ) ≤ P := by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN
  have hProduct := mul_le_mul hN' hT ht.le hP0.le
  have hVHi : v ≤ P := by nlinarith only [hHeight,hProduct,hv,hP0]
  have hRHi : r ≤ P := (show r ≤ v by linarith only [hSmall,hv]).trans hVHi
  have hVLo : (P^2)⁻¹ ≤ v := hLoR.trans (by linarith only [hSmall,hv])
  have hLogR := abs_log_le_two_log_of_common_scale hP1 hr hLoR hRHi
  have hLogV := abs_log_le_two_log_of_common_scale hP1 hv hVLo hVHi
  have hLog2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hLog3 : Real.log (3:ℝ) ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith only [hP])
  have hLog4 : Real.log (4:ℝ) ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith only [hP])
  have hLog2Hi : Real.log (2:ℝ) ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith only [hP])
  have hAbs2 : |Real.log (2*r)| ≤ 3*Real.log P := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne']
    have hTri := abs_add_le (Real.log (2:ℝ)) (Real.log r)
    rw [abs_of_nonneg hLog2] at hTri
    linarith only [hTri,hLog2Hi,hLogR]
  have hAbs4 : |Real.log (4*r)| ≤ 3*Real.log P := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hr.ne']
    have hTri := abs_add_le (Real.log (4:ℝ)) (Real.log r)
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤4))] at hTri
    linarith only [hTri,hLog4,hLogR]
  linarith only [hAbs2,hAbs4,hLogV,hLog3,hLog4,hLog,Real.pi_lt_four]

theorem DysonDescentGraphPhaseData.radial_core_count_endpoint_log_mass_le_commonCap
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    (hc : u+4*dysonResidueRadialCutoff x u v P<c)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P) :
    let r := dysonResidueRadialCutoff x u v P
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    let B := 4000000*Real.log P
    ∀ left e f : Bool,
      let p₀ := if left then -r else r
      let J := fun p => dysonConjugateIf e (deriv S p)*Q (dysonConjugateIf e (S p))*
        Complex.log (dysonConjugateIf e (S p)-dysonConjugateIf f (S p₀))
      IntervalIntegrable J volume (-r) r ∧ (∫ p in (-r)..r,‖J p‖) ≤ B ∧
        ‖∫ p in (-r)..r,J p‖ ≤ B := by
  intro r Q B left e f p₀ J
  have hRaw := D.radial_core_count_endpoint_log_mass_bound k hBand hP S hDiff hDeriv hZero hUpper hPhase hOwnCut hc left e f
  have hBudget := dyson_radial_core_endpoint_log_budget_le_commonCap x ht hv hMass k hBand hP hN hT hInv
  exact ⟨hRaw.1,hRaw.2.1.trans hBudget,hRaw.2.2.trans hBudget⟩

end
end AggarwalHuang
