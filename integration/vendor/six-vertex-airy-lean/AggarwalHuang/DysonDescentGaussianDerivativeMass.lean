import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonDescentDerivativeSinglePolePhaseTransfer
import AggarwalHuang.HeightCurveGlobalNormIntegral
import AggarwalHuang.VerticalGraphCompactArcFubini
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact absolute Gaussian derivative mass on the constructed descent graph -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonDescentGraphPhaseData.integrable_and_integral_norm_gaussian_deriv
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    Integrable (fun y => D.graph.velocity y*deriv F (D.graph.path y)) ∧
      (∫ y,‖D.graph.velocity y*deriv F (D.graph.path y)‖)=4*‖F (stieltjesSpectralPoint u v)‖ := by
  intro F
  let E := dysonGraphEdge t x u v
  let s := stieltjesSpectralPoint u v
  let N (y : ℝ) := D.graph.velocity y*deriv F (D.graph.path y)
  have hI : Integrable N := D.graph.integrable_gaussian_deriv D.bounded_re D.velocity_measurable
    D.velocity_bound (dysonStartingPolynomial x) ht E
  let V (W : C(Ioi (0:ℝ),ℂ)) (q : ℝ) :=
    -(deriv (finiteDysonPhase t E x) (positiveCurveExtension W s q))⁻¹
  have hPoint (W : C(Ioi (0:ℝ),ℂ)) (hU : ∀ q,0 < (W q).im)
      (hP : ∀ q,finiteDysonPhase t E x (W q)=finiteDysonPhase t E x s-(q.val:ℂ))
      (q : ℝ) (hq : 0 < q) :
      ‖V W q*deriv F (positiveCurveExtension W s q)‖=‖F s‖*Real.exp (-q) := by
    have hAt := positiveCurveExtension_of_pos W s hq
    have hCancel := dyson_phase_velocity_deriv_gaussian_count_cancellation x ht hv hMass
      (by norm_num : (-1:ℝ) ≠ 0) hq (hU ⟨q,hq⟩)
      (by simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hP ⟨q,hq⟩)
    have hNorm : ‖V W q*deriv F (positiveCurveExtension W s q)‖=‖F (W ⟨q,hq⟩)‖ := by
      dsimp only [V]
      rw [hAt]
      simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,norm_neg] using congrArg norm hCancel
    rw [hNorm,norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E (hU ⟨q,hq⟩),hP]
    rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E (by simpa only [s,stieltjesSpectralPoint_im] using hv)]
    simp only [Complex.sub_re,Complex.ofReal_re]
    rw [Real.exp_sub,Real.exp_neg,div_eq_mul_inv]
  have hMoment : (∫ q in Ioi (0:ℝ),‖F s‖*Real.exp (-q))=‖F s‖ := by
    rw [integral_const_mul,integral_exp_neg_Ioi]
    simp only [neg_zero,Real.exp_zero,mul_one]
  let DH := dyson_high_descent_height_data x ht hv hMass D.high D.high_upper D.high_phase D.high_endpoint D.high_height
  let DL := dyson_low_descent_height_data x ht hv hMass D.low D.low_upper D.low_phase D.low_endpoint D.low_mass
  have hHigh := D.graph.integrable_and_integral_norm_positiveHeight_phase D.high DH.1 DH.2.1 D.high_height s
    (V D.high) DH.2.2.2.1 DH.2.2.2.2 D.high_path (deriv F) hI.integrableOn
  have hLow := D.graph.integrable_and_integral_norm_lowerHeight_phase D.low DL.1 DL.2.1 D.low_height s
    (V D.low) DL.2.2.2.1 DL.2.2.2.2 D.low_path (deriv F) hI.integrableOn
  have hHighMass : (∫ y in Ioi v,‖N y‖)=‖F s‖ := hHigh.2.trans
    ((setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun q hq => hPoint D.high D.high_upper D.high_phase q hq)).trans hMoment)
  have hLowMass : (∫ y in Ioo 0 v,‖N y‖)=‖F s‖ := hLow.2.trans
    ((setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun q hq => hPoint D.low D.low_upper D.low_phase q hq)).trans hMoment)
  have hPositive : (∫ y in Ioi (0:ℝ),‖N y‖)=2*‖F s‖ := by
    rw [integral_Ioi_zero_eq_low_add_high hv hI.norm,hLowMass,hHighMass]
    ring
  have hNegative : (∫ y in Iic (0:ℝ),‖N y‖)=(∫ y in Ioi (0:ℝ),‖N y‖) := by
    calc
      _ = ∫ y in Ioi (0:ℝ),‖N (-y)‖ := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (fun y => ‖N y‖)).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only [N]
        rw [D.velocity_reflection y hy,D.reflection,
          show deriv F (conj (D.graph.path y))=conj (deriv F (D.graph.path y)) from
            deriv_gaussianInverseHeatIntegrand_dyson_conj_all x t E (D.graph.path y)]
        simp only [neg_mul,norm_neg,←map_mul,Complex.norm_conj]
  refine ⟨hI,?_⟩
  have hSplit := (integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hI.norm).symm
  rw [compl_Ioi,hNegative,hPositive] at hSplit
  exact hSplit.trans (by ring)

end
end AggarwalHuang
