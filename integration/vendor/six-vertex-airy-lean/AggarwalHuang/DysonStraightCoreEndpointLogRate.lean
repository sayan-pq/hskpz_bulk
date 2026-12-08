import AggarwalHuang.StraightCoreEndpointLogMass
import AggarwalHuang.DysonNearbyCoreArcCountMass
import AggarwalHuang.DysonRadialCoreEndpointLogRate

/-! # True count-weighted logarithms at both straight cross-core endpoints have a source logarithmic budget -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

private theorem straight_endpoint_prefactor_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P) :
    let r := dysonResidueRadialCutoff x u v P
    200000*(1+|Real.log r|+Real.log 5+|Real.log v|+Real.log 3+Real.pi) ≤ 10000000*Real.log P := by
  intro r
  have hBase := dyson_radial_core_endpoint_log_budget_le_commonCap x ht hv hMass k hBand hP hN hT hInv
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv (by linarith only [hP] : 0 < P)).1
  have hTwo : Real.log (2:ℝ) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hLogR : |Real.log r| ≤ |Real.log (2*r)|+Real.log 4 := by
    have he : Real.log r=Real.log (2*r)-Real.log 2 := by rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hr.ne'];ring
    rw [he]
    have h := abs_sub (Real.log (2*r)) (Real.log (2:ℝ))
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2))] at h
    linarith only [h,hTwo]
  have hFive : Real.log (5:ℝ) ≤ 1+Real.log 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)
    rw [Real.log_div (by norm_num : (5:ℝ)≠0) (by norm_num : (4:ℝ)≠0)] at h
    linarith only [h]
  change 160000*(|Real.log (2*r)|+1+Real.log 4+|Real.log (4*r)|+|Real.log v|+Real.log 3+Real.pi) ≤ 4000000*Real.log P at hBase
  have hLog3 : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hLog4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  linarith only [hBase,hLogR,hFive,hLog3,hLog4,abs_nonneg (Real.log (2*r)),
    abs_nonneg (Real.log (4*r)),abs_nonneg (Real.log v),Real.pi_pos]

theorem DysonDescentGraphPhaseData.straight_core_count_endpoint_log_mass_le_commonCap
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hc : u+4*dysonResidueRadialCutoff x u v P<c)
    (z₀ z₁ : ℂ)
    (hPath : ∀ q ∈ Icc (0:ℝ) 1,‖(straightDysonContourArc z₀ z₁).path q-stieltjesSpectralPoint u v‖ ≤
      3*dysonResidueRadialCutoff x u v P)
    (hLo : dysonResidueRadialCutoff x u v P/5 ≤ ‖z₁-z₀‖)
    (hHi : ‖z₁-z₀‖ ≤ 5*dysonResidueRadialCutoff x u v P)
    (left e f : Bool) :
    let K := straightDysonContourArc z₀ z₁
    let zEnd := if left then z₀ else z₁
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    let J := fun q => dysonConjugateIf e (K.velocity q)*Q (dysonConjugateIf e (K.path q))*
      Complex.log (dysonConjugateIf e (K.path q)-dysonConjugateIf f zEnd)
    IntervalIntegrable J volume 0 1 ∧ (∫ q in (0:ℝ)..1,‖J q‖) ≤ 10000000*Real.log P ∧
      ‖∫ q in (0:ℝ)..1,J q‖ ≤ 10000000*Real.log P := by
  intro K zEnd Q J
  let r := dysonResidueRadialCutoff x u v P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hSmall := (phase_radius_budget_of_conditioning hP hH hv hr.le hScale
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
      (hBand.trans (by norm_num : (1/4:ℝ)≤1/2)))).1
  have hQM : Measurable Q := measurable_const.mul (measurable_dysonVerticalCountKernel x t _ c)
  have hQConj (z : ℂ) : ‖Q (conj z)‖=‖Q z‖ := by
    dsimp only [Q]
    rw [dysonVerticalCountKernel_conj]
    simp only [norm_mul,norm_I,one_mul,Complex.norm_conj]
  have hBound (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (j : Bool) :
      ‖Q (dysonConjugateIf j (K.path q))‖ ≤ 40000/r := by
    have h := D.norm_exterior_count_on_triple_core_ball_le k hBand hP hc (hPath q hq)
    cases j
    · exact h
    · change ‖Q (conj (K.path q))‖ ≤ _
      rw [hQConj]
      exact h
  obtain ⟨hI,hLocalMass⟩ := straight_core_endpoint_log_kernel_integrable_norm_le hr hv (stieltjesSpectralPoint_im u v)
    (by linarith only [hSmall,hv]) hPath hLo hHi Q hQM (by positivity : 0 ≤ 40000/r) hBound left e f
  change IntervalIntegrable J volume 0 1 at hI
  change (∫ q in (0:ℝ)..1,‖J q‖) ≤ (40000/r)*‖z₁-z₀‖*
    (1+|Real.log r|+Real.log 5+|Real.log v|+Real.log 3+Real.pi) at hLocalMass
  have hBR : 0 ≤ 1+|Real.log r|+Real.log 5+|Real.log v|+Real.log 3+Real.pi := by
    positivity
  have hFinal : (∫ q in (0:ℝ)..1,‖J q‖) ≤ 10000000*Real.log P := by
    calc
      _ ≤ 200000*(1+|Real.log r|+Real.log 5+|Real.log v|+Real.log 3+Real.pi) := hLocalMass.trans
        (mul_le_mul_of_nonneg_right (by
          calc
            (40000/r)*‖z₁-z₀‖ ≤ (40000/r)*(5*r) := mul_le_mul_of_nonneg_left hHi (by positivity)
            _ = 200000 := by field_simp [hr.ne'];norm_num) hBR)
      _ ≤ _ := straight_endpoint_prefactor_le_commonCap x ht hv hMass k hBand hP hN hT hInv
  exact ⟨hI,hFinal,(intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans hFinal⟩

end
end AggarwalHuang
