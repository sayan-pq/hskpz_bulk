import AggarwalHuang.DysonMixedSteepSourceRadius
import AggarwalHuang.GaussianObservationShiftRatio
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A source-controlled exponential envelope for a tiny observation change -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1600000

theorem observation_shift_norm_small {t P a b : ℝ} (ht : 0 < t) (hP : 1 ≤ P)
    (hInv : t⁻¹ ≤ P) (hShift : |a-b| ≤ (10000*P^10)⁻¹) :
    |(a-b)/t| ≤ (10000*P^9)⁻¹ ∧
      |(a-b)/t| ≤ 1/2 ∧ |(a-b)/t| *(260*P^3) ≤ 1 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hBase : |(a-b)/t| ≤ (10000*P^10)⁻¹*P := by
    rw [abs_div,abs_of_pos ht,div_eq_mul_inv]
    exact mul_le_mul hShift hInv (inv_nonneg.mpr ht.le) (by positivity)
  have hNine : |(a-b)/t| ≤ (10000*P^9)⁻¹ := hBase.trans_eq (by field_simp)
  have hPow : 1 ≤ P^6 := one_le_pow₀ hP
  have hPow9 : 1 ≤ P^9 := one_le_pow₀ hP
  have hHalf : (10000*P^9)⁻¹ ≤ 1/2 := by
    apply (inv_le_comm₀ (by positivity : 0 < 10000*P^9) (by norm_num : (0:ℝ)<1/2)).mpr
    norm_num
    nlinarith only [hPow9]
  have hLarge : (10000*P^9)⁻¹*(260*P^3) ≤ 1 := by
    have hRewrite : (10000*P^9)⁻¹*(260*P^3)=(13/500:ℝ)*(P^6)⁻¹ := by field_simp;ring
    rw [hRewrite]
    have hInvPow : (P^6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPow
    nlinarith only [hInvPow]
  exact ⟨hNine,hNine.trans hHalf,(mul_le_mul_of_nonneg_right hNine (by positivity)).trans hLarge⟩

theorem exp_observation_shift_norm_le_halfGaussian_envelope {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P a q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹)
    {w z : ℂ} (hq : 0 ≤ q) (hz : ‖z‖ ≤ 4*P)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ)) :
    Real.exp (|((a-dysonGraphEdge t x u v)/t)| *‖w-z‖) ≤ 3*Real.exp (q/2) := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hPhaseCap := norm_dysonSaddlePhase_le_commonCap x ht hv hMass hP hN hT hInv hA hAP hX hE
  have hRadius := dysonPhasePairRadiusBase_le_commonCap_cube (n:=m+1) hP
    (by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN) hT hA hAP hE hPhaseCap
  have hW := norm_steep_point_le_source_radius x ht hA hX hq (by norm_num : |(-1:ℝ)|=1)
    (by simpa only [neg_mul,one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hPhase)
  have hP3 : P ≤ P^3 := by
    have hPow : 1 ≤ P^2 := one_le_pow₀ hP
    nlinarith only [mul_le_mul_of_nonneg_left hPow hP0]
  have hDist : ‖w-z‖ ≤ 260*P^3+q :=
    (norm_sub_le w z).trans (by linarith only [hW,hRadius,hz,hP3])
  have hSmall := observation_shift_norm_small ht hP hInv hShift
  have hExpArg : |((a-dysonGraphEdge t x u v)/t)| *‖w-z‖ ≤ 1+q/2 := by
    have h := mul_le_mul_of_nonneg_left hDist (abs_nonneg ((a-dysonGraphEdge t x u v)/t))
    have hqSmall := mul_le_mul_of_nonneg_right hSmall.2.1 hq
    nlinarith only [h,hqSmall,hSmall.2.2]
  calc
    _ ≤ Real.exp (1+q/2) := Real.exp_le_exp.mpr hExpArg
    _ = Real.exp 1*Real.exp (q/2) := Real.exp_add _ _
    _ ≤ 3*Real.exp (q/2) := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) (Real.exp_nonneg _)

end
end AggarwalHuang
