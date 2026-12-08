import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonSaddlePhaseCap
import AggarwalHuang.DysonPhaseHighRealLimit
import AggarwalHuang.DysonMassSupportBound
import AggarwalHuang.DysonNearbySaddlePolynomial
import AggarwalHuang.DysonBandSaddleSensitivity

/-! # A source-uniform real-coordinate cap for both actual descent sheets -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonDescentGraphPhaseData.sheet_real_source_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v A P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u v| ≤ P) (l : Bool) (q : Ioi (0:ℝ)) :
    |(D.sheet l q).re| ≤ 200*P^5 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP3 : P ≤ P^3 := by
    have h := one_le_pow₀ hP (n := 2)
    nlinarith only [mul_le_mul_of_nonneg_left h hP0.le]
  have hP5 : P ≤ P^5 := by
    have h := one_le_pow₀ hP (n := 4)
    nlinarith only [mul_le_mul_of_nonneg_left h hP0.le]
  cases l
  · change |(D.high q).re| ≤ 200*P^5
    let a := dysonGraphEdge t x u v
    let θ := (finiteDysonPhase t a x (stieltjesSpectralPoint u v)).im
    have hθ : |θ| ≤ 32*P^3 := (Complex.abs_im_le_norm _).trans
      (norm_dysonSaddlePhase_le_commonCap x ht hv hMass hP hN hT hInv hA hAP hX ha)
    have hD := dyson_high_descent_height_data x ht hv hMass D.high D.high_upper D.high_phase
      D.high_endpoint D.high_height
    have hHeight : v < (D.high q).im := endpointHeight_lt_of_strictMono D.high hD.1 hD.2.1 q
    have hV : Real.sqrt t/4 ≤ v :=
      (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv hMass k
        (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))).le
    have hRoot : P⁻¹ ≤ Real.sqrt t := inv_commonCap_le_sqrt_time ht hP hInv
    have hLower : (4*P)⁻¹ ≤ (D.high q).im := by
      rw [show (4 * P)⁻¹ = P⁻¹ / 4 by rw [mul_inv]; ring]
      linarith only [hHeight,hV,hRoot]
    have hPhase : (finiteDysonPhase t a x (D.high q)).im=θ := by
      rw [D.high_phase]
      simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
      rfl
    have hRe := abs_re_sub_observation_le_phase_budget_div_height x ht a θ (D.high_upper q) hPhase
    have hPi : ((m+1:ℕ):ℝ)*Real.pi ≤ 4*P := by
      have hN' : ((m+1:ℕ):ℝ) ≤ P := by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN
      exact (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (Nat.cast_nonneg (m+1))).trans
        (by linarith only [hN'])
    have hSum : |θ|+((m+1:ℕ):ℝ)*Real.pi ≤ 36*P^3 := by linarith only [hθ,hPi,hP3]
    have hNum : t*(|θ|+((m+1:ℕ):ℝ)*Real.pi) ≤ 36*P^4 := by
      have h := mul_le_mul hT hSum (by positivity) hP0.le
      nlinarith only [h]
    have hNorm : |(D.high q).re-a| ≤ 144*P^5 := by
      calc
        _ ≤ t*(|θ|+((m+1:ℕ):ℝ)*Real.pi)/(D.high q).im := hRe
        _ ≤ (36*P^4)/(D.high q).im := div_le_div_of_nonneg_right hNum (D.high_upper q).le
        _ ≤ (36*P^4)/((4*P)⁻¹) := div_le_div_of_nonneg_left (by positivity) (by positivity) hLower
        _ = _ := by field_simp;ring
    have hTri := abs_add_le ((D.high q).re-a) a
    rw [sub_add_cancel] at hTri
    linarith only [hTri,hNorm,ha,hP5,hP0]
  · change |(D.low q).re| ≤ 200*P^5
    have hNorm := norm_le_source_add_sqrt_count_time_of_mass_ge x ht (D.low_upper q)
      (D.low_mass q).le hX
    have hRoot : Real.sqrt (criticalCount m*t) ≤ P := Real.sqrt_le_iff.mpr
      ⟨hP0.le,(mul_le_mul hN hT ht.le hP0.le).trans_eq (by ring)⟩
    have hRe := (Complex.abs_re_le_norm (D.low q)).trans hNorm
    linarith only [hRe,hRoot,hAP,hP5,hP0]

end
end AggarwalHuang
