import AggarwalHuang.ComplexLeftVelocityCone
import AggarwalHuang.DysonVerticalCapMass
import AggarwalHuang.DysonPhaseFarInjectivity
import AggarwalHuang.DysonPhaseAscentHeight
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Actual far-left ascent velocities decrease height and have controlled arclength -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1500000

theorem phase_quarter_band_nonnegative {θ : ℝ} (k : ℕ)
    (hBand : |θ-Real.pi*((k:ℝ)+1/2)| ≤ 1/4) : 0 ≤ θ := by
  have hK : 0 ≤ Real.pi*(k:ℝ) := mul_nonneg Real.pi_pos.le (Nat.cast_nonneg k)
  have hLower := (abs_le.mp hBand).1
  nlinarith only [hK,hLower,Real.pi_gt_three]

theorem dyson_far_left_ascent_velocity_cone {n : ℕ} (x : Fin n → ℝ)
    {t E P θ : ℝ} (ht : 0 < t) (hP : 0 < P) (hN : (n:ℝ) ≤ P) (hT : t ≤ P)
    (hSource : ∀ i,|x i| ≤ P) (hE : |E| ≤ P) (hθ : 0 ≤ θ)
    {z : ℂ} (hUpper : 0 < z.im) (hFar : z.re ≤ -3*P)
    (hPhase : (finiteDysonPhase t E x z).im=θ) :
    let V := (deriv (finiteDysonPhase t E x) z)⁻¹
    V.re < 0 ∧ V.im ≤ 0 ∧ ‖V‖ ≤ 2*(-V.re) ∧ z.im ≤ t*(n:ℝ)*Real.pi/(E-z.re) := by
  intro V
  let A := deriv (finiteDysonPhase t E x) z
  have hGap : 2*P ≤ E-z.re := by linarith only [hFar,(abs_le.mp hE).1]
  have hD : 0 < E-z.re := (by positivity : (0:ℝ) < 2*P).trans_le hGap
  have hNt : (n:ℝ)*t ≤ P^2 := by
    have h := mul_le_mul hN hT ht.le hP.le
    simpa only [pow_two] using h
  have hHorizontal (i : Fin n) : 2*P ≤ |z.re-x i| := by
    have h := neg_le_abs (z.re-x i)
    linarith only [hFar,(abs_le.mp (hSource i)).1,h]
  have hMass := dysonHeightMass_le_inv_time_of_horizontal_gap x ht
    (show 0 < 2*P by positivity) hHorizontal (by nlinarith only [hNt,sq_nonneg P]) z.im
  have hMass0 : 0 ≤ dysonHeightMass x z.re z.im := by
    unfold dysonHeightMass
    apply Finset.sum_nonneg
    intro i _
    apply inv_nonneg.mpr
    dsimp only [dysonDistanceSq]
    positivity
  have hSlit (i : Fin n) : z-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hUpper.ne'))
  have hDer : A=(z-(E:ℂ))/(t:ℂ)+∑ i,(z-(x i:ℂ))⁻¹ :=
    (hasDerivAt_finiteDysonPhase x ht E z hSlit).deriv
  have hSum : (∑ i : Fin n,(z-(x i:ℂ))⁻¹).re ≤ 0 := by
    rw [←Complex.reCLM_apply,map_sum]
    apply Finset.sum_nonpos
    intro i _
    change ((z-(x i:ℂ))⁻¹).re ≤ 0
    rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith only [hFar,(abs_le.mp (hSource i)).1,hP]) (Complex.normSq_nonneg _)
  have hReal : A.re ≤ -(E-z.re)/t := by
    rw [hDer,Complex.add_re,Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re]
    rw [show (z.re-E)/t= -(E-z.re)/t by ring]
    exact add_le_of_nonpos_right hSum
  have hRealNeg : A.re < 0 := hReal.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hD) ht)
  have hImag : A.im=z.im*(t⁻¹-dysonHeightMass x z.re z.im) := by
    rw [hDer,im_finiteDysonPhase_gradient_eq_mass_defect]
  have hImag0 : 0 ≤ A.im := by rw [hImag];exact mul_nonneg hUpper.le (sub_nonneg.mpr hMass)
  have hImagBound : A.im ≤ z.im/t := by
    rw [hImag,div_eq_mul_inv]
    nlinarith only [mul_nonneg hUpper.le hMass0]
  have hHeight : z.im ≤ t*(n:ℝ)*Real.pi/(E-z.re) := by
    have h := im_le_time_mul_count_pi_sub_phase_im_div_sub_re_left x ht
      (show z.re < E by linarith only [hD]) hPhase
    apply h.trans
    apply div_le_div_of_nonneg_right ?_ hD.le
    nlinarith only [mul_nonneg ht.le hθ]
  have hPiBudget : (n:ℝ)*t*Real.pi ≤ P^2*4 :=
    mul_le_mul hNt Real.pi_lt_four.le Real.pi_pos.le (sq_nonneg P)
  have hHeightGap : z.im ≤ E-z.re := hHeight.trans ((div_le_iff₀ hD).mpr (by
    have hGapSq : 4*P^2 ≤ (E-z.re)^2 := by nlinarith only [hGap,hD,hP]
    nlinarith only [hPiBudget,hGapSq]))
  have hCone : A.im ≤ -A.re := by
    have h := div_le_div_of_nonneg_right hHeightGap ht.le
    rw [neg_div] at hReal
    linarith only [hImagBound,h,hReal]
  have hV := complex_inv_left_velocity_cone hRealNeg hImag0 hCone
  exact ⟨hV.1,hV.2.1,hV.2.2,hHeight⟩

end
end AggarwalHuang
