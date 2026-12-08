import AggarwalHuang.ComplexRightVelocityCone
import AggarwalHuang.DysonVerticalCapMass
import AggarwalHuang.DysonPhaseFarInjectivity
import AggarwalHuang.DysonPhaseAscentHeight
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Actual far-right ascent velocities decrease height and have controlled arclength -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_far_right_ascent_velocity_cone {n : ℕ} (x : Fin n → ℝ)
    {t E P θ : ℝ} (ht : 0 < t) (hP : 0 < P) (hN : (n:ℝ) ≤ P) (hT : t ≤ P)
    (hSource : ∀ i,|x i| ≤ P) (hE : |E| ≤ P) (hθ : θ ≤ (n:ℝ)*Real.pi)
    {z : ℂ} (hUpper : 0 < z.im) (hFar : 3*P ≤ z.re)
    (hPhase : (finiteDysonPhase t E x z).im=θ) :
    let V := (deriv (finiteDysonPhase t E x) z)⁻¹
    0 < V.re ∧ V.im ≤ 0 ∧ ‖V‖ ≤ 2*V.re ∧ z.im ≤ t*(n:ℝ)*Real.pi/(z.re-E) := by
  intro V
  let A := deriv (finiteDysonPhase t E x) z
  have hGap : 2*P ≤ z.re-E := by linarith only [hFar,(abs_le.mp hE).2]
  have hD : 0 < z.re-E := (by positivity : (0:ℝ) < 2*P).trans_le hGap
  have hNt : (n:ℝ)*t ≤ P^2 := by
    have h := mul_le_mul hN hT ht.le hP.le
    simpa only [pow_two] using h
  have hHorizontal (i : Fin n) : 2*P ≤ |z.re-x i| := by
    have h := le_abs_self (z.re-x i)
    linarith only [hFar,(abs_le.mp (hSource i)).2,h]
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
  have hSum : 0 ≤ (∑ i : Fin n,(z-(x i:ℂ))⁻¹).re := by
    rw [←Complex.reCLM_apply,map_sum]
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ ((z-(x i:ℂ))⁻¹).re
    rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
    exact div_nonneg
      (by linarith only [hFar,(abs_le.mp (hSource i)).2,hP]) (Complex.normSq_nonneg _)
  have hReal : (z.re-E)/t ≤ A.re := by
    rw [hDer,Complex.add_re,Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re]
    exact le_add_of_nonneg_right hSum
  have hRealPos : 0 < A.re := (div_pos hD ht).trans_le hReal
  have hImag : A.im=z.im*(t⁻¹-dysonHeightMass x z.re z.im) := by
    rw [hDer,im_finiteDysonPhase_gradient_eq_mass_defect]
  have hImag0 : 0 ≤ A.im := by rw [hImag];exact mul_nonneg hUpper.le (sub_nonneg.mpr hMass)
  have hImagBound : A.im ≤ z.im/t := by
    rw [hImag,div_eq_mul_inv]
    nlinarith only [mul_nonneg hUpper.le hMass0]
  have hHeight : z.im ≤ t*(n:ℝ)*Real.pi/(z.re-E) := by
    have h := im_le_time_mul_phase_im_div_re_sub_right x ht hUpper.le
      (show E < z.re by linarith only [hD]) hPhase
    apply h.trans
    apply div_le_div_of_nonneg_right ?_ hD.le
    nlinarith only [mul_le_mul_of_nonneg_left hθ ht.le]
  have hPiBudget : (n:ℝ)*t*Real.pi ≤ P^2*4 :=
    mul_le_mul hNt Real.pi_lt_four.le Real.pi_pos.le (sq_nonneg P)
  have hHeightGap : z.im ≤ z.re-E := hHeight.trans ((div_le_iff₀ hD).mpr (by
    have hGapSq : 4*P^2 ≤ (z.re-E)^2 := by nlinarith only [hGap,hD,hP]
    nlinarith only [hPiBudget,hGapSq]))
  have hCone : A.im ≤ A.re := by
    have h := div_le_div_of_nonneg_right hHeightGap ht.le
    linarith only [hImagBound,h,hReal]
  have hV := complex_inv_right_velocity_cone hRealPos hImag0 hCone
  exact ⟨hV.1,hV.2.1,hV.2.2,hHeight⟩

end
end AggarwalHuang
