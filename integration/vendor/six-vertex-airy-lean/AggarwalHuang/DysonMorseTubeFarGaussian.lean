import AggarwalHuang.DysonMorseTubeFarLogBound
import AggarwalHuang.DysonResidueCutoffBudgets
import AggarwalHuang.ExponentialTubeFarMajorant
import AggarwalHuang.DysonSeparatedKernelIntegrability
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The actual far descent double pole has an exponential, polylogarithmic envelope -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_dysonMorse_tube_descent_gaussian_ratio_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v P r q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1000000 ≤ P) (_hr : 0 < r)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    {z w : ℂ} (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r) (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ)) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) w/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z‖ ≤
      3*Real.exp (-q) := by
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  have hP0 : 0 < P := by linarith only [hP]
  have hε : (P^2)⁻¹ ≤ 1/4 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
    nlinarith only [hP,sq_nonneg (P-1000000)]
  have hzUpper : 0 < z.im := by
    have h := (Complex.abs_im_le_norm (z-s)).trans_lt (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz)
    dsimp only [s] at h
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_lt.mp h).1,hv]
  have hLarge : z ∈ Metric.ball s (v/100) := by
    have h := Metric.mem_ball.mp hz
    apply Metric.mem_ball.mpr
    linarith only [h,hv]
  have hNF := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 z hLarge
  change Φ z-Φ s=dysonSaddleHessian x u v*(dysonSaddleMorseCoordinate x t u v z)^2/2 at hNF
  have hLocal : ‖Φ z-Φ s‖ ≤ 4*(P^2)⁻¹ := by
    rw [hNF,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hCoord 2
    have hMul := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u v))
    nlinarith only [hMul,hScale]
  have hRe : (Φ w-Φ z).re ≤ 1-q := by
    have hId : Φ w-Φ z= -(q:ℂ)-(Φ z-Φ s) := by dsimp only [Φ,s];rw [hPhase];ring
    rw [hId,Complex.sub_re,Complex.neg_re,Complex.ofReal_re]
    have h := (Complex.abs_re_le_norm (Φ z-Φ s)).trans hLocal
    linarith only [(abs_le.mp h).1,hε]
  have hAvoid (a : ℂ) (ha : 0 < a.im) (i : Fin n) : a ≠ (x i:ℂ) := by
    intro h
    have hIm := congrArg Complex.im h
    simp only [Complex.ofReal_im] at hIm
    linarith only [ha,hIm]
  have hEq := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t
    (dysonGraphEdge t x u v) (dysonGraphEdge t x u v) (hAvoid w hw) (hAvoid z hzUpper)
  rw [div_eq_mul_inv,←hEq,Complex.norm_exp]
  have hExp : Real.exp 1 ≤ 3 := by have h := Real.exp_one_lt_d9;linarith only [h]
  calc
    _ ≤ Real.exp (1-q) := Real.exp_le_exp.mpr hRe
    _ = Real.exp 1*Real.exp (-q) := by rw [sub_eq_add_neg,Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le

theorem dysonMorse_tube_far_doublePole_envelope {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P r q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hX : ∀ i,|x i| ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    {z w : ℂ} (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (hq : 100*(P^2)⁻¹ ≤ q)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ))
    (hwHeight : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im) :
    r*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) w/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z)/
        (w-z)^2‖ ≤ 1000000000000*(Real.log P)^2*Real.exp (-q)*(1+q⁻¹)*(1+q)^2 := by
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let L := Real.log (‖z-star w‖/‖z-w‖)
  have hε : 0 < (P^2)⁻¹ := by
    have hP0 : 0 < P := by linarith only [hP]
    positivity
  have hq0 : 0 < q := by linarith only [hq,hε]
  have hw : 0 < w.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*q)).trans_le hwHeight
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  have hzG : z ∈ G.source := by rwa [hSrc]
  have hCoordG : ‖G z‖ ≤ 2*r := by rw [hG];exact hCoord
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hCond := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hRadius := (phase_radius_budget_of_conditioning hP hH hv hr.le hScale hCond).1
  have hSmall : 9*r/4 ≤ v/1600 := by linarith only [hRadius,hv]
  have hPair := dysonMorse_tube_far_descent_inverse_gradient_bound x ht hv hMass hr hε hScale hSmall
    G hG hSrc hTarget (c:=1) (by norm_num) hzG hCoordG hw k hBand hq hPhase
  have hLog := dysonMorse_tube_far_descent_log_geometry x ht hv hMass k hBand hP hN hT hInv hX hE
    hr hScale hz hCoord hq hPhase hwHeight
  have hSquare := tube_far_log_square_bound hP hq0.le hLog.2.2
  have hGauge := norm_dysonMorse_tube_descent_gaussian_ratio_le x ht hv hMass hP hr hScale hz hCoord hw hPhase
  have hPositive : 0 ≤ Real.exp (-q)*(1+q⁻¹) := by positivity
  change r*‖(deriv Φ w)⁻¹*(F w/F z)/(w-z)^2‖ ≤ _
  rw [norm_div,norm_mul,norm_pow,norm_sub_rev w z]
  calc
    _ = (r*‖(deriv Φ w)⁻¹‖/‖z-w‖^2)*‖F w/F z‖ := by ring
    _ ≤ (128*(1+q⁻¹)*(1+L^2))*(3*Real.exp (-q)) :=
      mul_le_mul hPair hGauge (norm_nonneg _) (by dsimp only [L];positivity)
    _ = (384*(1+L^2))*(Real.exp (-q)*(1+q⁻¹)) := by ring
    _ ≤ (1000000000000*(Real.log P)^2*(1+q)^2)*(Real.exp (-q)*(1+q⁻¹)) :=
      mul_le_mul_of_nonneg_right hSquare hPositive
    _ = _ := by ring

end
end AggarwalHuang
