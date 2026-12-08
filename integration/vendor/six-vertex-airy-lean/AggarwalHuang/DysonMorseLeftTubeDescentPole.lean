import AggarwalHuang.DysonMorseGraphCutOrientation
import AggarwalHuang.ConjugatedFourPoleDomination

/-! # A left Morse tube stays uniformly away from the entire true descent level -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

theorem dysonMorse_left_tube_global_descent_pole_lower_bound {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (hSmall : 8*r ≤ v/400)
    {c z w : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (hIm : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hRe : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) :
    r/16 ≤ ‖w-z‖ ∧ 0 < ‖w-z‖ ∧ r/‖w-z‖ ≤ 16 := by
  let C := dysonSaddleMorseCoordinate x t u v
  let s := stieltjesSpectralPoint u v
  have hDistance : r/16 ≤ ‖w-z‖ := by
    by_cases hw : w ∈ Metric.ball s (v/400)
    · have hZero := dysonMorseCoordinate_descent_real_projection_eq_zero x ht hv hMass hc hDirection hw hIm hRe
      change (C w/c).re=0 at hZero
      have hLip := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hw hz).1
      change ‖C z-C w‖ ≤ (9/8:ℝ)*‖z-w‖ at hLip
      have hReal := (Complex.abs_re_le_norm ((C z-C w)/c)).trans (by
        simpa only [norm_div,hc,div_one] using hLip)
      simp only [sub_div,Complex.sub_re,hZero,sub_zero] at hReal
      rw [norm_sub_rev z w] at hReal
      nlinarith only [(abs_le.mp hReal).1,hLeft,norm_nonneg (w-z),hr]
    · have hs : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
      have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
      have hZDistance := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hz).2
      change ‖z-s‖ ≤ 2*‖C z-C s‖ at hZDistance
      rw [hZero,sub_zero] at hZDistance
      have hFar : v/400 ≤ ‖w-s‖ := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hw
      have hTri := norm_sub_le_norm_sub_add_norm_sub w z s
      nlinarith only [hFar,hZDistance,hNorm,hSmall,hTri,hr]
  have hPositive : 0 < ‖w-z‖ := (div_pos hr (by norm_num)).trans_le hDistance
  exact ⟨hDistance,hPositive,(div_le_iff₀ hPositive).mpr (by linarith only [hDistance])⟩

theorem dysonMorse_left_tube_reflected_descent_pole_lower_bound {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (hSmall : 8*r ≤ v/400)
    {c z w : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (hw : 0 ≤ w.im)
    (hIm : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hRe : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) :
    r/16 ≤ ‖star w-z‖ ∧ 0 < ‖star w-z‖ ∧ r/‖star w-z‖ ≤ 16 := by
  have hBase := dysonMorse_left_tube_global_descent_pole_lower_bound x ht hv hMass hr hSmall hc hDirection hz hLeft hNorm hIm hRe
  have hzIm : 0 ≤ z.im := by
    have hDist := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at hDist
    have h := (Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)).trans_lt hDist
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_lt.mp h).1,hv]
  have hSquare : ‖w-z‖^2 ≤ ‖star w-z‖^2 := by
    change ‖w-z‖^2 ≤ ‖conj w-z‖^2
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im]
    nlinarith only [mul_nonneg hw hzIm]
  have hDom : ‖w-z‖ ≤ ‖star w-z‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSquare
  have hLower := hBase.1.trans hDom
  have hPos := hBase.2.1.trans_le hDom
  exact ⟨hLower,hPos,(div_le_iff₀ hPos).mpr (by linarith only [hLower])⟩

end
end AggarwalHuang
