import AggarwalHuang.DysonMorseRealAxisCoordinate
import AggarwalHuang.DysonMorseCycleBoxControl

/-! # A small ascent point stays transversely separated from the descent level -/

namespace AggarwalHuang
open Set Complex
noncomputable section

theorem exists_real_axis_coordinate_of_quadratic_phase
    {H U d : ℂ} {σ K q : ℝ} (hσ : σ ≠ 0) (hK : 0 < K) (hd : d ≠ 0)
    (hq : 0 ≤ q) (hDir : H*d^2=((σ*K:ℝ):ℂ))
    (hVal : H*U^2/2=((σ*q:ℝ):ℂ)) :
    ∃ p : ℝ, U=(p:ℂ)*d := by
  have hSq := complex_quadratic_axis_coordinate_sq hσ hK hd hDir hVal
  have hReal := im_eq_zero_of_complex_sq_eq_nonneg (div_nonneg (by positivity) hK.le) hSq
  refine ⟨(U/d).re, (div_eq_iff hd).mp ?_⟩
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using hReal

theorem dysonMorse_ascent_descent_distance_in_chart
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {z w : ℂ}
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hw : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hZI : (finiteDysonPhase t (dysonGraphEdge t x u v) x z).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hZR : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x z).re)
    (hWI : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hWR : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) :
    ‖z-stieltjesSpectralPoint u v‖ ≤ 3*‖z-w‖ ∧
      ‖w-stieltjesSpectralPoint u v‖ ≤ 3*‖z-w‖ := by
  let s := stieltjesSpectralPoint u v
  let F := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let H := dysonSaddleHessian x u v
  let C := dysonSaddleMorseCoordinate x t u v
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  obtain ⟨b,d,-,hd,-,hD,-⟩ := exists_unit_opposite_phase_directions H
  have hdNe : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
  have hIdNe : I*d ≠ 0 := mul_ne_zero I_ne_zero hdNe
  have hD' : H*(I*d)^2=((-1*‖H‖:ℝ):ℂ) := by
    calc
      _ = -(H*d^2) := by ring_nf; simp only [I_sq];ring
      _ = _ := by rw [hD];push_cast;ring
  have hSmall (a : ℂ) (ha : a ∈ Metric.ball s (v/400)) :
      a ∈ Metric.ball s (v/100) := by
    apply Metric.mem_ball.mpr
    have h := Metric.mem_ball.mp ha
    linarith only [h,hv]
  have hNFz := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 z (hSmall z hz)
  have hNFw := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 w (hSmall w hw)
  change F z-F s=H*(C z)^2/2 at hNFz
  change F w-F s=H*(C w)^2/2 at hNFw
  let qz := (F z).re-(F s).re
  let qw := (F s).re-(F w).re
  have hqz : 0 ≤ qz := sub_nonneg.mpr hZR
  have hqw : 0 ≤ qw := sub_nonneg.mpr hWR
  have hFz : F z-F s=(qz:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.sub_im,Complex.ofReal_im] using sub_eq_zero.mpr hZI
  have hFw : F w-F s=((-qw:ℝ):ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.ofReal_re,qw];ring
    · simpa only [Complex.sub_im,Complex.ofReal_im] using sub_eq_zero.mpr hWI
  obtain ⟨p,hp⟩ := exists_real_axis_coordinate_of_quadratic_phase
    (σ:=1) (by norm_num) hH hdNe hqz (by simpa only [one_mul] using hD)
    (by simpa only [one_mul] using hNFz.symm.trans hFz)
  obtain ⟨q,hq⟩ := exists_real_axis_coordinate_of_quadratic_phase
    (σ:= -1) (by norm_num) hH hIdNe hqw hD'
    (by simpa only [neg_one_mul] using hNFw.symm.trans hFw)
  have hControl := dysonMorse_perpendicular_points_control_of_norm_lower x ht hv hMass
    (d:=d) (by rw [hd];norm_num) hz hw hp hq
  exact ⟨hControl.2.2.1,hControl.2.2.2⟩

theorem dyson_small_ascent_distance_from_descent_level
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {z w : ℂ} (hSmall : ‖z-stieltjesSpectralPoint u v‖ ≤ v/12800)
    (hZI : (finiteDysonPhase t (dysonGraphEdge t x u v) x z).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hZR : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x z).re)
    (hWI : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hWR : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) :
    ‖z-stieltjesSpectralPoint u v‖ ≤ 3*‖z-w‖ := by
  by_cases hFar : v/12800 ≤ ‖z-w‖
  · nlinarith only [hSmall,hFar,norm_nonneg (z-w)]
  have hNear : ‖z-w‖ < v/12800 := lt_of_not_ge hFar
  have hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm];linarith only [hSmall,hv])
  have hw : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := by
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    have hTri := norm_sub_le_norm_sub_add_norm_sub w z (stieltjesSpectralPoint u v)
    rw [norm_sub_rev w z] at hTri
    linarith only [hTri,hSmall,hNear,hv]
  exact (dysonMorse_ascent_descent_distance_in_chart x ht hv hMass hz hw hZI hZR hWI hWR).1

end
end AggarwalHuang
