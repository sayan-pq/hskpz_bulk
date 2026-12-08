import AggarwalHuang.DysonMorseRealAxisCoordinate
import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.DysonBandMorseScale
import AggarwalHuang.DysonSteepDirectionComponents

/-! # Every small positive-phase point has a definite real displacement -/
namespace AggarwalHuang
open Set Complex
noncomputable section

/-- The actual inverse coordinate differs from its linear part by at most a quarter. -/
theorem norm_dysonMorse_inverse_linear_error_le
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {w : ℂ} (hw : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400)) :
    ‖(w-stieltjesSpectralPoint u v)-dysonSaddleMorseCoordinate x t u v w‖ ≤
      ‖dysonSaddleMorseCoordinate x t u v w‖/4 := by
  let s := stieltjesSpectralPoint u v
  let C := dysonSaddleMorseCoordinate x t u v
  have hDist : ‖w-s‖ ≤ v/400 := (show ‖w - s‖ < v / 400 by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw).le
  have hLarge : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100) :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; change ‖w-s‖ < v/100; linarith only [hDist,hv])
  have hError := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.2 w hLarge
  have hs : s ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) := Metric.mem_ball_self (by positivity)
  have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hw).2
  have hZero : dysonSaddleMorseCoordinate x t u v s=0 :=
    (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  rw [hZero,sub_zero] at hInv
  change ‖w-s‖ ≤ 2*‖C w‖ at hInv
  have hSq : ‖w-s‖^2 ≤ (v/400)*‖w-s‖ := by
    nlinarith only [mul_le_mul_of_nonneg_right hDist (norm_nonneg (w-s))]
  have hMul := mul_le_mul_of_nonneg_left hSq (show 0 ≤ 6/v by positivity)
  have hConst : 6/v*((v/400)*‖w-s‖)=(3/200:ℝ)*‖w-s‖ := by field_simp;ring
  rw [hConst] at hMul
  change ‖(w-s)-C w‖ ≤ ‖C w‖/4
  rw [norm_sub_rev]
  exact hError.trans (hMul.trans (by nlinarith only [hInv,norm_nonneg (C w)]))

/-- A real coordinate in a unit direction with positive real component
transfers the inverse error to an absolute real displacement. -/
theorem abs_re_sub_le_of_quarter_linear_error {z s c : ℂ} {p : ℝ}
    (hc : (1/2:ℝ) ≤ c.re)
    (hError : ‖(z-s)-(p:ℂ)*c‖ ≤ |p|/4) :
    |p|/4 ≤ |z.re-s.re| := by
  have hTri := abs_sub_le (((p:ℂ)*c).re) (z-s).re 0
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,abs_mul,abs_of_nonneg (show 0 ≤ c.re by linarith only [hc])] at hTri
  have hRe : |p*c.re-(z.re-s.re)| ≤ |p|/4 := by
    have h := (Complex.abs_re_le_norm ((z-s)-(p:ℂ)*c)).trans hError
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,abs_sub_comm] using h
  nlinarith only [hTri,hRe,mul_le_mul_of_nonneg_left hc (abs_nonneg p)]

/-- Both local ascent points have the same real displacement bound. -/
theorem dyson_small_ascent_phase_mem_and_real_displacement
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hTime : t⁻¹ ≤ P) {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(((P^2)⁻¹:ℝ):ℂ)) :
    z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) ∧
      (P^2)⁻¹/4 ≤ |z.re-u| := by
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  let ε := (P^2)⁻¹
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2 := lt_of_le_of_lt hBand (by norm_num)
  have hRadius := one_div_le_dysonSaddleMorse_phase_radius_of_phaseBand x ht hv k hBand'.le
  have hSmall : ε < ‖dysonSaddleHessian x u v‖*(v/1600)^2/2 := by
    apply lt_of_lt_of_le _ hRadius
    dsimp only [ε]
    rw [inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num : 0 < 10*(1600:ℝ)^2)
    nlinarith only [sq_nonneg (P-1000000),hP]
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,-,hc,-,hAsc,-,-,hcRe⟩ :=
    exists_unit_positive_steep_directions (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hDirection : dysonSaddleHessian x u v*c^2=((1*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    simpa only [one_mul] using hAsc
  obtain ⟨hcNe,hMem,hReal,-,hRel,-⟩ := dyson_band_small_phase_real_coordinate_data x ht hv hMass k hBand'
    (Or.inl rfl) hG hSrc hTarget hH hDirection hε.le hSmall hz
    (by simpa only [Complex.ofReal_one,mul_one] using hPhase)
  let p := dysonMorseRealAxisCoordinate x t u v c z
  have hCoord : dysonSaddleMorseCoordinate x t u v z=(p:ℂ)*c := by
    apply (div_eq_iff hcNe).mp
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hReal
  have hBall : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := hSrc ▸ hMem
  have hErr := norm_dysonMorse_inverse_linear_error_le x ht hv hMass hBall
  rw [hCoord,norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one] at hErr
  have hDisp := abs_re_sub_le_of_quarter_linear_error hcRe hErr
  have hHUpper : ‖dysonSaddleHessian x u v‖ ≤ 2*P := by
    exact (norm_dysonSaddleHessian_le x ht hv hMass).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hTime (by norm_num))
  have hPE : P*ε ≤ 1 := by
    dsimp only [ε]
    apply (mul_inv_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP1]
  have hScale : ‖dysonSaddleHessian x u v‖*ε ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hHUpper hε.le
    nlinarith only [h,hPE]
  have hSq : ε^2 ≤ p^2 := by
    have h := mul_le_mul_of_nonneg_right hScale hε.le
    change ‖dysonSaddleHessian x u v‖*p^2=2*ε at hRel
    nlinarith only [h,hRel,hH]
  have hAbs : ε ≤ |p| := by
    apply (sq_le_sq₀ hε.le (abs_nonneg p)).mp
    simpa only [sq_abs] using hSq
  refine ⟨hBall,?_⟩
  change ε/4 ≤ |z.re-u|
  have hS : (stieltjesSpectralPoint u v).re=u := by simp [stieltjesSpectralPoint]
  rw [hS] at hDisp
  exact (div_le_div_of_nonneg_right hAbs (by norm_num)).trans hDisp

theorem abs_re_sub_dysonSaddle_le_of_small_ascent_phase
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hTime : t⁻¹ ≤ P) {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(((P^2)⁻¹:ℝ):ℂ)) :
    (P^2)⁻¹/4 ≤ |z.re-u| :=
  (dyson_small_ascent_phase_mem_and_real_displacement x ht hv hMass k hBand hP hTime hz hPhase).2

theorem dyson_small_ascent_phase_mem_ball
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hTime : t⁻¹ ≤ P) {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(((P^2)⁻¹:ℝ):ℂ)) :
    z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) :=
  (dyson_small_ascent_phase_mem_and_real_displacement x ht hv hMass k hBand hP hTime hz hPhase).1

end
end AggarwalHuang
