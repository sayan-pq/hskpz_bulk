import AggarwalHuang.GaussianObservationShiftRatio
import AggarwalHuang.ComplexExpNegDividedDifferenceBound

/-! # Exact observation differences on one fixed genuine graph -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dysonGraphCountIntegrand_observation_difference {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (G : VerticalGraph)
    {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    {z : ℂ} (hz : (G.path z.im).re ≠ z.re) (hNodes : ∀ i,z ≠ (x i:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let K := fun y => G.velocity y*(F (G.path y)/F z)*
      (Complex.exp (-(((a-b)/t:ℝ):ℂ)*(G.path y-z))-1)/(G.path y-z)^2
    Integrable K ∧
      dysonGraphCountIntegrand x t a G z-dysonGraphCountIntegrand x t b G z=∫ y,K y := by
  intro F K
  let J (E : ℝ) (y : ℝ) := G.velocity y*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (G.path y)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)/(G.path y-z)^2
  have hJ (E : ℝ) : Integrable (J E) := by
    have h := (G.integrable_gaussian_div_pole hB hVel hM (dysonStartingPolynomial x) ht E z hz 2).div_const
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)
    apply h.congr
    exact ae_of_all _ fun y => by dsimp only [J];ring
  have hPoint (y : ℝ) : J a y-J b y=K y := by
    dsimp only [J,K,F]
    rw [gaussian_ratio_observation_shift x ht a b (G.path y) z hNodes]
    ring
  have hK : Integrable K := ((hJ a).sub (hJ b)).congr (ae_of_all _ hPoint)
  refine ⟨hK,?_⟩
  rw [dysonGraphCountIntegrand_eq_integral_gaussian_ratio x ht a G hB hVel hM hz,
    dysonGraphCountIntegrand_eq_integral_gaussian_ratio x ht b G hB hVel hM hz]
  change (∫ y,J a y)-(∫ y,J b y)=∫ y,K y
  rw [←integral_sub (hJ a) (hJ b)]
  exact integral_congr_ae (ae_of_all _ hPoint)

theorem norm_exp_neg_sub_one_le_norm_exp_norm (z : ℂ) :
    ‖Complex.exp (-z)-1‖ ≤ ‖z‖*Real.exp ‖z‖ := by
  have hz : -‖z‖ ≤ z.re := by
    have h := neg_le_neg ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z))
    simpa only [neg_neg] using h
  have h := norm_exp_neg_sub_le_real_lower_bound (z:=z) (w:=0) hz
    (by simpa only [Complex.zero_re] using neg_nonpos.mpr (norm_nonneg z))
  simpa only [neg_zero,Complex.exp_zero,neg_neg,sub_zero,mul_comm] using h

theorem norm_observation_difference_double_pole_le_single_pole (δ D V R : ℂ) :
    ‖V*R*(Complex.exp (-(δ*D))-1)/D^2‖ ≤
      ‖δ‖*‖V‖*‖R‖*Real.exp (‖δ‖*‖D‖)/‖D‖ := by
  by_cases hD : D=0
  · simp only [hD,mul_zero,neg_zero,Complex.exp_zero,sub_self,mul_zero,zero_pow (by decide : (2:ℕ)≠0),
      div_zero,norm_zero,le_refl]
  have hPos : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hExp := norm_exp_neg_sub_one_le_norm_exp_norm (δ*D)
  rw [norm_mul] at hExp
  rw [norm_div,norm_pow,norm_mul,norm_mul]
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExp (mul_nonneg (norm_nonneg V) (norm_nonneg R))) (sq_nonneg ‖D‖)
  exact h.trans_eq (by field_simp [hPos.ne'])

end
end AggarwalHuang
