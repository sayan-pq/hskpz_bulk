import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.FourPoleUnsquaredDomination
import AggarwalHuang.DysonFreeConvolutionPhase
import AggarwalHuang.StieltjesSubordinationCoLipschitz

/-! # Local transverse Morse points control the whole four-pole core -/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem norm_perpendicular_real_coordinates (p q : ℝ) (d : ℂ) (hd : ‖d‖=1) :
    |p| ≤ ‖(p:ℂ)*d-(q:ℂ)*(I*d)‖ ∧ |q| ≤ ‖(p:ℂ)*d-(q:ℂ)*(I*d)‖ := by
  have hNorm : ‖(p:ℂ)*d-(q:ℂ)*(I*d)‖=‖(p:ℂ)-(q:ℂ)*I‖ := by
    rw [show (p:ℂ)*d-(q:ℂ)*(I*d)=((p:ℂ)-(q:ℂ)*I)*d by ring,norm_mul,hd,mul_one]
  rw [hNorm]
  constructor
  · simpa only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero] using
      Complex.abs_re_le_norm ((p:ℂ)-(q:ℂ)*I)
  · simpa only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_sub,abs_neg] using
      Complex.abs_im_le_norm ((p:ℂ)-(q:ℂ)*I)

theorem dysonMorse_perpendicular_points_control {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v p q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {d w z : ℂ} (hd : ‖d‖=1)
    (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hz : z ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hW : dysonSaddleMorseCoordinate x t u v w=(p:ℂ)*d)
    (hZ : dysonSaddleMorseCoordinate x t u v z=(q:ℂ)*(I*d)) :
    |p| ≤ (9/8:ℝ)*‖w-z‖ ∧ |q| ≤ (9/8:ℝ)*‖w-z‖ ∧
      ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ 3*‖w-z‖ ∧
      ‖z-((u:ℂ)+(v:ℂ)*I)‖ ≤ 3*‖w-z‖ := by
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  change C w=(p:ℂ)*d at hW
  change C z=(q:ℂ)*(I*d) at hZ
  have hs : s ∈ Metric.ball s (v/400) := by rw [Metric.mem_ball,dist_self];positivity
  have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hPair := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hz hw).1
  change ‖C w-C z‖ ≤ (9/8:ℝ)*‖w-z‖ at hPair
  have hPQ := norm_perpendicular_real_coordinates p q d hd
  rw [← hW,← hZ] at hPQ
  have hP := hPQ.1.trans hPair
  have hQ := hPQ.2.trans hPair
  have hWS := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hw).2
  have hZS := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hz).2
  change ‖w-s‖ ≤ 2*‖C w-C s‖ at hWS
  change ‖z-s‖ ≤ 2*‖C z-C s‖ at hZS
  rw [hZero,sub_zero,hW,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one] at hWS
  rw [hZero,sub_zero,hZ,norm_mul,norm_mul,norm_I,hd,one_mul,mul_one,
    Complex.norm_real,Real.norm_eq_abs] at hZS
  refine ⟨hP,hQ,?_,?_⟩ <;> nlinarith only [hWS,hZS,hP,hQ,norm_nonneg (w-z)]

theorem dyson_mass_saddle_observation_separation {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b) :
    |a-b| ≤ 2*‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ := by
  have h := norm_sub_le_two_mul_norm_stieltjesSubordination_sub
    (dysonEmpiricalLaw x : MeasureTheory.Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (z := (b:ℂ)) (w := (a:ℂ)) (by simp) (by simp)
  rw [← hGraph₁,← hGraph₂,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁,
    stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂] at h
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hGraph₁,hGraph₂] using h

theorem dyson_mass_saddle_fourCyclePoleScale_lower {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (w₁ w₂ z₁ z₂ : ℂ)
    (hFirst : ‖w₁-stieltjesSpectralPoint u₁ v₁‖ ≤ 3*‖w₁-z₂‖)
    (hSecond : ‖z₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*‖w₂-z₁‖) :
    |a-b|/14 ≤ fourCyclePoleScale w₁ w₂ z₁ z₂ := by
  have hCenters := norm_sub_centers_le_fourCyclePoleScale
    (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) w₁ w₂ z₁ z₂
    (by norm_num : (0:ℝ) ≤ 3) hFirst hSecond
  have hObs := dyson_mass_saddle_observation_separation x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 14)).mpr
  linarith only [hCenters,hObs]

end
end AggarwalHuang
