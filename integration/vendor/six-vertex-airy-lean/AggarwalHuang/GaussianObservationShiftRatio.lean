import AggarwalHuang.DysonGraphCountSourceReflection

/-! # Exact observation shifts of the normalized Gaussian source ratio -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1800000

theorem gaussianInverseHeatIntegrand_observation_shift (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) (z : ℂ) :
    gaussianInverseHeatIntegrand p t a z=gaussianInverseHeatIntegrand p t b z*
      Complex.exp (-(((a-b)/t:ℝ):ℂ)*(z-(((a+b)/2:ℝ):ℂ))) := by
  have hQ : (z-(a:ℂ))^2/((2*t:ℝ):ℂ)=
      (z-(b:ℂ))^2/((2*t:ℝ):ℂ)+(-(((a-b)/t:ℝ):ℂ)*(z-(((a+b)/2:ℝ):ℂ))) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    ring
  unfold gaussianInverseHeatIntegrand
  rw [hQ,Complex.exp_add]
  ring

theorem gaussian_ratio_observation_shift {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) (w z : ℂ) (hz : ∀ i,z ≠ (x i:ℂ)) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z=
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)*
          Complex.exp (-(((a-b)/t:ℝ):ℂ)*(w-z)) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let δ : ℂ := (((a-b)/t:ℝ):ℂ)
  let c : ℂ := (((a+b)/2:ℝ):ℂ)
  have hF : F z ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z hz
  rw [gaussianInverseHeatIntegrand_observation_shift _ ht a b w,
    gaussianInverseHeatIntegrand_observation_shift _ ht a b z]
  change (F w*Complex.exp (-δ*(w-c)))/(F z*Complex.exp (-δ*(z-c)))=
    (F w/F z)*Complex.exp (-δ*(w-z))
  have hE : Complex.exp (-δ*(w-c))=Complex.exp (-δ*(z-c))*Complex.exp (-δ*(w-z)) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  rw [hE]
  field_simp [hF,Complex.exp_ne_zero]

end
end AggarwalHuang
