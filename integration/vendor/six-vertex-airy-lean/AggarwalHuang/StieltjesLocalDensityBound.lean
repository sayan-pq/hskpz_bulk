import AggarwalHuang.StieltjesLargeRadiusTail
import AggarwalHuang.StieltjesConvolutionDensity

/-!
# A pointwise convolution density bound from local source population
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- The positive height equation bounds the height by the local
population after the dyadic weighted tail has been absorbed. -/
theorem stieltjes_height_sq_le_of_large_radius_mass
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ B D E v : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B) (hD : 1 ≤ D) (hv : 0 < v)
    (hMass : ∀ r ≥ D,μ.real (Icc (E-r) (E+r)) ≤ B*r^(3/2:ℝ))
    (hCutoff : 128*B*τ ≤ Real.sqrt D)
    (hLevel : stieltjesHeightIntegral μ E v=τ⁻¹) :
    v^2 ≤ 2*τ*B*D^(3/2:ℝ) := by
  let f := fun x : ℝ => (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹
  have hI : Integrable f μ := integrable_stieltjesHeightKernel μ E hv
  have hNon (x : ℝ) : 0 ≤ f x := by
    dsimp only [f,stieltjesQuadraticDenominator]
    positivity
  have hDP : 0 < D := zero_lt_one.trans_le hD
  have hOut := integral_stieltjes_denominator_centered_outside_le μ hB hD hv hMass
  have hTailSize : 64*B*D^(-(1/2:ℝ)) ≤ 1/(2*τ) := by
    rw [Real.rpow_neg hDP.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hDP) (show 0 < 2*τ by positivity)).mpr
    nlinarith only [hCutoff]
  have hOutside : (∫ x in (Icc (E-D) (E+D))ᶜ,f x ∂μ) ≤ 1/(2*τ) := by
    have hSubset : (Icc (E-D) (E+D))ᶜ ⊆ {x : ℝ | D ≤ |x-E|} := by
      intro x hx
      by_contra! h
      have hSmall : |x-E| < D := lt_of_not_ge h
      have hAbs := abs_lt.mp hSmall
      apply hx
      constructor <;> linarith only [hAbs.1,hAbs.2]
    exact (setIntegral_mono_set hI.integrableOn (ae_of_all _ hNon)
      (ae_of_all _ hSubset)).trans (hOut.trans hTailSize)
  have hInside : (∫ x in Icc (E-D) (E+D),f x ∂μ) ≤ B*D^(3/2:ℝ)/v^2 := by
    have hPoint (x : ℝ) : f x ≤ (v^2)⁻¹ := by
      dsimp only [f,stieltjesQuadraticDenominator]
      rw [stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
      exact (inv_le_inv₀ (by positivity) (sq_pos_of_pos hv)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    have hConst : Integrable (fun _ : ℝ => (v^2)⁻¹) (μ.restrict (Icc (E-D) (E+D))) := integrable_const _
    have h := integral_mono hI.integrableOn hConst hPoint
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at h
    exact (h.trans (mul_le_mul_of_nonneg_right (hMass D le_rfl) (by positivity))).trans_eq
      (div_eq_mul_inv (B*D^(3/2:ℝ)) (v^2)).symm
  have hSplit := integral_add_compl (s := Icc (E-D) (E+D)) measurableSet_Icc hI
  change (∫ x in Icc (E-D) (E+D),f x ∂μ)+(∫ x in (Icc (E-D) (E+D))ᶜ,f x ∂μ)=
    stieltjesHeightIntegral μ E v at hSplit
  rw [hLevel] at hSplit
  have hHalfEq : τ⁻¹=2*(1/(2*τ)) := by field_simp
  have hHalf : 1/(2*τ) ≤ B*D^(3/2:ℝ)/v^2 := by
    linarith only [hSplit,hInside,hOutside,hHalfEq]
  have hMul := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos hv)).mp hHalf)
    (show 0 ≤ 2*τ by positivity)
  calc
    v^2 = (2*τ)*((1/(2*τ))*v^2) := by field_simp
    _ ≤ (2*τ)*(B*D^(3/2:ℝ)) := hMul
    _ = _ := by ring

/-- A local source population bound yields an actual convolution density
bound at every target, including the zero-density set. -/
theorem semicircleConvolutionDensity_le_of_large_radius_mass
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ B D : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B) (hD : 1 ≤ D) (y : ℝ)
    (hMass : ∀ r ≥ D,μ.real (Icc
      (stieltjesSubordinationReal μ hμ hτ (y:ℂ)-r)
      (stieltjesSubordinationReal μ hμ hτ (y:ℂ)+r)) ≤ B*r^(3/2:ℝ))
    (hCutoff : 128*B*τ ≤ Real.sqrt D) :
    semicircleConvolutionDensity μ hμ hτ y ≤ Real.sqrt (2*τ*B*D^(3/2:ℝ))/(τ*Real.pi) := by
  let E := stieltjesSubordinationReal μ hμ hτ (y:ℂ)
  let v := stieltjesVerticalRoot μ τ⁻¹ E
  have hv : 0 ≤ v := stieltjesVerticalRoot_nonneg _ _ _
  have hDensity : semicircleConvolutionDensity μ hμ hτ y=v/(τ*Real.pi) :=
    semicircleConvolutionDensity_eq_verticalRoot μ hμ hτ y
  rw [hDensity]
  apply div_le_div_of_nonneg_right _ (mul_pos hτ Real.pi_pos).le
  rcases hv.eq_or_lt with hZero | hPos
  · rw [← hZero]
    exact Real.sqrt_nonneg _
  · have hSq := stieltjes_height_sq_le_of_large_radius_mass μ hτ hB hD hPos hMass
      hCutoff (stieltjesHeightIntegral_verticalRoot_eq hPos)
    have hRoot := Real.sqrt_le_sqrt hSq
    simpa only [Real.sqrt_sq hv] using hRoot

end
end AggarwalHuang
