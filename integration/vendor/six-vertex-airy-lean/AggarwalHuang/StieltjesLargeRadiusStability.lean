import AggarwalHuang.StieltjesLocalDensityBound
import AggarwalHuang.StieltjesKernelStability

/-!
# Uniform characteristic stability from a local source population bound

The weighted mass outside a sufficiently large radius occupies at most
half of the height equation.  The remaining local mass gives a lower
bound for the characteristic derivative at positive height.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem norm_stieltjesCharacteristic_derivative_ge_of_large_radius_mass
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ B D E v : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B) (hD : 1 ≤ D) (hv : 0 < v)
    (hMass : ∀ r ≥ D,μ.real (Icc (E-r) (E+r)) ≤ B*r^(3/2:ℝ))
    (hCutoff : 128*B*τ ≤ Real.sqrt D)
    (hLevel : stieltjesHeightIntegral μ E v=τ⁻¹) :
    v^2/(D^2+v^2) ≤
      ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (stieltjesSpectralPoint E v)‖ := by
  let f := fun x : ℝ => (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹
  have hI : Integrable f μ := integrable_stieltjesHeightKernel μ E hv
  have hNon (x : ℝ) : 0 ≤ f x := by
    dsimp only [f,stieltjesQuadraticDenominator]
    positivity
  have hDP : 0 < D := zero_lt_one.trans_le hD
  have hOut := integral_stieltjes_denominator_centered_outside_le μ hB hD hv hMass
  have hTailSize : 64*B*D^(-(1/2:ℝ)) ≤ 1/(2*τ) := by
    rw [Real.rpow_neg hDP.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv]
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
  have hSplit := integral_add_compl (s := Icc (E-D) (E+D)) measurableSet_Icc hI
  change (∫ x in Icc (E-D) (E+D),f x ∂μ)+(∫ x in (Icc (E-D) (E+D))ᶜ,f x ∂μ)=
    stieltjesHeightIntegral μ E v at hSplit
  rw [hLevel] at hSplit
  have hLocal : (1/2:ℝ)/τ ≤ ∫ x in Icc (E-D) (E+D),f x ∂μ := by
    have hHalf : τ⁻¹=2*(1/(2*τ)) := by field_simp
    have hEq : (1/2:ℝ)/τ=1/(2*τ) := by ring
    rw [hEq]
    linarith only [hSplit,hOutside,hHalf]
  have hBound := norm_one_sub_stieltjesInverseSquareIntegral_ge μ
    (w := stieltjesSpectralPoint E v) (D := D) (θ := (1/2:ℝ))
    (show 0 < (stieltjesSpectralPoint E v).im by simpa using hv) hτ hLevel
    (by simpa only [f,stieltjesSpectralPoint_re] using hLocal)
  simpa only [stieltjesSpectralPoint_re,stieltjesSpectralPoint_im,
    show (2:ℝ)*(1/2)=1 by norm_num,one_mul] using hBound

end
end AggarwalHuang
