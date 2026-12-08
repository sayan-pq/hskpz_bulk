import AggarwalHuang.ConvolutionDensityDerivativesFromTail

/-!
# The actual density derivative bound used by Proposition 9.5

At first derivative order the inverse-disk radius cancels.  Uniform
characteristic stability therefore bounds the derivative by a constant
times the inverse square of the density itself.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem exists_semicircle_density_cubic_derivative_bound
    {β T A B : ℝ} (hβ : 0 < β) (hT : 0 < T) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ C > 0,∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ}
      (hτ : 0 < τ),β ≤ τ → τ ≤ T →
      (∀ᵐ x : ℝ ∂μ,|x| ≤ R) →
      (∀ y : ℝ,(semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi y) ≤
        B*(max 1 (-y))^(3/2:ℝ)) →
      ∀ y ∈ Icc (-A) A,0 < semicircleConvolutionDensity μ hμ hτ y →
        DifferentiableAt ℝ (semicircleConvolutionDensity μ hμ hτ) y ∧
        |deriv (semicircleConvolutionDensity μ hμ hτ) y| ≤
          C/(semicircleConvolutionDensity μ hμ hτ y)^2 := by
  obtain ⟨D,H,α,hD,hH,hα,hStable⟩ := exists_stieltjes_boundary_uniform_stability hB hT hA
  let C := 4/(α*(Real.pi*β)^3)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro μ _ hμ τ R hτ hβτ hτT hR hTail y hy hρPos
  let w (q : ℝ) := stieltjesSubordination μ hμ hτ (q:ℂ)
  let v := (w y).im
  let c := Real.pi*τ
  let ρ := semicircleConvolutionDensity μ hμ hτ
  have hc : 0 < c := mul_pos Real.pi_pos hτ
  have hDensity : ρ y=v/c := semicircleConvolutionDensity_eq_subordination_im μ hμ hτ y
  have hvEq : ρ y*c=v := by rw [hDensity]; exact div_mul_cancel₀ v hc.ne'
  have hv : 0 < v := by
    rw [←hvEq]
    exact mul_pos hρPos hc
  have hActual : w y=stieltjesSpectralPoint
      (stieltjesSubordinationReal μ hμ hτ (y:ℂ))
      (stieltjesVerticalRoot μ τ⁻¹ (stieltjesSubordinationReal μ hμ hτ (y:ℂ))) := by
    simp only [w,stieltjesSubordination,Complex.ofReal_im,lt_self_iff_false,if_false,stieltjesBoundaryPoint]
  have hIm : v=stieltjesVerticalRoot μ τ⁻¹ (stieltjesSubordinationReal μ hμ hτ (y:ℂ)) := by
    change (w y).im = _
    rw [hActual,stieltjesSpectralPoint_im]
  have hStablePoint : α*v^2 ≤ ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w y)‖ := by
    have h := hStable μ hμ hτ hτT hR hTail y hy
    dsimp only at h
    have hResult := (h (hIm ▸ hv)).2
    simpa only [←hActual,hIm] using hResult
  have hCont : ContinuousAt w y :=
    ((continuous_stieltjesSubordination μ hμ hτ).comp Complex.continuous_ofReal).continuousAt
  have hEq : ∀ᶠ q : ℝ in 𝓝 y,stieltjesCharacteristic μ τ (w q)=(q:ℂ) :=
    Eventually.of_forall fun q => stieltjesCharacteristic_subordination_eq μ hμ hτ (by simp)
  have hPoint := stieltjes_density_smoothAt_and_derivative_le μ hτ hv hα hCont le_rfl hEq hStablePoint 1
  have hFunction : (fun q => (w q).im/(Real.pi*τ))=ρ := by
    funext q
    exact (semicircleConvolutionDensity_eq_subordination_im μ hμ hτ q).symm
  dsimp only at hPoint
  rw [hFunction] at hPoint
  refine ⟨hPoint.1.differentiableAt (by norm_num),?_⟩
  have hBound := hPoint.2 (by norm_num : 0 < (1:ℕ))
  rw [iteratedDeriv_one] at hBound
  let r := min (v/2) (α*v^3/32)
  have hr : 0 < r := lt_min (half_pos hv) (by positivity)
  have hSimplify : ((Nat.factorial 1:ℝ)*r*(α*v^2*r/4)⁻¹^1)/(Real.pi*τ)=
      (4/(α*c^3))/(ρ y)^2 := by
    rw [hDensity]
    dsimp only [c]
    norm_num only [Nat.factorial_one,Nat.cast_one,one_mul,pow_one]
    field_simp [hα.ne',hv.ne',hr.ne',Real.pi_ne_zero,hτ.ne']
  change |deriv ρ y| ≤ C/(ρ y)^2
  apply (hBound.trans_eq hSimplify).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  dsimp only [C,c]
  exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hβτ Real.pi_pos.le) 3) hα.le)

end
end AggarwalHuang
