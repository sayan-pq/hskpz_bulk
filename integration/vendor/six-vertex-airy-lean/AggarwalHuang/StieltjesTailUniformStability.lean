import AggarwalHuang.StieltjesLargeRadiusStability
import AggarwalHuang.StieltjesConvolutionLocalMass

/-!
# Uniform positive-height stability on a bounded observation band

The convolution tail envelope fixes a source-independent radius.  Both
the squared boundary height and the characteristic derivative are then
controlled uniformly throughout any bounded observation interval.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem exists_stieltjes_boundary_uniform_stability {B T A : ℝ}
    (hB : 0 ≤ B) (hT : 0 < T) (hA : 1 ≤ A) :
    ∃ D H α : ℝ,1 ≤ D ∧ 0 ≤ H ∧ 0 < α ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ),τ ≤ T →
        (∀ᵐ x : ℝ ∂μ,|x| ≤ R) →
        (∀ y : ℝ,(semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi y) ≤
          B*(max 1 (-y))^(3/2:ℝ)) →
        ∀ y ∈ Icc (-A) A,
          let E := stieltjesSubordinationReal μ hμ hτ (y:ℂ)
          let v := stieltjesVerticalRoot μ τ⁻¹ E
          0 < v → v^2 ≤ H ∧
            α*v^2 ≤ ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (stieltjesSpectralPoint E v)‖ := by
  let K := 2048*B*T+1
  let D := K^2*A
  let H := 32*T*B*D^(3/2:ℝ)
  let α := (D^2+H)⁻¹
  have hK : 1 ≤ K := by
    have hNon : 0 ≤ 2048*B*T := by positivity
    dsimp only [K]
    linarith only [hNon]
  have hKNon : 0 ≤ K := zero_le_one.trans hK
  have hKSq : 1 ≤ K^2 := one_le_pow₀ hK
  have hAD : A ≤ D := le_mul_of_one_le_left (zero_le_one.trans hA) hKSq
  have hD : 1 ≤ D := hA.trans hAD
  have hDPos : 0 < D := zero_lt_one.trans_le hD
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hα : 0 < α := inv_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hDPos) hH)
  refine ⟨D,H,α,hD,hH,hα,?_⟩
  intro μ _ hμ τ R hτ hτT hR hTail y hy E v hv
  have hY : stieltjesBoundaryCoordinate μ τ E=y := by
    dsimp only [E]
    rw [stieltjesSubordinationReal,dif_neg (by simp),Complex.ofReal_re]
    exact (stieltjesBoundaryOrderIso μ hμ hτ).apply_symm_apply y
  have hMass (r : ℝ) (hr : D ≤ r) : μ.real (Icc (E-r) (E+r)) ≤ (16*B)*r^(3/2:ℝ) := by
    apply source_local_mass_le_of_convolution_tail_envelope μ hμ hτ hR hB hTail E r
    rw [hY]
    exact (max_le (by linarith only [hA]) (by linarith only [hy.1])).trans (hAD.trans hr)
  have hRootD : K ≤ Real.sqrt D := by
    dsimp only [D]
    rw [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hKNon]
    exact le_mul_of_one_le_right hKNon (Real.one_le_sqrt.mpr hA)
  have hCutoff : 128*(16*B)*τ ≤ Real.sqrt D := by
    have hTimes := mul_le_mul_of_nonneg_left hτT (show 0 ≤ 2048*B by positivity)
    dsimp only [K] at hRootD
    nlinarith only [hRootD,hTimes]
  have hLevel : stieltjesHeightIntegral μ E v=τ⁻¹ := stieltjesHeightIntegral_verticalRoot_eq hv
  have hHeight := stieltjes_height_sq_le_of_large_radius_mass μ hτ (by positivity : 0 ≤ 16*B)
    hD hv hMass hCutoff hLevel
  have hHeightBound : v^2 ≤ H := by
    exact hHeight.trans (by
      dsimp only [H]
      have hMul := mul_le_mul_of_nonneg_right hτT (show 0 ≤ 32*B*D^(3/2:ℝ) by positivity)
      nlinarith only [hMul])
  refine ⟨hHeightBound,?_⟩
  have hStable := norm_stieltjesCharacteristic_derivative_ge_of_large_radius_mass μ hτ
    (by positivity : 0 ≤ 16*B) hD hv hMass hCutoff hLevel
  apply le_trans _ hStable
  change (D^2+H)⁻¹*v^2 ≤ v^2/(D^2+v^2)
  rw [mul_comm,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity)
    (add_le_add_right hHeightBound (D^2))

end
end AggarwalHuang
