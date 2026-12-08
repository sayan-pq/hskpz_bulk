import AggarwalHuang.StieltjesCharacteristicModulus
import AggarwalHuang.StieltjesSubordinationSlope

/-!
# Quantitative horizontal continuity of the actual subordination map
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem admissible_stieltjesSubordination
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    let w := stieltjesSubordination μ hμ hτ z
    (∀ᵐ x : ℝ ∂μ, (x:ℂ)-w ≠ 0) ∧
      Integrable (fun x : ℝ => ‖((x:ℂ)-w)⁻¹‖^2) μ ∧
      τ*(∫ x : ℝ, ‖((x:ℂ)-w)⁻¹‖^2 ∂μ) ≤ 1 := by
  intro w
  obtain ⟨hA,hI,hJ⟩ := admissible_stieltjesClosedPoint μ hμ hτ
    (stieltjesSubordinationReal μ hμ hτ z) z.im
  rw [← stieltjesSubordination_eq_closedPoint] at hA hI hJ
  refine ⟨hA,hI,?_⟩
  exact (mul_le_mul_of_nonneg_left hJ hτ.le).trans_eq (mul_inv_cancel₀ hτ.ne')

theorem stieltjesSubordination_boundaryCoordinate_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    stieltjesSubordination μ hμ hτ (stieltjesBoundaryCoordinate μ τ u:ℂ) =
      stieltjesBoundaryPoint μ τ u := by
  rw [stieltjesSubordination,if_neg (by simp),stieltjesSubordinationReal,dif_neg (by simp),Complex.ofReal_re]
  congr 1
  exact (stieltjesBoundaryOrderIso μ hμ hτ).symm_apply_apply u

theorem stieltjesSubordination_horizontal_cubic_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η L y₁ y₂ : ℝ}
    (hτ : 0 < τ) (hη : 0 ≤ η) (hL : 0 < L) (hy : y₁ ≤ y₂)
    (hD₁ : ∀ᵐ x : ℝ ∂μ, ‖(x:ℂ)-stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y₁ η)‖ ≤ L)
    (hD₂ : ∀ᵐ x : ℝ ∂μ, ‖(x:ℂ)-stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y₂ η)‖ ≤ L) :
    τ*μ.real univ*((stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y₂ η)).re-
      (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y₁ η)).re)^3 ≤ 2*L^4*(y₂-y₁) := by
  rcases hy.eq_or_lt with he | hy
  · subst y₂
    simp only [sub_self,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,le_refl]
  let w₁ := stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y₁ η)
  let w₂ := stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y₂ η)
  have hC₁ : stieltjesCharacteristic μ τ w₁ = stieltjesSpectralPoint y₁ η :=
    stieltjesCharacteristic_subordination_eq μ hμ hτ (by simpa using hη)
  have hC₂ : stieltjesCharacteristic μ τ w₂ = stieltjesSpectralPoint y₂ η :=
    stieltjesCharacteristic_subordination_eq μ hμ hτ (by simpa using hη)
  obtain ⟨hA₁,hI₁,hJ₁⟩ := admissible_stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y₁ η)
  obtain ⟨hA₂,hI₂,hJ₂⟩ := admissible_stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y₂ η)
  have hOrder : w₁.re < w₂.re := strictMono_re_stieltjesSubordination_horizontal μ hμ hτ η hy
  have h := stieltjesCharacteristic_cubic_lower_bound μ hτ hL hOrder
    hA₁ hA₂ hD₁ hD₂ hI₁ hI₂ hJ₁ hJ₂ (by rw [hC₁,hC₂]; simp only [stieltjesSpectralPoint_im])
  simpa only [hC₁,hC₂,stieltjesSpectralPoint_re] using h

theorem norm_sub_stieltjesSubordination_horizontal_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η R S : ℝ}
    (hτ : 0 < τ) (hη : 0 ≤ η) (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R)
    {y : ℝ} (hy : |y| ≤ S) :
    ∀ᵐ x : ℝ ∂μ, ‖(x:ℂ)-stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y η)‖ ≤
      |R|+S+η+τ*((τ⁻¹+μ.real univ)/2) := by
  let z := stieltjesSpectralPoint y η
  let w := stieltjesSubordination μ hμ hτ z
  have hW := norm_stieltjesSubordination_sub_le μ hμ hτ (z := z) (by simpa only [z,stieltjesSpectralPoint_im] using hη)
  have hZ : ‖z‖ ≤ S+η := by
    apply (norm_add_le (y:ℂ) ((η:ℂ)*Complex.I)).trans
    simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one,abs_of_nonneg hη] using
      add_le_add_left hy η
  filter_upwards [hR] with x hx
  have hX : ‖(x:ℂ)‖ ≤ |R| := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hx.trans (le_abs_self R)
  have h := norm_sub_le (x:ℂ) w
  have hW' := (norm_add_le (w-z) z).trans (add_le_add hW hZ)
  rw [sub_add_cancel] at hW'
  exact h.trans (by linarith only [hX,hW'])

end
end AggarwalHuang
