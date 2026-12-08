import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Four resolvent poles dominated by the two pairings

The crossed-pair permutation preserves the genuine product measures.
Consequently four pair-kernel L¹ bounds imply full cycle integrability
and its arithmetic-mean product bound.
-/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def fourPolePairKernel (a b w z : ℂ) : ℝ := ‖a‖*‖b‖/‖w-z‖^2

lemma four_pole_scalar_pairing_bound {v d₁₁ d₁₂ d₂₁ d₂₂ : ℝ}
    (hv : 0 ≤ v) (h₁₁ : 0 < d₁₁) (h₁₂ : 0 < d₁₂) (h₂₁ : 0 < d₂₁) (h₂₂ : 0 < d₂₂) :
    v/(d₁₁*d₁₂*d₂₁*d₂₂) ≤
      (v/(d₁₁^2*d₂₂^2)+v/(d₁₂^2*d₂₁^2))/2 := by
  have h : 0 ≤ v*(d₁₁*d₂₂-d₁₂*d₂₁)^2 := mul_nonneg hv (sq_nonneg _)
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  field_simp [h₁₁.ne',h₁₂.ne',h₂₁.ne',h₂₂.ne']
  nlinarith

theorem norm_fourPole_cycle_le_pairings
    (a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ : ℂ)
    (h₁₁ : w₁ ≠ z₁) (h₁₂ : w₁ ≠ z₂) (h₂₁ : w₂ ≠ z₁) (h₂₂ : w₂ ≠ z₂) :
    ‖a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤
      (fourPolePairKernel a₁ b₁ w₁ z₁*fourPolePairKernel a₂ b₂ w₂ z₂+
        fourPolePairKernel a₁ b₂ w₁ z₂*fourPolePairKernel a₂ b₁ w₂ z₁)/2 := by
  have h := four_pole_scalar_pairing_bound
    (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg a₁) (norm_nonneg a₂)) (norm_nonneg b₁)) (norm_nonneg b₂))
    (norm_pos_iff.mpr (sub_ne_zero.mpr h₁₁)) (norm_pos_iff.mpr (sub_ne_zero.mpr h₁₂))
    (norm_pos_iff.mpr (sub_ne_zero.mpr h₂₁)) (norm_pos_iff.mpr (sub_ne_zero.mpr h₂₂))
  simp only [norm_div,norm_mul,fourPolePairKernel]
  convert h using 1; ring

section Product
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

def crossedPairEquiv : ((α × β) × (γ × δ)) ≃ᵐ ((α × δ) × (γ × β)) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by
    change Measurable (fun p : (α × β) × (γ × δ) => ((p.1.1,p.2.2),(p.2.1,p.1.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (α × δ) × (γ × β) => ((p.1.1,p.2.2),(p.2.1,p.1.2)))
    fun_prop

variable (μ₁ : Measure α) (ν₁ : Measure β) (μ₂ : Measure γ) (ν₂ : Measure δ)
    [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂]

theorem measurePreserving_crossedPairEquiv :
    MeasurePreserving (crossedPairEquiv (α := α) (β := β) (γ := γ) (δ := δ))
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ((μ₁.prod ν₂).prod (μ₂.prod ν₁)) := by
  have h₁ := measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)
  have h₂ := (MeasurePreserving.id μ₁).prod
    (Measure.measurePreserving_swap (μ := ν₁) (ν := μ₂.prod ν₂))
  have h₃ := (MeasurePreserving.id μ₁).prod
    ((Measure.measurePreserving_swap (μ := μ₂) (ν := ν₂)).prod (MeasurePreserving.id ν₁))
  have h₄ := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₂ μ₂ ν₁)
  have h₅ := (measurePreserving_prodAssoc μ₁ ν₂ (μ₂.prod ν₁)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

theorem integrable_crossed_pair_product
    {A : α × δ → ℝ} {B : γ × β → ℝ}
    (hA : Integrable A (μ₁.prod ν₂)) (hB : Integrable B (μ₂.prod ν₁)) :
    Integrable (fun p : (α × β) × (γ × δ) => A (p.1.1,p.2.2)*B (p.2.1,p.1.2))
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) :=
  (measurePreserving_crossedPairEquiv μ₁ ν₁ μ₂ ν₂).integrable_comp_of_integrable (hA.mul_prod hB)

theorem integral_crossed_pair_product (A : α × δ → ℝ) (B : γ × β → ℝ) :
    (∫ p : (α × β) × (γ × δ),A (p.1.1,p.2.2)*B (p.2.1,p.1.2)
      ∂((μ₁.prod ν₁).prod (μ₂.prod ν₂)))=
      (∫ p,A p ∂μ₁.prod ν₂)*(∫ p,B p ∂μ₂.prod ν₁) := by
  have h := (measurePreserving_crossedPairEquiv μ₁ ν₁ μ₂ ν₂).integral_comp'
    (fun p : (α × δ) × (γ × β) => A p.1*B p.2)
  exact h.trans (integral_prod_mul A B)

theorem integrable_and_integral_norm_le_of_four_pair_bounds
    (K : (α × β) × (γ × δ) → ℂ)
    (A₁₁ : α × β → ℝ) (A₂₂ : γ × δ → ℝ) (A₁₂ : α × δ → ℝ) (A₂₁ : γ × β → ℝ)
    (hK : AEStronglyMeasurable K ((μ₁.prod ν₁).prod (μ₂.prod ν₂)))
    (h₁₁ : Integrable A₁₁ (μ₁.prod ν₁)) (h₂₂ : Integrable A₂₂ (μ₂.prod ν₂))
    (h₁₂ : Integrable A₁₂ (μ₁.prod ν₂)) (h₂₁ : Integrable A₂₁ (μ₂.prod ν₁))
    (hBound : ∀ᵐ p : (α × β) × (γ × δ) ∂((μ₁.prod ν₁).prod (μ₂.prod ν₂)),
      ‖K p‖ ≤ (A₁₁ p.1*A₂₂ p.2+A₁₂ (p.1.1,p.2.2)*A₂₁ (p.2.1,p.1.2))/2) :
    Integrable K ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ∧
      (∫ p,‖K p‖ ∂((μ₁.prod ν₁).prod (μ₂.prod ν₂))) ≤
        ((∫ p,A₁₁ p ∂μ₁.prod ν₁)*(∫ p,A₂₂ p ∂μ₂.prod ν₂)+
          (∫ p,A₁₂ p ∂μ₁.prod ν₂)*(∫ p,A₂₁ p ∂μ₂.prod ν₁))/2 := by
  let D (p : (α × β) × (γ × δ)) :=
    (A₁₁ p.1*A₂₂ p.2+A₁₂ (p.1.1,p.2.2)*A₂₁ (p.2.1,p.1.2))/2
  have hD : Integrable D ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) :=
    ((h₁₁.mul_prod h₂₂).add (integrable_crossed_pair_product μ₁ ν₁ μ₂ ν₂ h₁₂ h₂₁)).div_const 2
  have hInt : Integrable K ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) := hD.mono' hK hBound
  refine ⟨hInt,(integral_mono_ae hInt.norm hD hBound).trans_eq ?_⟩
  dsimp only [D]
  rw [integral_div,integral_add (h₁₁.mul_prod h₂₂)
    (integrable_crossed_pair_product μ₁ ν₁ μ₂ ν₂ h₁₂ h₂₁),
    integral_prod_mul A₁₁ A₂₂,integral_crossed_pair_product μ₁ ν₁ μ₂ ν₂ A₁₂ A₂₁]


theorem norm_integral_le_of_four_pair_bounds
    (K : (α × β) × (γ × δ) → ℂ)
    (A₁₁ : α × β → ℝ) (A₂₂ : γ × δ → ℝ) (A₁₂ : α × δ → ℝ) (A₂₁ : γ × β → ℝ)
    (hK : AEStronglyMeasurable K ((μ₁.prod ν₁).prod (μ₂.prod ν₂)))
    (h₁₁ : Integrable A₁₁ (μ₁.prod ν₁)) (h₂₂ : Integrable A₂₂ (μ₂.prod ν₂))
    (h₁₂ : Integrable A₁₂ (μ₁.prod ν₂)) (h₂₁ : Integrable A₂₁ (μ₂.prod ν₁))
    (hBound : ∀ᵐ p : (α × β) × (γ × δ) ∂((μ₁.prod ν₁).prod (μ₂.prod ν₂)),
      ‖K p‖ ≤ (A₁₁ p.1*A₂₂ p.2+A₁₂ (p.1.1,p.2.2)*A₂₁ (p.2.1,p.1.2))/2) :
    ‖∫ p,K p ∂((μ₁.prod ν₁).prod (μ₂.prod ν₂))‖ ≤
      ((∫ p,A₁₁ p ∂μ₁.prod ν₁)*(∫ p,A₂₂ p ∂μ₂.prod ν₂)+
        (∫ p,A₁₂ p ∂μ₁.prod ν₂)*(∫ p,A₂₁ p ∂μ₂.prod ν₁))/2 :=
  (norm_integral_le_integral_norm _).trans
    (integrable_and_integral_norm_le_of_four_pair_bounds μ₁ ν₁ μ₂ ν₂ K A₁₁ A₂₂ A₁₂ A₂₁
      hK h₁₁ h₂₂ h₁₂ h₂₁ hBound).2

end Product
end
end AggarwalHuang
