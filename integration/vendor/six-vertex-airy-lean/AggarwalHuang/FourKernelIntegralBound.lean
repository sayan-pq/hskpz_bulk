import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Four actual integrable kernels retain their summed L1 bound -/
namespace AggarwalHuang
open MeasureTheory
noncomputable section

theorem integrable_four_sum_integral_norm_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f₁ f₂ f₃ f₄ : α → ℂ} {B₁ B₂ B₃ B₄ : ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (hB₁ : (∫ p,‖f₁ p‖ ∂μ) ≤ B₁) (hB₂ : (∫ p,‖f₂ p‖ ∂μ) ≤ B₂)
    (hB₃ : (∫ p,‖f₃ p‖ ∂μ) ≤ B₃) (hB₄ : (∫ p,‖f₄ p‖ ∂μ) ≤ B₄) :
    Integrable (fun p => f₁ p+f₂ p+f₃ p+f₄ p) μ ∧
      (∫ p,‖f₁ p+f₂ p+f₃ p+f₄ p‖ ∂μ) ≤ B₁+B₂+B₃+B₄ := by
  have hI := ((h₁.add h₂).add h₃).add h₄
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ p,‖f₁ p‖+‖f₂ p‖+‖f₃ p‖+‖f₄ p‖ ∂μ := integral_mono hI.norm
      (((h₁.norm.add h₂.norm).add h₃.norm).add h₄.norm) (fun p => by
        change ‖f₁ p+f₂ p+f₃ p+f₄ p‖ ≤ _
        have h12 := norm_add_le (f₁ p) (f₂ p)
        have h123 := norm_add_le (f₁ p+f₂ p) (f₃ p)
        have h1234 := norm_add_le (f₁ p+f₂ p+f₃ p) (f₄ p)
        linarith only [h12,h123,h1234])
    _ = (∫ p,‖f₁ p‖ ∂μ)+(∫ p,‖f₂ p‖ ∂μ)+(∫ p,‖f₃ p‖ ∂μ)+(∫ p,‖f₄ p‖ ∂μ) := by
      have h12 := integral_add h₁.norm h₂.norm
      have h123 := integral_add (h₁.norm.add h₂.norm) h₃.norm
      have h1234 := integral_add ((h₁.norm.add h₂.norm).add h₃.norm) h₄.norm
      simp only [Pi.add_apply] at h12 h123 h1234
      rw [h1234,h123,h12]
    _ ≤ _ := by linarith only [hB₁,hB₂,hB₃,hB₄]

end
end AggarwalHuang
