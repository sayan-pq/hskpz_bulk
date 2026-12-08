import AggarwalHuang.DysonEnclosingProductFubini

/-! # Actual Gaussian cycle Fubini on two enclosing contours -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem DysonEnclosingContour.integrable_and_integral_covarianceGaussian_swap
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour c d)
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    (hInsideΓ : ∀ i,x i ∈ Ioo a b) (hInsideΔ : ∀ i,x i ∈ Ioo c d)
    {L U cR cL : ℝ} (hRight : U < cR) (hLeft : cL < L)
    (hΓLower : ∀ r ∈ Icc a b,(Γ.lower.path r).re ∈ Icc L U)
    (hΓUpper : ∀ r ∈ Icc a b,(Γ.upper.path r).re ∈ Icc L U)
    (hΔLower : ∀ s ∈ Icc c d,(Δ.lower.path s).re ∈ Icc L U)
    (hΔUpper : ∀ s ∈ Icc c d,(Δ.upper.path s).re ∈ Icc L U) :
    let K (q : ℝ × ℝ) (z w : ℂ) := dysonCovarianceGaussianOuterKernel x t E₁ E₂
      (verticalLinePoint cR q.1) (verticalLinePoint cL q.2) z w
    Integrable (fun q => Γ.integral (fun z => Δ.integral (fun w => K q z w))) (volume.prod volume) ∧
    Γ.integral (fun z => Δ.integral (fun w => ∫ q : ℝ × ℝ,K q z w ∂volume.prod volume))=
      ∫ q : ℝ × ℝ,Γ.integral (fun z => Δ.integral (fun w => K q z w)) ∂volume.prod volume := by
  intro K
  have hΓL (r : ℝ) (hr : r ∈ Icc a b) (i : Fin n) : Γ.lower.path r ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInsideΓ i) Γ.lower_start Γ.lower_end
      (fun u hu => (Γ.lower_im_neg u hu).ne) ⟨r,hr,he⟩
  have hΓU (r : ℝ) (hr : r ∈ Icc a b) (i : Fin n) : Γ.upper.path r ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInsideΓ i) Γ.upper_start Γ.upper_end
      (fun u hu => (Γ.upper_im_pos u hu).ne') ⟨r,hr,he⟩
  have hΔL (s : ℝ) (hs : s ∈ Icc c d) (i : Fin n) : Δ.lower.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInsideΔ i) Δ.lower_start Δ.lower_end
      (fun u hu => (Δ.lower_im_neg u hu).ne) ⟨s,hs,he⟩
  have hΔU (s : ℝ) (hs : s ∈ Icc c d) (i : Fin n) : Δ.upper.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInsideΔ i) Δ.upper_start Δ.upper_end
      (fun u hu => (Δ.upper_im_pos u hu).ne') ⟨s,hs,he⟩
  exact Γ.integrable_and_integral_product_measure_swap hab hcd Δ (volume.prod volume) K
    (Γ.lower.integrable_covarianceGaussian_product hab hcd Δ.lower x ht E₁ E₂ hRight hLeft hΓLower hΔLower hΓL hΔL)
    (Γ.lower.integrable_covarianceGaussian_product hab hcd Δ.upper x ht E₁ E₂ hRight hLeft hΓLower hΔUpper hΓL hΔU)
    (Γ.upper.integrable_covarianceGaussian_product hab hcd Δ.lower x ht E₁ E₂ hRight hLeft hΓUpper hΔLower hΓU hΔL)
    (Γ.upper.integrable_covarianceGaussian_product hab hcd Δ.upper x ht E₁ E₂ hRight hLeft hΓUpper hΔUpper hΓU hΔU)

end
end AggarwalHuang
