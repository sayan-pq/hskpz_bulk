import AggarwalHuang.DyadicShellLogHorizon

/-!
# Logarithmic aggregation of genuine dyadic shell integrals

The measurable radius is bounded above and below on the actual measure.
Finite shell integrability and a uniform shell bound yield full
integrability and the explicit logarithmic number of contributions.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_and_integral_le_log_of_dyadic_shell_bounds
    (μ : Measure Ω) (R : Ω → ℝ) (hR : Measurable R) {δ K C : ℝ}
    (hδ : 0 < δ) (hδK : δ ≤ K) (hC : 0 ≤ C) {f : Ω → ℝ}
    (hRadius : ∀ᵐ x ∂μ,δ ≤ R x ∧ R x ≤ K)
    (hI : ∀ i < dyadicShellLogHorizon δ K,IntegrableOn f (dyadicShell R δ i) μ)
    (hB : ∀ i < dyadicShellLogHorizon δ K,(∫ x in dyadicShell R δ i,f x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x,f x ∂μ) ≤ C*(2+Real.log (K/δ)/Real.log 2) := by
  obtain ⟨hUpper,hCount⟩ := dyadicShellLogHorizon_bounds hδ hδK
  obtain ⟨hInt,hBound⟩ := integrableOn_dyadicAnnulus_and_integral_le_mul μ R hR hδ
    (dyadicShellLogHorizon δ K) hI hB
  have hAE : ∀ᵐ x ∂μ,x ∈ dyadicAnnulus R δ (dyadicShellLogHorizon δ K) :=
    hRadius.mono fun x hx => ⟨hx.1,hx.2.trans_lt hUpper⟩
  have hMeasure : μ.restrict (dyadicAnnulus R δ (dyadicShellLogHorizon δ K))=μ :=
    Measure.restrict_eq_self_of_ae_mem hAE
  change Integrable f (μ.restrict _) at hInt
  change (∫ x,f x ∂μ.restrict _ ) ≤ _ at hBound
  rw [hMeasure] at hInt hBound
  refine ⟨hInt,hBound.trans ?_⟩
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hCount hC

theorem integrableOn_radius_annulus_and_integral_le_log
    (μ : Measure Ω) (R : Ω → ℝ) (hR : Measurable R) {δ K C : ℝ}
    (hδ : 0 < δ) (hδK : δ ≤ K) (hC : 0 ≤ C) {f : Ω → ℝ}
    (hNonneg : ∀ᵐ x ∂μ,0 ≤ f x)
    (hI : ∀ i < dyadicShellLogHorizon δ K,IntegrableOn f (dyadicShell R δ i) μ)
    (hB : ∀ i < dyadicShellLogHorizon δ K,(∫ x in dyadicShell R δ i,f x ∂μ) ≤ C) :
    let S := {x | δ ≤ R x ∧ R x ≤ K}
    IntegrableOn f S μ ∧ (∫ x in S,f x ∂μ) ≤ C*(2+Real.log (K/δ)/Real.log 2) := by
  intro S
  obtain ⟨hUpper,hCount⟩ := dyadicShellLogHorizon_bounds hδ hδK
  obtain ⟨hInt,hBound⟩ := integrableOn_dyadicAnnulus_and_integral_le_mul μ R hR hδ
    (dyadicShellLogHorizon δ K) hI hB
  have hSub : S ⊆ dyadicAnnulus R δ (dyadicShellLogHorizon δ K) :=
    fun _ hx => ⟨hx.1,hx.2.trans_lt hUpper⟩
  have hCompare := setIntegral_mono_set hInt (ae_restrict_of_ae hNonneg)
    (Eventually.of_forall hSub)
  refine ⟨hInt.mono_set hSub,hCompare.trans (hBound.trans ?_)⟩
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hCount hC

end
end AggarwalHuang
