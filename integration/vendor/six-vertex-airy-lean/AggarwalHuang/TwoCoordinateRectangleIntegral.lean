import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A scale-canceling bound on a two-coordinate rectangle -/

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem twoCoordinate_rectangle_integrable_integral_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {S : Set (ℝ×ℝ)} (hS : MeasurableSet S) {v w A : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hA : 0 ≤ A)
    (hSub : S ⊆ Icc (-v) v ×ˢ Icc (-w) w) {F : ℝ×ℝ → 𝔼}
    (hM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict S))
    (hDom : ∀ p ∈ S, ‖F p‖ ≤ A/(v*w)) :
    IntegrableOn F S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S, ‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 4*A := by
  let T := Icc (-v) v ×ˢ Icc (-w) w
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  have hConst : IntegrableOn (fun _ : ℝ×ℝ => A/(v*w)) T μ :=
    integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hI : IntegrableOn F S μ :=
    (hConst.mono_set hSub).mono' hM ((ae_restrict_mem hS).mono hDom)
  have hCompare := integral_mono_ae hI.norm (hConst.mono_set hSub)
    ((ae_restrict_mem hS).mono hDom)
  have hSetCompare := setIntegral_mono_set hConst
    (ae_of_all _ (fun _ => div_nonneg hA (mul_pos hv hw).le)) (show S ≤ᵐ[μ] T from ae_of_all μ fun p hp => hSub hp)
  have hExact : (∫ _ : ℝ×ℝ in T,A/(v*w) ∂μ)=4*A := by
    rw [integral_const]
    simp only [μ,T,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      measureReal_prod_prod,Real.volume_real_Icc_of_le (neg_le_self hv.le),
      Real.volume_real_Icc_of_le (neg_le_self hw.le),smul_eq_mul]
    field_simp
    ring
  exact ⟨hI,hCompare.trans (hSetCompare.trans_eq hExact)⟩

end
end AggarwalHuang
