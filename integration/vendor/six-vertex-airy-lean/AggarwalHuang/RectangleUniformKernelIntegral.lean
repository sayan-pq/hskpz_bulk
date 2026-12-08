import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A bounded measurable kernel on a finite rectangle -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem rectangle_integrableOn_integral_norm_le {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hM : 0 ≤ M) {F : ℝ × ℝ → 𝔼}
    (hF : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict
      (Icc (-a) a ×ˢ Icc (-b) b)))
    (hBound : ∀ p ∈ Icc (-a) a ×ˢ Icc (-b) b, ‖F p‖ ≤ M) :
    IntegrableOn F (Icc (-a) a ×ˢ Icc (-b) b) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Icc (-a) a ×ˢ Icc (-b) b, ‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 4*M*a*b := by
  let T : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc (-b) b
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hConst : IntegrableOn (fun _ : ℝ × ℝ => M) T μ :=
    integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hAE : ∀ᵐ p ∂μ.restrict T, ‖F p‖ ≤ M :=
    (ae_restrict_mem (μ := μ) (measurableSet_Icc.prod measurableSet_Icc)).mono hBound
  have hI : IntegrableOn F T μ := hConst.mono' hF hAE
  have hCompare := integral_mono_ae hI.norm hConst hAE
  have hExact : (∫ _ : ℝ × ℝ in T,M ∂μ)=4*M*a*b := by
    rw [integral_const]
    simp only [T,μ,measureReal_restrict_apply MeasurableSet.univ,univ_inter,measureReal_prod_prod,
      Real.volume_real_Icc_of_le (neg_le_self ha),Real.volume_real_Icc_of_le (neg_le_self hb),smul_eq_mul]
    ring
  exact ⟨hI,hCompare.trans_eq hExact⟩

end
end AggarwalHuang
