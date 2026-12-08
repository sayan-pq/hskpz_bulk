import Mathlib.MeasureTheory.Integral.Prod

/-! # Restricting a nonnegative pole-pair integral to a larger phase cutoff -/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem integrable_pair_larger_cutoff_and_integral_le {ε R : ℝ} (hCut : ε ≤ R)
    {K : ℝ×ℝ → ℝ} (hNonneg : ∀ p,0 ≤ K p)
    (hI : Integrable K (((volume : Measure ℝ).restrict (Ioi ε)).prod (volume.restrict (Ioi ε)))) :
    Integrable K (((volume : Measure ℝ).restrict (Ioi R)).prod (volume.restrict (Ioi R))) ∧
      (∫ p,K p ∂((volume : Measure ℝ).restrict (Ioi R)).prod (volume.restrict (Ioi R))) ≤
        (∫ p,K p ∂((volume : Measure ℝ).restrict (Ioi ε)).prod (volume.restrict (Ioi ε))) := by
  have hSmall : IntegrableOn K (Ioi ε ×ˢ Ioi ε) ((volume : Measure ℝ).prod volume) := by
    simpa only [IntegrableOn,Measure.prod_restrict] using hI
  have hSub : Ioi R ×ˢ Ioi R ⊆ Ioi ε ×ˢ Ioi ε := fun p hp =>
    ⟨hCut.trans_lt hp.1,hCut.trans_lt hp.2⟩
  have hLarge := hSmall.mono_set hSub
  have hBound := setIntegral_mono_set hSmall
    (Filter.Eventually.of_forall hNonneg) (Filter.Eventually.of_forall hSub)
  constructor
  · simpa only [IntegrableOn,Measure.prod_restrict] using hLarge
  · simpa only [Measure.prod_restrict] using hBound

end
end AggarwalHuang
