import AggarwalHuang.TwoSignedQuadrantIntegral

/-! # A sign-invariant measurable set inherits four positive-quadrant bounds -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem four_quadrants_set_integrable_integral_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (F : ℝ × ℝ → 𝔼) {B : ℝ}
    (hSign : ∀ e₁ e₂ p,(signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2) ∈ S ↔ p ∈ S)
    (hPositive : ∀ e₁ e₂,
      IntegrableOn (fun p : ℝ × ℝ => F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
        (S ∩ (Ioi 0 ×ˢ Ioi 0)) (volume.prod volume) ∧
      (∫ p in S ∩ (Ioi 0 ×ˢ Ioi 0),
        ‖F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖ ∂volume.prod volume) ≤ B) :
    IntegrableOn F S (volume.prod volume) ∧
      (∫ p in S,‖F p‖ ∂volume.prod volume) ≤ 4*B := by
  let G := S.indicator F
  have hEq (e₁ e₂ : Bool) :
      (fun p : ℝ × ℝ => G (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))=
      S.indicator (fun p : ℝ × ℝ => F (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)) := by
    funext p
    by_cases hp : p ∈ S
    · simp only [G,Set.indicator_of_mem hp,Set.indicator_of_mem ((hSign e₁ e₂ p).mpr hp)]
    · simp only [G,Set.indicator_of_notMem hp,Set.indicator_of_notMem (mt (hSign e₁ e₂ p).mp hp)]
  have hI (e₁ e₂ : Bool) : IntegrableOn
      (fun p : ℝ × ℝ => G (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    rw [hEq]
    apply (integrable_indicator_iff hS).mpr
    simpa only [IntegrableOn,Measure.restrict_restrict hS] using (hPositive e₁ e₂).1
  have hB (e₁ e₂ : Bool) : (∫ p in Ioi 0 ×ˢ Ioi 0,
      ‖G (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖ ∂volume.prod volume) ≤ B := by
    have hNorm (p : ℝ × ℝ) : ‖G (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖=
        S.indicator (fun q : ℝ × ℝ => ‖F (signedPositiveParameter e₁ q.1,signedPositiveParameter e₂ q.2)‖) p := by
      have hPoint := congrFun (hEq e₁ e₂) p
      rw [hPoint,norm_indicator_eq_indicator_norm]
    simp_rw [hNorm]
    rw [setIntegral_indicator hS]
    simpa only [Set.inter_comm] using (hPositive e₁ e₂).2
  have h := four_signed_quadrants_integrable_integral_norm_le G hI hB
  refine ⟨(integrable_indicator_iff hS).mp h.1,?_⟩
  have hNorm : (fun p => ‖G p‖)=S.indicator (fun p => ‖F p‖) := by
    funext p
    exact norm_indicator_eq_indicator_norm F p
  rw [hNorm,integral_indicator hS] at h
  exact h.2

end
end AggarwalHuang
