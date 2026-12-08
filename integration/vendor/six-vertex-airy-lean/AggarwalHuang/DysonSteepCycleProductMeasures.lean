import AggarwalHuang.DysonSteepPhaseCycle

/-!
# Actual steep cycles on different local and far phase measures

The two disjoint pairings use the genuine four marginal measures.
This permits separate local and exterior phase intervals.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem dysonSteepPhaseWeightedPair_swap {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (p : ℝ×ℝ) :
    dysonSteepPhaseWeightedPair x t a b W Z sW sZ p=
      dysonSteepPhaseWeightedPair x t b a Z W sZ sW (p.2,p.1) := by
  have hExp : Real.exp (-p.1-p.2)=Real.exp (-p.2-p.1) := by congr 1;ring
  unfold dysonSteepPhaseWeightedPair dysonMixedSteepPolePairKernel
  rw [hExp,norm_sub_rev (positiveCurveExtension W sW p.1) (positiveCurveExtension Z sZ p.2)]
  ring

section

variable {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (hW₁ : ∀ q,finiteDysonPhase t a x (W₁ q)=finiteDysonPhase t a x sₐ-(q.val:ℂ))
    (hW₂ : ∀ q,finiteDysonPhase t b x (W₂ q)=finiteDysonPhase t b x sᵦ-(q.val:ℂ))
    (hZ₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x sᵦ+(q.val:ℂ))
    (hZ₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x sₐ+(q.val:ℂ))
    (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂]
    (hμ₁ : ∀ᵐ q ∂μ₁,0 < q) (hν₁ : ∀ᵐ q ∂ν₁,0 < q)
    (hμ₂ : ∀ᵐ q ∂μ₂,0 < q) (hν₂ : ∀ᵐ q ∂ν₂,0 < q)

include hW₁ hW₂ hZ₁ hZ₂ hμ₁ hν₁ hμ₂ hν₂

theorem dysonSteepPhaseCycle_integrable_integral_le_product_pair_integrals
    (h₁₁ : Integrable (dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ) (μ₁.prod ν₁))
    (h₂₂ : Integrable (dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ) (μ₂.prod ν₂))
    (h₁₂ : Integrable (dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ) (μ₁.prod ν₂))
    (h₂₁ : Integrable (dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ) (μ₂.prod ν₁)) :
    Integrable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ∧
      (∫ p,‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂)) ≤
        ((∫ p,dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ p ∂μ₁.prod ν₁)*
          (∫ p,dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ p ∂μ₂.prod ν₂)+
          (∫ p,dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ p ∂μ₁.prod ν₂)*
          (∫ p,dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ p ∂μ₂.prod ν₁))/2 := by
  have hPair₁ : ∀ᵐ p : ℝ×ℝ ∂μ₁.prod ν₁,0 < p.1 ∧ 0 < p.2 := by
    exact (Measure.quasiMeasurePreserving_fst.ae hμ₁).and (Measure.quasiMeasurePreserving_snd.ae hν₁)
  have hPair₂ : ∀ᵐ p : ℝ×ℝ ∂μ₂.prod ν₂,0 < p.1 ∧ 0 < p.2 := by
    exact (Measure.quasiMeasurePreserving_fst.ae hμ₂).and (Measure.quasiMeasurePreserving_snd.ae hν₂)
  have hDomain : ∀ᵐ p : (ℝ×ℝ)×(ℝ×ℝ) ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂),
      p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0) := by
    exact (Measure.quasiMeasurePreserving_fst.ae hPair₁).and (Measure.quasiMeasurePreserving_snd.ae hPair₂)
  apply integrable_and_integral_norm_le_of_four_pair_bounds μ₁ ν₁ μ₂ ν₂
    (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ)
    (dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ)
    (dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ)
    (dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ)
    (dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ)
    (measurable_dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ).aestronglyMeasurable h₁₁ h₂₂ h₁₂ h₂₁
  exact hDomain.mono fun p hp => norm_dysonSteepPhaseCycle_le_pairings x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ
    hW₁ hW₂ hZ₁ hZ₂ hp

theorem dysonSteepPhaseCycle_integrable_integral_le_square_product_pair_bound {L : ℝ}
    (hL : 0 ≤ L)
    (h₁₁ : Integrable (dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ) (μ₁.prod ν₁))
    (h₂₂ : Integrable (dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ) (μ₂.prod ν₂))
    (h₁₂ : Integrable (dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ) (μ₁.prod ν₂))
    (h₂₁ : Integrable (dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ) (μ₂.prod ν₁))
    (hB₁₁ : (∫ p,dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ p ∂μ₁.prod ν₁) ≤ L)
    (hB₂₂ : (∫ p,dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ p ∂μ₂.prod ν₂) ≤ L)
    (hB₁₂ : (∫ p,dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ p ∂μ₁.prod ν₂) ≤ L)
    (hB₂₁ : (∫ p,dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ p ∂μ₂.prod ν₁) ≤ L) :
    Integrable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ∧
      (∫ p,‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂)) ≤ L^2 := by
  obtain ⟨hI,hB⟩ := dysonSteepPhaseCycle_integrable_integral_le_product_pair_integrals x t a b
    W₁ W₂ Z₁ Z₂ sₐ sᵦ hW₁ hW₂ hZ₁ hZ₂ μ₁ ν₁ μ₂ ν₂ hμ₁ hν₁ hμ₂ hν₂ h₁₁ h₂₂ h₁₂ h₂₁
  have hN₂₂ : 0 ≤ ∫ p,dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ p ∂μ₂.prod ν₂ :=
    integral_nonneg (dysonSteepPhaseWeightedPair_nonneg x t b a W₂ Z₂ sᵦ sₐ)
  have hN₂₁ : 0 ≤ ∫ p,dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ p ∂μ₂.prod ν₁ :=
    integral_nonneg (dysonSteepPhaseWeightedPair_nonneg x t b b W₂ Z₁ sᵦ sᵦ)
  have hFirst := mul_le_mul hB₁₁ hB₂₂ hN₂₂ hL
  have hSecond := mul_le_mul hB₁₂ hB₂₁ hN₂₁ hL
  exact ⟨hI,hB.trans (by nlinarith only [hFirst,hSecond])⟩

end
end
end AggarwalHuang
