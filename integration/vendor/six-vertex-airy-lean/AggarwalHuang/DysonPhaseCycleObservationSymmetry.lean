import AggarwalHuang.DysonSteepCycleProductMeasures

/-! # Observation-preserving symmetries of the genuine phase cycle -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem dysonSteepPhaseWeightedPair_integrable_swap {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hI : Integrable (dysonSteepPhaseWeightedPair x t a b W Z sW sZ) (μ.prod ν)) :
    Integrable (dysonSteepPhaseWeightedPair x t b a Z W sZ sW) (ν.prod μ) := by
  convert hI.swap using 1
  funext p
  exact (dysonSteepPhaseWeightedPair_swap x t a b W Z sW sZ p.swap).symm

theorem integral_dysonSteepPhaseWeightedPair_swap {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    (∫ p,dysonSteepPhaseWeightedPair x t b a Z W sZ sW p ∂ν.prod μ)=
      ∫ p,dysonSteepPhaseWeightedPair x t a b W Z sW sZ p ∂μ.prod ν := by
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p =>
    (dysonSteepPhaseWeightedPair_swap x t a b W Z sW sZ p).symm

theorem dysonSteepPhaseWeightedPair_reverse_bound {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] {L : ℝ}
    (h : Integrable (dysonSteepPhaseWeightedPair x t a b W Z sW sZ) (μ.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t a b W Z sW sZ p ∂μ.prod ν) ≤ L) :
    Integrable (dysonSteepPhaseWeightedPair x t b a Z W sZ sW) (ν.prod μ) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t b a Z W sZ sW p ∂ν.prod μ) ≤ L := by
  exact ⟨dysonSteepPhaseWeightedPair_integrable_swap x t a b W Z sW sZ μ ν h.1,
    (integral_dysonSteepPhaseWeightedPair_swap x t a b W Z sW sZ μ ν).trans_le h.2⟩

theorem dysonSteepPhaseCycle_swap_observations {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (p : (ℝ×ℝ)×(ℝ×ℝ)) :
    dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p=
      dysonSteepPhaseCycle x t b a W₂ W₁ Z₂ Z₁ sᵦ sₐ p.swap := by
  have hPhase :
      finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ p.1.1)+
        finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ p.2.1)-
        finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ p.1.2)-
        finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ p.2.2)=
      finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ p.2.1)+
        finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ p.1.1)-
        finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ p.2.2)-
        finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ p.1.2) := by ring
  unfold dysonSteepPhaseCycle dysonSteepPhaseCycleGradientFactor
  dsimp only [Prod.swap]
  rw [hPhase]
  ring

theorem dysonSteepPhaseCycle_integrable_swap_observations {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂]
    (hI : Integrable (dysonSteepPhaseCycle x t b a W₂ W₁ Z₂ Z₁ sᵦ sₐ)
      ((μ₂.prod ν₂).prod (μ₁.prod ν₁))) :
    Integrable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ)
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) := by
  convert hI.swap using 1
  funext p
  exact dysonSteepPhaseCycle_swap_observations x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p

theorem integral_norm_dysonSteepPhaseCycle_swap_observations {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂] :
    (∫ p,‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂))=
      ∫ p,‖dysonSteepPhaseCycle x t b a W₂ W₁ Z₂ Z₁ sᵦ sₐ p‖ ∂(μ₂.prod ν₂).prod (μ₁.prod ν₁) := by
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => congrArg norm
    (dysonSteepPhaseCycle_swap_observations x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p.swap)

end
end AggarwalHuang
