import AggarwalHuang.DysonPhaseCycleObservationSymmetry
import AggarwalHuang.FourPhaseCellAggregation

/-! # Observation exchange on local and exterior phase cells -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

instance phaseCellMarginal_sfinite (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (b : Bool) :
    SFinite (phaseCellMarginal μ ν b) := by
  cases b <;> simp only [phaseCellMarginal,Bool.false_eq_true,↓reduceIte] <;> infer_instance

theorem dysonSteepPhaseCycle_observation_cell_bound {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (mask : FourPhaseMask) {L : ℝ}
    (h : Integrable (dysonSteepPhaseCycle x t b a W₂ W₁ Z₂ Z₁ sᵦ sₐ)
        (fourPhaseCellMeasure μ ν mask.swap) ∧
      (∫ p,‖dysonSteepPhaseCycle x t b a W₂ W₁ Z₂ Z₁ sᵦ sₐ p‖
        ∂fourPhaseCellMeasure μ ν mask.swap) ≤ L) :
    Integrable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ)
        (fourPhaseCellMeasure μ ν mask) ∧
      (∫ p,‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖
        ∂fourPhaseCellMeasure μ ν mask) ≤ L := by
  have hMP : MeasurePreserving (MeasurableEquiv.prodComm : FourPoleBoxPoint ≃ᵐ FourPoleBoxPoint) (fourPhaseCellMeasure μ ν mask)
      (fourPhaseCellMeasure μ ν mask.swap) := Measure.measurePreserving_swap
  have hEq : dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ=
      (fun p => dysonSteepPhaseCycle x t b a W₂ W₁ Z₂ Z₁ sᵦ sₐ (Prod.swap p)) :=
    funext (dysonSteepPhaseCycle_swap_observations x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ)
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact hMP.integrable_comp_of_integrable h.1
  · have hIntegral := integral_norm_dysonSteepPhaseCycle_swap_observations x t a b
      W₁ W₂ Z₁ Z₂ sₐ sᵦ (phaseCellMarginal μ ν mask.1.1) (phaseCellMarginal μ ν mask.1.2)
      (phaseCellMarginal μ ν mask.2.1) (phaseCellMarginal μ ν mask.2.2)
    exact hIntegral.trans_le h.2


theorem fourPhase_larger_cutoff_integrable_integral_norm_le {ε Q : ℝ} (hCut : ε ≤ Q)
    {F : FourPoleBoxPoint → ℂ}
    (hI : Integrable F (((volume : Measure ℝ).restrict (Ioi ε)).prod (volume.restrict (Ioi ε)) |>.prod
      ((volume.restrict (Ioi ε)).prod (volume.restrict (Ioi ε))))) :
    Integrable F (((volume : Measure ℝ).restrict (Ioi Q)).prod (volume.restrict (Ioi Q)) |>.prod
      ((volume.restrict (Ioi Q)).prod (volume.restrict (Ioi Q)))) ∧
    (∫ p,‖F p‖ ∂(((volume : Measure ℝ).restrict (Ioi Q)).prod (volume.restrict (Ioi Q)) |>.prod
      ((volume.restrict (Ioi Q)).prod (volume.restrict (Ioi Q))))) ≤
    (∫ p,‖F p‖ ∂(((volume : Measure ℝ).restrict (Ioi ε)).prod (volume.restrict (Ioi ε)) |>.prod
      ((volume.restrict (Ioi ε)).prod (volume.restrict (Ioi ε))))) := by
  have hSmall : IntegrableOn F ((Ioi ε ×ˢ Ioi ε) ×ˢ (Ioi ε ×ˢ Ioi ε)) fourPoleRealVolume := by
    simpa only [IntegrableOn,fourPoleRealVolume,Measure.prod_restrict] using hI
  have hSub : ((Ioi Q ×ˢ Ioi Q) ×ˢ (Ioi Q ×ˢ Ioi Q)) ⊆
      ((Ioi ε ×ˢ Ioi ε) ×ˢ (Ioi ε ×ˢ Ioi ε)) := fun p hp =>
    ⟨⟨hCut.trans_lt hp.1.1,hCut.trans_lt hp.1.2⟩,⟨hCut.trans_lt hp.2.1,hCut.trans_lt hp.2.2⟩⟩
  have hLarge := hSmall.mono_set hSub
  have hBound := setIntegral_mono_set hSmall.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hSub)
  constructor
  · simpa only [IntegrableOn,fourPoleRealVolume,Measure.prod_restrict] using hLarge
  · simpa only [fourPoleRealVolume,Measure.prod_restrict] using hBound

end
end AggarwalHuang
