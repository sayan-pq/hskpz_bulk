import AggarwalHuang.DysonCombinedCapSourceReflection

namespace AggarwalHuang
open MeasureTheory Set
noncomputable section

theorem cap_product_second_negation_integrable_integral_norm
    (η : Measure ℝ) [SFinite η] (J : Set ℝ) (hJ : MeasurableSet J)
    (F Fm : ℝ×ℝ → ℂ)
    (hFm : Integrable Fm (η.prod (volume.restrict J)))
    (hF : AEStronglyMeasurable F (η.prod (volume.restrict ((fun r : ℝ => -r) ⁻¹' J))))
    (hNorm : ∀ᵐ p : ℝ×ℝ ∂η.prod (volume.restrict ((fun r : ℝ => -r) ⁻¹' J)),
      ‖F p‖=‖Fm (p.1,-p.2)‖) :
    Integrable F (η.prod (volume.restrict ((fun r : ℝ => -r) ⁻¹' J))) ∧
    (∫ p,‖F p‖ ∂η.prod (volume.restrict ((fun r : ℝ => -r) ⁻¹' J)))=
      ∫ p,‖Fm p‖ ∂η.prod (volume.restrict J) := by
  have hId : MeasurePreserving (id : ℝ → ℝ) η η := ⟨measurable_id,by simp⟩
  have hNeg := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage hJ
  have hMP := hId.prod hNeg
  have hComp : Integrable (fun p : ℝ×ℝ => Fm (p.1,-p.2))
      (η.prod (volume.restrict ((fun r : ℝ => -r) ⁻¹' J))) :=
    hMP.integrable_comp_of_integrable hFm
  have hI : Integrable F (η.prod (volume.restrict ((fun r : ℝ => -r) ⁻¹' J))) :=
    hComp.norm.mono' hF (hNorm.mono fun _ h => h.le)
  refine ⟨hI,(integral_congr_ae hNorm).trans ?_⟩
  have hEmb : MeasurableEmbedding (fun p : ℝ×ℝ => (p.1,-p.2)) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (Homeomorph.neg ℝ).toMeasurableEquiv).measurableEmbedding
  exact hMP.integral_comp hEmb (fun p => ‖Fm p‖)

end
end AggarwalHuang
