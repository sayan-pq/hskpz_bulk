import AggarwalHuang.DysonContourArcs

/-!
# Bounds on measurable contour-integral pieces
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory

noncomputable section

theorem DysonContourArc.integrableOn_piece_and_norm_integral_le {a b c d V C : ℝ}
    (δ : DysonContourArc a b) (hac : a≤c) (hcd : c≤d) (hdb : d≤b)
    (hV : 0≤V) (hC : 0≤C) {G : ℂ → ℂ} (hG : Measurable G)
    (hVel : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc c d)), ‖δ.velocity q‖≤V)
    (hBound : ∀ q∈Ioc c d, ‖G (δ.path q)‖≤C) :
    IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc c d) ∧
      ‖∫ q in Ioc c d, δ.velocity q*G (δ.path q)‖≤V*C*(d-c) := by
  let ν := (volume : Measure ℝ).restrict (Ioc c d)
  have hab : a≤b := hac.trans (hcd.trans hdb)
  have hSubset : Ioc c d⊆Ioc a b := Ioc_subset_Ioc hac hdb
  have hVelI : Integrable δ.velocity ν :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 δ.intervalIntegrable_velocity).mono_set hSubset
  have hSubClosed : Ioc c d ⊆ Icc a b := fun q hq =>
    ⟨hac.trans hq.1.le, hq.2.trans hdb⟩
  have hPath : AEMeasurable δ.path ν :=
    ((δ.continuousOn_path.mono hSubClosed).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hMeas : AEStronglyMeasurable (fun q => δ.velocity q*G (δ.path q)) ν :=
    (hVelI.aestronglyMeasurable.aemeasurable.mul (hG.comp_aemeasurable hPath)).aestronglyMeasurable
  have hAE : ∀ᵐ q ∂ν, ‖δ.velocity q*G (δ.path q)‖≤V*C := by
    filter_upwards [hVel,ae_restrict_mem measurableSet_Ioc] with q hq hRange
    rw [norm_mul]
    exact mul_le_mul hq (hBound q hRange) (norm_nonneg _) hV
  have hCI : Integrable (fun _ : ℝ => V*C) ν :=
    integrableOn_const (μ:=volume) (s:=Ioc c d) (by simp)
  have hI : Integrable (fun q => δ.velocity q*G (δ.path q)) ν := hCI.mono' hMeas hAE
  refine ⟨hI,(norm_integral_le_of_norm_le hCI hAE).trans_eq ?_⟩
  change (∫ q in Ioc c d, (V*C:ℝ))=_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hcd,smul_eq_mul]
  ring

end
end AggarwalHuang
