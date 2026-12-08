import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Indicator

/-! # Swapping a measurable planar integration region -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem integrableOn_swap_and_integral_norm_eq {T : Set (ℝ × ℝ)} (hT : MeasurableSet T)
    (F : ℝ × ℝ → ℂ)
    (hI : IntegrableOn (fun p => F p.swap) (Prod.swap ⁻¹' T) ((volume : Measure ℝ).prod volume)) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume))=
        ∫ p in Prod.swap ⁻¹' T,‖F p.swap‖ ∂((volume : Measure ℝ).prod volume) := by
  have hTS : MeasurableSet (Prod.swap ⁻¹' T) := hT.preimage measurable_swap
  have hInd : (Prod.swap ⁻¹' T).indicator (fun p => F p.swap)=fun p => T.indicator F p.swap := by
    funext p
    by_cases hp : p.swap ∈ T <;> simp only [indicator,mem_preimage,hp,↓reduceIte]
  have hGlobal := (integrable_indicator_iff hTS).mpr hI
  rw [hInd] at hGlobal
  have hBack := hGlobal.swap
  have hFinal : IntegrableOn F T ((volume : Measure ℝ).prod volume) := by
    apply (integrable_indicator_iff hT).mp
    simpa only [Function.comp_def, Prod.swap_swap] using hBack
  refine ⟨hFinal,?_⟩
  rw [←integral_indicator hT,←integral_indicator hTS]
  have hNormInd : (Prod.swap ⁻¹' T).indicator (fun p => ‖F p.swap‖)=
      fun p => T.indicator (fun q => ‖F q‖) p.swap := by
    funext p
    by_cases hp : p.swap ∈ T <;> simp only [indicator,mem_preimage,hp,↓reduceIte]
  rw [hNormInd]
  exact (integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (T.indicator (fun q => ‖F q‖))).symm

end
end AggarwalHuang
