import AggarwalHuang.DysonMixedAscentGraphCrossings

/-! # Quadratic phase curves have a null planar coincidence set -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem ae_pair_ne_of_quadratic_complex_phase (S₁ S₂ : ℝ → ℂ)
    (hS₁ : Measurable S₁) (hS₂ : Measurable S₂) (Φ : ℂ → ℂ) (c : ℂ)
    {κ : ℝ} (hκ : κ ≠ 0) (hPhase : ∀ r,Φ (S₂ r)=c+((κ*r^2:ℝ):ℂ)) :
    ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), S₁ p.1 ≠ S₂ p.2 := by
  let D := {p : ℝ × ℝ | S₁ p.1=S₂ p.2}
  have hD : MeasurableSet D := measurableSet_eq_fun (hS₁.comp measurable_fst) (hS₂.comp measurable_snd)
  have hZero : ((volume : Measure ℝ).prod volume) D=0 := by
    apply (Measure.measure_prod_null hD).mpr
    apply Filter.Eventually.of_forall
    intro r
    have hFiber := (finite_fibers_of_quadratic_complex_phase S₂ Φ c hκ hPhase (S₁ r)).countable
    have hEq : (Prod.mk r) ⁻¹' D={s : ℝ | S₂ s=S₁ r} := by
      ext s
      exact eq_comm
    change volume ((Prod.mk r) ⁻¹' D)=0
    rw [hEq]
    exact hFiber.measure_zero volume
  exact measure_eq_zero_iff_ae_notMem.mp hZero

end
end AggarwalHuang
