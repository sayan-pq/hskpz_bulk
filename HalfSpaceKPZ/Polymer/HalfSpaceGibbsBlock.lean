module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsArrayLaw
public import HalfSpaceKPZ.Polymer.AnchorConditionalDensity

/-! # Conditioning on any exterior set of the finite log-gamma array -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem grskTriangleLogDensity_pos (T : ℕ) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :
    0 < grskTrapezoidLogOutputDensity (T := (T:ℤ)) (m := 0) le_rfl (Int.natCast_nonneg T) θ α x := by
  unfold grskTrapezoidLogOutputDensity grskTrapezoidOutputDensity
  apply ENNReal.ofReal_pos.mpr
  refine mul_pos (Finset.prod_pos (fun p _ ↦ ?_)) (Real.exp_pos _)
  exact div_pos (Real.rpow_pos_of_pos (grskSymmetricScale_pos p.val) _)
    (Real.Gamma_pos_of_pos (grskSymmetricShape_pos hθ hα p.val))

set_option maxHeartbeats 800000 in
/-- The conditional law in the complement of an exterior subset is the
normalized density obtained by holding the exterior values fixed. -/
theorem exists_halfSpaceGibbsArray_blockKernel (T : ℕ) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (P : GRSKTrapezoidLowerIndex (T:ℤ) 0 → Prop) [DecidablePred P] :
    let I := GRSKTrapezoidLowerIndex (T:ℤ) 0
    let E := {i : I // P i} → ℝ
    let V := {i : I // ¬ P i} → ℝ
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) P
    let f := grskTrapezoidLogOutputDensity (T := (T:ℤ)) (m := 0) le_rfl (Int.natCast_nonneg T) θ α ∘ e.symm
    let ρ := (environmentLaw θ).map (e ∘ halfSpaceGibbsArray T θ α)
    ∃ κ : Kernel E V, IsMarkovKernel κ ∧ ρ = ρ.fst.compProd κ ∧
      ∀ᵐ x ∂ρ.fst, κ x = (volume : Measure V).withDensity
        (fun y ↦ (anchorFiberMass (volume : Measure V) f x)⁻¹*f (x,y)) := by
  intro I E V e f ρ
  let μ := (volume : Measure E)
  let ν := (volume : Measure V)
  let g := grskTrapezoidLogOutputDensity (T := (T:ℤ)) (m := 0) le_rfl (Int.natCast_nonneg T) θ α
  have mg : Measurable g := measurable_grskTrapezoidLogOutputDensity _ _ _ _
  have mf : Measurable f := mg.comp e.symm.measurable
  have hPos (x : E × V) : 0 < f x := grskTriangleLogDensity_pos T hθ hα _
  have hMP : MeasurePreserving e volume (μ.prod ν) := volume_preserving_piEquivPiSubtypeProd (fun _ : I ↦ ℝ) P
  have mA : Measurable (halfSpaceGibbsArray T θ α) := by
    apply (measurePreserving_log_grskReflectedTrapezoid (T:ℤ) 0).measurable.comp
    apply Measurable.of_eval
    intro i
    unfold halfSpaceGibbsArrayInput
    apply Measurable.log
    apply Measurable.const_mul
    unfold halfWeights
    split_ifs
    · exact measurable_environment_bulkWeight _
    · exact measurable_environment_boundaryWeight _ _ _
    · exact measurable_const
  have hρ : ρ = (μ.prod ν).withDensity f := by
    change (environmentLaw θ).map (e ∘ halfSpaceGibbsArray T θ α) = _
    rw [← Measure.map_map e.measurable mA,map_halfSpaceGibbsArray_eq_density T hθ hα]
    change (volume.withDensity g).map e = _
    have he : g = f ∘ e := by
      funext x
      change g x = g (e.symm (e x))
      rw [e.symm_apply_apply]
    rw [he]
    exact map_withDensity_of_comp hMP f mf
  have hρ' : ρ = (μ.prod ν).withDensity (fun z ↦ (1:ℝ≥0∞)*f z) := by simpa only [one_mul] using hρ
  let : IsProbabilityMeasure (environmentLaw θ) := isProbabilityMeasure_environmentLaw hθ
  have hFinite : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  let : IsFiniteMeasure ((μ.prod ν).withDensity (fun z ↦ (1:ℝ≥0∞)*f z)) := hρ' ▸ hFinite
  have hGood := ae_anchorFiberMass_good ν μ mf hPos measurable_const (fun _ ↦ zero_lt_one (α := ℝ≥0∞))
  let κ := anchorPatternKernel ν f mf (0:V)
  refine ⟨κ,inferInstance,?_,?_⟩
  · rw [hρ']
    exact withDensity_eq_compProd_anchorPattern ν μ f mf 0 hGood (fun _ ↦ 1) measurable_const
  · have hAbs : ρ.fst ≪ μ := by
      rw [hρ',fst_withDensity_anchorFiber ν μ f mf (fun _ ↦ 1) measurable_const]
      exact withDensity_absolutelyContinuous _ _
    exact hAbs.ae_le (hGood.mono fun x hx ↦ anchorPatternKernel_apply ν f mf 0 hx)

end HalfSpaceKPZ.Polymer
