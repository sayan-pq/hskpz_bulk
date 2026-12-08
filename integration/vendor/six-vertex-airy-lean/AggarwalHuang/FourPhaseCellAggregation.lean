import AggarwalHuang.FourPoleBoxAmbientIntegral
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Abel

/-! # Summing all sixteen local and exterior phase cells -/

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

abbrev FourPhaseMask := (Bool × Bool) × (Bool × Bool)

def phaseCellMarginal (μ ν : Measure ℝ) (b : Bool) : Measure ℝ :=
  if b then μ else ν

def fourPhaseCellMeasure (μ ν : Measure ℝ) (b : FourPhaseMask) : Measure FourPoleBoxPoint :=
  ((phaseCellMarginal μ ν b.1.1).prod (phaseCellMarginal μ ν b.1.2)).prod
    ((phaseCellMarginal μ ν b.2.1).prod (phaseCellMarginal μ ν b.2.2))

theorem fourPhaseMeasure_eq_sum_cells (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    ((μ+ν).prod (μ+ν)).prod ((μ+ν).prod (μ+ν)) =
      ∑ b : FourPhaseMask, fourPhaseCellMeasure μ ν b := by
  simp only [FourPhaseMask, Fintype.sum_prod_type, Fintype.sum_bool, fourPhaseCellMeasure,
    phaseCellMarginal, Bool.false_eq_true, ↓reduceIte, Measure.prod_add, Measure.add_prod]
  abel

theorem fourPhase_integrable_integral_norm_le_sum
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (F : FourPoleBoxPoint → 𝔼) (B : FourPhaseMask → ℝ)
    (hI : ∀ b, Integrable F (fourPhaseCellMeasure μ ν b))
    (hB : ∀ b, (∫ p, ‖F p‖ ∂fourPhaseCellMeasure μ ν b) ≤ B b) :
    Integrable F (((μ+ν).prod (μ+ν)).prod ((μ+ν).prod (μ+ν))) ∧
      (∫ p, ‖F p‖ ∂((μ+ν).prod (μ+ν)).prod ((μ+ν).prod (μ+ν))) ≤ ∑ b, B b := by
  rw [fourPhaseMeasure_eq_sum_cells]
  refine ⟨integrable_finsetSum_measure.mpr (fun b _ => hI b), ?_⟩
  rw [integral_finsetSum_measure (fun b _ => (hI b).norm)]
  exact Finset.sum_le_sum fun b _ => hB b

theorem fourPhase_integrable_integral_norm_le_sixteen
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (F : FourPoleBoxPoint → 𝔼) {B : ℝ}
    (hI : ∀ b, Integrable F (fourPhaseCellMeasure μ ν b))
    (hB : ∀ b, (∫ p, ‖F p‖ ∂fourPhaseCellMeasure μ ν b) ≤ B) :
    Integrable F (((μ+ν).prod (μ+ν)).prod ((μ+ν).prod (μ+ν))) ∧
      (∫ p, ‖F p‖ ∂((μ+ν).prod (μ+ν)).prod ((μ+ν).prod (μ+ν))) ≤ 16*B := by
  simpa [FourPhaseMask, Fintype.card_prod] using
    fourPhase_integrable_integral_norm_le_sum μ ν F (fun _ => B) hI hB

theorem positivePhaseMeasure_eq_local_add_far {Q : ℝ} (hQ : 0 ≤ Q) :
    (volume : Measure ℝ).restrict (Ioi 0) =
      volume.restrict (Ioo 0 Q) + volume.restrict (Ioi Q) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  rw [←Measure.restrict_union]
  · rw [Ioc_union_Ioi_eq_Ioi hQ]
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂
  · exact measurableSet_Ioi

theorem fourPositivePhase_integrable_integral_norm_le_sixteen
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {Q B : ℝ} (hQ : 0 ≤ Q) (F : FourPoleBoxPoint → 𝔼)
    (hI : ∀ b, Integrable F (fourPhaseCellMeasure
      (volume.restrict (Ioo 0 Q)) (volume.restrict (Ioi Q)) b))
    (hB : ∀ b, (∫ p, ‖F p‖ ∂fourPhaseCellMeasure
      (volume.restrict (Ioo 0 Q)) (volume.restrict (Ioi Q)) b) ≤ B) :
    IntegrableOn F ((Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) fourPoleRealVolume ∧
      (∫ p in (Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0), ‖F p‖ ∂fourPoleRealVolume) ≤ 16*B := by
  have h := fourPhase_integrable_integral_norm_le_sixteen
    (volume.restrict (Ioo 0 Q)) (volume.restrict (Ioi Q)) F hI hB
  rw [←positivePhaseMeasure_eq_local_add_far hQ] at h
  simpa only [IntegrableOn, fourPoleRealVolume, Measure.prod_restrict] using h

end
end AggarwalHuang
