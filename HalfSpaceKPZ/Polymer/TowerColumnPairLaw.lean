module

public import HalfSpaceKPZ.Polymer.TowerColumnExtension
public import HalfSpaceKPZ.Polymer.TowerRectanglePatternLaw
public import HalfSpaceKPZ.Polymer.TowerSeparatorExterior

/-! # The original and enlarged shapes have the same pair law on either side -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- Independent logarithmic weights of a common inverse-gamma shape. -/
@[expose] noncomputable def towerIidLogLaw (I : Type*) [Fintype I] (θ : ℝ) : Measure (I → ℝ) :=
  Measure.pi (fun _ ↦ (inverseGammaMeasure θ).map Real.log)

theorem logWeight_isProbability {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure ((inverseGammaMeasure θ).map Real.log) := by
  have := isProbabilityMeasure_inverseGammaMeasure hθ
  refine ⟨?_⟩
  rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem towerIidLogLaw_isProbability (I : Type*) [Fintype I] {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (towerIidLogLaw I θ) := by
  have := logWeight_isProbability hθ
  unfold towerIidLogLaw
  infer_instance

private theorem measurePreserving_towerIidLogLaw_reindex {I : Type*} [Fintype I] (e : I ≃ I) (θ : ℝ)
    (hθ : 0 < θ) : MeasurePreserving (fun p : I → ℝ ↦ p ∘ e) (towerIidLogLaw I θ) (towerIidLogLaw I θ) := by
  have := logWeight_isProbability hθ
  convert measurePreserving_piCongrLeft (fun _ ↦ (inverseGammaMeasure θ).map Real.log) e.symm using 1
  · funext w i
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ ↦ ℝ) w (e i)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  · rfl
  · rfl

theorem measurable_towerRectangleShape_expArray (m n : ℕ) :
    Measurable (fun w : TowerRectangleIndex m n → ℝ ↦ towerRectangleShape (expArray w)) := by
  exact measurable_fst.comp ((towerRectangleCoordinates m n).measurable.comp
    (measurePreserving_log_geometricRSKRectangle (m+1) (n+1)).measurable)

@[expose] noncomputable def appendLogColumn {m n : ℕ}
    (z : (TowerRectangleIndex m n → ℝ) × (Fin (m+1) → ℝ)) : TowerRectangleIndex m (n+1) → ℝ :=
  fun p ↦ Fin.lastCases (z.2 p.1) (fun j ↦ z.1 (p.1,j)) p.2

@[expose] noncomputable def prependLogColumn {m n : ℕ}
    (z : (TowerRectangleIndex m n → ℝ) × (Fin (m+1) → ℝ)) : TowerRectangleIndex m (n+1) → ℝ :=
  fun p ↦ Fin.cases (z.2 p.1) (fun j ↦ z.1 (p.1,j)) p.2

theorem measurable_appendLogColumn (m n : ℕ) : Measurable (appendLogColumn (m := m) (n := n)) := by
  refine Measurable.of_eval fun ⟨i,j⟩ ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp only [appendLogColumn,Fin.lastCases_last]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [appendLogColumn,Fin.lastCases_castSucc]
    exact (measurable_pi_apply (i,k)).comp measurable_fst

theorem measurable_prependLogColumn (m n : ℕ) : Measurable (prependLogColumn (m := m) (n := n)) := by
  refine Measurable.of_eval fun ⟨i,j⟩ ↦ ?_
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [prependLogColumn,Fin.cases_zero]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [prependLogColumn,Fin.cases_succ]
    exact (measurable_pi_apply (i,k)).comp measurable_fst

theorem appendColumn_expArray {m n : ℕ}
    (z : (TowerRectangleIndex m n → ℝ) × (Fin (m+1) → ℝ)) :
    towerAppendColumn (expArray z.1) (expArray z.2) = expArray (appendLogColumn z) := by
  funext p
  rcases p with ⟨i,j⟩
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;>
    simp only [towerAppendColumn,appendLogColumn,expArray,Fin.lastCases_last,Fin.lastCases_castSucc]

theorem prependColumn_expArray {m n : ℕ}
    (z : (TowerRectangleIndex m n → ℝ) × (Fin (m+1) → ℝ)) :
    towerPrependColumn (expArray z.1) (expArray z.2) = expArray (prependLogColumn z) := by
  funext p
  rcases p with ⟨i,j⟩
  refine Fin.cases ?_ (fun k ↦ ?_) j <;>
    simp only [towerPrependColumn,prependLogColumn,expArray,Fin.cases_zero,Fin.cases_succ]

/-- Conditional on the original shape in the joint law, adjoining one
independent column has the same enlarged shape law on the left and right. -/
theorem towerColumnAppendPair_eq_prepend {m n : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ((towerIidLogLaw (TowerRectangleIndex m n) θ).prod (towerIidLogLaw (Fin (m+1)) θ)).map
      (fun z ↦ (towerRectangleShape (expArray z.1),
        towerRectangleShape (towerAppendColumn (expArray z.1) (expArray z.2)))) =
    ((towerIidLogLaw (TowerRectangleIndex m n) θ).prod (towerIidLogLaw (Fin (m+1)) θ)).map
      (fun z ↦ (towerRectangleShape (expArray z.1),
        towerRectangleShape (towerPrependColumn (expArray z.1) (expArray z.2)))) := by
  let e : TowerRectangleIndex m n ≃ TowerRectangleIndex m n := Fin.revPerm.prodCongr Fin.revPerm
  have := towerIidLogLaw_isProbability (TowerRectangleIndex m n) hθ
  have := towerIidLogLaw_isProbability (Fin (m+1)) hθ
  have hM := (measurePreserving_towerIidLogLaw_reindex e θ hθ).prod
    (measurePreserving_towerIidLogLaw_reindex (Fin.revPerm : Fin (m+1) ≃ Fin (m+1)) θ hθ)
  let S (z : (TowerRectangleIndex m n → ℝ) × (Fin (m+1) → ℝ)) :=
    (towerRectangleShape (expArray z.1),towerRectangleShape (towerPrependColumn (expArray z.1) (expArray z.2)))
  have mS : Measurable S := by
    unfold S
    simp_rw [prependColumn_expArray]
    exact ((measurable_towerRectangleShape_expArray m n).comp measurable_fst).prodMk
      ((measurable_towerRectangleShape_expArray m (n+1)).comp (measurable_prependLogColumn m n))
  change _ = Measure.map S _
  conv_rhs => rw [← hM.map_eq,Measure.map_map mS hM.measurable]
  apply Measure.map_congr
  apply ae_of_all
  intro z
  change (towerRectangleShape (expArray z.1),
      towerRectangleShape (towerAppendColumn (expArray z.1) (expArray z.2))) =
    (towerRectangleShape (towerRotateRectangle (expArray z.1)),
      towerRectangleShape (towerPrependColumn (towerRotateRectangle (expArray z.1)) (expArray z.2 ∘ Fin.rev)))
  rw [← towerRotateRectangle_appendColumn, towerRectangleShape_rotate, towerRectangleShape_rotate]

end HalfSpaceKPZ.Polymer
