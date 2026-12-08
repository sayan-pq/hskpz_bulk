import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fin.VecNotation

/-! # Genuine joint integrals on a three-by-three interval partition -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def threePieceIntervalLower (a c d : ℝ) : Fin 3 → ℝ := ![a,c,d]
def threePieceIntervalUpper (c d b : ℝ) : Fin 3 → ℝ := ![c,d,b]
def threePieceIntervalMeasure (a c d b : ℝ) (i : Fin 3) : Measure ℝ :=
  volume.restrict (Ioc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i))

instance threePieceIntervalMeasure_sfinite (a c d b : ℝ) (i : Fin 3) :
    SFinite (threePieceIntervalMeasure a c d b i) := by
  unfold threePieceIntervalMeasure
  infer_instance

theorem threePieceIntervalMeasure_sum {a c d b : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ∑ i : Fin 3,threePieceIntervalMeasure a c d b i=(volume : Measure ℝ).restrict (Ioc a b) := by
  rw [Fin.sum_univ_three]
  change volume.restrict (Ioc a c)+volume.restrict (Ioc c d)+volume.restrict (Ioc d b)=_
  rw [←Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,Ioc_union_Ioc_eq_Ioc hac hcd,
    ←Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,Ioc_union_Ioc_eq_Ioc (hac.trans hcd) hdb]

theorem integrable_integral_eq_nine_interval_pieces {a c d b A C D B : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hAC : A ≤ C) (hCD : C ≤ D) (hDB : D ≤ B)
    (K : ℝ×ℝ → ℂ) (F : (Fin 3×Fin 3) → ℝ×ℝ → ℂ)
    (hI : ∀ p,Integrable (F p) ((threePieceIntervalMeasure a c d b p.1).prod (threePieceIntervalMeasure A C D B p.2)))
    (hEq : ∀ p,K=ᵐ[(threePieceIntervalMeasure a c d b p.1).prod (threePieceIntervalMeasure A C D B p.2)] F p) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let ν := (volume : Measure ℝ).restrict (Ioc A B)
    Integrable K (μ.prod ν) ∧
      (∫ p,K p ∂μ.prod ν)=∑ i : Fin 3×Fin 3,∫ p,F i p ∂(threePieceIntervalMeasure a c d b i.1).prod (threePieceIntervalMeasure A C D B i.2) ∧
      (∫ p,‖K p‖ ∂μ.prod ν)=∑ i : Fin 3×Fin 3,∫ p,‖F i p‖ ∂(threePieceIntervalMeasure a c d b i.1).prod (threePieceIntervalMeasure A C D B i.2) := by
  intro μ ν
  let σ := fun p : Fin 3×Fin 3 => (threePieceIntervalMeasure a c d b p.1).prod (threePieceIntervalMeasure A C D B p.2)
  have hMeasure : μ.prod ν=∑ p : Fin 3×Fin 3,σ p := by
    rw [show μ=∑ i : Fin 3,threePieceIntervalMeasure a c d b i from (threePieceIntervalMeasure_sum hac hcd hdb).symm,
      show ν=∑ i : Fin 3,threePieceIntervalMeasure A C D B i from (threePieceIntervalMeasure_sum hAC hCD hDB).symm,
      ←Measure.sum_fintype,←Measure.sum_fintype,Measure.prod_sum,Measure.sum_fintype]
  have hKI (p : Fin 3×Fin 3) : Integrable K (σ p) := (hI p).congr (hEq p).symm
  have hTotal : Integrable K (μ.prod ν) := by
    rw [hMeasure]
    exact integrable_finsetSum_measure.mpr (fun p _ => hKI p)
  refine ⟨hTotal,?_,?_⟩
  · rw [hMeasure,integral_finsetSum_measure (fun p _ => hKI p)]
    apply Finset.sum_congr rfl
    intro p _
    exact integral_congr_ae (hEq p)
  · rw [hMeasure,integral_finsetSum_measure (fun p _ => (hKI p).norm)]
    apply Finset.sum_congr rfl
    intro p _
    exact integral_congr_ae ((hEq p).mono fun _ h => congrArg norm h)

end
end AggarwalHuang
