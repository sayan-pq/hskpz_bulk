import AggarwalHuang.FiniteRelationCoupling
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite measure formulation of the quantitative Hall coupling
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal Classical

noncomputable section

private def weightedDiracMatrix {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (w : α → β → ℝ) : Measure (α × β) :=
  ∑ i, ∑ j, ENNReal.ofReal (w i j) • Measure.dirac (i,j)

private theorem weightedDiracMatrix_apply {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (w : α → β → ℝ) (hw : ∀ i j, 0 ≤ w i j) (S : Set (α × β)) :
    weightedDiracMatrix w S =
      ENNReal.ofReal (∑ i, ∑ j ∈ Finset.univ.filter (fun j => (i,j) ∈ S), w i j) := by
  have hS : MeasurableSet S := S.to_countable.measurableSet
  simp only [weightedDiracMatrix,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hS]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hw i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (i,j) ∈ S <;> simp [hj]
  · intro j _
    by_cases hj : (i,j) ∈ S <;> simp [hj,hw i j]

private theorem weightedDiracMatrix_fst {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (w : α → β → ℝ) (hw : ∀ i j, 0 ≤ w i j) (μ : ProbabilityMeasure α)
    (hRow : ∀ i, (∑ j, w i j)=μ.toMeasure.real {i}) :
    (weightedDiracMatrix w).fst = μ.toMeasure := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.fst_apply (measurableSet_singleton i), weightedDiracMatrix_apply w hw]
  have hI (l : α) : (∑ j ∈ Finset.univ.filter (fun j : β => (l,j) ∈ Prod.fst ⁻¹' {i}), w l j) =
      if l=i then μ.toMeasure.real {l} else 0 := by
    by_cases hl : l=i <;> simp [hl,hRow]
  simp_rw [hI]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ i)]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

private theorem weightedDiracMatrix_snd {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (w : α → β → ℝ) (hw : ∀ i j, 0 ≤ w i j) (ν : ProbabilityMeasure β)
    (hCol : ∀ j, (∑ i, w i j)=ν.toMeasure.real {j}) :
    (weightedDiracMatrix w).snd = ν.toMeasure := by
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.snd_apply (measurableSet_singleton j), weightedDiracMatrix_apply w hw]
  have hJ (i : α) : Finset.univ.filter (fun j' : β => (i,j') ∈ Prod.snd ⁻¹' {j}) = {j} := by
    ext z
    simp
  simp only [hJ,Finset.sum_singleton,hCol]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

set_option maxHeartbeats 500000 in
/-- Coupling two finite probability laws with a prescribed bound on
the failure of a bipartite relation. -/
theorem exists_finite_measure_coupling_of_Hall
    {α β : Type*} [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β)
    (R : α → β → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hHall : ∀ A : Finset α, μ.toMeasure.real A ≤
      ν.toMeasure.real {j | ∃ i ∈ A, R i j}+ε) :
    ∃ κ : ProbabilityMeasure (α × β),
      κ.toMeasure.fst=μ.toMeasure ∧ κ.toMeasure.snd=ν.toMeasure ∧
      ENNReal.ofReal (1-ε) ≤ κ.toMeasure {x | R x.1 x.2} := by
  let p (i : α) := μ.toMeasure.real {i}
  let q (j : β) := ν.toMeasure.real {j}
  have hP : (∑ i, p i)=1 := by
    rw [show (∑ i, p i)=μ.toMeasure.real (↑(Finset.univ : Finset α)) from sum_measureReal_singleton _]
    simp [measureReal_def]
  have hQ : (∑ j, q j)=1 := by
    rw [show (∑ j, q j)=ν.toMeasure.real (↑(Finset.univ : Finset β)) from sum_measureReal_singleton _]
    simp [measureReal_def]
  have hFinite (A : Finset α) :
      (∑ i ∈ A, p i) ≤ (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ A, R i j), q j)+ε := by
    have hA : (↑(Finset.univ.filter (fun j => ∃ i ∈ A, R i j)) : Set β) =
        {j | ∃ i ∈ A, R i j} := by ext j; simp
    rw [sum_measureReal_singleton,sum_measureReal_singleton,hA]
    exact hHall A
  obtain ⟨w,hw,hRow,hCol,hGood⟩ := exists_finite_coupling_of_Hall R p q
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hε hP hQ hFinite
  let κ := weightedDiracMatrix w
  have hValue := weightedDiracMatrix_apply w hw
  have hMass : κ univ = 1 := by
    rw [hValue]
    simp only [mem_univ,Finset.filter_true,hRow,hP,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure κ := ⟨hMass⟩
  refine ⟨⟨κ,inferInstance⟩,weightedDiracMatrix_fst w hw μ hRow,
    weightedDiracMatrix_snd w hw ν hCol,?_⟩
  change ENNReal.ofReal (1-ε) ≤ weightedDiracMatrix w {x | R x.1 x.2}
  rw [weightedDiracMatrix_apply w hw]
  exact ENNReal.ofReal_le_ofReal hGood

end
end AggarwalHuang
