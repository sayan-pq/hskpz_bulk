import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Uniqueness of dominated invariant probabilities for positive dynamics
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem positive_lintegral_of_nonzero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hμ : μ ≠ 0) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hPos : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫⁻ x, f x ∂μ := by
  apply pos_iff_ne_zero.mpr
  intro h
  have h0 := (lintegral_eq_zero_iff hf).1 h
  have hFalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hPos,h0] with x hx h0
    simp [h0] at hx
  exact hμ (by simpa [ae_iff] using hFalse)

/-- If a kernel is positive on every non-null measurable target set,
then every nonzero measure absolutely continuous with respect to the
target makes a full-support step. -/
theorem measure_absolutelyContinuous_kernel_comp_of_positive
    {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) (μ : Measure X) (ν : Measure X) (hν : ν ≠ 0) (hAC : ν ≪ μ)
    (hPositive : ∀ s, MeasurableSet s → 0 < μ s → ∀ᵐ x ∂μ, 0 < κ x s) :
    μ ≪ (κ ∘ₘ ν) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  by_contra! h
  have hM := κ.measurable_coe hs
  have hh := hAC.ae_le (hPositive s hs (pos_iff_ne_zero.mpr h))
  have hp := positive_lintegral_of_nonzero ν hν hM hh
  rw [Measure.bind_apply hs κ.aemeasurable] at hs0
  exact hp.ne' hs0

/-- Strict positivity on all non-null target sets gives uniqueness among
absolutely continuous invariant probabilities. -/
theorem eq_of_invariant_of_positive {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : κ.Invariant μ) (hν : κ.Invariant ν) (hAC : ν ≪ μ)
    (hPositive : ∀ s, MeasurableSet s → 0 < μ s → ∀ᵐ x ∂μ, 0 < κ x s) :
    ν = μ := by
  by_contra hne
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
  let J := μ.restrict s + ν.restrict sᶜ
  have hJμ : J ≤ μ := by
    calc
      _ ≤ μ.restrict s + μ.restrict sᶜ := add_le_add le_rfl hs.ge_on_compl
      _ = _ := Measure.restrict_add_restrict_compl hs.measurableSet
  have hJν : J ≤ ν := by
    calc
      _ ≤ ν.restrict s + ν.restrict sᶜ := add_le_add hs.le_on le_rfl
      _ = _ := Measure.restrict_add_restrict_compl hs.measurableSet
  have hMax (τ : Measure X) (hτμ : τ ≤ μ) (hτν : τ ≤ ν) : τ ≤ J := by
    calc
      τ = τ.restrict s + τ.restrict sᶜ :=
        (Measure.restrict_add_restrict_compl hs.measurableSet).symm
      _ ≤ J := add_le_add (Measure.restrict_mono Subset.rfl hτμ)
        (Measure.restrict_mono Subset.rfl hτν)
  let μ' := μ-J
  let ν' := ν-J
  letI : IsFiniteMeasure J := isFiniteMeasure_of_le _ hJμ
  have hJsum₁ : μ' + J = μ := Measure.sub_add_cancel_of_le hJμ
  have hJsum₂ : ν' + J = ν := Measure.sub_add_cancel_of_le hJν
  have hJmass : J univ < 1 := by
    have hj : J univ ≤ 1 := (hJμ univ).trans_eq measure_univ
    by_contra! hh
    have he : J univ = 1 := hj.antisymm hh
    have heμ : J = μ := Measure.eq_of_le_of_measure_univ_eq hJμ (he.trans measure_univ.symm)
    have heν : J = ν := Measure.eq_of_le_of_measure_univ_eq hJν (he.trans measure_univ.symm)
    exact hne (heν.symm.trans heμ)
  have hμ' : μ' ≠ 0 := by
    have hM : μ' univ ≠ 0 := by
      change (μ-J) univ ≠ 0
      rw [Measure.sub_apply MeasurableSet.univ hJμ, measure_univ]
      exact tsub_pos_of_lt hJmass |>.ne'
    exact fun h => hM (by simp [h])
  have hν' : ν' ≠ 0 := by
    have hM : ν' univ ≠ 0 := by
      change (ν-J) univ ≠ 0
      rw [Measure.sub_apply MeasurableSet.univ hJν, measure_univ]
      exact tsub_pos_of_lt hJmass |>.ne'
    exact fun h => hM (by simp [h])
  have hCμ : (κ ∘ₘ μ') + (κ ∘ₘ J) = μ := by rw [← Measure.comp_add,hJsum₁,hμ.def]
  have hCν : (κ ∘ₘ ν') + (κ ∘ₘ J) = ν := by rw [← Measure.comp_add,hJsum₂,hν.def]
  have hCJ : κ ∘ₘ J ≤ J := hMax _ (hCμ ▸ Measure.le_add_left le_rfl)
    (hCν ▸ Measure.le_add_left le_rfl)
  have hCJm : (κ ∘ₘ J) univ = J univ := by
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    simp
  have hJInv : κ ∘ₘ J = J := Measure.eq_of_le_of_measure_univ_eq hCJ hCJm
  rw [hJInv] at hCμ hCν
  have hμInv : κ ∘ₘ μ' = μ' := by
    ext t ht
    have he := congrArg (fun m : Measure X => m t) (hCμ.trans hJsum₁.symm)
    simpa only [Measure.add_apply, ENNReal.add_left_inj (measure_ne_top J t)] using he
  have hνInv : κ ∘ₘ ν' = ν' := by
    ext t ht
    have he := congrArg (fun m : Measure X => m t) (hCν.trans hJsum₂.symm)
    simpa only [Measure.add_apply, ENNReal.add_left_inj (measure_ne_top J t)] using he
  have hACμ : μ' ≪ μ := Measure.absolutelyContinuous_of_le Measure.sub_le
  have hACν : ν' ≪ μ := (Measure.absolutelyContinuous_of_le Measure.sub_le).trans hAC
  have hPosμ := measure_absolutelyContinuous_kernel_comp_of_positive κ μ μ' hμ' hACμ hPositive
  have hPosν := measure_absolutelyContinuous_kernel_comp_of_positive κ μ ν' hν' hACν hPositive
  rw [hμInv] at hPosμ
  rw [hνInv] at hPosν
  have hS : μ' s = 0 := by
    rw [show μ' = μ-J from rfl,Measure.sub_apply hs.measurableSet hJμ,tsub_eq_zero_iff_le]
    simp only [J,Measure.add_apply,Measure.restrict_apply hs.measurableSet,Set.inter_self,
      Set.inter_compl_self,measure_empty,add_zero,le_rfl]
  have hSc : ν' sᶜ = 0 := by
    rw [show ν' = ν-J from rfl,Measure.sub_apply hs.measurableSet.compl hJν,tsub_eq_zero_iff_le]
    simp only [J,Measure.add_apply,Measure.restrict_apply hs.measurableSet.compl,Set.inter_self,
      Set.compl_inter_self,measure_empty,zero_add,le_rfl]
  have he := measure_add_measure_compl (μ := μ) hs.measurableSet
  rw [hPosμ hS,hPosν hSc,zero_add,measure_univ] at he
  exact zero_ne_one he


end
end AggarwalHuang
