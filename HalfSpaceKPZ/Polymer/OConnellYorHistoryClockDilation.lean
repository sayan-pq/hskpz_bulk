module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryLaw

/-! # Exact dilation of normalized OY jump clocks -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Multiply every internal jump clock by the same factor. -/
@[expose] def oyHistoryClockDilation {m : ℕ} {a b : OYParticleConfiguration m}
    (α : ℝ) (x : OYHistoryClock a b) : OYHistoryClock a b :=
  ⟨x.1,fun i ↦ α*x.2 i⟩

theorem measurable_oyHistoryClockDilation {m : ℕ} {a b : OYParticleConfiguration m} (α : ℝ) :
    Measurable (oyHistoryClockDilation (a := a) (b := b) α) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro p
  exact ((measurable_oyHistoryClock_mk a b p).comp
    (Measurable.of_eval (fun i ↦ measurable_const.mul (measurable_pi_apply i)))) hS

theorem oyPathTimes_dilation {k : ℕ} (α t : ℝ) (u : Fin k → ℝ) :
    oyPathTimes 0 (α*t) (fun i ↦ α*u i) = fun i ↦ α*oyPathTimes 0 t u i := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [oyPathTimes]
  · refine Fin.lastCases ?_ (fun q ↦ ?_) j
    · simp [oyPathTimes]
    · simp [oyPathTimes]

theorem oyJumpSimplex_preimage_dilation (k : ℕ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (fun u : Fin k → ℝ ↦ fun i ↦ α*u i) ⁻¹' oyJumpSimplex k 0 (α*t) = oyJumpSimplex k 0 t := by
  ext u
  simp only [Set.mem_preimage,oyJumpSimplex,mem_ofPred_eq,StrictMono,Set.mem_Ioo,
    mul_lt_mul_iff_of_pos_left hα,mul_pos_iff_of_pos_left hα]

private theorem map_volume_oyClockDilation (k : ℕ) {α : ℝ} (hα : 0 < α) :
    (volume : Measure (Fin k → ℝ)).map (fun u i ↦ α*u i) =
      ENNReal.ofReal ((α^k)⁻¹) • volume := by
  let f : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := α • LinearMap.id
  have hd : LinearMap.det f = α^k := by simp [f,LinearMap.det_smul]
  change Measure.map f volume = _
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (hd ▸ (pow_pos hα k).ne'),hd,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hα.le k))]

theorem map_restrict_oyJumpSimplex_dilation (k : ℕ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (volume.restrict (oyJumpSimplex k 0 t)).map (fun u i ↦ α*u i) =
      ENNReal.ofReal ((α^k)⁻¹) • volume.restrict (oyJumpSimplex k 0 (α*t)) := by
  let f (u : Fin k → ℝ) (i : Fin k) := α*u i
  have hm : Measurable f := Measurable.of_eval (fun i ↦ measurable_const.mul (measurable_pi_apply i))
  ext S hS
  rw [Measure.map_apply hm hS,Measure.restrict_apply (hm hS),smul_apply,Measure.restrict_apply hS]
  have hM : MeasurableSet (oyJumpSimplex k 0 (α*t)) := (isOpen_oyJumpSimplex _ _ _).measurableSet
  have hEq := congrArg (fun μ : Measure (Fin k → ℝ) ↦ μ (S ∩ oyJumpSimplex k 0 (α*t)))
    (map_volume_oyClockDilation k hα)
  change (Measure.map f volume) _ = _ at hEq
  rw [Measure.map_apply hm (hS.inter hM),smul_apply,preimage_inter,
    oyJumpSimplex_preimage_dilation k hα t] at hEq
  exact hEq

/-- Dilation changes the unnormalized history clock measure by the same
Jacobian on every legal history because every history has the same length. -/
theorem map_oyHistoryClockMeasure_dilation {m : ℕ} (a b : OYParticleConfiguration m)
    {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (oyHistoryClockMeasure a b 0 t).map (oyHistoryClockDilation α) =
      ENNReal.ofReal ((α^((∑ i, b.level i)-(∑ i, a.level i)))⁻¹) •
        oyHistoryClockMeasure a b 0 (α*t) := by
  let d := (∑ i, b.level i)-(∑ i, a.level i)
  let c := ENNReal.ofReal ((α^d)⁻¹)
  let g := oyHistoryClockDilation (a := a) (b := b) α
  have hm : Measurable g := measurable_oyHistoryClockDilation _
  ext S hS
  rw [Measure.map_apply hm hS,oyHistoryClockMeasure,sum_apply,
    smul_apply,oyHistoryClockMeasure,sum_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  let f (u : Fin p.length → ℝ) (i : Fin p.length) := α*u i
  have hf : Measurable f := Measurable.of_eval (fun i ↦ measurable_const.mul (measurable_pi_apply i))
  have hs := measurable_oyHistoryClock_mk a b p
  rw [Measure.map_apply hs (hm hS),Measure.map_apply hs hS]
  change _ = c * _
  rw [show c = ENNReal.ofReal ((α^p.length)⁻¹) by rw [p.length_eq_displacement]]
  have hEq := congrArg (fun μ : Measure (Fin p.length → ℝ) ↦
    μ ((fun u : Fin p.length → ℝ ↦ (⟨p,u⟩ : OYHistoryClock a b)) ⁻¹' S))
    (map_restrict_oyJumpSimplex_dilation p.length hα t)
  change (Measure.map f _ _) = _ at hEq
  rw [Measure.map_apply hf (hs hS),smul_apply] at hEq
  exact hEq

/-- Normalizing cancels that common Jacobian exactly. -/
theorem measurePreserving_oyHistoryClockLaw_dilation {m : ℕ} (a b : OYParticleConfiguration m)
    {α : ℝ} (hα : 0 < α) (t : ℝ) :
    MeasurePreserving (oyHistoryClockDilation α) (oyHistoryClockLaw a b 0 t)
      (oyHistoryClockLaw a b 0 (α*t)) := by
  let d := (∑ i, b.level i)-(∑ i, a.level i)
  let c := ENNReal.ofReal ((α^d)⁻¹)
  let μ := oyHistoryClockMeasure a b 0 t
  let ν := oyHistoryClockMeasure a b 0 (α*t)
  let F := oyHistoryClockDilation (a := a) (b := b) α
  have hm : Measurable F := measurable_oyHistoryClockDilation _
  have hMap : μ.map F = c • ν := map_oyHistoryClockMeasure_dilation a b hα t
  have hMass : μ univ = c * ν univ := by
    have h := congrArg (fun ρ : Measure (OYHistoryClock a b) ↦ ρ univ) hMap
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,smul_apply,smul_eq_mul] at h
    exact h
  have h0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hα _))).ne'
  have hTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨hm,?_⟩
  change Measure.map F ((μ univ)⁻¹ • μ) = (ν univ)⁻¹ • ν
  rw [Measure.map_smul _ hm.aemeasurable,hMap,smul_smul,hMass,ENNReal.mul_inv (Or.inl h0) (Or.inl hTop),
    mul_comm c⁻¹, mul_assoc,ENNReal.inv_mul_cancel h0 hTop,mul_one]

end HalfSpaceKPZ.Polymer
