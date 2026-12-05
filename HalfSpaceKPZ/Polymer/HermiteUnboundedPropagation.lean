module

public import HalfSpaceKPZ.Polymer.HermiteWindowCutoff

/-! # Closed propagators for the unbounded Hermite observation chain -/

noncomputable section

public section

open MeasureTheory Real Set Matrix

namespace HalfSpaceKPZ.Polymer

/-- A labelled integral supported at one observation time reduces to its
one-dimensional spatial integral. -/
theorem integral_hermiteObservationMeasure_single {k : ℕ} (j : Fin (k+1))
    (f : Fin (k+1) × ℝ → ℝ) (hf : ∀ p, p.1 ≠ j → f p = 0) :
    ∫ p, f p ∂hermiteObservationMeasure k = ∫ x, f (j,x) := by
  classical
  let L : Set (Fin (k+1) × ℝ) := {j} ×ˢ univ
  have mL : MeasurableSet L := (measurableSet_singleton j).prod MeasurableSet.univ
  have hInd : L.indicator f = f := by
    funext p
    by_cases hj : p.1 = j
    · exact indicator_of_mem (by simpa [L] using hj) _
    · rw [indicator_of_notMem (show p ∉ L by simpa [L] using hj), hf p hj]
  nth_rw 1 [← hInd]
  rw [integral_indicator mL]
  unfold hermiteObservationMeasure
  change (∫ p, f p ∂((Measure.count.prod (volume : Measure ℝ)).restrict ({j} ×ˢ univ))) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
    show (Measure.count : Measure (Fin (k+1))) {j} = 1 by simp, one_smul, Measure.dirac_prod]
  exact (MeasurableEmbedding.prodMk_left j MeasurableEmbedding.id).integral_map f

/-- A successive-time propagation of length (m+1) can only connect
labels whose difference is exactly (m+1). -/
theorem kernelPropagation_labelledStepKernel_eq_zero {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Measure (Fin (k+1) × X)) (K : ℕ → X → X → ℝ)
    (m : ℕ) (p q : Fin (k+1) × X) (h : q.1.val ≠ p.1.val+m+1) :
    kernelPropagation μ (labelledStepKernel K) m p q = 0 := by
  induction m generalizing p q with
  | zero => exact ite_eq_right h
  | succ m ih =>
    change (∫ z, labelledStepKernel K p z * kernelPropagation μ (labelledStepKernel K) m z q ∂μ) = 0
    have hz (z : Fin (k+1) × X) :
        labelledStepKernel K p z * kernelPropagation μ (labelledStepKernel K) m z q = 0 := by
      by_cases hz : z.1.val = p.1.val+1
      · rw [ih z q (by omega), mul_zero]
      · rw [labelledStepKernel,ite_eq_right hz,zero_mul]
    simp only [hz,integral_zero]

section Times

variable {k : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t) (r : ℕ → Ioo (0:ℝ) 1)
  (hStep : ∀ p q : Fin (k+1), q.val = p.val+1 → -Real.log (r p.val) = t q-t p)

include ht hStep in
/-- Unbounded integration of a consecutive Mehler chain gives the Mehler
kernel for the elapsed time between its two labels. -/
theorem kernelPropagation_hermiteObservationMeasure_eq_mehler (m : ℕ)
    (p q : Fin (k+1) × ℝ) (h : q.1.val = p.1.val+m+1) :
    kernelPropagation (hermiteObservationMeasure k) (labelledStepKernel (ouMehlerPropagator r)) m p q =
      symmetricMehlerKernel (t q.1-t p.1) p.2 q.2 := by
  let K := ouMehlerPropagator r
  let μ := hermiteObservationMeasure k
  induction m generalizing p q with
  | zero =>
    change labelledStepKernel K p q = _
    rw [labelledStepKernel,ite_eq_left (by omega)]
    change symmetricMehlerKernel (-Real.log (r p.1.val)) p.2 q.2 = _
    rw [hStep p.1 q.1 (by omega)]
  | succ m ih =>
    have hq := q.1.isLt
    let j : Fin (k+1) := ⟨p.1.val+1, by omega⟩
    let f (z : Fin (k+1) × ℝ) := labelledStepKernel K p z * kernelPropagation μ (labelledStepKernel K) m z q
    change (∫ z, f z ∂hermiteObservationMeasure k) = _
    have hf (z : Fin (k+1) × ℝ) (hz : z.1 ≠ j) : f z = 0 := by
      have hn : z.1.val ≠ p.1.val+1 := fun he ↦ hz (Fin.ext he)
      simp only [f,labelledStepKernel,ite_eq_right hn,zero_mul]
    rw [integral_hermiteObservationMeasure_single j f hf]
    have hpz (z : ℝ) : f (j,z) =
        symmetricMehlerKernel (t j-t p.1) p.2 z*symmetricMehlerKernel (t q.1-t j) z q.2 := by
      have he : q.1.val = j.val+m+1 := by dsimp only [j]; omega
      simp only [f,labelledStepKernel,show j.val = p.1.val+1 from rfl,ite_true]
      rw [ih (j,z) q he]
      unfold K ouMehlerPropagator
      rw [hStep p.1 j rfl]
    simp_rw [hpz]
    rw [integral_symmetricMehlerKernel_mul
      (sub_pos.mpr (ht (show p.1 < j by show p.1.val < p.1.val+1; omega)))
      (sub_pos.mpr (ht (show j < q.1 by show p.1.val+1 < q.1.val; omega)))]
    congr 1
    ring

include ht hStep in
/-- The sum of positive-length propagators is the triangular Mehler term. -/
theorem propagationSum_hermiteObservationMeasure_eq_mehler (p q : Fin (k+1) × ℝ) :
    propagationSum (hermiteObservationMeasure k) (labelledStepKernel (ouMehlerPropagator r)) k p q =
      if p.1 < q.1 then symmetricMehlerKernel (t q.1-t p.1) p.2 q.2 else 0 := by
  unfold propagationSum
  by_cases hpq : p.1 < q.1
  · let m := q.1.val-p.1.val-1
    have hlt : p.1.val < q.1.val := hpq
    have hm : m ∈ Finset.range k := by rw [Finset.mem_range]; dsimp [m]; have := q.1.isLt; omega
    have he : q.1.val = p.1.val+m+1 := by dsimp [m]; omega
    rw [ite_eq_left hpq, Finset.sum_eq_single m]
    · exact kernelPropagation_hermiteObservationMeasure_eq_mehler t ht r hStep m p q he
    · intro j _ hj
      exact kernelPropagation_labelledStepKernel_eq_zero _ _ j p q (by omega)
    · exact fun hn ↦ (hn hm).elim
  · have hLe : q.1.val ≤ p.1.val := Nat.le_of_not_gt hpq
    rw [ite_eq_right hpq]
    exact Finset.sum_eq_zero fun j _ ↦
      kernelPropagation_labelledStepKernel_eq_zero _ _ j p q (by omega)

end Times

end HalfSpaceKPZ.Polymer
