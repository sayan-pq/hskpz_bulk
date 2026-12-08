import AggarwalHuang.AiryKernelApproximation
import SixVertexJams.AiryFredholmBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.Matrix

/-!
# Fredholm coefficients for the finite Airy kernels

A tuple of points in the cells maps to a tuple of cell labels. Integrating
its matrix determinant recovers the corresponding finite-matrix coefficient.
-/

namespace AggarwalHuang.AiryCells

open MeasureTheory Set Filter SixVertexJams Airy
open scoped ENNReal Topology BigOperators

noncomputable section

def kernelTupleDet (s : ℝ) (n k : ℕ) (z : Fin k → ℝ) : ℝ :=
  Matrix.det (fun i j : Fin k => kernel s n (z i) (z j))

def shiftedAiryTupleDet (s : ℝ) (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  Matrix.det (fun i j : Fin k => airyKernel (s + z i) (s + z j))

private theorem measurable_det_of_entries {α : Type*} [MeasurableSpace α] {k : ℕ}
    (f : α → Matrix (Fin k) (Fin k) ℝ) (hf : ∀ i j, Measurable (fun x => f x i j)) :
    Measurable (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  change Measurable (fun x : α => ∏ j, f x (σ j) j)
  exact Finset.measurable_fun_prod Finset.univ fun j _ => hf (σ j) j

theorem measurable_kernelTupleDet (s : ℝ) (n k : ℕ) : Measurable (kernelTupleDet s n k) := by
  apply measurable_det_of_entries
  intro i j
  change Measurable ((fun z : ℝ × ℝ => kernel s n z.1 z.2) ∘ fun z : Fin k → ℝ => (z i, z j))
  exact (measurable_kernel s n).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

theorem measurable_shiftedAiryTupleDet (s : ℝ) (k : ℕ) : Measurable (shiftedAiryTupleDet s k) := by
  apply measurable_det_of_entries
  intro i j
  change Measurable ((fun z : ℝ × ℝ => airyKernel (s + z.1) (s + z.2)) ∘ fun z : Fin k → ℝ => (z i, z j))
  exact (continuous_shiftedKernel s).measurable.comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

def halfLineVolume : Measure ℝ := volume.restrict (Ioi 0)

theorem halfLineVolume_def : halfLineVolume = volume.restrict (Ioi 0) := rfl

instance : SigmaFinite halfLineVolume := by unfold halfLineVolume; infer_instance

def tupleHalfLineVolume (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi (fun _ => halfLineVolume)

private def weightedCellCount (n : ℕ) : Measure (Fin (cellCount n)) :=
  ENNReal.ofReal (cellWidth n) • Measure.count

private theorem weightedCellCount_ne_top (n : ℕ) : weightedCellCount n univ < ∞ := by
  unfold weightedCellCount
  rw [Measure.smul_apply, ← Finset.coe_univ, Measure.count_apply_finset]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)

private instance (n : ℕ) : IsFiniteMeasure (weightedCellCount n) := ⟨weightedCellCount_ne_top n⟩

private theorem weightedCellPi_apply_singleton (n k : ℕ) (z : Fin k → Fin (cellCount n)) :
    (Measure.pi (fun _ : Fin k => weightedCellCount n)).real {z} = cellWidth n ^ k := by
  have he : ({z} : Set (Fin k → Fin (cellCount n))) = univ.pi (fun i => {z i}) := by
    ext f
    simp only [mem_singleton_iff, mem_univ_pi, funext_iff]
  rw [measureReal_def, he, Measure.pi_pi]
  simp only [weightedCellCount, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
    Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (cellWidth_pos n).le]

private theorem integral_weightedCellPi (n k : ℕ) (f : (Fin k → Fin (cellCount n)) → ℝ) :
    (∫ z, f z ∂Measure.pi (fun _ : Fin k => weightedCellCount n)) =
      cellWidth n ^ k * ∑ z, f z := by
  let μ := Measure.pi (fun _ : Fin k => weightedCellCount n)
  have hfm : Measurable f := measurable_of_countable _
  have hInt : Integrable f μ := by
    refine (integrable_const (∑ z, |f z|)).mono' hfm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun x _ => abs_nonneg (f x)) (Finset.mem_univ z)
  rw [integral_fintype hInt]
  simp only [μ, weightedCellPi_apply_singleton, smul_eq_mul, Finset.mul_sum]

theorem integral_kernelTupleDet (s : ℝ) (n k : ℕ) :
    (∫ z, kernelTupleDet s n k z ∂tupleHalfLineVolume k) =
      ∑ z : Fin k → Fin (cellCount n), ((gram s n).submatrix z z).det := by
  classical
  let B := univ.pi fun _ : Fin k => inside n
  let ν := Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (inside n))
  let ω := Measure.pi (fun _ : Fin k => weightedCellCount n)
  let E (z : Fin k → ℝ) (i : Fin k) := cellIndex n (z i)
  let F (z : Fin k → Fin (cellCount n)) := ((gram s n).submatrix z z).det
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_inside n
  have hRestrict : (tupleHalfLineVolume k).restrict B = ν := by
    have h1 : halfLineVolume.restrict (inside n) = volume.restrict (inside n) := by
      rw [halfLineVolume_def, Measure.restrict_restrict (measurableSet_inside n),
        inter_eq_left.mpr (show inside n ⊆ Ioi (0 : ℝ) from Ioc_subset_Ioi_self)]
    unfold tupleHalfLineVolume B
    rw [Measure.restrict_pi_pi]
    simp only [h1, ν]
  have hE : Measurable E := Measurable.of_eval fun i =>
    (measurable_cellIndex n).comp (measurable_pi_apply i)
  have hMap : ν.map E = ω := by
    have hσ : ∀ _ : Fin k,
        SigmaFinite (((volume : Measure ℝ).restrict (inside n)).map (cellIndex n)) := by
      intro _
      rw [map_cellIndex_restrict]
      exact (inferInstance : SigmaFinite (weightedCellCount n))
    have h := Measure.pi_map_pi (μ := fun _ : Fin k => (volume : Measure ℝ).restrict (inside n))
      (hμ := hσ) (f := fun _ => cellIndex n) (fun _ => (measurable_cellIndex n).aemeasurable)
    change ν.map E = Measure.pi (fun _ : Fin k =>
      ((volume : Measure ℝ).restrict (inside n)).map (cellIndex n)) at h
    simpa only [map_cellIndex_restrict] using! h
  have hSupp (z : Fin k → ℝ) (hz : z ∉ B) : kernelTupleDet s n k z = 0 := by
    have hz' : ¬ ∀ i, z i ∈ inside n := by simpa [B, mem_univ_pi] using hz
    obtain ⟨i, hi⟩ := not_forall.mp hz'
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    change kernel s n (z i) (z j) = 0
    rw [kernel, if_neg (fun h => hi h.1)]
  have hInd : B.indicator (kernelTupleDet s n k) = kernelTupleDet s n k := by
    ext z
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hSupp z hz]
  have hDet (z : Fin k → ℝ) (hz : z ∈ B) :
      kernelTupleDet s n k z = ((cellWidth n)⁻¹) ^ k * F (E z) := by
    have hMem : ∀ i, z i ∈ inside n := mem_univ_pi.mp hz
    have he : (fun i j : Fin k => kernel s n (z i) (z j)) =
        (cellWidth n)⁻¹ • (gram s n).submatrix (E z) (E z) := by
      ext i j
      change kernel s n (z i) (z j) = (cellWidth n)⁻¹ * gram s n (E z i) (E z j)
      rw [kernel, if_pos ⟨hMem i, hMem j⟩]
    rw [kernelTupleDet, he, Matrix.det_smul, Fintype.card_fin]
  have hA : ∀ᵐ z ∂ν, z ∈ B := hRestrict ▸ ae_restrict_mem hB
  rw [← hInd, integral_indicator hB, hRestrict]
  calc
    _ = ∫ z, ((cellWidth n)⁻¹) ^ k * F (E z) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hA] with z hz using hDet z hz
    _ = ((cellWidth n)⁻¹) ^ k * ∫ z, F z ∂ω := by
      rw [integral_const_mul, ← hMap,
        integral_map hE.aemeasurable (measurable_of_countable F).aestronglyMeasurable]
    _ = _ := by
      rw [show (∫ z, F z ∂ω) = cellWidth n ^ k * ∑ z, F z from integral_weightedCellPi n k F,
        inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (cellWidth_pos n).ne'), one_mul]

private theorem tupleDet_eq_zero_of_lt {n k : ℕ} (s : ℝ) (h : cellCount n < k)
    (z : Fin k → Fin (cellCount n)) : ((gram s n).submatrix z z).det = 0 := by
  have hN : ¬ Function.Injective z := by
    intro hInj
    have hle := Fintype.card_le_of_injective z hInj
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    exact h.not_ge hle
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hN
  exact Matrix.det_zero_of_row_eq hne (funext fun x => congrArg (fun v => gram s n v (z x)) hij)

/-- The Fredholm expansion of the compressed kernel is exactly a finite determinant. -/
theorem hasSum_integral_kernelTupleDet (s : ℝ) (n : ℕ) (v : ℝ) :
    HasSum (fun k => v ^ k / (k.factorial : ℝ) *
      ∫ z, kernelTupleDet s n k z ∂tupleHalfLineVolume k)
      (1 + v • gram s n).det := by
  rw [det_one_add_smul_eq_tupleDeterminants]
  simp_rw [← integral_kernelTupleDet s n]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have h : cellCount n < k := by simpa only [Fintype.card_fin, Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
  rw [integral_kernelTupleDet]
  simp_rw [tupleDet_eq_zero_of_lt s h, Finset.sum_const_zero, mul_zero]

theorem tupleHalfLineVolume_eq_restrict (k : ℕ) :
    tupleHalfLineVolume k = (Measure.pi (fun _ : Fin k => (volume : Measure ℝ))).restrict
      (univ.pi fun _ : Fin k => Ioi (0 : ℝ)) := by
  rw [Measure.restrict_pi_pi]
  rfl

private theorem norm_kernelTupleDet_le {c C : ℝ} (hC : 0 ≤ C)
    {F : ℝ → ℝ → ℝ} (hF : ∀ x y : ℝ, |F x y| ≤ C * Real.exp (-c * (x + y)))
    (k : ℕ) (z : Fin k → ℝ) :
    ‖Matrix.det (fun i j : Fin k => F (z i) (z j))‖ ≤
      (Real.sqrt k * C) ^ k * ∏ i, Real.exp (-2 * c * z i) := by
  have h := abs_det_le_of_product_bound (fun i j : Fin k => F (z i) (z j))
    (fun i => Real.exp (-c * z i)) (fun _ => Real.exp_pos _) hC (fun i j => by
      have hh := hF (z i) (z j)
      rw [mul_add, Real.exp_add, ← mul_assoc] at hh
      exact hh)
  have hEq (i : Fin k) : Real.exp (-c * z i) ^ 2 = Real.exp (-2 * c * z i) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [Real.norm_eq_abs, hEq] using h

private theorem integrable_kernelDet_envelope {c : ℝ} (hc : 0 < c) (C : ℝ) (k : ℕ) :
    Integrable (fun z : Fin k → ℝ => (Real.sqrt k * C) ^ k *
      ∏ i, Real.exp (-2 * c * z i)) (tupleHalfLineVolume k) := by
  have hf : Integrable (fun x => Real.exp (-2 * c * x)) halfLineVolume :=
    integrableOn_exp_mul_Ioi (show -2 * c < 0 by linarith) 0
  exact (Integrable.fin_nat_prod fun _ => hf).const_mul _

private theorem tupleDet_tendsto (s : ℝ) (k : ℕ) (z : Fin k → ℝ) (hz : ∀ i, 0 < z i) :
    Tendsto (fun n => kernelTupleDet s n k z) atTop (𝓝 (shiftedAiryTupleDet s k z)) := by
  have hMatrix :
      Tendsto (fun n => (fun i j : Fin k => kernel s n (z i) (z j) : Matrix (Fin k) (Fin k) ℝ))
        atTop (𝓝 (fun i j : Fin k => airyKernel (s + z i) (s + z j))) := by
    exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr fun j =>
      kernel_tendsto (s := s) (hz i) (hz j))
  have hD : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => M.det) := continuous_id.matrix_det
  exact hD.continuousAt.tendsto.comp hMatrix

/-- Every fixed coefficient converges to the corresponding true Airy coefficient. -/
theorem integral_kernelTupleDet_tendsto (s : ℝ) (k : ℕ) :
    Tendsto (fun n => ∫ z, kernelTupleDet s n k z ∂tupleHalfLineVolume k) atTop
      (𝓝 (∫ z, shiftedAiryTupleDet s k z ∂tupleHalfLineVolume k)) := by
  obtain ⟨c, C, hc, hC, _, hn⟩ := exists_kernel_uniform_exp_bound s
  let G (z : Fin k → ℝ) := (Real.sqrt k * C) ^ k * ∏ i, Real.exp (-2 * c * z i)
  have hPos : ∀ᵐ z ∂tupleHalfLineVolume k, ∀ i, 0 < z i := by
    rw [tupleHalfLineVolume_eq_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin k => measurableSet_Ioi)]
      with z hz
    exact mem_univ_pi.mp hz
  exact tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun n => (measurable_kernelTupleDet s n k).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun z => norm_kernelTupleDet_le hC (hn n) k z)
    (integrable_kernelDet_envelope hc C k)
    (hPos.mono fun z hz => tupleDet_tendsto s k z hz)

private theorem integral_kernelDet_envelope {c : ℝ} (hc : 0 < c) (C : ℝ) (k : ℕ) :
    (∫ z : Fin k → ℝ, (Real.sqrt k * C) ^ k * ∏ i, Real.exp (-2 * c * z i)
      ∂tupleHalfLineVolume k) = (Real.sqrt k * (C / (2 * c))) ^ k := by
  have hExp : (∫ x : ℝ, Real.exp (-2 * c * x) ∂halfLineVolume) = 1 / (2 * c) := by
    change (∫ x in Ioi (0 : ℝ), Real.exp (-2 * c * x)) = _
    rw [integral_exp_mul_Ioi (show -2 * c < 0 by linarith), mul_zero, Real.exp_zero]
    ring
  have hi : (∫ z : Fin k → ℝ, ∏ i, Real.exp (-2 * c * z i) ∂tupleHalfLineVolume k) =
      (∫ x : ℝ, Real.exp (-2 * c * x) ∂halfLineVolume) ^ Fintype.card (Fin k) :=
    integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (-2 * c * x))
  rw [integral_const_mul, hi, Fintype.card_fin, hExp, ← mul_pow]
  congr 1
  ring

theorem norm_integral_shiftedAiryTupleDet_le {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (s : ℝ) (k : ℕ)
    (h : ∀ x y : ℝ, |airyKernel (s + x) (s + y)| ≤ C * Real.exp (-c * (x + y))) :
    ‖∫ z, shiftedAiryTupleDet s k z ∂tupleHalfLineVolume k‖ ≤
      (Real.sqrt k * (C / (2 * c))) ^ k := by
  rw [← integral_kernelDet_envelope hc]
  exact norm_integral_le_of_norm_le (integrable_kernelDet_envelope hc C k)
    (ae_of_all _ fun z => norm_kernelTupleDet_le hC h k z)

/-- The finite determinants converge to the convergent Airy Fredholm series. -/
theorem det_gram_tendsto_fredholm (s v : ℝ) :
    Tendsto (fun n => (1 + v • gram s n).det) atTop
      (𝓝 (∑' k : ℕ, (v ^ k / (k.factorial : ℝ)) *
        ∫ z, shiftedAiryTupleDet s k z ∂tupleHalfLineVolume k)) := by
  obtain ⟨c, C, hc, hC, _, h⟩ := exists_kernel_uniform_exp_bound s
  let A := |v| * (C / (2 * c))
  have hA : 0 ≤ A := by unfold A; positivity
  let f (n k : ℕ) := (v ^ k / (k.factorial : ℝ)) *
    ∫ z, kernelTupleDet s n k z ∂tupleHalfLineVolume k
  have hPt (k : ℕ) : Tendsto (fun n => f n k) atTop
      (𝓝 ((v ^ k / (k.factorial : ℝ)) *
        ∫ z, shiftedAiryTupleDet s k z ∂tupleHalfLineVolume k)) :=
    (integral_kernelTupleDet_tendsto s k).const_mul _
  have hBound (n k : ℕ) : ‖f n k‖ ≤ (Real.sqrt k * A) ^ k / (k.factorial : ℝ) := by
    have hd : ‖∫ z, kernelTupleDet s n k z ∂tupleHalfLineVolume k‖ ≤
        (Real.sqrt k * (C / (2 * c))) ^ k := by
      rw [← integral_kernelDet_envelope hc]
      exact norm_integral_le_of_norm_le (integrable_kernelDet_envelope hc C k)
        (ae_of_all _ fun z => norm_kernelTupleDet_le hC (h n) k z)
    unfold f
    rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs v,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (|v| ^ k / (k.factorial : ℝ)) * (Real.sqrt k * (C / (2 * c))) ^ k :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by
        unfold A
        rw [div_mul_eq_mul_div, ← mul_pow]
        congr 2
        ring
  have hApprox (n : ℕ) : (∑' k, f n k) = (1 + v • gram s n).det :=
    (hasSum_integral_kernelTupleDet s n v).tsum_eq
  have hLim := tendsto_tsum_of_dominated_convergence (summable_fredholmMajorant hA)
    hPt (Eventually.of_forall hBound)
  simpa only [hApprox] using hLim

end

end AggarwalHuang.AiryCells
