import AggarwalHuang.AiryCompression

/-!
# Approximation by finite Airy kernels

The piecewise-constant kernels are cell averages of the true Airy kernel.
They converge on the positive half-line and share an exponential envelope.
-/

namespace AggarwalHuang.AiryCells

open MeasureTheory Set Filter SixVertexJams Airy
open scoped ENNReal Topology

noncomputable section

def kernel (s : ℝ) (n : ℕ) (x y : ℝ) : ℝ := by
  classical
  exact if x ∈ inside n ∧ y ∈ inside n then
    (cellWidth n)⁻¹ * gram s n (cellIndex n x) (cellIndex n y)
  else 0

theorem measurable_kernel (s : ℝ) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => kernel s n z.1 z.2) := by
  classical
  change Measurable (fun z : ℝ × ℝ => if z ∈ inside n ×ˢ inside n then
    (cellWidth n)⁻¹ * gram s n (cellIndex n z.1) (cellIndex n z.2) else (0 : ℝ))
  have hGram : Measurable (fun z : Fin (cellCount n) × Fin (cellCount n) => gram s n z.1 z.2) :=
    measurable_of_countable _
  exact ((hGram.comp (((measurable_cellIndex n).comp measurable_fst).prodMk
    ((measurable_cellIndex n).comp measurable_snd))).const_mul _).ite
    ((measurableSet_inside n).prod (measurableSet_inside n)) measurable_const

theorem kernel_eq_of_mem_cell (s : ℝ) (n : ℕ) {x y : ℝ} {i j : Fin (cellCount n)}
    (hx : x ∈ cell 0 n i) (hy : y ∈ cell 0 n j) :
    kernel s n x y = (cellWidth n)⁻¹ * gram s n i j := by
  rw [kernel, if_pos ⟨cell_subset_inside n i hx, cell_subset_inside n j hy⟩,
    cellIndex_eq_of_mem hx, cellIndex_eq_of_mem hy]

theorem kernel_eq_average (s : ℝ) (n : ℕ) {x y : ℝ} {i j : Fin (cellCount n)}
    (hx : x ∈ cell 0 n i) (hy : y ∈ cell 0 n j) :
    kernel s n x y = ((cellWidth n) ^ 2)⁻¹ *
      ∫ z in cell 0 n i ×ˢ cell 0 n j, airyKernel (s + z.1) (s + z.2) ∂volume.prod volume := by
  rw [kernel_eq_of_mem_cell s n hx hy, gram_eq_cell_integral, ← mul_assoc, ← pow_two, inv_pow]

private theorem cell_prod_measureReal (n : ℕ) (i j : Fin (cellCount n)) :
    ((volume : Measure ℝ).prod volume).real (cell 0 n i ×ˢ cell 0 n j) = cellWidth n ^ 2 := by
  rw [measureReal_prod_prod, cell_measureReal, cell_measureReal, pow_two]

private theorem cell_prod_measure_lt_top (n : ℕ) (i j : Fin (cellCount n)) :
    ((volume : Measure ℝ).prod volume) (cell 0 n i ×ˢ cell 0 n j) < ∞ := by
  rw [Measure.prod_prod, cell_volume, cell_volume]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem continuous_shiftedKernel (s : ℝ) :
    Continuous (fun z : ℝ × ℝ => airyKernel (s + z.1) (s + z.2)) := by
  have hP : Continuous (fun z : ℝ × ℝ => (s + z.1, s + z.2)) := by fun_prop
  change Continuous ((fun z : ℝ × ℝ => airyKernel z.1 z.2) ∘ fun z : ℝ × ℝ => (s + z.1, s + z.2))
  exact continuous_airyKernel.comp hP

private theorem integrableOn_shiftedKernel_cell_prod (s : ℝ) (n : ℕ)
    (i j : Fin (cellCount n)) :
    IntegrableOn (fun z : ℝ × ℝ => airyKernel (s + z.1) (s + z.2))
      (cell 0 n i ×ˢ cell 0 n j) (volume.prod volume) := by
  have hC := continuous_shiftedKernel s
  have h₁ : cell 0 n i ⊆ Icc 0 ((n : ℝ) + 1) :=
    (cell_subset_inside n i).trans Ioc_subset_Icc_self
  have h₂ : cell 0 n j ⊆ Icc 0 ((n : ℝ) + 1) :=
    (cell_subset_inside n j).trans Ioc_subset_Icc_self
  have hInt : IntegrableOn (fun z : ℝ × ℝ => airyKernel (s + z.1) (s + z.2))
      (Icc 0 ((n : ℝ) + 1) ×ˢ Icc 0 ((n : ℝ) + 1)) (volume.prod volume) :=
    hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hInt.mono_set (Set.prod_mono h₁ h₂)

private theorem kernel_average_sub_le {s x y K C : ℝ} {n : ℕ} {i j : Fin (cellCount n)}
    (hx : x ∈ cell 0 n i) (hy : y ∈ cell 0 n j)
    (h : ∀ z : ℝ × ℝ, z ∈ cell 0 n i ×ˢ cell 0 n j →
      |airyKernel (s + z.1) (s + z.2) - K| ≤ C) :
    |kernel s n x y - K| ≤ C := by
  let E := cell 0 n i ×ˢ cell 0 n j
  let μ := ((volume : Measure ℝ).prod volume).restrict E
  let f (z : ℝ × ℝ) := airyKernel (s + z.1) (s + z.2)
  letI : IsFiniteMeasure μ :=
    ⟨by unfold μ E; rw [Measure.restrict_apply_univ]; exact cell_prod_measure_lt_top n i j⟩
  have hE : MeasurableSet E := (measurableSet_cell 0 n i).prod (measurableSet_cell 0 n j)
  have hInt : Integrable f μ := integrableOn_shiftedKernel_cell_prod s n i j
  have hConst (k : ℝ) : (∫ z : ℝ × ℝ, k ∂μ) = cellWidth n ^ 2 * k := by
    unfold μ E
    rw [integral_const, measureReal_restrict_apply_univ, cell_prod_measureReal, smul_eq_mul]
  have hExpr : kernel s n x y - K = ((cellWidth n) ^ 2)⁻¹ * ∫ z, f z - K ∂μ := by
    rw [kernel_eq_average s n hx hy, integral_sub hInt (integrable_const K), hConst K]
    change ((cellWidth n) ^ 2)⁻¹ * (∫ z, f z ∂μ) - K =
      ((cellWidth n) ^ 2)⁻¹ * ((∫ z, f z ∂μ) - cellWidth n ^ 2 * K)
    have hne := (cellWidth_pos n).ne'
    field_simp
  have hBd : ‖∫ z, f z - K ∂μ‖ ≤ cellWidth n ^ 2 * C := by
    rw [← hConst C]
    apply norm_integral_le_of_norm_le (integrable_const _)
    filter_upwards [ae_restrict_mem hE] with z hz
    rw [Real.norm_eq_abs]
    exact h z hz
  rw [hExpr, abs_mul, abs_of_nonneg (by positivity), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hBd (by positivity)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (cellWidth_pos n).ne'), one_mul]

theorem exists_kernel_uniform_exp_bound (s : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      (∀ x y : ℝ, |airyKernel (s + x) (s + y)| ≤ C * Real.exp (-c * (x + y))) ∧
      ∀ (n : ℕ) (x y : ℝ), |kernel s n x y| ≤ C * Real.exp (-c * (x + y)) := by
  obtain ⟨c, A, hc, hA, hB⟩ := exists_extendedKernel_exp_bound 0 0
  let B := A * Real.exp (-2 * c * s)
  let C := B * Real.exp (2 * c)
  have hB₀ : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hReal (x y : ℝ) :
      |airyKernel (s + x) (s + y)| ≤ B * Real.exp (-c * (x + y)) := by
    have h := hB (s + x) (s + y)
    rw [extendedKernel_same_time] at h
    refine h.trans_eq ?_
    unfold B
    rw [show -c * (s + x + (s + y)) = -2 * c * s + -c * (x + y) by ring,
      Real.exp_add, ← mul_assoc]
  refine ⟨c, C, hc, hC, fun x y => (hReal x y).trans ?_, fun n x y => ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hB₀ (Real.one_le_exp (by positivity))) (Real.exp_nonneg _)
  · by_cases hxy : x ∈ inside n ∧ y ∈ inside n
    · have hx := mem_cellIndex_cell hxy.1
      have hy := mem_cellIndex_cell hxy.2
      simpa only [sub_zero] using kernel_average_sub_le (K := (0 : ℝ)) hx hy (fun z hz => by
        rw [sub_zero]
        have hdx := (abs_le.mp (abs_sub_le_cellWidth hx hz.1)).2
        have hdy := (abs_le.mp (abs_sub_le_cellWidth hy hz.2)).2
        have hw := cellWidth_le_one n
        have hdiff : x + y - (z.1 + z.2) ≤ 2 := by linarith
        calc
          _ ≤ B * Real.exp (-c * (z.1 + z.2)) := hReal z.1 z.2
          _ ≤ B * Real.exp (2 * c + -c * (x + y)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              nlinarith [mul_le_mul_of_nonneg_left hdiff hc.le])) hB₀
          _ = _ := by rw [Real.exp_add, ← mul_assoc])
    · rw [kernel, if_neg hxy, abs_zero]
      positivity

theorem kernel_tendsto {s x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ => kernel s n x y) atTop (𝓝 (airyKernel (s + x) (s + y))) := by
  have hC := continuous_shiftedKernel s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hBd⟩ := Metric.continuousAt_iff.mp (hC.continuousAt (x := (x, y))) (ε / 2)
    (half_pos hε)
  have hw : ∀ᶠ n in atTop, cellWidth n < δ :=
    cellWidth_tendsto.eventually (Iio_mem_nhds hδ)
  filter_upwards [eventually_exists_mem_cell hx, eventually_exists_mem_cell hy, hw] with n hxn hyn hn
  obtain ⟨i, hi⟩ := hxn
  obtain ⟨j, hj⟩ := hyn
  have hBound := kernel_average_sub_le (C := ε / 2) hi hj (fun z hz => by
    have hDist : dist z (x, y) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt_iff.mpr ⟨(abs_sub_le_cellWidth hz.1 hi).trans_lt hn,
        (abs_sub_le_cellWidth hz.2 hj).trans_lt hn⟩
    have hDiff := hBd hDist
    rw [Real.dist_eq] at hDiff
    exact hDiff.le)
  rw [Real.dist_eq]
  exact hBound.trans_lt (half_lt_self hε)

end

end AggarwalHuang.AiryCells
