import AggarwalHuang.AiryCells
import AggarwalHuang.FredholmFinite

/-!
# Finite Airy compressions

Averaging the Airy waves on disjoint cells gives finite Gram matrices.
The half-line Airy isometry turns their quadratic forms into squared norms
and proves that the matrices are positive contractions.
-/

namespace AggarwalHuang.AiryCells

open MeasureTheory Set Filter Matrix SixVertexJams Airy
open scoped ENNReal Topology BigOperators

noncomputable section

def step (n : ℕ) (i : Fin (cellCount n)) : ℝ → ℝ :=
  (cell 0 n i).indicator fun _ => (Real.sqrt (cellWidth n))⁻¹

theorem measurable_step (n : ℕ) (i : Fin (cellCount n)) : Measurable (step n i) :=
  measurable_const.indicator (measurableSet_cell 0 n i)

theorem integrable_step (n : ℕ) (i : Fin (cellCount n)) : Integrable (step n i) := by
  rw [step, integrable_indicator_iff (measurableSet_cell 0 n i)]
  have h : volume (cell 0 n i) < ∞ := by rw [cell_volume]; exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (cell 0 n i)) :=
    ⟨by rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter]⟩
  exact integrable_const _

theorem step_continuousAt_ae (n : ℕ) (i : Fin (cellCount n)) :
    ∀ᵐ x : ℝ, ContinuousAt (step n i) x := by
  have hWidth : (i.val : ℝ) * cellWidth n < ((i.val : ℝ) + 1) * cellWidth n :=
    mul_lt_mul_of_pos_right (by linarith) (cellWidth_pos n)
  have hFrontier : volume (frontier (cell 0 n i)) = 0 := by
    have h := frontier_Ioc (show 0 + (i.val : ℝ) * cellWidth n <
      0 + ((i.val : ℝ) + 1) * cellWidth n from add_lt_add_right hWidth _)
    rw [cell, h]
    have hd : ({0 + (i.val : ℝ) * cellWidth n, 0 + ((i.val : ℝ) + 1) * cellWidth n} : Set ℝ).Finite :=
      (Set.finite_singleton _).insert _
    exact hd.countable.measure_zero _
  filter_upwards [compl_mem_ae_iff.mpr hFrontier] with x hx
  exact (continuousOn_const (c := (Real.sqrt (cellWidth n))⁻¹)).continuousAt_indicator hx

def stepCombination (n : ℕ) (a : Fin (cellCount n) → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * step n i x

theorem measurable_stepCombination (n : ℕ) (a : Fin (cellCount n) → ℝ) :
    Measurable (stepCombination n a) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_step n i)

theorem integrable_stepCombination (n : ℕ) (a : Fin (cellCount n) → ℝ) :
    Integrable (stepCombination n a) :=
  integrable_finsetSum _ fun i _ => (integrable_step n i).const_mul _

theorem stepCombination_continuousAt_ae (n : ℕ) (a : Fin (cellCount n) → ℝ) :
    ∀ᵐ x : ℝ, ContinuousAt (stepCombination n a) x := by
  filter_upwards [ae_all_iff.mpr (step_continuousAt_ae n)] with x hx
  exact tendsto_finsetSum _ fun i _ => (continuousAt_const.mul (hx i)).tendsto

private theorem stepCombination_exp_bound (n : ℕ) (a : Fin (cellCount n) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |stepCombination n a x| ≤ C * Real.exp (-x) := by
  let B := (Real.sqrt (cellWidth n))⁻¹
  let C := ∑ i, |a i| * (B * Real.exp ((n : ℝ) + 1))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨C, Finset.sum_nonneg (fun _ _ => by positivity), fun x => ?_⟩
  have hStep (i : Fin (cellCount n)) :
      |step n i x| ≤ (B * Real.exp ((n : ℝ) + 1)) * Real.exp (-x) := by
    by_cases hx : x ∈ cell 0 n i
    · have hFin := (exists_mem_cell_iff.mp ⟨i, hx⟩).2
      rw [step, Set.indicator_of_mem hx, abs_of_nonneg hB, mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hB (Real.one_le_exp (by linarith))
    · rw [step, Set.indicator_of_notMem hx, abs_zero]
      positivity
  unfold stepCombination C
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_assoc (|a i|)]
  exact mul_le_mul_of_nonneg_left (hStep i) (abs_nonneg _)

private theorem stepCombination_sq (n : ℕ) (a : Fin (cellCount n) → ℝ) (x : ℝ) :
    stepCombination n a x ^ 2 = ∑ i, (a i * step n i x) ^ 2 := by
  classical
  by_cases hx : ∃ i, x ∈ cell 0 n i
  · obtain ⟨i, hi⟩ := hx
    have hZero (j : Fin (cellCount n)) (hji : j ≠ i) : step n j x = 0 := by
      rw [step, Set.indicator_of_notMem]
      intro hj
      exact Set.disjoint_left.mp (pairwise_disjoint_cells 0 n hji) hj hi
    unfold stepCombination
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · intro j _ hji
      simp [hZero j hji]
    · simp
    · intro j _ hji
      simp [hZero j hji]
    · simp
  · unfold stepCombination
    have h0 (i : Fin (cellCount n)) : step n i x = 0 := by
      rw [step, Set.indicator_of_notMem (fun hi => hx ⟨i, hi⟩)]
    simp [h0]

theorem integral_stepCombination_sq (n : ℕ) (a : Fin (cellCount n) → ℝ) :
    (∫ x in Ioi (0 : ℝ), stepCombination n a x ^ 2) = ∑ i, a i ^ 2 := by
  classical
  have h₁ (i : Fin (cellCount n)) :
      (fun x => (a i * step n i x) ^ 2) =
        (cell 0 n i).indicator (fun _ => (a i * (Real.sqrt (cellWidth n))⁻¹) ^ 2) := by
    funext x
    by_cases hx : x ∈ cell 0 n i <;> simp [step, hx]
  have hInt (i : Fin (cellCount n)) : IntegrableOn (fun x => (a i * step n i x) ^ 2) (Ioi 0) := by
    rw [h₁]
    refine (integrable_indicator_iff (measurableSet_cell 0 n i)).2 ?_
    have h : (volume.restrict (Ioi (0 : ℝ))) (cell 0 n i) < ∞ := by
      exact (Measure.restrict_le_self _).trans_lt
        (by rw [cell_volume]; exact ENNReal.ofReal_lt_top)
    letI : IsFiniteMeasure ((volume.restrict (Ioi (0 : ℝ))).restrict (cell 0 n i)) :=
      ⟨by rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter]⟩
    exact integrable_const _
  simp_rw [stepCombination_sq]
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₁, setIntegral_indicator (measurableSet_cell 0 n i),
    inter_eq_right.mpr (cell_subset_halfLine 0 n i), integral_const, measureReal_restrict_apply_univ,
    cell_measureReal, smul_eq_mul]
  have hs : Real.sqrt (cellWidth n) ≠ 0 := (Real.sqrt_pos.2 (cellWidth_pos n)).ne'
  field_simp
  rw [Real.sq_sqrt (cellWidth_pos n).le, mul_comm]

def wave (s : ℝ) (n : ℕ) (i : Fin (cellCount n)) (u : ℝ) : ℝ :=
  airyHalfTransform (step n i) (s + u)

theorem measurable_wave (s : ℝ) (n : ℕ) (i : Fin (cellCount n)) : Measurable (wave s n i) :=
  (measurable_airyHalfTransform (measurable_step n i)).comp (measurable_const.add measurable_id)

theorem integrableOn_wave_mul (s : ℝ) (n : ℕ) (i j : Fin (cellCount n)) :
    IntegrableOn (fun u => wave s n i u * wave s n j u) (Ioi 0) := by
  obtain ⟨A, hA, hAi⟩ := airyHalfTransform_exp_bound (measurable_step n i)
    (integrable_step n i).integrableOn zero_lt_one
  obtain ⟨B, hB, hBi⟩ := airyHalfTransform_exp_bound (measurable_step n j)
    (integrable_step n j).integrableOn zero_lt_one
  refine ((integrableOn_exp_mul_Ioi (show (-2 : ℝ) < 0 by norm_num) 0).const_mul
    (A * B * Real.exp (-2 * s))).mono'
    ((measurable_wave s n i).mul (measurable_wave s n j)).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (A * Real.exp (-1 * (s + u))) * (B * Real.exp (-1 * (s + u))) := by
      exact mul_le_mul (hAi _) (hBi _) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show -1 * (s + u) = -s + -u by ring, Real.exp_add]
      simp only [show ∀ x : ℝ, -2 * x = -x + -x from fun x => by ring, Real.exp_add]
      ring

theorem wave_combination_eq_transform (s : ℝ) (n : ℕ) (a : Fin (cellCount n) → ℝ) (u : ℝ) :
    (∑ i, a i * wave s n i u) = airyHalfTransform (stepCombination n a) (s + u) := by
  have hInt (i : Fin (cellCount n)) :
      IntegrableOn (fun v => a i * (step n i v * ai (s + u + v))) (Ioi 0) :=
    (integrableOn_airyHalfTransform_integrand (measurable_step n i)
      (integrable_step n i).integrableOn (s + u)).const_mul _
  change (∑ i, a i * ∫ v in Ioi (0 : ℝ), step n i v * ai (s + u + v)) =
    ∫ v in Ioi (0 : ℝ), (∑ i, a i * step n i v) * ai (s + u + v)
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp_rw [integral_const_mul]

/-- The finite Gram matrix of the averaged Airy waves. -/
def gram (s : ℝ) (n : ℕ) : Matrix (Fin (cellCount n)) (Fin (cellCount n)) ℝ :=
  fun i j => ∫ u in Ioi (0 : ℝ), wave s n i u * wave s n j u

theorem gram_apply (s : ℝ) (n : ℕ) (i j : Fin (cellCount n)) :
    gram s n i j = ∫ u in Ioi (0 : ℝ), wave s n i u * wave s n j u := rfl

theorem gram_hermitian (s : ℝ) (n : ℕ) : (gram s n).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, gram_apply, mul_comm]

private theorem gram_quadratic (s : ℝ) (n : ℕ) (a : Fin (cellCount n) → ℝ) :
    star a ⬝ᵥ (gram s n *ᵥ a) = ∫ u in Ioi (0 : ℝ), (∑ i, a i * wave s n i u) ^ 2 := by
  have hInt (i j : Fin (cellCount n)) :
      IntegrableOn (fun u => (a i * wave s n i u) * (a j * wave s n j u)) (Ioi 0) := by
    refine ((integrableOn_wave_mul s n i j).const_mul (a i * a j)).congr ?_
    filter_upwards with u
    ring
  calc
    _ = ∑ i, ∑ j, a i * (gram s n i j * a j) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ u in Ioi (0 : ℝ),
        (a i * wave s n i u) * (a j * wave s n j u) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [gram_apply, ← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      ring
    _ = ∫ u in Ioi (0 : ℝ), ∑ i, ∑ j, (a i * wave s n i u) * (a j * wave s n j u) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hInt i j)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]

private theorem gram_quadratic_le_one (s : ℝ) (n : ℕ) (a : Fin (cellCount n) → ℝ) :
    star a ⬝ᵥ (gram s n *ᵥ a) ≤ star a ⬝ᵥ a := by
  let f := stepCombination n a
  obtain ⟨C, hC, hBound⟩ := stepCombination_exp_bound n a
  have h := integral_airyHalfTransform_sq (measurable_stepCombination n a)
    ((stepCombination_continuousAt_ae n a).filter_mono (ae_mono Measure.restrict_le_self))
    (integrable_stepCombination n a).integrableOn hC zero_lt_one
    (fun x _ => by simpa only [neg_one_mul] using hBound x)
  let g (u : ℝ) := (airyHalfTransform f (s + u)) ^ 2
  have hG : Integrable g := h.1.comp_add_left s
  rw [gram_quadratic]
  simp_rw [wave_combination_eq_transform s n a]
  change (∫ u in Ioi (0 : ℝ), g u) ≤ star a ⬝ᵥ a
  calc
    _ ≤ ∫ u : ℝ, g u := by
      calc
        _ ≤ ∫ u in (univ : Set ℝ), g u := by
          apply setIntegral_mono_set (s := Ioi (0 : ℝ)) (t := univ) hG.integrableOn
          · exact ae_of_all _ fun _ => sq_nonneg _
          · exact ae_of_all _ fun (x : ℝ) _ => Set.mem_univ x
        _ = _ := setIntegral_univ
    _ = ∫ y : ℝ, airyHalfTransform f y ^ 2 := by
      exact integral_add_left_eq_self s (μ := (volume : Measure ℝ)) (f := fun y => airyHalfTransform f y ^ 2)
    _ = ∫ v in Ioi (0 : ℝ), f v ^ 2 := h.2
    _ = _ := by
      unfold f
      rw [integral_stepCombination_sq]
      simp only [dotProduct, Pi.star_apply, star_trivial, pow_two]

theorem gram_posSemidef (s : ℝ) (n : ℕ) : (gram s n).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨gram_hermitian s n, fun a => ?_⟩
  rw [gram_quadratic]
  exact integral_nonneg fun _ => sq_nonneg _

theorem one_sub_gram_posSemidef (s : ℝ) (n : ℕ) : (1 - gram s n).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_one.sub (gram_hermitian s n), fun a => ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  exact sub_nonneg.mpr (gram_quadratic_le_one s n a)

private theorem wave_eq_cellIntegral (s : ℝ) (n : ℕ) (i : Fin (cellCount n)) (u : ℝ) :
    wave s n i u = (Real.sqrt (cellWidth n))⁻¹ *
      ∫ x in cell 0 n i, ai (s + u + x) := by
  change (∫ x in Ioi (0 : ℝ), step n i x * ai (s + u + x)) = _
  have h (x : ℝ) : step n i x * ai (s + u + x) =
      (cell 0 n i).indicator (fun x => (Real.sqrt (cellWidth n))⁻¹ * ai (s + u + x)) x := by
    by_cases hx : x ∈ cell 0 n i <;> simp [step, hx]
  simp_rw [h]
  rw [setIntegral_indicator (measurableSet_cell 0 n i),
    inter_eq_right.mpr (cell_subset_halfLine 0 n i), integral_const_mul]

private theorem integrable_cell_airypair (s : ℝ) (n : ℕ) (i j : Fin (cellCount n)) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    let μi := volume.restrict (cell 0 n i)
    let μj := volume.restrict (cell 0 n j)
    Integrable (fun z : ℝ × (ℝ × ℝ) =>
      ai (s + z.1 + z.2.1) * ai (s + z.1 + z.2.2)) (ν.prod (μi.prod μj)) := by
  dsimp
  let ν := volume.restrict (Ioi (0 : ℝ))
  let μi := volume.restrict (cell 0 n i)
  let μj := volume.restrict (cell 0 n j)
  let G (z : ℝ × (ℝ × ℝ)) := ai (s + z.1 + z.2.1) * ai (s + z.1 + z.2.2)
  letI : IsFiniteMeasure μi := ⟨by unfold μi; rw [Measure.restrict_apply_univ, cell_volume]; simp⟩
  letI : IsFiniteMeasure μj := ⟨by unfold μj; rw [Measure.restrict_apply_univ, cell_volume]; simp⟩
  obtain ⟨C, hC, h⟩ := exists_ai_exp_bound zero_lt_one
  have hD : Integrable (fun u : ℝ => C ^ 2 * Real.exp (-2 * s) * Real.exp (-2 * u)) ν :=
    (integrableOn_exp_mul_Ioi (show (-2 : ℝ) < 0 by norm_num) 0).const_mul _
  have hDom : Integrable (fun z : ℝ × (ℝ × ℝ) =>
      (C ^ 2 * Real.exp (-2 * s) * Real.exp (-2 * z.1)) * (1 : ℝ)) (ν.prod (μi.prod μj)) :=
    hD.mul_prod (integrable_const 1)
  have hG : Measurable G := by
    unfold G
    exact (measurable_ai.comp (by fun_prop)).mul (measurable_ai.comp (by fun_prop))
  change Integrable G (ν.prod (μi.prod μj))
  refine hDom.mono' hG.aestronglyMeasurable ?_
  have hx : ∀ᵐ x ∂μi, 0 ≤ x :=
    (ae_restrict_mem (measurableSet_cell 0 n i)).mono fun x hx => (cell_subset_halfLine 0 n i hx).le
  have hy : ∀ᵐ y ∂μj, 0 ≤ y :=
    (ae_restrict_mem (measurableSet_cell 0 n j)).mono fun y hy => (cell_subset_halfLine 0 n j hy).le
  have h1 : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂ν.prod (μi.prod μj), 0 ≤ z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hx)
  have h2 : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂ν.prod (μi.prod μj), 0 ≤ z.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hy)
  filter_upwards [h1, h2] with z hx' hy'
  rcases z with ⟨u,x,y⟩
  change 0 ≤ x at hx'
  change 0 ≤ y at hy'
  simp only [G, Real.norm_eq_abs, abs_mul, mul_one]
  calc
    _ ≤ (C * Real.exp (-1 * (s + u + x))) * (C * Real.exp (-1 * (s + u + y))) := by
      exact mul_le_mul (h _) (h _) (abs_nonneg _) (by positivity)
    _ = C ^ 2 * Real.exp (-2 * (s + u) - (x + y)) := by
      rw [show -2 * (s + u) - (x + y) = -1 * (s + u + x) + -1 * (s + u + y) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)

/-- Each matrix entry is one cell width times the mean of the Airy kernel on a cell product. -/
theorem gram_eq_cell_integral (s : ℝ) (n : ℕ) (i j : Fin (cellCount n)) :
    gram s n i j = (cellWidth n)⁻¹ *
      ∫ z in (cell 0 n i) ×ˢ (cell 0 n j), airyKernel (s + z.1) (s + z.2) ∂volume.prod volume := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let μi := volume.restrict (cell 0 n i)
  let μj := volume.restrict (cell 0 n j)
  let G (u : ℝ) (z : ℝ × ℝ) := ai (s + u + z.1) * ai (s + u + z.2)
  have hInt : Integrable (Function.uncurry G) (ν.prod (μi.prod μj)) :=
    integrable_cell_airypair s n i j
  have hi (u : ℝ) : wave s n i u * wave s n j u =
      (cellWidth n)⁻¹ * ∫ z, G u z ∂μi.prod μj := by
    rw [wave_eq_cellIntegral, wave_eq_cellIntegral]
    have h := integral_prod_mul (μ := μi) (ν := μj) (fun x => ai (s + u + x))
      (fun y => ai (s + u + y))
    change (∫ z, G u z ∂μi.prod μj) =
      (∫ x, ai (s + u + x) ∂μi) * (∫ y, ai (s + u + y) ∂μj) at h
    rw [h]
    have hc : (Real.sqrt (cellWidth n))⁻¹ * (Real.sqrt (cellWidth n))⁻¹ = (cellWidth n)⁻¹ := by
      rw [← pow_two, inv_pow, Real.sq_sqrt (cellWidth_pos n).le]
    change _ = _
    conv_rhs => rw [← hc]
    ring
  have ho (z : ℝ × ℝ) : (∫ u, G u z ∂ν) = airyKernel (s + z.1) (s + z.2) := by
    apply integral_congr_ae
    filter_upwards with u
    unfold G
    rw [add_right_comm s u z.1, add_right_comm s u z.2]
  rw [gram_apply]
  simp_rw [hi]
  rw [integral_const_mul]
  change (cellWidth n)⁻¹ * (∫ u, ∫ z, G u z ∂μi.prod μj ∂ν) = _
  rw [integral_integral_swap (f := G) hInt]
  simp_rw [ho]
  rw [show μi.prod μj = (volume.prod volume).restrict (cell 0 n i ×ˢ cell 0 n j) from
    Measure.prod_restrict _ _]

end

end AggarwalHuang.AiryCells
