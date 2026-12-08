import AggarwalHuang.AiryProjection

/-!
# Uniform cells on a growing Airy half-line

The equal-width cells partition a finite part of the half-line. Their widths
tend to zero and every fixed point of the half-line eventually lies in a cell.
-/

namespace AggarwalHuang.AiryCells

open MeasureTheory Set Filter SixVertexJams Airy
open scoped ENNReal Topology

noncomputable section

def cellCount (n : ℕ) : ℕ := (n + 1) ^ 2

def cellWidth (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem cellWidth_pos (n : ℕ) : 0 < cellWidth n := by
  unfold cellWidth
  positivity

theorem cellWidth_le_one (n : ℕ) : cellWidth n ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by
    change 1 ≤ (n : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) n])

theorem cellWidth_tendsto : Tendsto cellWidth atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem cellCount_pos (n : ℕ) : 0 < cellCount n := by unfold cellCount; positivity

def cell (s : ℝ) (n : ℕ) (i : Fin (cellCount n)) : Set ℝ :=
  Ioc (s + (i.val : ℝ) * cellWidth n) (s + ((i.val : ℝ) + 1) * cellWidth n)

theorem measurableSet_cell (s : ℝ) (n : ℕ) (i : Fin (cellCount n)) : MeasurableSet (cell s n i) :=
  measurableSet_Ioc

theorem cell_subset_halfLine (s : ℝ) (n : ℕ) (i : Fin (cellCount n)) : cell s n i ⊆ Ioi s := by
  intro x hx
  exact (le_add_of_nonneg_right (by unfold cellWidth; positivity)).trans_lt hx.1

theorem cell_volume (s : ℝ) (n : ℕ) (i : Fin (cellCount n)) :
    volume (cell s n i) = ENNReal.ofReal (cellWidth n) := by
  rw [cell, Real.volume_Ioc]
  ring_nf

theorem cell_measureReal (s : ℝ) (n : ℕ) (i : Fin (cellCount n)) :
    volume.real (cell s n i) = cellWidth n := by
  rw [measureReal_def, cell_volume, ENNReal.toReal_ofReal (cellWidth_pos n).le]

theorem pairwise_disjoint_cells (s : ℝ) (n : ℕ) :
    Pairwise (fun i j : Fin (cellCount n) => Disjoint (cell s n i) (cell s n j)) := by
  intro i j hij
  have hAux {i j : Fin (cellCount n)} (hlt : i < j) :
      Disjoint (cell s n i) (cell s n j) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hval : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hlt
    have hr : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hval
    exact (not_lt_of_ge (hx.2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hr (cellWidth_pos n).le) _))) hy.1
  rcases lt_or_gt_of_ne hij with h | h
  · exact hAux h
  · exact (hAux h).symm

theorem abs_sub_le_cellWidth {s : ℝ} {n : ℕ} {i : Fin (cellCount n)} {x y : ℝ}
    (hx : x ∈ cell s n i) (hy : y ∈ cell s n i) : |x - y| ≤ cellWidth n := by
  apply abs_le.mpr
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem cellCount_mul_cellWidth (n : ℕ) :
    (cellCount n : ℝ) * cellWidth n = (n : ℝ) + 1 := by
  unfold cellCount cellWidth
  push_cast
  have h : 0 < (n : ℝ) + 1 := by positivity
  field_simp

theorem exists_mem_cell_iff {s x : ℝ} {n : ℕ} :
    (∃ i : Fin (cellCount n), x ∈ cell s n i) ↔ x ∈ Ioc s (s + ((n : ℝ) + 1)) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨cell_subset_halfLine s n i hi, hi.2.trans ?_⟩
    rw [← cellCount_mul_cellWidth n]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (cellWidth_pos n).le
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  · intro h
    let r := (x - s) / cellWidth n
    have hw : 0 < cellWidth n := cellWidth_pos n
    have hr : 0 < r := by unfold r; exact div_pos (sub_pos.mpr h.1) hw
    let k := Nat.ceil r
    have hk₀ : 0 < k := Nat.ceil_pos.mpr hr
    have hk₁ : k ≤ cellCount n := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ hw).mpr
      rw [cellCount_mul_cellWidth n]
      linarith [h.2]
    let i : Fin (cellCount n) := ⟨k - 1, by omega⟩
    have hik : (i.val : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (show i.val + 1 = k by dsimp [i]; omega)
    have h₁ : (i.val : ℝ) < r := by linarith [hik, Nat.ceil_lt_add_one hr.le]
    have h₂ : r ≤ (i.val : ℝ) + 1 := by rw [hik]; exact Nat.le_ceil _
    exact ⟨i, ⟨by linarith [(lt_div_iff₀ hw).mp h₁],
      by linarith [(div_le_iff₀ hw).mp h₂]⟩⟩

theorem eventually_exists_mem_cell {s x : ℝ} (hx : s < x) :
    ∀ᶠ n : ℕ in atTop, ∃ i : Fin (cellCount n), x ∈ cell s n i := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (x - s)] with n hn
  exact exists_mem_cell_iff.mpr ⟨hx, by linarith⟩

def inside (n : ℕ) : Set ℝ := Ioc 0 ((n : ℝ) + 1)

theorem measurableSet_inside (n : ℕ) : MeasurableSet (inside n) := measurableSet_Ioc

theorem cell_subset_inside (n : ℕ) (i : Fin (cellCount n)) : cell 0 n i ⊆ inside n := by
  intro x hx
  simpa only [inside, zero_add] using (exists_mem_cell_iff (s := 0)).mp ⟨i, hx⟩

def cellIndex (n : ℕ) (x : ℝ) : Fin (cellCount n) := by
  classical
  exact if h : ∃ i, x ∈ cell 0 n i then Classical.choose h else ⟨0, cellCount_pos n⟩

theorem cellIndex_eq_of_mem {n : ℕ} {x : ℝ} {i : Fin (cellCount n)} (hx : x ∈ cell 0 n i) :
    cellIndex n x = i := by
  have h : ∃ j, x ∈ cell 0 n j := ⟨i, hx⟩
  rw [cellIndex, dif_pos h]
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_cells 0 n hne) (Classical.choose_spec h) hx

theorem mem_cellIndex_cell {n : ℕ} {x : ℝ} (hx : x ∈ inside n) : x ∈ cell 0 n (cellIndex n x) := by
  have h : ∃ j, x ∈ cell 0 n j := exists_mem_cell_iff.mpr (by simpa only [inside, zero_add] using hx)
  rw [cellIndex, dif_pos h]
  exact Classical.choose_spec h

theorem cellIndex_preimage_inter_inside (n : ℕ) (i : Fin (cellCount n)) :
    cellIndex n ⁻¹' {i} ∩ inside n = cell 0 n i := by
  ext x
  constructor
  · intro hx
    have hh := mem_cellIndex_cell hx.2
    have h : cellIndex n x = i := mem_singleton_iff.mp hx.1
    rwa [h] at hh
  · exact fun hx => ⟨mem_singleton_iff.mpr (cellIndex_eq_of_mem hx), cell_subset_inside n i hx⟩

theorem measurable_cellIndex (n : ℕ) : Measurable (cellIndex n) := by
  apply measurable_to_countable'
  intro i
  classical
  let i₀ : Fin (cellCount n) := ⟨0, cellCount_pos n⟩
  have hm : {x | cellIndex n x = i} = cell 0 n i ∪ (if i₀ = i then (inside n)ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ inside n
    · have h : cellIndex n x = i ↔ x ∈ cell 0 n i := by
        constructor
        · intro h
          have hh := mem_cellIndex_cell hx
          rwa [h] at hh
        · exact cellIndex_eq_of_mem
      by_cases hi : i₀ = i <;> simp [h, hx, hi]
    · have hne : ¬ ∃ j, x ∈ cell 0 n j := fun ⟨j, hj⟩ => hx (cell_subset_inside n j hj)
      have h0 : x ∉ cell 0 n i := fun h => hne ⟨i, h⟩
      have h : cellIndex n x = i₀ := by rw [cellIndex, dif_neg hne]
      by_cases hi : i₀ = i <;> simp [h, hx, h0, hi]
  change MeasurableSet {x | cellIndex n x = i}
  rw [hm]
  apply (measurableSet_cell 0 n i).union
  split_ifs
  · exact (measurableSet_inside n).compl
  · exact MeasurableSet.empty

theorem map_cellIndex_restrict (n : ℕ) :
    (volume.restrict (inside n)).map (cellIndex n) =
      ENNReal.ofReal (cellWidth n) • Measure.count := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (measurable_cellIndex n) (measurableSet_singleton _),
    Measure.restrict_apply ((measurable_cellIndex n) (measurableSet_singleton _)),
    cellIndex_preimage_inter_inside, cell_volume, Measure.smul_apply,
    Measure.count_singleton, smul_eq_mul, mul_one]

/-- The Airy kernel is jointly continuous. -/
theorem continuous_airyKernel : Continuous (fun z : ℝ × ℝ => airyKernel z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hAi : Continuous ai :=
    (show Differentiable ℝ ai from fun x => (hasDerivAt_ai x).differentiableAt).continuous
  let f (q : ℝ × ℝ) (u : ℝ) := ai (q.1 + u) * ai (q.2 + u)
  obtain ⟨C, hC, hB⟩ := exists_ai_exp_bound zero_lt_one
  let g (u : ℝ) := (C ^ 2 * Real.exp (2 - z.1 - z.2)) * Real.exp (-2 * u)
  have hg : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
  have hE₁ : ∀ᶠ q : ℝ × ℝ in 𝓝 z, z.1 - 1 ≤ q.1 := by
    have h := continuous_fst.continuousAt (x := z)
    exact (h.tendsto.eventually (Ioi_mem_nhds (by linarith : z.1 - 1 < z.1))).mono
      (fun q hq => le_of_lt hq)
  have hE₂ : ∀ᶠ q : ℝ × ℝ in 𝓝 z, z.2 - 1 ≤ q.2 := by
    have h := continuous_snd.continuousAt (x := z)
    exact (h.tendsto.eventually (Ioi_mem_nhds (by linarith : z.2 - 1 < z.2))).mono
      (fun q hq => le_of_lt hq)
  change Tendsto (fun q => ∫ u, f q u ∂volume.restrict (Ioi (0 : ℝ)))
    (𝓝 z) (𝓝 (∫ u, f z u ∂volume.restrict (Ioi (0 : ℝ))))
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · exact Eventually.of_forall fun q =>
      (show Continuous (f q) by unfold f; fun_prop).aestronglyMeasurable
  · filter_upwards [hE₁, hE₂] with q hq₁ hq₂
    filter_upwards with u
    rw [Real.norm_eq_abs]
    unfold f g
    rw [abs_mul]
    calc
      _ ≤ (C * Real.exp (-1 * (q.1 + u))) * (C * Real.exp (-1 * (q.2 + u))) := by
        exact mul_le_mul (hB _) (hB _) (abs_nonneg _) (by positivity)
      _ = C ^ 2 * Real.exp (-q.1 - q.2 - 2 * u) := by
        rw [show -q.1 - q.2 - 2 * u = -1 * (q.1 + u) + -1 * (q.2 + u) by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  · exact ae_of_all _ fun u =>
      (show Continuous (fun q => f q u) by unfold f; fun_prop).continuousAt.tendsto

end

end AggarwalHuang.AiryCells
