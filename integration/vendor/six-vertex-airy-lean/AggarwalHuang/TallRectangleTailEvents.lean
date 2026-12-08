import AggarwalHuang.TallRectangleUniformComparison

/-!
# Measurability of the exact tail event

For finite reference measures the uniform tail event is closed in the
bridge paths. At an atom, a strict upper-side violation can be tested
at a slightly smaller height using continuity from above of the
reference tail.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

theorem tallEmpiricalTail_le_of_inclusion {n k : ℕ} {x y : Fin n → ℝ} {z w : ℝ}
    (h : ∀ i, z ≤ x i → w ≤ y i) : tallEmpiricalTail k x z ≤ tallEmpiricalTail k y w := by
  classical
  unfold tallEmpiricalTail
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  have hSub : (Finset.univ.filter fun i : Fin n => z ≤ x i) ⊆
      (Finset.univ.filter fun i : Fin n => w ≤ y i) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i (Finset.mem_filter.mp hi).2⟩
  exact_mod_cast Finset.card_le_card hSub

/-- A strict tail inequality at a height persists at some smaller height. -/
theorem exists_smaller_height_of_tail_lt {ν : Measure ℝ} (hν : ν univ ≠ ∞)
    {z θ a : ℝ} (h : ν.real (Ici (z-θ))+θ < a) :
    ∃ w < z, ν.real (Ici (w-θ))+θ < a := by
  let d (j : ℕ) := ((j:ℝ)+1)⁻¹
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  have hV : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) t] with j hj
    linarith only [hj]
  have hT : Tendsto d atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hV
  let w (j : ℕ) := z-d j
  let A (j : ℕ) := Ici (w j-θ)
  have hA : Antitone A := by
    intro i j hij
    apply Ici_subset_Ici.mpr
    have h := inv_anti₀ (by positivity : (0:ℝ)<(i:ℝ)+1)
      (add_le_add_left (show (i:ℝ) ≤ j by exact_mod_cast hij) 1)
    dsimp [w,d]
    linarith only [h]
  have hI : (⋂ j, A j) = Ici (z-θ) := by
    ext x
    simp only [mem_iInter,A,mem_Ici,w]
    constructor
    · intro hX
      by_contra! hBad
      obtain ⟨j,hJ⟩ := (hT.eventually_lt_const (show 0 < z-θ-x by linarith only [hBad])).exists
      have h := hX j
      linarith only [h,hJ]
    · intro hX j
      have h := hd j
      linarith only [hX,h]
  have hMeasure := tendsto_measure_iInter_atTop
    (μ := ν) (s := A) (fun _ => measurableSet_Ici.nullMeasurableSet) hA
    ⟨0,ne_top_of_le_ne_top hν (measure_mono (subset_univ _))⟩
  rw [hI] at hMeasure
  have hFin : ν (Ici (z-θ)) ≠ ∞ :=
    ne_top_of_le_ne_top hν (measure_mono (subset_univ _))
  have hReal : Tendsto (fun j => ν.real (A j)) atTop (𝓝 (ν.real (Ici (z-θ)))) :=
    (ENNReal.tendsto_toReal hFin).comp hMeasure
  obtain ⟨j,hJ⟩ := ((hReal.add_const θ).eventually_lt_const h).exists
  exact ⟨w j,sub_lt_self _ (hd j),hJ⟩

/-- The exact Lévy tail event of one snapshot is closed even for a
reference measure with atoms and for nondescending input arrays. -/
theorem isClosed_tallEmpiricalTailApprox {n : ℕ} (k : ℕ) (θ : ℝ)
    (ν : Measure ℝ) (hν : ν univ ≠ ∞) :
    IsClosed {x : Fin n → ℝ | TallTailApprox θ (tallEmpiricalTail k x)
      (fun z => ν.real (Ici z))} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬ TallTailApprox θ (tallEmpiricalTail k x) (fun z => ν.real (Ici z)) at hx
  obtain ⟨z,hz⟩ := not_forall.mp hx
  rcases not_and_or.mp hz with hz | hz
  · let N := ⋂ i : {i : Fin n // x i < z}, {y : Fin n → ℝ | y i.val < z}
    have hz := lt_of_not_ge hz
    have hO : IsOpen N :=
      isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i.val) continuous_const
    have hxN : x ∈ N := mem_iInter.mpr fun i => i.2
    refine Filter.mem_of_superset (hO.mem_nhds hxN) ?_
    intro y hy
    have hTail : tallEmpiricalTail k y z ≤ tallEmpiricalTail k x z := by
      apply tallEmpiricalTail_le_of_inclusion
      intro i hi
      by_contra! h
      exact (not_lt_of_ge hi) (mem_iInter.mp hy ⟨i,h⟩)
    change ¬ TallTailApprox θ (tallEmpiricalTail k y) (fun w => ν.real (Ici w))
    intro h
    exact (hTail.trans_lt hz).not_ge (h z).1
  · obtain ⟨w,hw,hTail⟩ := exists_smaller_height_of_tail_lt hν (lt_of_not_ge hz)
    let N := ⋂ i : {i : Fin n // z ≤ x i}, {y : Fin n → ℝ | w < y i.val}
    have hO : IsOpen N :=
      isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i.val)
    have hxN : x ∈ N := mem_iInter.mpr fun i => hw.trans_le i.2
    refine Filter.mem_of_superset (hO.mem_nhds hxN) ?_
    intro y hy
    have hY : tallEmpiricalTail k x z ≤ tallEmpiricalTail k y w := by
      apply tallEmpiricalTail_le_of_inclusion
      intro i hi
      have hv : w < y i := mem_iInter.mp hy ⟨i,hi⟩
      exact hv.le
    change ¬ TallTailApprox θ (tallEmpiricalTail k y) (fun u => ν.real (Ici u))
    intro h
    exact (hTail.trans_le hY).not_ge (h w).2

/-- The exact all-time tail event for an ordered path family. -/
def tallBridgeTailEvent (n k : ℕ) (S θ : ℝ) (ν : UnitTime → Measure ℝ) :
    Set (BridgeFamily n) :=
  freeBridgeOrdered n ∩ {p | ∀ t, TallTailApprox θ
    (tallEmpiricalTail k (fun i => p i t/S)) (fun z => (ν t).real (Ici z))}

theorem measurableSet_tallBridgeTailEvent (n k : ℕ) (S θ : ℝ)
    (ν : UnitTime → Measure ℝ) (hν : ∀ t, ν t univ ≠ ∞) :
    MeasurableSet (tallBridgeTailEvent n k S θ ν) := by
  apply (measurableSet_freeBridgeOrdered n).inter
  apply IsClosed.measurableSet
  let ev (t : UnitTime) (p : BridgeFamily n) (i : Fin n) := p i t/S
  have hEv (t : UnitTime) : Continuous (ev t) :=
    continuous_pi fun i =>
      ((continuous_eval_const (x := t)).comp (continuous_apply i)).div_const S
  have he : {p : BridgeFamily n | ∀ t, TallTailApprox θ
      (tallEmpiricalTail k (fun i => p i t/S)) (fun z => (ν t).real (Ici z))} =
      ⋂ t, ev t ⁻¹' {x : Fin n → ℝ | TallTailApprox θ
        (tallEmpiricalTail k x) (fun z => (ν t).real (Ici z))} := by
    ext p
    simp [ev]
  rw [he]
  exact isClosed_iInter fun t => (isClosed_tallEmpiricalTailApprox k θ (ν t) (hν t)).preimage (hEv t)

end

end AggarwalHuang
