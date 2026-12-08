import SixVertexJams.AnchoredProbePath

/-!
# The two independent blocks in an anchored probe
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology BigOperators ENNReal

noncomputable section

/-- Reverse the steps immediately preceding the anchor. -/
def leftProbeIndex {N M : ℕ} (a : Fin N) (_h : M ≤ a.val) (i : Fin M) : Fin N :=
  ⟨a.val - (i.val + 1), (Nat.sub_le _ _).trans_lt a.isLt⟩

/-- Keep the steps immediately following the anchor. -/
def rightProbeIndex {N M : ℕ} (a : Fin N) (h : a.val + M ≤ N) (i : Fin M) : Fin N :=
  ⟨a.val + i.val, (Nat.add_lt_add_left i.isLt _).trans_le h⟩

private theorem leftProbeIndex_lt {N M : ℕ} (a : Fin N) (h : M ≤ a.val) (i : Fin M) :
    leftProbeIndex a h i < a := by
  change a.val - (i.val + 1) < a.val
  have hi := i.isLt
  omega

private theorem anchor_le_rightProbeIndex {N M : ℕ} (a : Fin N) (h : a.val + M ≤ N) (i : Fin M) :
    a ≤ rightProbeIndex a h i := Nat.le_add_right _ _

private theorem leftProbeIndex_injective {N M : ℕ} (a : Fin N) (h : M ≤ a.val) :
    Function.Injective (leftProbeIndex a h) := by
  intro i j he
  have hE := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  change a.val - (i.val + 1) = a.val - (j.val + 1) at hE
  exact Fin.ext (by omega)

private theorem rightProbeIndex_injective {N M : ℕ} (a : Fin N) (h : a.val + M ≤ N) :
    Function.Injective (rightProbeIndex a h) := by
  intro i j he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem clipUnit_one_sub (s : ℝ) : clipUnit (1 - s) = 1 - clipUnit s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [clipUnit_of_nonpos hs, clipUnit_of_one_le (by linarith only [hs]), sub_zero]
  rcases le_or_gt s 1 with hh | hh
  · rw [clipUnit_of_unit hs.le hh, clipUnit_of_unit (by linarith only [hh]) (by linarith only [hs])]
  · rw [clipUnit_of_one_le hh.le, clipUnit_of_nonpos (by linarith only [hh]), sub_self]

private theorem rawWalkInterpolation_nonpos {N : ℕ} (z : Fin N → ℝ) {s : ℝ} (hs : s ≤ 0) :
    rawWalkInterpolation z s = 0 := by
  unfold rawWalkInterpolation
  apply Finset.sum_eq_zero
  intro i _
  rw [clipUnit_of_nonpos (sub_nonpos.mpr (hs.trans (Nat.cast_nonneg _))), mul_zero]

private theorem add_rawWalkInterpolation_eq_right {N M : ℕ} (a : Fin N)
    (hR : a.val + M ≤ N) (z : Fin N → ℝ) {q : ℝ} (hq : q ∈ Icc 0 (M : ℝ)) :
    rawWalkInterpolation z ((a.val : ℝ) + q) - rawWalkInterpolation z a.val =
    rawWalkInterpolation (z ∘ rightProbeIndex a hR) q := by
  classical
  let e := rightProbeIndex a hR
  unfold rawWalkInterpolation
  rw [← Finset.sum_sub_distrib]
  let f (i : Fin N) := z i * clipUnit ((a.val : ℝ) + q - (i.val : ℝ)) -
    z i * clipUnit ((a.val : ℝ) - (i.val : ℝ))
  change ∑ i, f i = ∑ i : Fin M, z (e i) * clipUnit (q - (i.val : ℝ))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))
    (fun i _ hi => ?_), Finset.sum_image (fun i _ j _ hij => rightProbeIndex_injective a hR hij)]
  · apply Finset.sum_congr rfl
    intro i _
    change z (e i) * clipUnit ((a.val : ℝ) + q - ((a.val + i.val : ℕ) : ℝ)) -
      z (e i) * clipUnit ((a.val : ℝ) - ((a.val + i.val : ℕ) : ℝ)) = _
    have hI : (a.val : ℝ) - ((a.val : ℝ) + i.val) ≤ 0 := by
      linarith only [Nat.cast_nonneg (α := ℝ) i.val]
    rw [Nat.cast_add, show (a.val : ℝ) + q - ((a.val : ℝ) + i.val) = q - i.val by ring,
      clipUnit_of_nonpos hI, mul_zero, sub_zero]
  · unfold f
    rcases lt_or_ge i.val a.val with hia | hia
    · have h := show (i.val : ℝ) + 1 ≤ (a.val : ℝ) by exact_mod_cast Nat.succ_le_of_lt hia
      rw [clipUnit_of_one_le (by linarith only [h, hq.1]), clipUnit_of_one_le (by linarith only [h]),
        sub_self]
    · have hi' : a.val + M ≤ i.val := by
        by_contra! h
        let j : Fin M := ⟨i.val - a.val, by omega⟩
        exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Fin.ext (by
          change a.val + (i.val - a.val) = i.val
          omega)⟩)
      have h := show (a.val : ℝ) + (M : ℝ) ≤ (i.val : ℝ) by exact_mod_cast hi'
      have h' : (a.val : ℝ) - (i.val : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hia)
      rw [clipUnit_of_nonpos (by linarith only [h, hq.2]), clipUnit_of_nonpos h', sub_self]

private theorem add_rawWalkInterpolation_eq_left {N M : ℕ} (a : Fin N)
    (hL : M ≤ a.val) (z : Fin N → ℝ) {q : ℝ} (hq : q ∈ Icc (-(M : ℝ)) 0) :
    rawWalkInterpolation z ((a.val : ℝ) + q) - rawWalkInterpolation z a.val =
    -rawWalkInterpolation (z ∘ leftProbeIndex a hL) (-q) := by
  classical
  let e := leftProbeIndex a hL
  unfold rawWalkInterpolation
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  let f (i : Fin N) := z i * clipUnit ((a.val : ℝ) + q - (i.val : ℝ)) -
    z i * clipUnit ((a.val : ℝ) - (i.val : ℝ))
  change ∑ i, f i = ∑ i : Fin M, -(z (e i) * clipUnit (-q - (i.val : ℝ)))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))
    (fun i _ hi => ?_), Finset.sum_image (fun i _ j _ hij => leftProbeIndex_injective a hL hij)]
  · apply Finset.sum_congr rfl
    intro i _
    have hNat : i.val + 1 ≤ a.val := (Nat.succ_le_of_lt i.isLt).trans hL
    change z (e i) * clipUnit ((a.val : ℝ) + q - ((a.val - (i.val + 1) : ℕ) : ℝ)) -
      z (e i) * clipUnit ((a.val : ℝ) - ((a.val - (i.val + 1) : ℕ) : ℝ)) = _
    have hI : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have h' : 1 ≤ (a.val : ℝ) - ((a.val : ℝ) - ((i.val : ℝ) + 1)) := by linarith only [hI]
    rw [Nat.cast_sub hNat, Nat.cast_add, Nat.cast_one,
      show (a.val : ℝ) + q - ((a.val : ℝ) - (i.val + 1)) = 1 - (-q - i.val) by ring,
      clipUnit_one_sub, clipUnit_of_one_le h']
    ring
  · unfold f
    rcases le_or_gt a.val i.val with hia | hia
    · have h := show (a.val : ℝ) ≤ (i.val : ℝ) by exact_mod_cast hia
      rw [clipUnit_of_nonpos (by linarith only [h, hq.2]), clipUnit_of_nonpos (sub_nonpos.mpr h), sub_self]
    · have hi' : i.val + M < a.val := by
        by_contra! h
        let j : Fin M := ⟨a.val - (i.val + 1), by omega⟩
        exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Fin.ext (by
          change a.val - (a.val - (i.val + 1) + 1) = i.val
          omega)⟩)
      have h := show (i.val : ℝ) + M + 1 ≤ (a.val : ℝ) by exact_mod_cast Nat.succ_le_of_lt hi'
      have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
      rw [clipUnit_of_one_le (by linarith only [h, hq.1]), clipUnit_of_one_le (by linarith only [h, hM]),
        sub_self]

theorem rawWalkInterpolation_sub_anchor {N M : ℕ} (a : Fin N)
    (hL : M ≤ a.val) (hR : a.val + M ≤ N) (z : Fin N → ℝ) {q : ℝ} (hq : |q| ≤ (M : ℝ)) :
    rawWalkInterpolation z ((a.val : ℝ) + q) - rawWalkInterpolation z a.val =
      rawWalkInterpolation (z ∘ rightProbeIndex a hR) q -
        rawWalkInterpolation (z ∘ leftProbeIndex a hL) (-q) := by
  rcases le_or_gt q 0 with h | h
  · rw [rawWalkInterpolation_nonpos _ h, zero_sub]
    exact add_rawWalkInterpolation_eq_left a hL z ⟨(abs_le.mp hq).1, h⟩
  · rw [rawWalkInterpolation_nonpos _ (neg_nonpos.mpr h.le), sub_zero]
    exact add_rawWalkInterpolation_eq_right a hR z ⟨h.le, (abs_le.mp hq).2⟩

private theorem inhomogeneousProbeMeasure_map_coordinates (W : Weights) {N : ℕ}
    (u : Fin N → ℝ) (hu : ∀ i, 0 < u i)
    {ι : Type*} [Fintype ι] (g : ι → Fin N) (hg : Function.Injective g) :
    (inhomogeneousProbeMeasure W u hu).map (fun x i => x (g i)) =
      Measure.pi (fun i : ι => (stepPMF W (hu (g i))).toMeasure) := by
  let μ (i : Fin N) := (stepPMF W (hu i)).toMeasure
  have hI : iIndepFun (fun i (x : Fin N → ℕ) => x i) (inhomogeneousProbeMeasure W u hu) :=
    iIndepFun_pi (X := fun _ : Fin N => (id : ℕ → ℕ)) (fun _ => measurable_id.aemeasurable)
  have hM : ∀ i : ι, Measurable (fun x : Fin N → ℕ => x (g i)) := fun _ => measurable_pi_apply _
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hM i).aemeasurable)).mp (hI.precomp hg)]
  exact congrArg Measure.pi (funext fun i => (measurePreserving_eval μ (g i)).map_eq)

theorem anchorProbeMeasure_map_blocks (W : Weights) {N M : ℕ} (a : Fin N)
    (hL : M ≤ a.val) (hR : a.val + M ≤ N) {u k : ℝ} (hu : 0 < u) (huk : 0 < u + k) :
    (inhomogeneousProbeMeasure W (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)).map
      (fun x => (x ∘ leftProbeIndex a hL, x ∘ rightProbeIndex a hR)) =
      (probeProductMeasure W huk M).prod (probeProductMeasure W hu M) := by
  let e : Fin M ⊕ Fin M → Fin N := Sum.elim (leftProbeIndex a hL) (rightProbeIndex a hR)
  have he : Function.Injective e := by
    intro i j hij
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (leftProbeIndex_injective a hL hij)
    · change leftProbeIndex a hL i = rightProbeIndex a hR j at hij
      exact False.elim ((leftProbeIndex_lt a hL i).not_ge
        (hij ▸ anchor_le_rightProbeIndex a hR j))
    · change rightProbeIndex a hR i = leftProbeIndex a hL j at hij
      exact False.elim ((leftProbeIndex_lt a hL j).not_ge
        (hij ▸ anchor_le_rightProbeIndex a hR i))
    · exact congrArg Sum.inr (rightProbeIndex_injective a hR hij)
  let F (x : Fin N → ℕ) (i : Fin M ⊕ Fin M) := x (e i)
  let H (x : Fin M ⊕ Fin M → ℕ) := (x ∘ Sum.inl, x ∘ Sum.inr)
  have hmap := inhomogeneousProbeMeasure_map_coordinates W _ (anchorRowTilt_pos a hu huk) e he
  change (inhomogeneousProbeMeasure W _ _).map (H ∘ F) = _
  rw [← Measure.map_map (measurable_of_countable H) (measurable_of_countable F), hmap]
  have hStep : (fun i : Fin M ⊕ Fin M => (stepPMF W (anchorRowTilt_pos a hu huk (e i))).toMeasure) =
      Sum.elim (fun _ => (stepPMF W huk).toMeasure) (fun _ => (stepPMF W hu).toMeasure) := by
    funext i
    rcases i with i|i
    · have ht : anchorRowTilt a u k (e (Sum.inl i)) = u + k := if_pos (leftProbeIndex_lt a hL i)
      congr 2
    · have ht : anchorRowTilt a u k (e (Sum.inr i)) = u := if_neg (not_lt.mpr (anchor_le_rightProbeIndex a hR i))
      congr 2
  rw [hStep]
  let μ := Sum.elim (fun _ : Fin M => (stepPMF W huk).toMeasure)
    (fun _ : Fin M => (stepPMF W hu).toMeasure)
  letI (i : Fin M ⊕ Fin M) : SigmaFinite (μ i) := by
    rcases i with i|i
    · change SigmaFinite ((stepPMF W huk).toMeasure); infer_instance
    · change SigmaFinite ((stepPMF W hu).toMeasure); infer_instance
  exact (MeasureTheory.measurePreserving_sumPiEquivProdPi μ).map_eq

end

end SixVertexJams.Probe
