import AggarwalHuang.OrderedMidpointKernel

/-!
# Conditioning Gaussian midpoints on a distinguished rank

The paths above and below a fixed midpoint height are independent
conditioned on that height. Their walls are obtained by inserting the
height as a lower wall for the upper group and an upper wall for the lower group.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

noncomputable section

def midpointAboveIndex (p q : ℕ) (i : Fin p) : Fin (p+1+q) := i.castSucc.castAdd q

def midpointAnchorIndex (p q : ℕ) : Fin (p+1+q) := (Fin.last p).castAdd q

def midpointBelowIndex (p q : ℕ) (i : Fin q) : Fin (p+1+q) := Fin.natAdd (p+1) i

private theorem midpointAboveIndex_strictMono (p q : ℕ) :
    StrictMono (midpointAboveIndex p q) := fun _ _ h => h

private theorem midpointBelowIndex_strictMono (p q : ℕ) :
    StrictMono (midpointBelowIndex p q) := by
  intro i j h
  change p+1+i.val < p+1+j.val
  exact Nat.add_lt_add_left h _

private theorem midpointAboveIndex_lt_anchor (p q : ℕ) (i : Fin p) :
    midpointAboveIndex p q i < midpointAnchorIndex p q :=
  i.isLt

private theorem midpointAnchorIndex_lt_below (p q : ℕ) (i : Fin q) :
    midpointAnchorIndex p q < midpointBelowIndex p q i := by
  change p < p+1+i.val
  omega

theorem midpointIndex_cases {p q : ℕ} (j : Fin (p+1+q)) :
    (∃ i, j = midpointAboveIndex p q i) ∨
      j = midpointAnchorIndex p q ∨ (∃ i, j = midpointBelowIndex p q i) := by
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inl rfl)
    | cast i => exact Or.inl ⟨i, rfl⟩
  | right j => exact Or.inr (Or.inr ⟨j, rfl⟩)

private def midpointRankFirstSplit (p q : ℕ) : (Fin (p+1+q) → ℝ) ≃ᵐ
    ((Fin (p+1) → ℝ) × (Fin q → ℝ)) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin (p+1+q) => ℝ) finSumFinEquiv).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (p+1) ⊕ Fin q => ℝ))

/-- Split a midpoint vector into anchor height, upper ranks, and lower ranks. -/
def midpointRankSplit (p q : ℕ) : (Fin (p+1+q) → ℝ) ≃ᵐ
    ℝ × (Fin p → ℝ) × (Fin q → ℝ) :=
  (midpointRankFirstSplit p q).trans
    (((bottomMidpointSplit p).prodCongr (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.prodAssoc : (ℝ × (Fin p → ℝ)) × (Fin q → ℝ) ≃ᵐ _))

private theorem midpointRankFirstSplit_fst {p q : ℕ} (x : Fin (p+1+q) → ℝ) (j : Fin (p+1)) :
    (midpointRankFirstSplit p q x).1 j = x (j.castAdd q) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin (p+1+q) => ℝ) finSumFinEquiv
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (p+1+q) => ℝ)
      finSumFinEquiv).symm x) (Sum.inl j : Fin (p+1) ⊕ Fin q)
  rw [MeasurableEquiv.apply_symm_apply, finSumFinEquiv_apply_left] at h
  exact h.symm

private theorem midpointRankFirstSplit_snd {p q : ℕ} (x : Fin (p+1+q) → ℝ) (j : Fin q) :
    (midpointRankFirstSplit p q x).2 j = x (Fin.natAdd (p+1) j) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin (p+1+q) => ℝ) finSumFinEquiv
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (p+1+q) => ℝ)
      finSumFinEquiv).symm x) (Sum.inr j : Fin (p+1) ⊕ Fin q)
  rw [MeasurableEquiv.apply_symm_apply, finSumFinEquiv_apply_right] at h
  exact h.symm

@[simp] theorem midpointRankSplit_anchor {p q : ℕ} (x : Fin (p+1+q) → ℝ) :
    (midpointRankSplit p q x).1 = x (midpointAnchorIndex p q) :=
  midpointRankFirstSplit_fst x (Fin.last p)

@[simp] theorem midpointRankSplit_above {p q : ℕ} (x : Fin (p+1+q) → ℝ) (i : Fin p) :
    (midpointRankSplit p q x).2.1 i = x (midpointAboveIndex p q i) := by
  change (bottomMidpointSplit p (midpointRankFirstSplit p q x).1).2 i = _
  rw [bottomMidpointSplit_snd]
  exact midpointRankFirstSplit_fst x i.castSucc

@[simp] theorem midpointRankSplit_below {p q : ℕ} (x : Fin (p+1+q) → ℝ) (i : Fin q) :
    (midpointRankSplit p q x).2.2 i = x (midpointBelowIndex p q i) :=
  midpointRankFirstSplit_snd x i

/-- Region after splitting off the anchor. -/
def midpointRankRegion (p q : ℕ) (l u : ℝ) :
    Set (ℝ × (Fin p → ℝ) × (Fin q → ℝ)) :=
  {x | x.1 ∈ Ioo l u ∧
    x.2.1 ∈ orderedMidpointRegion x.1 u ∧
    x.2.2 ∈ orderedMidpointRegion l x.1}

theorem preimage_midpointRankRegion {p q : ℕ} (l u : ℝ) :
    midpointRankSplit p q ⁻¹' midpointRankRegion p q l u = orderedMidpointRegion l u := by
  ext x
  simp only [Set.mem_preimage, midpointRankRegion, orderedMidpointRegion, Set.mem_setOf_eq,
    midpointRankSplit_anchor]
  constructor
  · rintro ⟨hA, ⟨hUpper, hUpperBounds⟩, ⟨hLower, hLowerBounds⟩⟩
    have hU (i j : Fin p) (h : i < j) : x (midpointAboveIndex p q j) <
        x (midpointAboveIndex p q i) := by
      simpa only [midpointRankSplit_above] using hUpper h
    have hL (i j : Fin q) (h : i < j) : x (midpointBelowIndex p q j) <
        x (midpointBelowIndex p q i) := by
      simpa only [midpointRankSplit_below] using hLower h
    simp only [midpointRankSplit_above, midpointRankSplit_below] at hUpperBounds hLowerBounds
    constructor
    · intro i j hij
      rcases midpointIndex_cases i with ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ <;>
        rcases midpointIndex_cases j with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
      · exact hU i j hij
      · exact (hUpperBounds i).1
      · exact (hLowerBounds j).2.trans (hUpperBounds i).1
      · exact ((midpointAboveIndex_lt_anchor p q j).not_gt hij).elim
      · exact ((lt_irrefl _ hij)).elim
      · exact (hLowerBounds j).2
      · exact (((midpointAboveIndex_lt_anchor p q j).trans
          (midpointAnchorIndex_lt_below p q i)).not_gt hij).elim
      · exact ((midpointAnchorIndex_lt_below p q i).not_gt hij).elim
      · exact hL i j (Nat.lt_of_add_lt_add_left hij)
    · intro i
      rcases midpointIndex_cases i with ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact ⟨hA.1.trans (hUpperBounds i).1, (hUpperBounds i).2⟩
      · exact hA
      · exact ⟨(hLowerBounds i).1, (hLowerBounds i).2.trans hA.2⟩
  · rintro ⟨hAnti, hBounds⟩
    refine ⟨hBounds _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact fun i j hij => by
        simpa only [midpointRankSplit_above] using hAnti (midpointAboveIndex_strictMono p q hij)
    · intro i
      simpa only [midpointRankSplit_above] using
        And.intro (hAnti (midpointAboveIndex_lt_anchor p q i)) (hBounds (midpointAboveIndex p q i)).2
    · exact fun i j hij => by
        simpa only [midpointRankSplit_below] using hAnti (midpointBelowIndex_strictMono p q hij)
    · intro i
      simpa only [midpointRankSplit_below] using
        And.intro (hBounds (midpointBelowIndex p q i)).1 (hAnti (midpointAnchorIndex_lt_below p q i))

theorem measurableSet_midpointRankRegion (p q : ℕ) (l u : ℝ) :
    MeasurableSet (midpointRankRegion p q l u) := by
  rw [← (midpointRankSplit p q).measurableSet_preimage, preimage_midpointRankRegion]
  exact measurableSet_orderedMidpointRegion l u

private theorem map_midpointRankFirstSplit_independentMidpointLaw {p q : ℕ}
    (m : Fin (p+1+q) → ℝ) (v : NNReal) :
    (independentMidpointLaw m v).map (midpointRankFirstSplit p q) =
      (independentMidpointLaw (fun i => m (i.castAdd q)) v).prod
        (independentMidpointLaw (fun i => m (Fin.natAdd (p+1) i)) v) := by
  let e : Fin (p+1) ⊕ Fin q ≃ Fin (p+1+q) := finSumFinEquiv
  let ρ (i : Fin (p+1+q)) := gaussianReal (m i) v
  have hπ := measurePreserving_piCongrLeft ρ e
  have hProd := measurePreserving_sumPiEquivProdPi (X := fun _ => ℝ) (fun i => ρ (e i))
  exact ((hProd.comp hπ.symm).map_eq : _)

theorem map_midpointRankSplit_independentMidpointLaw {p q : ℕ}
    (m : Fin (p+1+q) → ℝ) (v : NNReal) :
    (independentMidpointLaw m v).map (midpointRankSplit p q) =
      (gaussianReal (m (midpointAnchorIndex p q)) v).prod
        ((independentMidpointLaw (m ∘ midpointAboveIndex p q) v).prod
          (independentMidpointLaw (m ∘ midpointBelowIndex p q) v)) := by
  unfold midpointRankSplit
  simp only [MeasurableEquiv.coe_trans]
  rw [← Measure.map_map
    ((MeasurableEquiv.prodAssoc : (ℝ × (Fin p → ℝ)) × (Fin q → ℝ) ≃ᵐ _).measurable.comp
      ((bottomMidpointSplit p).prodCongr (MeasurableEquiv.refl (Fin q → ℝ))).measurable)
    (midpointRankFirstSplit p q).measurable]
  rw [← Measure.map_map
    (MeasurableEquiv.prodAssoc : (ℝ × (Fin p → ℝ)) × (Fin q → ℝ) ≃ᵐ _).measurable
    ((bottomMidpointSplit p).prodCongr (MeasurableEquiv.refl (Fin q → ℝ))).measurable]
  rw [map_midpointRankFirstSplit_independentMidpointLaw]
  change (Measure.map (MeasurableEquiv.prodAssoc : (ℝ × (Fin p → ℝ)) × (Fin q → ℝ) ≃ᵐ _)
    (Measure.map (Prod.map (bottomMidpointSplit p) id) (_ : Measure _))) = _
  rw [← Measure.map_prod_map _ _ (bottomMidpointSplit p).measurable measurable_id,
    Measure.map_id, map_bottomMidpointSplit_independentMidpointLaw]
  exact (measurePreserving_prodAssoc _ _ _).map_eq

theorem map_midpointRankSplit_orderedMidpointLaw {p q : ℕ}
    (m : Fin (p+1+q) → ℝ) (v : NNReal) (l u : ℝ) :
    (orderedMidpointLaw m v l u).map (midpointRankSplit p q) =
      ((gaussianReal (m (midpointAnchorIndex p q)) v).prod
        ((independentMidpointLaw (m ∘ midpointAboveIndex p q) v).prod
          (independentMidpointLaw (m ∘ midpointBelowIndex p q) v)))[|
            midpointRankRegion p q l u] := by
  rw [← map_midpointRankSplit_independentMidpointLaw]
  ext s hs
  have hm := (midpointRankSplit p q).measurable
  rw [orderedMidpointLaw, Measure.map_apply hm hs, cond_apply' (hm hs), cond_apply' hs,
    Measure.map_apply hm (measurableSet_midpointRankRegion p q l u),
    Measure.map_apply hm ((measurableSet_midpointRankRegion p q l u).inter hs),
    preimage_inter, preimage_midpointRankRegion]

private theorem cond_prod_rectangle {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set α) (B : Set β) :
    (μ.prod ν)[|A ×ˢ B] = (μ[|A]).prod (ν[|B]) := by
  ext E hE
  simp only [ProbabilityTheory.cond, smul_eq_mul, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, Measure.prod_prod, Measure.smul_apply, smul_smul]
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl (measure_ne_top _ _)),
    mul_comm (μ A)⁻¹ (ν B)⁻¹]

/-- After the anchor is fixed, its two neighboring blocks have independent
ordered midpoint laws, with the anchor height as their new common wall. -/
theorem midpointRank_sectionConditionKernel_apply {p q : ℕ}
    (m : Fin (p+1+q) → ℝ) {v : NNReal} (hv : v ≠ 0)
    {l u x : ℝ} (hx : x ∈ Ioo l u) :
    sectionConditionKernel
      ((independentMidpointLaw (m ∘ midpointAboveIndex p q) v).prod
        (independentMidpointLaw (m ∘ midpointBelowIndex p q) v))
      (midpointRankRegion p q l u) (measurableSet_midpointRankRegion p q l u) (0,0) x =
      (orderedMidpointLaw (m ∘ midpointAboveIndex p q) v x u).prod
        (orderedMidpointLaw (m ∘ midpointBelowIndex p q) v l x) := by
  let μ := independentMidpointLaw (m ∘ midpointAboveIndex p q) v
  let ν := independentMidpointLaw (m ∘ midpointBelowIndex p q) v
  have h : Prod.mk x ⁻¹' midpointRankRegion p q l u =
      orderedMidpointRegion x u ×ˢ orderedMidpointRegion l x := by
    ext y
    have hx' : l < x ∧ x < u := hx
    simp [midpointRankRegion, hx']
  have hPos : (μ.prod ν) (Prod.mk x ⁻¹' midpointRankRegion p q l u) ≠ 0 := by
    rw [h, Measure.prod_prod]
    exact mul_ne_zero
      (independentMidpointLaw_orderedMidpointRegion_pos _ hv hx.2).ne'
      (independentMidpointLaw_orderedMidpointRegion_pos _ hv hx.1).ne'
  rw [sectionConditionKernel_apply_of_ne_zero (μ.prod ν) _ hPos, h, cond_prod_rectangle]
  rfl

/-- The full disintegration of the midpoint law at any anchor rank. -/
theorem orderedMidpointLaw_rank_disintegrate {p q : ℕ}
    (m : Fin (p+1+q) → ℝ) (v : NNReal) (l u : ℝ) :
    let μ := (orderedMidpointLaw m v l u).map (midpointRankSplit p q)
    μ = μ.fst ⊗ₘ sectionConditionKernel
      ((independentMidpointLaw (m ∘ midpointAboveIndex p q) v).prod
        (independentMidpointLaw (m ∘ midpointBelowIndex p q) v))
      (midpointRankRegion p q l u) (measurableSet_midpointRankRegion p q l u) (0,0) := by
  dsimp only
  rw [map_midpointRankSplit_orderedMidpointLaw]
  exact cond_prod_eq_sectionConditionKernel _ (0,0)

/-- The anchor marginal is the original marginal at the selected rank. -/
theorem fst_map_midpointRankSplit {p q : ℕ} (μ : Measure (Fin (p+1+q) → ℝ)) :
    (μ.map (midpointRankSplit p q)).fst = μ.map (fun z => z (midpointAnchorIndex p q)) := by
  unfold Measure.fst
  rw [Measure.map_map measurable_fst (midpointRankSplit p q).measurable]
  rfl

theorem ae_fst_map_midpointRankSplit_mem {p q : ℕ} (m : Fin (p+1+q) → ℝ)
    (v : NNReal) (l u : ℝ) :
    ∀ᵐ x ∂((orderedMidpointLaw m v l u).map (midpointRankSplit p q)).fst,
      x ∈ Ioo l u := by
  rw [fst_map_midpointRankSplit]
  apply (ae_map_iff (measurable_pi_apply (midpointAnchorIndex p q)).aemeasurable
    measurableSet_Ioo).mpr
  exact (ae_orderedMidpointLaw_mem_orderedMidpointRegion m v l u).mono fun x hx => hx.2 _


end
end AggarwalHuang
