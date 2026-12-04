module

public import HalfSpaceKPZ.Probability.NoiseProducts
public import HalfSpaceKPZ.Probability.OrderedIntervalTests
import Mathlib.Algebra.BigOperators.Fin

/-! # Splicing multiple Wiener integrals on disjoint time slabs -/

noncomputable section

public section

open MeasureTheory Set
open scoped BigOperators

namespace HalfSpaceKPZ

/-- The deterministic restriction to times strictly before the cut. -/
@[expose] def timesBefore (r : ℝ) : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iio r

/-- The deterministic restriction to times strictly after the cut. -/
@[expose] def timesAfter (r : ℝ) : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi r

theorem measurableSet_timesBefore (r : ℝ) : MeasurableSet (timesBefore r) :=
  measurable_snd measurableSet_Iio

theorem measurableSet_timesAfter (r : ℝ) : MeasurableSet (timesAfter r) :=
  measurable_snd measurableSet_Ioi

theorem disjoint_timesBefore_timesAfter (r : ℝ) : Disjoint (timesBefore r) (timesAfter r) :=
  disjoint_left.mpr fun _ hl hr ↦ (lt_irrefl r) (hr.trans hl)

private def splitPoints {m n : ℕ} (z : Fin (m + n) → ℝ × ℝ) :
    (Fin m → ℝ × ℝ) × (Fin n → ℝ × ℝ) :=
  (fun i ↦ z (i.castAdd n), fun j ↦ z (j.natAdd m))

private theorem measurePreserving_splitPoints (m n : ℕ) :
    MeasurePreserving (splitPoints (m := m) (n := n)) volume
      ((volume : Measure (Fin m → ℝ × ℝ)).prod (volume : Measure (Fin n → ℝ × ℝ))) := by
  let α : Fin m ⊕ Fin n → Type := fun _ ↦ ℝ × ℝ
  let e : Fin (m + n) ≃ Fin m ⊕ Fin n := (finSumFinEquiv (m := m) (n := n)).symm
  have h₁ := volume_measurePreserving_piCongrLeft α e
  have h₂ := volume_measurePreserving_sumPiEquivProdPi α
  convert h₂.comp h₁ using 1
  funext z
  apply Prod.ext
  · funext i
    change z (i.castAdd n) = MeasurableEquiv.piCongrLeft α e z (Sum.inl i)
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := α) e z (e.symm (Sum.inl i))
    rw [e.apply_symm_apply, show e.symm (Sum.inl i) = i.castAdd n from rfl] at h
    exact h.symm
  · funext i
    change z (i.natAdd m) = MeasurableEquiv.piCongrLeft α e z (Sum.inr i)
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := α) e z (e.symm (Sum.inr i))
    rw [e.apply_symm_apply, show e.symm (Sum.inr i) = i.natAdd m from rfl] at h
    exact h.symm

/-- The first block of insertion coordinates has its original Lebesgue measure
class under projection from the full tuple. -/
theorem quasiMeasurePreserving_splitPoints_left (m n : ℕ) :
    QuasiMeasurePreserving (fun z : Fin (m + n) → ℝ × ℝ ↦ fun i : Fin m ↦ z (i.castAdd n))
      volume volume :=
  Measure.quasiMeasurePreserving_fst.comp (measurePreserving_splitPoints m n).quasiMeasurePreserving

/-- The second block of insertion coordinates has its original Lebesgue measure
class under projection from the full tuple. -/
theorem quasiMeasurePreserving_splitPoints_right (m n : ℕ) :
    QuasiMeasurePreserving (fun z : Fin (m + n) → ℝ × ℝ ↦ fun j : Fin n ↦ z (j.natAdd m))
      volume volume :=
  Measure.quasiMeasurePreserving_snd.comp (measurePreserving_splitPoints m n).quasiMeasurePreserving

private def l2Splice {m n : ℕ} :
    Lp ℝ 2 (volume : Measure (Fin m → ℝ × ℝ)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 (volume : Measure (Fin (m + n) → ℝ × ℝ)) :=
  let P := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    (measurePreserving_splitPoints m n)).toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ _ _ _ P).comp l2TensorCLM

private theorem l2Splice_apply {m n : ℕ} (F : Lp ℝ 2 (volume : Measure (Fin m → ℝ × ℝ)))
    (G : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) :
    l2Splice F G = Lp.compMeasurePreserving _ (measurePreserving_splitPoints m n) (l2Tensor F G) := by
  rw [l2Splice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, l2TensorCLM_apply]
  rfl

private theorem coeFn_l2Splice {m n : ℕ} (F : Lp ℝ 2 (volume : Measure (Fin m → ℝ × ℝ)))
    (G : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) :
    ⇑(l2Splice F G) =ᵐ[volume] fun z ↦ F (splitPoints z).1 * G (splitPoints z).2 := by
  rw [l2Splice_apply]
  exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_splitPoints m n)).trans
    ((measurePreserving_splitPoints m n).quasiMeasurePreserving.ae_eq_comp (coeFn_l2Tensor F G))

private theorem splitPoints_ordered {m n : ℕ} {r : ℝ} {z : Fin (m + n) → ℝ × ℝ}
    (hF : (splitPoints z).1 ∈ orderedSimplexWithin m (timesBefore r))
    (hG : (splitPoints z).2 ∈ orderedSimplexWithin n (timesAfter r)) : z ∈ orderedSimplex (m + n) := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j hij
      exact hF.1 (show i < j from hij)
    · intro j _
      have hl : (z (i.castAdd n)).2 < r := hF.2 i (mem_univ i)
      have hr : r < (z (j.natAdd m)).2 := hG.2 j (mem_univ j)
      exact hl.trans hr
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j hij
      exact False.elim (Nat.not_lt_of_ge
        (j.isLt.le.trans (Nat.le_add_right m i.val)) hij)
    · intro j hij
      exact hG.1 ((Fin.natAdd_lt_natAdd_iff m).mp hij)

private theorem l2Splice_mem_ordered {m n : ℕ} {r : ℝ}
    (F : OrderedWienerTestsWithin m (timesBefore r)) (G : OrderedWienerTestsWithin n (timesAfter r)) :
    l2Splice F.val G.val ∈ OrderedWienerTests (m + n) := by
  apply (mem_supportedL2_iff volume).mpr
  apply (ae_restrict_iff' (measurableSet_orderedSimplex (m + n)).compl).mpr
  have hF : ∀ᵐ w ∂(volume : Measure (Fin m → ℝ × ℝ)), w ∉ orderedSimplexWithin m (timesBefore r) →
      F.val w = 0 := (ae_restrict_iff' (measurableSet_orderedSimplexWithin _ (measurableSet_timesBefore r)).compl).mp
        ((mem_supportedL2_iff volume).mp F.property)
  have hG : ∀ᵐ w ∂(volume : Measure (Fin n → ℝ × ℝ)), w ∉ orderedSimplexWithin n (timesAfter r) →
      G.val w = 0 := (ae_restrict_iff' (measurableSet_orderedSimplexWithin _ (measurableSet_timesAfter r)).compl).mp
        ((mem_supportedL2_iff volume).mp G.property)
  have hMP := measurePreserving_splitPoints m n
  have hF' := (Measure.quasiMeasurePreserving_fst.comp hMP.quasiMeasurePreserving).ae hF
  have hG' := (Measure.quasiMeasurePreserving_snd.comp hMP.quasiMeasurePreserving).ae hG
  filter_upwards [coeFn_l2Splice F.val G.val, hF', hG'] with z hz hf hg hn
  simp only [Function.comp_def] at hf hg
  rw [hz]
  change F.val (splitPoints z).1 * G.val (splitPoints z).2 = (0 : ℝ)
  by_cases h₁ : (splitPoints z).1 ∈ orderedSimplexWithin m (timesBefore r)
  · rw [hg (fun h₂ ↦ hn (splitPoints_ordered h₁ h₂)), mul_zero]
  · rw [hf h₁, zero_mul]

/-- Concatenate two square-integrable ordered kernels separated by a fixed time. -/
def orderedSplice {m n : ℕ} (r : ℝ) :
    OrderedWienerTestsWithin m (timesBefore r) →L[ℝ] OrderedWienerTestsWithin n (timesAfter r) →L[ℝ]
      OrderedWienerTests (m + n) :=
  let P := (OrderedWienerTests (m + n)).orthogonalProjectionOnto
  (ContinuousLinearMap.compL ℝ _ _ _ P).comp
    (l2Splice.bilinearComp (OrderedWienerTestsWithin m (timesBefore r)).subtypeL
      (OrderedWienerTestsWithin n (timesAfter r)).subtypeL)

private theorem orderedSplice_apply_val {m n : ℕ} {r : ℝ}
    (F : OrderedWienerTestsWithin m (timesBefore r)) (G : OrderedWienerTestsWithin n (timesAfter r)) :
    (orderedSplice r F G).val = l2Splice F.val G.val := by
  change ((OrderedWienerTests (m + n)).orthogonalProjectionOnto (l2Splice F.val G.val)).val = _
  exact congrArg Subtype.val ((OrderedWienerTests (m + n)).orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨l2Splice F.val G.val, l2Splice_mem_ordered F G⟩)

/-- The spliced test is the product of the two tests on successive blocks of
insertion points. -/
theorem coeFn_orderedSplice {m n : ℕ} {r : ℝ}
    (F : OrderedWienerTestsWithin m (timesBefore r)) (G : OrderedWienerTestsWithin n (timesAfter r)) :
    ⇑(orderedSplice r F G).val =ᵐ[volume] fun z ↦
      F.val (fun i ↦ z (i.castAdd n)) * G.val (fun j ↦ z (j.natAdd m)) := by
  rw [orderedSplice_apply_val]
  exact coeFn_l2Splice F.val G.val

theorem norm_orderedSplice {m n : ℕ} {r : ℝ}
    (F : OrderedWienerTestsWithin m (timesBefore r)) (G : OrderedWienerTestsWithin n (timesAfter r)) :
    ‖orderedSplice r F G‖ = ‖F‖ * ‖G‖ := by
  change ‖(orderedSplice r F G).val‖ = ‖F.val‖ * ‖G.val‖
  rw [orderedSplice_apply_val, l2Splice_apply, Lp.norm_compMeasurePreserving, norm_l2Tensor]


private def beforeIntervalTests {m : ℕ} {r : ℝ} (D : OrderedSlabBox m)
    (f : ∀ i, SupportedTests (restrictSlabs (timesBefore r) D i)) :
    OrderedIntervalTests m := by
  let F := (OrderedSlabProduct.of_restrictSlabs _ D f).toIntervalTests
  refine ⟨F.lower, fun i ↦ min (F.upper i) r, fun _ _ h ↦ (min_le_left ..).trans (F.ordered h), ?_⟩
  intro i
  refine ⟨(f i).val, ?_⟩
  filter_upwards [(F.test i).property, (f i).property] with z hF hf hz
  by_cases hr : z.2 < r
  · refine hF (fun h ↦ hz ⟨h.1, lt_min h.2 hr⟩)
  · exact hf (fun h ↦ hr h.2)

private def afterIntervalTests {n : ℕ} {r : ℝ} (D : OrderedSlabBox n)
    (g : ∀ i, SupportedTests (restrictSlabs (timesAfter r) D i)) :
    OrderedIntervalTests n := by
  let G := (OrderedSlabProduct.of_restrictSlabs _ D g).toIntervalTests
  refine ⟨fun i ↦ max (G.lower i) r, G.upper, fun _ _ h ↦ (G.ordered h).trans (le_max_left ..), ?_⟩
  intro i
  refine ⟨(g i).val, ?_⟩
  filter_upwards [(G.test i).property, (g i).property] with z hG hg hz
  by_cases hr : r < z.2
  · refine hG (fun h ↦ hz ⟨max_lt h.1 hr, h.2⟩)
  · exact hg (fun h ↦ hr h.2)

private def OrderedIntervalTests.appendAt {m n : ℕ} {r : ℝ} (F : OrderedIntervalTests m)
    (G : OrderedIntervalTests n) (hf : ∀ i, F.upper i ≤ r) (hg : ∀ j, r ≤ G.lower j) :
    OrderedIntervalTests (m + n) where
  lower := Fin.append F.lower G.lower
  upper := Fin.append F.upper G.upper
  ordered := by
    intro i j
    refine Fin.addCases ?_ ?_ i
    · intro i
      refine Fin.addCases ?_ ?_ j
      · intro j hij
        simpa only [Fin.append_left] using F.ordered (show i < j from hij)
      · intro j _
        simpa only [Fin.append_left, Fin.append_right] using (hf i).trans (hg j)
    · intro i
      refine Fin.addCases ?_ ?_ j
      · intro j hij
        exact False.elim (Nat.not_lt_of_ge (j.isLt.le.trans (Nat.le_add_right m i.val)) hij)
      · intro j hij
        simpa only [Fin.append_right] using G.ordered ((Fin.natAdd_lt_natAdd_iff m).mp hij)
  test := Fin.addCases
    (fun i ↦ ⟨(F.test i).val, by simpa only [Fin.append_left] using (F.test i).property⟩)
    (fun j ↦ ⟨(G.test j).val, by simpa only [Fin.append_right] using (G.test j).property⟩)

private theorem OrderedIntervalTests.appendAt_test_castAdd {m n : ℕ} {r : ℝ}
    (F : OrderedIntervalTests m) (G : OrderedIntervalTests n)
    (hf : ∀ i, F.upper i ≤ r) (hg : ∀ j, r ≤ G.lower j) (i : Fin m) :
    ((F.appendAt G hf hg).test (i.castAdd n)).val = (F.test i).val := by
  simp only [appendAt, Fin.addCases_left]

private theorem OrderedIntervalTests.appendAt_test_natAdd {m n : ℕ} {r : ℝ}
    (F : OrderedIntervalTests m) (G : OrderedIntervalTests n)
    (hf : ∀ i, F.upper i ≤ r) (hg : ∀ j, r ≤ G.lower j) (j : Fin n) :
    ((F.appendAt G hf hg).test (j.natAdd m)).val = (G.test j).val := by
  simp only [appendAt, Fin.addCases_right]

private theorem tensor_appendAt {m n : ℕ} {r : ℝ}
    (F : OrderedIntervalTests m) (G : OrderedIntervalTests n)
    (hf : ∀ i, F.upper i ≤ r) (hg : ∀ j, r ≤ G.lower j) :
    (F.appendAt G hf hg).tensor = l2Splice F.tensor G.tensor := by
  apply Lp.ext
  let he := measurePreserving_splitPoints m n
  let h₁ := (Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving)
  let h₂ := (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving)
  filter_upwards [coeFn_slabTensor (F.appendAt G hf hg).test, coeFn_l2Splice F.tensor G.tensor,
    h₁.ae_eq_comp (coeFn_slabTensor F.test), h₂.ae_eq_comp (coeFn_slabTensor G.test)] with z hF hG hL hR
  change slabTensor (F.appendAt G hf hg).test z = l2Splice F.tensor G.tensor z
  rw [hF, hG, show F.tensor (splitPoints z).1 = _ from hL, show G.tensor (splitPoints z).2 = _ from hR,
    Fin.prod_univ_add]
  simp only [OrderedIntervalTests.appendAt_test_castAdd, OrderedIntervalTests.appendAt_test_natAdd,
    Function.comp_def, splitPoints]

private theorem coeFn_integral_appendAt {m n : ℕ} {r : ℝ}
    (F : OrderedIntervalTests m) (G : OrderedIntervalTests n)
    (hf : ∀ i, F.upper i ≤ r) (hg : ∀ j, r ≤ G.lower j) :
    ⇑(F.appendAt G hf hg).integral =ᵐ[whiteNoiseLaw] fun ω ↦ F.integral ω * G.integral ω := by
  let J := F.appendAt G hf hg
  filter_upwards [coeFn_elementaryWienerL2 J.test J.pairwiseDisjoint_slab,
    coeFn_elementaryWienerL2 F.test F.pairwiseDisjoint_slab,
    coeFn_elementaryWienerL2 G.test G.pairwiseDisjoint_slab] with ω hJ hF hG
  change J.integral ω = F.integral ω * G.integral ω
  rw [show J.integral ω = _ from hJ, show F.integral ω = _ from hF, show G.integral ω = _ from hG]
  simp only [elementaryWiener, J, Fin.prod_univ_add,
    OrderedIntervalTests.appendAt_test_castAdd, OrderedIntervalTests.appendAt_test_natAdd]

private theorem splice_on_slabTensors {m n : ℕ} {r : ℝ}
    (D : OrderedSlabBox m) (f : ∀ i, SupportedTests (restrictSlabs (timesBefore r) D i))
    (E : OrderedSlabBox n) (g : ∀ i, SupportedTests (restrictSlabs (timesAfter r) E i)) :
    let F := restrictedSlabTensor (measurableSet_timesBefore r) D f
    let G := restrictedSlabTensor (measurableSet_timesAfter r) E g
    orderedWienerIntegral (m + n) (orderedSplice r F G) =
      independentNoiseProduct (disjoint_timesBefore_timesAfter r)
        (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) F)
        (restrictedOrderedWienerIntegral (measurableSet_timesAfter r) G) := by
  intro F G
  let L := beforeIntervalTests D f
  let R := afterIntervalTests E g
  have hL (i : Fin m) : L.upper i ≤ r := min_le_right ..
  have hR (j : Fin n) : r ≤ R.lower j := le_max_right ..
  let H := L.appendAt R hL hR
  have heL : L.tensor = F.val := by
    apply Lp.ext
    filter_upwards [coeFn_slabTensor L.test, coeFn_slabTensor f] with z h₁ h₂
    exact h₁.trans h₂.symm
  have heR : R.tensor = G.val := by
    apply Lp.ext
    filter_upwards [coeFn_slabTensor R.test, coeFn_slabTensor g] with z h₁ h₂
    exact h₁.trans h₂.symm
  have hFG : orderedSplice r F G = ⟨H.tensor, H.tensor_mem_orderedWienerTests⟩ := by
    apply Subtype.ext
    rw [orderedSplice_apply_val, ← heL, ← heR]
    exact (tensor_appendAt L R hL hR).symm
  have hIL : (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) F).val = L.integral := by
    change orderedWienerIntegral m ⟨F.val, _⟩ = L.integral
    exact (congrArg (orderedWienerIntegral m) (Subtype.ext heL.symm)).trans
      (orderedWienerIntegral_intervalTensor L)
  have hIR : (restrictedOrderedWienerIntegral (measurableSet_timesAfter r) G).val = R.integral := by
    change orderedWienerIntegral n ⟨G.val, _⟩ = R.integral
    exact (congrArg (orderedWienerIntegral n) (Subtype.ext heR.symm)).trans
      (orderedWienerIntegral_intervalTensor R)
  rw [hFG, orderedWienerIntegral_intervalTensor]
  apply Lp.ext
  have hProd := coeFn_independentNoiseProduct (disjoint_timesBefore_timesAfter r)
    (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) F)
    (restrictedOrderedWienerIntegral (measurableSet_timesAfter r) G)
  simp only [hIL, hIR] at hProd
  exact (coeFn_integral_appendAt L R hL hR).trans hProd.symm

/-- Integrating a tensor across a deterministic time cut gives the product of its
two Wiener integrals on the independent restrictions. -/
theorem orderedWienerIntegral_splice {m n : ℕ} (r : ℝ)
    (F : OrderedWienerTestsWithin m (timesBefore r)) (G : OrderedWienerTestsWithin n (timesAfter r)) :
    orderedWienerIntegral (m + n) (orderedSplice r F G) =
      independentNoiseProduct (disjoint_timesBefore_timesAfter r)
        (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) F)
        (restrictedOrderedWienerIntegral (measurableSet_timesAfter r) G) := by
  let L := (ContinuousLinearMap.compL ℝ _ _ _ (orderedWienerIntegral (m + n)).toContinuousLinearMap).comp
    (orderedSplice r)
  let R := (independentNoiseProduct (disjoint_timesBefore_timesAfter r)).bilinearComp
    (restrictedOrderedWienerIntegral (n := m) (measurableSet_timesBefore r)).toContinuousLinearMap
    (restrictedOrderedWienerIntegral (n := n) (measurableSet_timesAfter r)).toContinuousLinearMap
  have h : L.flip G = R.flip G := by
    refine orderedWienerTestsWithin_continuousLinearMap_ext (n := m) (measurableSet_timesBefore r)
      (u := L.flip G) (v := R.flip G) ?_
    intro D f
    let f' := restrictedSlabTensor (measurableSet_timesBefore r) D f
    have h' : L f' = R f' := by
      refine orderedWienerTestsWithin_continuousLinearMap_ext (n := n) (measurableSet_timesAfter r)
        (u := L f') (v := R f') ?_
      intro E g
      exact splice_on_slabTensors D f E g
    exact DFunLike.congr_fun h' G
  exact DFunLike.congr_fun h F

end HalfSpaceKPZ
