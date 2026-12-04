module

public import HalfSpaceKPZ.Probability.SHEChainComposition
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Composition at a deterministic time for each pair of chaos orders -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

variable {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
  (a b : ℝ × ℝ) {r : ℝ} (har : a.2 < r) (hrb : r < b.2)

/-- The kernel chain on the first interval, viewed as a test before the cut. -/
def chainBefore (m : ℕ) (w : ℝ) : OrderedWienerTestsWithin m (timesBefore r) :=
  ⟨(kernelChainTest (a := a) (b := (w,r)) (H (r - a.2)) har m).val,
    kernelChainTest_mem_orderedWienerTestsWithin (a := a) (b := (w,r)) (H (r - a.2)) har m
      (measurableSet_timesBefore r) (fun _ hz ↦ hz.2)⟩

/-- The kernel chain on the second interval, viewed as a test after the cut. -/
def chainAfter (n : ℕ) (w : ℝ) : OrderedWienerTestsWithin n (timesAfter r) :=
  ⟨(kernelChainTest (a := (w,r)) (b := b) (H (b.2 - r)) hrb n).val,
    kernelChainTest_mem_orderedWienerTestsWithin (a := (w,r)) (b := b) (H (b.2 - r)) hrb n
      (measurableSet_timesAfter r) (fun _ hz ↦ hz.1)⟩

/-- The (m,n) chain product at a fixed cut, using the intermediate position
as the parameter of the integrable family. -/
def sheSplitChainTest (m n : ℕ) (w : ℝ) : OrderedWienerTests (m + n) :=
  orderedSplice r (chainBefore H a har m w) (chainAfter H b hrb n w)

private theorem stronglyMeasurable_chainBefore (m : ℕ) :
    StronglyMeasurable (chainBefore H a har m) := by
  let E (w : ℝ) : DirectedEndpoints := ⟨(a,(w,r)), har⟩
  have hm : Measurable E :=
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)).subtype_mk
  apply (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
  change StronglyMeasurable (Subtype.val ∘
    (fun e : DirectedEndpoints ↦ kernelChainTest (H (e.val.2.2 - e.val.1.2)) e.property m) ∘ E)
  exact continuous_subtypeVal.comp_stronglyMeasurable
    ((stronglyMeasurable_kernelChainTest_family H m).comp_measurable hm)

private theorem stronglyMeasurable_chainAfter (n : ℕ) :
    StronglyMeasurable (chainAfter H b hrb n) := by
  let E (w : ℝ) : DirectedEndpoints := ⟨((w,r),b), hrb⟩
  have hm : Measurable E :=
    ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  apply (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
  change StronglyMeasurable (Subtype.val ∘
    (fun e : DirectedEndpoints ↦ kernelChainTest (H (e.val.2.2 - e.val.1.2)) e.property n) ∘ E)
  exact continuous_subtypeVal.comp_stronglyMeasurable
    ((stronglyMeasurable_kernelChainTest_family H n).comp_measurable hm)

private theorem norm_sheSplitChainTest_le (m n : ℕ) (w : ℝ) :
    ‖sheSplitChainTest H a b har hrb m n w‖ ≤
      (chaosEnvelope (H (r - a.2)).constant (r - a.2) m *
        chaosEnvelope (H (b.2 - r)).constant (b.2 - r) n) *
        (heatKernel (r - a.2).toNNReal (w - a.1) * heatKernel (b.2 - r).toNNReal (b.1 - w)) := by
  let C := chaosEnvelope (H (r - a.2)).constant (r - a.2) m
  let D := chaosEnvelope (H (b.2 - r)).constant (b.2 - r) n
  let s := (r - a.2).toNNReal
  let t := (b.2 - r).toNNReal
  rw [sheSplitChainTest, norm_orderedSplice]
  have hL : ‖chainBefore H a har m w‖ ≤ C * heatKernel s (w - a.1) := by
    change ‖kernelChainTest (a := a) (b := (w,r)) (H (r - a.2)) har m‖ ≤ _
    rw [← (orderedWienerIntegral m).norm_map]
    simpa only [sheChaosTerm] using norm_sheChaosTerm_le (a := a) (b := (w,r)) (H (r - a.2)) har m
  have hR : ‖chainAfter H b hrb n w‖ ≤ D * heatKernel t (b.1 - w) := by
    change ‖kernelChainTest (a := (w,r)) (b := b) (H (b.2 - r)) hrb n‖ ≤ _
    rw [← (orderedWienerIntegral n).norm_map]
    simpa only [sheChaosTerm] using norm_sheChaosTerm_le (a := (w,r)) (b := b) (H (b.2 - r)) hrb n
  exact (mul_le_mul hL hR (norm_nonneg _) (mul_nonneg (chaosEnvelope_nonneg _ _ _) (heatKernel_nonneg _ _))).trans
    (mul_mul_mul_comm C _ D _).le

theorem integrable_sheSplitChainTest (m n : ℕ) :
    Integrable (sheSplitChainTest H a b har hrb m n) := by
  have hs := (Real.toNNReal_pos.mpr (sub_pos.mpr har)).ne'
  have ht := (Real.toNNReal_pos.mpr (sub_pos.mpr hrb)).ne'
  have h0 := (integrable_heatKernel_between hs ht a.1 b.1).const_mul
    (chaosEnvelope (H (r - a.2)).constant (r - a.2) m *
      chaosEnvelope (H (b.2 - r)).constant (b.2 - r) n)
  have hc : Continuous (fun z : OrderedWienerTestsWithin m (timesBefore r) ×
      OrderedWienerTestsWithin n (timesAfter r) ↦ orderedSplice r z.1 z.2) :=
    ((orderedSplice r).continuous.comp continuous_fst).clm_apply continuous_snd
  have hm : StronglyMeasurable (sheSplitChainTest H a b har hrb m n) :=
    hc.comp_stronglyMeasurable ((stronglyMeasurable_chainBefore H a har m).prodMk
      (stronglyMeasurable_chainAfter H b hrb n))
  exact h0.mono' hm.aestronglyMeasurable (ae_of_all _ (norm_sheSplitChainTest_le H a b har hrb m n))

/-- The Wiener integral commutes with integrating the spliced chain in its
intermediate position. -/
theorem orderedWienerIntegral_integral_sheSplitChain (m n : ℕ) :
    orderedWienerIntegral (m + n) (∫ w, sheSplitChainTest H a b har hrb m n w) =
      ∫ w, independentNoiseProduct (disjoint_timesBefore_timesAfter r)
        (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) (chainBefore H a har m w))
        (restrictedOrderedWienerIntegral (measurableSet_timesAfter r) (chainAfter H b hrb n w)) := by
  rw [orderedWienerIntegral_bochnerIntegral]
  exact integral_congr_ae (ae_of_all _ fun w ↦ orderedWienerIntegral_splice r _ _)

private def splitCoefficient (m n : ℕ) (w : ℝ) (z : Fin (m + n) → ℝ × ℝ) : ℝ :=
  kernelChain p m a (w,r) (fun i ↦ z (i.castAdd n)) *
    kernelChain p n (w,r) b (fun j ↦ z (j.natAdd m))

include H in
private theorem measurable_splitCoefficient (m n : ℕ) :
    Measurable (Function.uncurry (splitCoefficient (p := p) a b (r := r) m n)) := by
  have hL : Measurable (fun q : ℝ × (Fin (m + n) → ℝ × ℝ) ↦ fun i : Fin m ↦ q.2 (i.castAdd n)) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (i.castAdd n)).comp measurable_snd
  have hR : Measurable (fun q : ℝ × (Fin (m + n) → ℝ × ℝ) ↦ fun j : Fin n ↦ q.2 (j.natAdd m)) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply (j.natAdd m)).comp measurable_snd
  have hM := measurable_fst.prodMk (measurable_const : Measurable (fun _ : ℝ × (Fin (m+n) → ℝ×ℝ) ↦ r))
  exact ((measurable_kernelChain (H 0).measurable m).comp
    (measurable_const.prodMk (hM.prodMk hL))).mul
    ((measurable_kernelChain (H 0).measurable n).comp
      (hM.prodMk (measurable_const.prodMk hR)))

private theorem coeFn_sheSplitChainTest (m n : ℕ) (w : ℝ) :
    ⇑(sheSplitChainTest H a b har hrb m n w).val =ᵐ[volume] splitCoefficient (p := p) a b (r := r) m n w := by
  let L := fun z : Fin (m + n) → ℝ × ℝ ↦ fun i : Fin m ↦ z (i.castAdd n)
  let R := fun z : Fin (m + n) → ℝ × ℝ ↦ fun j : Fin n ↦ z (j.natAdd m)
  have hL : QuasiMeasurePreserving L volume volume :=
    quasiMeasurePreserving_splitPoints_left m n
  have hR : QuasiMeasurePreserving R volume volume :=
    quasiMeasurePreserving_splitPoints_right m n
  refine (coeFn_orderedSplice _ _).trans ?_
  filter_upwards [hL.ae_eq_comp (coeFn_kernelChainTest (a := a) (b := (w,r)) (H (r - a.2)) har m),
    hR.ae_eq_comp (coeFn_kernelChainTest (a := (w,r)) (b := b) (H (b.2 - r)) hrb n)] with z h1 h2
  exact congrArg₂ (· * ·) h1 h2

/-- At a given split of the chaos order, integration in the intermediate
position gives the original chain on the region with that split. -/
theorem coeFn_integral_sheSplitChainTest (hp : HasHeatSemigroup p) (m n : ℕ) :
    ⇑(∫ w, sheSplitChainTest H a b har hrb m n w : OrderedWienerTests (m + n)).val =ᵐ[volume] fun z ↦
      if (∀ i : Fin m, (z (i.castAdd n)).2 < r) ∧ (∀ j : Fin n, r < (z (j.natAdd m)).2) then
        kernelChain p (m + n) a b z
      else 0 := by
  classical
  let L := (OrderedWienerTests (m + n)).subtypeL
  have hI := integrable_sheSplitChainTest H a b har hrb m n
  change ⇑(L (∫ w, sheSplitChainTest H a b har hrb m n w)) =ᵐ[volume] _
  rw [← L.integral_comp_comm hI]
  have hf := coeFn_integral_L2_eq_integral_pointwise (μ := volume) (η := volume)
    (measurable_splitCoefficient H a b (r := r) m n)
    (fun w ↦ (coeFn_sheSplitChainTest H a b har hrb m n w).symm)
    (L.integrable_comp hI)
  refine hf.trans (ae_of_all _ fun z ↦ ?_)
  let x (i : Fin m) := z (i.castAdd n)
  let y (j : Fin n) := z (j.natAdd m)
  change (∫ w, splitCoefficient (p := p) a b (r := r) m n w z) =
    if (∀ i, (x i).2 < r) ∧ (∀ j, r < (y j).2) then kernelChain p (m + n) a b z else 0
  by_cases hz : (∀ i, (x i).2 < r) ∧ (∀ j, r < (y j).2)
  · rw [ite_eq_left hz]
    exact (integral_kernelChain_append_of_separated hp a b har hrb x y hz.1 hz.2).trans
      (congrArg (kernelChain p (m + n) a b) Fin.append_castAdd_natAdd)
  · rw [ite_eq_right hz]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro w
    change kernelChain p m a (w,r) x * kernelChain p n (w,r) b y = 0
    by_contra! hne
    obtain ⟨hL, hR⟩ := mul_ne_zero_iff.mp hne
    exact hz ⟨fun i ↦ ((kernelChain_nonzero_timeOrder hL).2 i).2,
      fun j ↦ ((kernelChain_nonzero_timeOrder hR).2 j).1⟩

/-- An increasing finite list of insertion times avoiding the cut has a
unique number of entries before it. -/
private theorem existsUnique_timeCut {k : ℕ} {τ : Fin k → ℝ} (hτ : StrictMono τ)
    {r : ℝ} (hr : ∀ i, τ i ≠ r) :
    ∃! m : Fin (k + 1), ∀ i : Fin k, i.val < m.val ↔ τ i < r := by
  classical
  have hUnique (m : Fin (k + 1)) (hm : ∀ i : Fin k, i.val < m.val ↔ τ i < r) :
      ∀ l : Fin (k + 1), (∀ i : Fin k, i.val < l.val ↔ τ i < r) → l = m := by
    intro l hl
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · let i : Fin k := ⟨l.val, by omega⟩
      exact (lt_irrefl l.val) ((hl i).mpr ((hm i).mp h))
    · let i : Fin k := ⟨m.val, by omega⟩
      exact (lt_irrefl m.val) ((hm i).mpr ((hl i).mp h))
  let S := (Finset.univ : Finset (Fin k)).filter (fun i ↦ r < τ i)
  by_cases hS : S.Nonempty
  · let i₀ := S.min' hS
    have hi₀ : r < τ i₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
    let m : Fin (k + 1) := i₀.castSucc
    have hm (i : Fin k) : i.val < m.val ↔ τ i < r := by
      change i < i₀ ↔ _
      constructor
      · intro hi
        refine lt_of_le_of_ne (le_of_not_gt fun h ↦ ?_) (hr i)
        exact hi.not_ge (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · intro hi
        by_contra! h
        exact (hi₀.trans_le (hτ.monotone h)).not_gt hi
    exact ⟨m, hm, hUnique m hm⟩
  · let m := Fin.last k
    have hm (i : Fin k) : i.val < m.val ↔ τ i < r := by
      refine iff_of_true i.isLt (lt_of_le_of_ne (le_of_not_gt fun h ↦ ?_) (hr i))
      exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    exact ⟨m, hm, hUnique m hm⟩

private theorem ae_insertions_avoid (k : ℕ) (r : ℝ) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume, ∀ i, (z i).2 ≠ r := by
  rw [ae_all_iff]
  intro i
  have h := (Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ (volume : Measure (ℝ × ℝ))) i)
  have hr : ∀ᵐ t : ℝ ∂volume, t ≠ r := by simp [ae_iff, measure_singleton]
  exact h.ae (Measure.quasiMeasurePreserving_snd.ae hr)

private theorem coeFn_cast_orderedTest {j k : ℕ} (h : j = k) (F : OrderedWienerTests j) :
    ⇑(cast (congrArg (fun n ↦ ↥(OrderedWienerTests n)) h) F).val =ᵐ[volume]
      fun z : Fin k → ℝ × ℝ ↦ F.val (fun i ↦ z (i.cast h)) := by
  subst k
  exact Filter.EventuallyEq.rfl

private theorem orderedWienerIntegral_cast {j k : ℕ} (h : j = k) (F : OrderedWienerTests j) :
    orderedWienerIntegral k (cast (congrArg (fun n ↦ ↥(OrderedWienerTests n)) h) F) =
      orderedWienerIntegral j F := by
  subst k
  rfl

private theorem measurePreserving_castPoints {j k : ℕ} (h : j = k) :
    MeasurePreserving (fun z : Fin k → ℝ × ℝ ↦ fun i : Fin j ↦ z (i.cast h)) volume volume := by
  subst k
  exact MeasurePreserving.id volume

private theorem kernelChain_castPoints {j k : ℕ} (h : j = k) (z : Fin k → ℝ × ℝ) :
    kernelChain p j a b (fun i ↦ z (i.cast h)) = kernelChain p k a b z := by
  subst k
  rfl

private def integratedSplitTest {k : ℕ} (i : Fin (k + 1)) : OrderedWienerTests k :=
  cast (congrArg (fun n ↦ ↥(OrderedWienerTests n)) (Nat.add_sub_of_le (show i.val ≤ k by omega)))
    (∫ w, sheSplitChainTest H a b har hrb i.val (k - i.val) w)

private theorem coeFn_integratedSplitTest (hp : HasHeatSemigroup p) {k : ℕ} (i : Fin (k + 1)) :
    ⇑(integratedSplitTest H a b har hrb i).val =ᵐ[volume] fun z ↦
      if (∀ j : Fin k, j.val < i.val → (z j).2 < r) ∧ (∀ j : Fin k, i.val ≤ j.val → r < (z j).2) then
        kernelChain p k a b z else 0 := by
  classical
  let n := k - i.val
  have h : i.val + n = k := Nat.add_sub_of_le (show i.val ≤ k by omega)
  let E := ∫ w, sheSplitChainTest H a b har hrb i.val n w
  let pull := fun z : Fin k → ℝ × ℝ ↦ fun j : Fin (i.val + n) ↦ z (j.cast h)
  have hMP : MeasurePreserving pull volume volume := measurePreserving_castPoints h
  refine (coeFn_cast_orderedTest h E).trans ?_
  filter_upwards [hMP.quasiMeasurePreserving.ae_eq_comp
    (coeFn_integral_sheSplitChainTest H a b har hrb hp i.val n)] with z hz
  change E.val (pull z) = _
  rw [show E.val (pull z) = _ from hz]
  have hcut : ((∀ j : Fin i.val, (pull z (j.castAdd n)).2 < r) ∧
      (∀ j : Fin n, r < (pull z (j.natAdd i.val)).2)) ↔
      ((∀ j : Fin k, j.val < i.val → (z j).2 < r) ∧
        (∀ j : Fin k, i.val ≤ j.val → r < (z j).2)) := by
    constructor
    · rintro ⟨hL, hR⟩
      constructor
      · intro j hj
        have heq : (Fin.castAdd n (⟨j.val, hj⟩ : Fin i.val)).cast h = j := Fin.ext rfl
        simpa only [pull, heq] using hL ⟨j.val, hj⟩
      · intro j hj
        let u : Fin n := ⟨j.val - i.val, by have := j.isLt; omega⟩
        have heq : (u.natAdd i.val).cast h = j := Fin.ext (Nat.add_sub_of_le hj)
        simpa only [pull, heq] using hR u
    · rintro ⟨hL, hR⟩
      exact ⟨fun j ↦ hL _ j.isLt, fun j ↦ hR _ (Nat.le_add_right _ _)⟩
  simp only [Function.comp_apply]
  exact if_congr hcut (kernelChain_castPoints (p := p) a b h z) rfl

private theorem sum_integratedSplitTest (hp : HasHeatSemigroup p) (k : ℕ) :
    (∑ i : Fin (k + 1), integratedSplitTest H a b har hrb i) =
      kernelChainTest (H (b.2 - a.2)) (har.trans hrb) k := by
  classical
  let F := fun i : Fin (k + 1) ↦ integratedSplitTest H a b har hrb i
  let L := (OrderedWienerTests k).subtype
  apply Subtype.ext
  change L (∑ i, F i) = _
  rw [map_sum]
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum _ (fun i ↦ L (F i))).trans ?_
  have hF : ∀ᵐ z : Fin k → ℝ × ℝ ∂volume, ∀ i : Fin (k + 1),
      (F i).val z =
        if (∀ j : Fin k, j.val < i.val → (z j).2 < r) ∧ (∀ j : Fin k, i.val ≤ j.val → r < (z j).2) then
          kernelChain p k a b z else 0 := by
    rw [ae_all_iff]
    exact fun i ↦ coeFn_integratedSplitTest H a b har hrb hp i
  filter_upwards [ae_insertions_avoid k r,
    coeFn_kernelChainTest (H (b.2 - a.2)) (har.trans hrb) k, hF] with z havoid hchain hFz
  change (∑ i, (F i).val z) = _
  simp only [hFz]
  rw [hchain]
  by_cases hz : kernelChain p k a b z = 0
  · simp [hz]
  · obtain ⟨m, hm, hunique⟩ := existsUnique_timeCut (kernelChain_nonzero_timeOrder hz).1 havoid
    have hcut (i : Fin (k + 1)) :
        ((∀ j : Fin k, j.val < i.val → (z j).2 < r) ∧
          (∀ j : Fin k, i.val ≤ j.val → r < (z j).2)) ↔ i = m := by
      constructor
      · rintro ⟨hl, hR⟩
        exact hunique i fun j ↦ ⟨hl j, fun hj ↦ lt_of_not_ge fun h ↦ (hR j h).not_gt hj⟩
      · rintro rfl
        exact ⟨fun j ↦ (hm j).mp,
          fun j hj ↦ lt_of_le_of_ne (le_of_not_gt fun h ↦ hj.not_gt ((hm j).mpr h)) (havoid j).symm⟩
    simp only [hcut, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The product of the two fixed-order integrals on the independent restrictions. -/
def localChaosProduct (m n : ℕ) (w : ℝ) : Lp ℝ 2 whiteNoiseLaw :=
  independentNoiseProduct (disjoint_timesBefore_timesAfter r)
    (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) (chainBefore H a har m w))
    (restrictedOrderedWienerIntegral (measurableSet_timesAfter r) (chainAfter H b hrb n w))

/-- Composing at a deterministic time and summing the finitely many splits
of a fixed total order gives the full kernel term of that order. -/
theorem sheChaosTerm_eq_sum_integral_localChaosProduct (hp : HasHeatSemigroup p) (k : ℕ) :
    sheChaosTerm (H (b.2 - a.2)) (har.trans hrb) k =
      ∑ i : Fin (k + 1), ∫ w, localChaosProduct H a b har hrb i.val (k - i.val) w := by
  rw [sheChaosTerm, ← sum_integratedSplitTest H a b har hrb hp k, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.val + (k - i.val) = k := Nat.add_sub_of_le (show i.val ≤ k by omega)
  rw [integratedSplitTest, orderedWienerIntegral_cast h]
  exact orderedWienerIntegral_integral_sheSplitChain H a b har hrb i.val (k - i.val)

private theorem localChaosProduct_eq (m n : ℕ) (w : ℝ) :
    localChaosProduct H a b har hrb m n w =
      orderedWienerIntegral (m + n) (sheSplitChainTest H a b har hrb m n w) :=
  (orderedWienerIntegral_splice r _ _).symm

private theorem integrable_localChaosProduct (m n : ℕ) :
    Integrable (localChaosProduct H a b har hrb m n) := by
  change Integrable (fun w ↦ localChaosProduct H a b har hrb m n w)
  simp only [localChaosProduct_eq]
  exact (orderedWienerIntegral (m + n)).toContinuousLinearMap.integrable_comp
    (integrable_sheSplitChainTest H a b har hrb m n)

private theorem norm_localChaosProduct_le (m n : ℕ) (w : ℝ) :
    ‖localChaosProduct H a b har hrb m n w‖ ≤
      (chaosEnvelope (H (r - a.2)).constant (r - a.2) m *
        chaosEnvelope (H (b.2 - r)).constant (b.2 - r) n) *
        (heatKernel (r - a.2).toNNReal (w - a.1) * heatKernel (b.2 - r).toNNReal (b.1 - w)) := by
  rw [localChaosProduct_eq, LinearIsometry.norm_map]
  exact norm_sheSplitChainTest_le H a b har hrb m n w

/-- The full kernel before the cut as an element of the first noise subspace. -/
def sheKernelBeforeCut (w : ℝ) : restrictedNoiseL2 (timesBefore r) :=
  ∑' m, restrictedOrderedWienerIntegral (measurableSet_timesBefore r) (chainBefore H a har m w)

/-- The full kernel after the cut as an element of the second noise subspace. -/
def sheKernelAfterCut (w : ℝ) : restrictedNoiseL2 (timesAfter r) :=
  ∑' n, restrictedOrderedWienerIntegral (measurableSet_timesAfter r) (chainAfter H b hrb n w)

private theorem summable_beforeCut (w : ℝ) :
    Summable (fun m ↦ restrictedOrderedWienerIntegral (measurableSet_timesBefore r)
      (chainBefore H a har m w)) := by
  apply Summable.of_norm
  exact summable_norm_sheChaosTerm (a := a) (b := (w,r)) (H (r - a.2)) har

private theorem summable_afterCut (w : ℝ) :
    Summable (fun n ↦ restrictedOrderedWienerIntegral (measurableSet_timesAfter r)
      (chainAfter H b hrb n w)) := by
  apply Summable.of_norm
  exact summable_norm_sheChaosTerm (a := (w,r)) (b := b) (H (b.2 - r)) hrb

theorem sheKernelBeforeCut_val (w : ℝ) :
    (sheKernelBeforeCut H a har w).val = sheChaosKernel (a := a) (b := (w,r)) (H (r - a.2)) har := by
  rw [sheChaosKernel_eq_tsum]
  exact (restrictedNoiseL2 (timesBefore r)).subtypeL.map_tsum (summable_beforeCut H a har w)

theorem sheKernelAfterCut_val (w : ℝ) :
    (sheKernelAfterCut H b hrb w).val = sheChaosKernel (a := (w,r)) (b := b) (H (b.2 - r)) hrb := by
  rw [sheChaosKernel_eq_tsum]
  exact (restrictedNoiseL2 (timesAfter r)).subtypeL.map_tsum (summable_afterCut H b hrb w)

private def pairOrdersEquiv : ℕ × ℕ ≃ (Σ k : ℕ, Fin (k + 1)) where
  toFun i := ⟨i.1 + i.2, ⟨i.1, by omega⟩⟩
  invFun i := (i.2.val, i.1 - i.2.val)
  left_inv i := Prod.ext rfl (by simp)
  right_inv i := by
    obtain ⟨k, j⟩ := i
    have h : j.val + (k - j.val) = k := Nat.add_sub_of_le (by omega)
    refine Sigma.ext h ?_
    exact Fin.heq_ext_iff (congrArg (· + 1) h) |>.2 rfl

/-- Stochastic Chapman–Kolmogorov at a fixed deterministic intermediate
time, as an identity in (L²). -/
theorem sheChaosKernel_compose_at (hp : HasHeatSemigroup p) :
    sheChaosKernel (H (b.2 - a.2)) (har.trans hrb) =
      ∫ w, independentNoiseProduct (disjoint_timesBefore_timesAfter r)
        (sheKernelBeforeCut H a har w) (sheKernelAfterCut H b hrb w) := by
  let F (i : ℕ × ℕ) (w : ℝ) := localChaosProduct H a b har hrb i.1 i.2 w
  let C := chaosEnvelope (H (r - a.2)).constant (r - a.2)
  let D := chaosEnvelope (H (b.2 - r)).constant (b.2 - r)
  let G (w : ℝ) := heatKernel (r - a.2).toNNReal (w - a.1) * heatKernel (b.2 - r).toNNReal (b.1 - w)
  let W (i : ℕ × ℕ) := C i.1 * D i.2
  have hC := summable_chaosEnvelope (H (r - a.2)).constant (sub_pos.mpr har)
  have hD := summable_chaosEnvelope (H (b.2 - r)).constant (sub_pos.mpr hrb)
  have hW : Summable W := by
    apply (summable_prod_of_nonneg (f := W) (fun i ↦
      mul_nonneg (chaosEnvelope_nonneg _ _ _) (chaosEnvelope_nonneg _ _ _))).2
    exact ⟨fun m ↦ hD.mul_left (C m),
      (hC.mul_right (∑' n, D n)).congr (fun m ↦ (hD.tsum_mul_left (C m)).symm)⟩
  have hG : Integrable G := integrable_heatKernel_between
    (Real.toNNReal_pos.mpr (sub_pos.mpr har)).ne' (Real.toNNReal_pos.mpr (sub_pos.mpr hrb)).ne' a.1 b.1
  have hB (i : ℕ × ℕ) (w : ℝ) : ‖F i w‖ ≤ W i * G w :=
    norm_localChaosProduct_le H a b har hrb i.1 i.2 w
  have hFi (i : ℕ × ℕ) : Integrable (F i) := integrable_localChaosProduct H a b har hrb i.1 i.2
  have hS : Summable (fun i ↦ ∫ w, ‖F i w‖) := by
    apply Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ (hW.mul_right (∫ w, G w))
    intro i
    rw [← integral_const_mul]
    exact integral_mono (hFi i).norm (hG.const_mul _) (hB i)
  have hI := hasSum_integral_of_summable_integral_norm hFi hS
  have hProd (w : ℝ) : (∑' i, F i w) = independentNoiseProduct (disjoint_timesBefore_timesAfter r)
      (sheKernelBeforeCut H a har w) (sheKernelAfterCut H b hrb w) := by
    have hs := (hW.mul_right (G w)).of_norm_bounded (hB · w)
    rw [hs.tsum_prod]
    simp only [F, localChaosProduct]
    let P := independentNoiseProduct (disjoint_timesBefore_timesAfter r)
    let X (m : ℕ) := restrictedOrderedWienerIntegral (measurableSet_timesBefore r) (chainBefore H a har m w)
    let Y (n : ℕ) := restrictedOrderedWienerIntegral (measurableSet_timesAfter r) (chainAfter H b hrb n w)
    change (∑' m, ∑' n, P (X m) (Y n)) = P (∑' m, X m) (∑' n, Y n)
    refine (tsum_congr fun m ↦ ((P (X m)).map_tsum (summable_afterCut H b hrb w)).symm).trans ?_
    exact ((P.flip (∑' n, Y n)).map_tsum (summable_beforeCut H a har w)).symm
  calc
    sheChaosKernel (H (b.2 - a.2)) (har.trans hrb) =
        ∑' k, ∑ i : Fin (k + 1), ∫ w, F (i.val, k - i.val) w := by
      rw [sheChaosKernel_eq_tsum]
      exact tsum_congr (sheChaosTerm_eq_sum_integral_localChaosProduct H a b har hrb hp)
    _ = ∑' i, ∫ w, F i w := by
      have hσ := pairOrdersEquiv.symm.summable_iff.mpr hI.summable
      rw [← pairOrdersEquiv.symm.tsum_eq (fun i ↦ ∫ w, F i w)]
      change _ = ∑' c, ((fun i ↦ ∫ w, F i w) ∘ pairOrdersEquiv.symm) c
      rw [hσ.tsum_sigma]
      simp [pairOrdersEquiv]
    _ = ∫ w, ∑' i, F i w := hI.tsum_eq
    _ = _ := integral_congr_ae (ae_of_all _ hProd)

private theorem stronglyMeasurable_sheKernelBeforeCut :
    StronglyMeasurable (sheKernelBeforeCut H a har) := by
  let E (w : ℝ) : DirectedEndpoints := ⟨(a,(w,r)), har⟩
  have hm : Measurable E :=
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)).subtype_mk
  apply (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
  rw [show (fun w ↦ (sheKernelBeforeCut H a har w).val) =
      (fun e : DirectedEndpoints ↦ sheChaosKernel (H (e.val.2.2 - e.val.1.2)) e.property) ∘ E from
    funext (sheKernelBeforeCut_val H a har)]
  exact (stronglyMeasurable_sheChaosKernel_family H).comp_measurable hm

private theorem stronglyMeasurable_sheKernelAfterCut :
    StronglyMeasurable (sheKernelAfterCut H b hrb) := by
  let E (w : ℝ) : DirectedEndpoints := ⟨((w,r),b), hrb⟩
  have hm : Measurable E :=
    ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  apply (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
  rw [show (fun w ↦ (sheKernelAfterCut H b hrb w).val) =
      (fun e : DirectedEndpoints ↦ sheChaosKernel (H (e.val.2.2 - e.val.1.2)) e.property) ∘ E from
    funext (sheKernelAfterCut_val H b hrb)]
  exact (stronglyMeasurable_sheChaosKernel_family H).comp_measurable hm

theorem integrable_sheKernelProduct :
    Integrable (fun w ↦ independentNoiseProduct (disjoint_timesBefore_timesAfter r)
      (sheKernelBeforeCut H a har w) (sheKernelAfterCut H b hrb w)) := by
  let P := independentNoiseProduct (disjoint_timesBefore_timesAfter r)
  let C := sheKernelEnvelope (H (r - a.2)).constant (r - a.2)
  let D := sheKernelEnvelope (H (b.2 - r)).constant (b.2 - r)
  let s := (r - a.2).toNNReal
  let t := (b.2 - r).toNNReal
  have hs := (Real.toNNReal_pos.mpr (sub_pos.mpr har)).ne'
  have ht := (Real.toNNReal_pos.mpr (sub_pos.mpr hrb)).ne'
  have hP : Continuous (fun x : restrictedNoiseL2 (timesBefore r) ×
      restrictedNoiseL2 (timesAfter r) ↦ P x.1 x.2) :=
    (P.continuous.comp continuous_fst).clm_apply continuous_snd
  refine ((integrable_heatKernel_between hs ht a.1 b.1).const_mul (C * D)).mono'
    (hP.comp_stronglyMeasurable ((stronglyMeasurable_sheKernelBeforeCut H a har).prodMk
      (stronglyMeasurable_sheKernelAfterCut H b hrb))).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  have hC : ‖sheKernelBeforeCut H a har w‖ ≤ C * heatKernel s (w - a.1) := by
    change ‖(sheKernelBeforeCut H a har w).val‖ ≤ _
    rw [sheKernelBeforeCut_val]
    exact norm_sheChaosKernel_le (a := a) (b := (w,r)) (H (r - a.2)) har
  have hD : ‖sheKernelAfterCut H b hrb w‖ ≤ D * heatKernel t (b.1 - w) := by
    change ‖(sheKernelAfterCut H b hrb w).val‖ ≤ _
    rw [sheKernelAfterCut_val]
    exact norm_sheChaosKernel_le (a := (w,r)) (b := b) (H (b.2 - r)) hrb
  have hC₀ : 0 ≤ C := sheKernelEnvelope_nonneg (H (r - a.2)).constant_nonneg _
  rw [norm_independentNoiseProduct]
  exact (mul_le_mul hC hD (norm_nonneg _) (mul_nonneg hC₀ (heatKernel_nonneg _ _))).trans_eq
    (mul_mul_mul_comm C _ D _)

/-- The jointly measurable version satisfies stochastic Chapman–Kolmogorov
almost surely for each fixed pair of endpoints and each deterministic cut. -/
theorem ae_sheChaosKernel_compose_at (hp : HasHeatSemigroup p)
    {Z : DirectedEndpoints × (NoiseTests → ℝ) → ℝ} (hm : Measurable Z)
    (hZ : ∀ e : DirectedEndpoints, (fun ω ↦ Z (e,ω)) =ᵐ[whiteNoiseLaw]
      ⇑(sheChaosKernel (H (e.val.2.2 - e.val.1.2)) e.property)) :
    ∀ᵐ ω ∂whiteNoiseLaw, Z (⟨(a,b),har.trans hrb⟩,ω) =
      ∫ w, Z (⟨(a,(w,r)),har⟩,ω) * Z (⟨((w,r),b),hrb⟩,ω) := by
  let E (w : ℝ) : DirectedEndpoints := ⟨(a,(w,r)), har⟩
  let F (w : ℝ) : DirectedEndpoints := ⟨((w,r),b), hrb⟩
  have hE : Measurable E :=
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)).subtype_mk
  have hF : Measurable F :=
    ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have hEF : Measurable (fun z : ℝ × (NoiseTests → ℝ) ↦ Z (E z.1,z.2) * Z (F z.1,z.2)) :=
    (hm.comp ((hE.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp ((hF.comp measurable_fst).prodMk measurable_snd))
  have hPoint (w : ℝ) :
      (fun ω ↦ Z (E w,ω) * Z (F w,ω)) =ᵐ[whiteNoiseLaw]
        ⇑(independentNoiseProduct (disjoint_timesBefore_timesAfter r)
          (sheKernelBeforeCut H a har w) (sheKernelAfterCut H b hrb w)) := by
    have h := coeFn_independentNoiseProduct (disjoint_timesBefore_timesAfter r)
      (sheKernelBeforeCut H a har w) (sheKernelAfterCut H b hrb w)
    rw [sheKernelBeforeCut_val, sheKernelAfterCut_val] at h
    exact ((hZ (E w)).mul (hZ (F w))).trans h.symm
  refine (hZ ⟨(a,b),har.trans hrb⟩).trans ?_
  rw [sheChaosKernel_compose_at H a b har hrb hp]
  exact coeFn_integral_L2_eq_integral_pointwise hEF hPoint (integrable_sheKernelProduct H a b har hrb)

end HalfSpaceKPZ
