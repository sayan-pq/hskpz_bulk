module

public import HalfSpaceKPZ.Probability.SlabRefinement
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The ordered multiple Wiener integral -/

noncomputable section

public section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace HalfSpaceKPZ

/-- One product test with its dyadic slab box. -/
abbrev OrderedSlabProduct (n : ℕ) :=
  Σ B : OrderedSlabBox n, (i : Fin n) → SupportedTests (B.slabs i)

/-- The deterministic (L²) product of the tests in the box. -/
@[expose] def OrderedSlabProduct.tensor {n : ℕ} (f : OrderedSlabProduct n) :
    Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) :=
  slabTensor f.2

/-- The product of white-noise coordinates associated with the box. -/
@[expose] def OrderedSlabProduct.integral {n : ℕ} (f : OrderedSlabProduct n) :
    Lp ℝ 2 whiteNoiseLaw :=
  elementaryWienerL2 f.2 f.1.pairwiseDisjoint_slabs

namespace OrderedSlabProduct

variable {n k : ℕ} (f : OrderedSlabProduct n) (g : OrderedSlabProduct k)

private def childIndices (f : OrderedSlabProduct n) (l : ℕ) (i : Fin n) : Finset ℤ :=
  dyadicChildren f.1.1 l (f.1.2.2.val i)

private def cut (f : OrderedSlabProduct n) (l N : ℕ) (i : Fin n)
    (j : f.childIndices l i) : SupportedTests (dyadicSlab l N j) :=
  cutSlabTest _ (measurableSet_dyadicSlab l N j) (f.2 i).val

private theorem sum_cut (l N : ℕ) (hl : f.1.1 ≤ l) (hN : f.1.2.1 ≤ N) (i : Fin n) :
    (∑ j : f.childIndices l i, (f.cut l N i j).val) = (f.2 i).val :=
  sum_cutSlabTest (f.2 i) (f.childIndices l i) (measurableSet_dyadicSlab l N)
    (pairwiseDisjoint_dyadicSlab l N) (dyadicSlab_subset_iUnion_children hl hN _)

private theorem strictMono_childIndices {l : ℕ} (a : ∀ i, f.childIndices l i) :
    StrictMono (fun i ↦ (a i).val) :=
  fun i j hij ↦ lt_of_mem_dyadicChildren (f.1.2.2.property hij) (a i).property (a j).property

private theorem tensor_refinement {l N : ℕ} (hl : f.1.1 ≤ l) (hN : f.1.2.1 ≤ N) :
    f.tensor = ∑ a : ∀ i, f.childIndices l i, slabTensor (fun i ↦ f.cut l N i (a i)) :=
  slabTensor_sum_refinement _ _ _ (f.sum_cut l N hl hN)

private theorem integral_refinement {l N : ℕ} (hl : f.1.1 ≤ l) (hN : f.1.2.1 ≤ N) :
    f.integral = ∑ a : ∀ i, f.childIndices l i, elementaryWienerL2 (fun i ↦ f.cut l N i (a i))
      ((pairwiseDisjoint_dyadicSlab l N).comp_of_injective (f.strictMono_childIndices a).injective) :=
  elementaryWienerL2_sum_refinement _ _ _ (f.sum_cut l N hl hN) f.1.pairwiseDisjoint_slabs _

/-- Any two dyadic slab products have matching Gram inner products after refinement
to a common grid. -/
theorem gram (g : OrderedSlabProduct n) :
    ⟪f.tensor, g.tensor⟫_ℝ = ⟪f.integral, g.integral⟫_ℝ := by
  let l := max f.1.1 g.1.1
  let N := max f.1.2.1 g.1.2.1
  rw [f.tensor_refinement (l := l) (N := N) (le_max_left ..) (le_max_left ..),
    g.tensor_refinement (l := l) (N := N) (le_max_right ..) (le_max_right ..),
    f.integral_refinement (l := l) (N := N) (le_max_left ..) (le_max_left ..),
    g.integral_refinement (l := l) (N := N) (le_max_right ..) (le_max_right ..)]
  simp only [sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    gridWiener_gram (f.strictMono_childIndices b) (g.strictMono_childIndices a) _ _
      (pairwiseDisjoint_dyadicSlab l N)

private theorem range_ne_of_order_ne {u : Fin n → ℤ} {v : Fin k → ℤ} (h : n ≠ k)
    (hu : Function.Injective u) (hv : Function.Injective v) : range u ≠ range v := by
  intro hR
  have hfin : Finset.univ.image u = Finset.univ.image v := by
    apply Finset.coe_inj.mp
    simpa [Finset.coe_image] using hR
  apply h
  simpa only [Finset.card_image_of_injective _ hu, Finset.card_image_of_injective _ hv,
    Finset.card_univ, Fintype.card_fin] using congrArg Finset.card hfin

/-- The inner product of two elementary integrals of distinct orders vanishes. -/
theorem inner_integral_eq_zero (h : n ≠ k) : ⟪f.integral, g.integral⟫_ℝ = 0 := by
  let l := max f.1.1 g.1.1
  let N := max f.1.2.1 g.1.2.1
  rw [f.integral_refinement (l := l) (N := N) (le_max_left ..) (le_max_left ..),
    g.integral_refinement (l := l) (N := N) (le_max_right ..) (le_max_right ..)]
  simp only [sum_inner, inner_sum]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  have ha := (f.strictMono_childIndices b).injective
  have hb := (g.strictMono_childIndices a).injective
  exact inner_elementaryWienerL2_eq_zero_of_range_ne ha hb
    (range_ne_of_order_ne h ha hb) _ _ (pairwiseDisjoint_dyadicSlab l N)

end OrderedSlabProduct

private abbrev orderedWienerSpan (n : ℕ) :=
  LinearMap.range (Finsupp.linearCombination ℝ (OrderedSlabProduct.tensor (n := n)))

private theorem orderedWienerSpan_eq (n : ℕ) : orderedWienerSpan n = orderedSlabTensorSpan n := by
  rw [orderedWienerSpan, Finsupp.range_linearCombination, range_sigma_eq_iUnion_range,
    Submodule.span_iUnion, orderedSlabTensorSpan]
  simp only [OrderedSlabProduct.tensor, slabTensorSpan, Finsupp.range_linearCombination]

private def orderedSpanIntegral (n : ℕ) :
    orderedWienerSpan n →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  gramSpanIsometry OrderedSlabProduct.gram

/-- The deterministic domain of the ordered Wiener integral of order (n). -/
abbrev OrderedWienerTests (n : ℕ) :=
  supportedL2 volume (orderedSimplex n)

instance (n : ℕ) : CompleteSpace (OrderedWienerTests n) :=
  (isClosed_supportedL2 volume (orderedSimplex n)).isComplete.completeSpace_coe

private theorem orderedWienerSpan_closure (n : ℕ) :
    (orderedWienerSpan n).topologicalClosure = OrderedWienerTests n := by
  rw [orderedWienerSpan_eq, orderedSlabTensorSpan_topologicalClosure]

private theorem orderedWienerSpan_le (n : ℕ) : orderedWienerSpan n ≤ OrderedWienerTests n :=
  (orderedWienerSpan_closure n) ▸ (orderedWienerSpan n).le_topologicalClosure

private def orderedSpanInclusion (n : ℕ) : orderedWienerSpan n →ₗ[ℝ] OrderedWienerTests n :=
  Submodule.inclusion (orderedWienerSpan_le n)

private theorem denseRange_orderedSpanInclusion (n : ℕ) : DenseRange (orderedSpanInclusion n) := by
  change DenseRange (Set.inclusion (orderedWienerSpan_le n))
  exact (denseRange_inclusion_iff (orderedWienerSpan_le n)).2 (orderedWienerSpan_closure n).ge

/-- Multiple integration of an (L²) test supported on the open ordered simplex.
The extension acts on a common white-noise sample space at every order. -/
def orderedWienerIntegral (n : ℕ) : OrderedWienerTests n →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  (orderedSpanIntegral n).toLinearMap.extendOfIsometry (denseRange_orderedSpanInclusion n)
    fun f ↦ (orderedSpanIntegral n).norm_map f

/-- Stochastic Fubini for a Bochner-integrable family of deterministic ordered
tests. Both sides are equal as square-integrable random variables. -/
theorem orderedWienerIntegral_bochnerIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (n : ℕ) (f : X → OrderedWienerTests n) :
    orderedWienerIntegral n (∫ x, f x ∂μ) = ∫ x, orderedWienerIntegral n (f x) ∂μ :=
  ((orderedWienerIntegral n).integral_comp_comm f).symm

private theorem orderedWienerIntegral_span (n : ℕ) (f : orderedWienerSpan n) :
    orderedWienerIntegral n (orderedSpanInclusion n f) = orderedSpanIntegral n f :=
  LinearMap.extendOfIsometry_eq _ _ _ _

theorem OrderedSlabProduct.tensor_mem_orderedWienerTests {n : ℕ} (f : OrderedSlabProduct n) :
    f.tensor ∈ OrderedWienerTests n := by
  apply orderedWienerSpan_le
  exact ⟨Finsupp.single f 1, by rw [Finsupp.linearCombination_single, one_smul]⟩

/-- Multiple integration recovers the white-noise product for every dyadic product test. -/
theorem orderedWienerIntegral_tensor {n : ℕ} (f : OrderedSlabProduct n) :
    orderedWienerIntegral n ⟨f.tensor, f.tensor_mem_orderedWienerTests⟩ = f.integral := by
  let F := (Finsupp.linearCombination ℝ (OrderedSlabProduct.tensor (n := n))).rangeRestrict
    (Finsupp.single f 1)
  have hF : orderedSpanInclusion n F = ⟨f.tensor, f.tensor_mem_orderedWienerTests⟩ := by
    apply Subtype.ext
    change Finsupp.linearCombination ℝ OrderedSlabProduct.tensor (Finsupp.single f 1) = f.tensor
    rw [Finsupp.linearCombination_single, one_smul]
  rw [← hF, orderedWienerIntegral_span, orderedSpanIntegral, gramSpanIsometry_apply_linearCombination,
    Finsupp.linearCombination_single, one_smul]

/-- The dense family used to construct ordered Wiener integration consists
of finite linear combinations of the dyadic product tests. -/
theorem denseRange_orderedSlab_linearCombination (n : ℕ) :
    DenseRange (Finsupp.linearCombination ℝ fun f : OrderedSlabProduct n ↦
      (⟨f.tensor, f.tensor_mem_orderedWienerTests⟩ : OrderedWienerTests n)) := by
  let R := (Finsupp.linearCombination ℝ (OrderedSlabProduct.tensor (n := n))).rangeRestrict
  let I := (orderedSpanInclusion n).comp R
  have hI : I = Finsupp.linearCombination ℝ fun f : OrderedSlabProduct n ↦
      (⟨f.tensor, f.tensor_mem_orderedWienerTests⟩ : OrderedWienerTests n) := by
    apply Finsupp.lhom_ext
    intro f c
    apply Subtype.ext
    change Finsupp.linearCombination ℝ OrderedSlabProduct.tensor (Finsupp.single f c) = _
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    rfl
  rw [← hI]
  have hR : Function.Surjective R := LinearMap.surjective_rangeRestrict _
  exact (denseRange_orderedSpanInclusion n).comp hR.denseRange
    (continuous_subtypeVal.subtype_mk _)

/-- Any finite linear combination of elementary Wiener integrals refines to a
finite linear combination of products on a single dyadic time grid. -/
theorem exists_elementaryWienerL2_common_grid {n : ℕ} {J : Type} (T : Finset J)
    (f : J → OrderedSlabProduct n) (a : J → ℝ) :
    ∃ (l N : ℕ) (K : Type) (_ : Fintype K) (b : K → ℝ) (k : K → Fin n → ℤ)
      (hk : ∀ q, Function.Injective (k q))
      (g : ∀ q i, SupportedTests (dyadicSlab l N (k q i))),
      (∑ j ∈ T, a j • (f j).integral) =
        ∑ q, b q • elementaryWienerL2 (g q) ((pairwiseDisjoint_dyadicSlab l N).comp_of_injective (hk q)) := by
  classical
  let l := T.sup fun j ↦ (f j).1.1
  let N := T.sup fun j ↦ (f j).1.2.1
  let K := Σ j : T, ∀ i, (f j).childIndices l i
  let k (q : K) (i : Fin n) : ℤ := (q.2 i).val
  have hk (q : K) : Function.Injective (k q) := ((f q.1).strictMono_childIndices q.2).injective
  refine ⟨l, N, K, inferInstance, fun q ↦ a q.1, k, hk, fun q i ↦ (f q.1).cut l N i (q.2 i), ?_⟩
  rw [Fintype.sum_sigma, ← Finset.sum_attach T]
  apply Finset.sum_congr rfl
  intro j _
  have hl : (f j).1.1 ≤ l := Finset.le_sup (f := fun j ↦ (f j).1.1) j.property
  have hN : (f j).1.2.1 ≤ N := Finset.le_sup (f := fun j ↦ (f j).1.2.1) j.property
  rw [(f j).integral_refinement hl hN, Finset.smul_sum]

/-- Continuous linear maps on the ordered simplex are determined by their
values on dyadic slab products. -/
theorem orderedWienerTests_continuousLinearMap_ext {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : OrderedWienerTests n →L[ℝ] E}
    (h : ∀ f : OrderedSlabProduct n,
      u ⟨f.tensor, f.tensor_mem_orderedWienerTests⟩ = v ⟨f.tensor, f.tensor_mem_orderedWienerTests⟩) :
    u = v := by
  let R := (Finsupp.linearCombination ℝ (OrderedSlabProduct.tensor (n := n))).rangeRestrict
  let I := (orderedSpanInclusion n).comp R
  have hgen (f : OrderedSlabProduct n) : I (Finsupp.single f 1) =
      ⟨f.tensor, f.tensor_mem_orderedWienerTests⟩ := by
    apply Subtype.ext
    change Finsupp.linearCombination ℝ OrderedSlabProduct.tensor (Finsupp.single f 1) = f.tensor
    rw [Finsupp.linearCombination_single, one_smul]
  have hlin : u.toLinearMap.comp I = v.toLinearMap.comp I := by
    apply Finsupp.lhom_ext
    intro f c
    rw [← Finsupp.smul_single_one f c]
    simp only [LinearMap.comp_apply, map_smul, ContinuousLinearMap.coe_coe, hgen, h]
  ext x
  refine (denseRange_orderedSpanInclusion n).induction_on
    (p := fun x ↦ u x = v x) x (isClosed_eq u.continuous v.continuous) ?_
  intro f
  obtain ⟨c, hc⟩ := f.property
  have hR : R c = f := Subtype.ext hc
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, I, hR] using LinearMap.congr_fun hlin c

private theorem inner_orderedSpanIntegral_eq_zero {n k : ℕ} (h : n ≠ k)
    (f : orderedWienerSpan n) (g : orderedWienerSpan k) :
    ⟪orderedSpanIntegral n f, orderedSpanIntegral k g⟫_ℝ = 0 := by
  obtain ⟨a, ha⟩ := f.property
  obtain ⟨b, hb⟩ := g.property
  have hf : (Finsupp.linearCombination ℝ (OrderedSlabProduct.tensor (n := n))).rangeRestrict a = f :=
    Subtype.ext ha
  have hg : (Finsupp.linearCombination ℝ (OrderedSlabProduct.tensor (n := k))).rangeRestrict b = g :=
    Subtype.ext hb
  rw [← hf, ← hg, orderedSpanIntegral, orderedSpanIntegral,
    gramSpanIsometry_apply_linearCombination, gramSpanIsometry_apply_linearCombination]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, OrderedSlabProduct.inner_integral_eq_zero _ _ h,
    mul_zero, Finset.sum_const_zero]

/-- Integrals of distinct orders are orthogonal on the common noise space. -/
theorem inner_orderedWienerIntegral_eq_zero {n k : ℕ} (h : n ≠ k)
    (f : OrderedWienerTests n) (g : OrderedWienerTests k) :
    ⟪orderedWienerIntegral n f, orderedWienerIntegral k g⟫_ℝ = 0 := by
  have hd := (denseRange_orderedSpanInclusion n).prodMap (denseRange_orderedSpanInclusion k)
  have hc : IsClosed {p : OrderedWienerTests n × OrderedWienerTests k |
      ⟪orderedWienerIntegral n p.1, orderedWienerIntegral k p.2⟫_ℝ = 0} :=
    isClosed_eq (continuous_inner.comp
      ((orderedWienerIntegral n).continuous.fst'.prodMk ((orderedWienerIntegral k).continuous.snd')))
      continuous_const
  refine hd.induction_on (p := fun p ↦
    ⟪orderedWienerIntegral n p.1, orderedWienerIntegral k p.2⟫_ℝ = 0) (f, g) hc ?_
  intro p
  change ⟪orderedWienerIntegral n (orderedSpanInclusion n p.1),
    orderedWienerIntegral k (orderedSpanInclusion k p.2)⟫_ℝ = 0
  rw [orderedWienerIntegral_span, orderedWienerIntegral_span]
  exact inner_orderedSpanIntegral_eq_zero h p.1 p.2

end HalfSpaceKPZ
