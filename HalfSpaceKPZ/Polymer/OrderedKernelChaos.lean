module

public import HalfSpaceKPZ.Polymer.NoiseCellProjection
public import HalfSpaceKPZ.Polymer.RectangleTestDensity

/-! # Ordered Wiener tests in the discrete product-cell integrals -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

theorem measurePreserving_swapNoiseCoordinates (k : ℕ) :
    MeasurePreserving (fun z : Fin k → ℝ × ℝ ↦ fun j ↦ (z j).swap) volume volume := by
  refine measurePreserving_pi (fun _ : Fin k ↦ volume) (fun _ ↦ volume) fun _ ↦ ?_
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

/-- A continuum test in space-time coordinates read in the time-space coordinates
of the discrete cell partition. -/
@[expose] noncomputable def orderedKernelOnCells {k : ℕ} (F : OrderedWienerTests k)
    (z : Fin k → ℝ × ℝ) : ℝ := F.val (fun j ↦ (z j).swap)

theorem memLp_orderedKernelOnCells {k : ℕ} (F : OrderedWienerTests k) :
    MemLp (orderedKernelOnCells F) 2 volume :=
  (Lp.memLp F.val).comp_measurePreserving (measurePreserving_swapNoiseCoordinates k)

theorem integral_sq_orderedKernelOnCells {k : ℕ} (F : OrderedWienerTests k) :
    (∫ z, orderedKernelOnCells F z ^ 2 ∂volume) = ‖F‖ ^ 2 := by
  have h := measurePreserving_swapNoiseCoordinates k
  have hF : StronglyMeasurable (fun z ↦ F.val z ^ 2) := (Lp.stronglyMeasurable F.val).pow _
  change (∫ z : Fin k → ℝ × ℝ, F.val (fun j ↦ (z j).swap) ^ 2 ∂volume) = ‖F.val‖ ^ 2
  rw [← integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

theorem orderedKernelOnCells_rectangleProduct {k : ℕ} (B : OrderedRectangleProduct k) :
    orderedKernelOnCells B.test =ᵐ[volume] rectangleProductIndicator B.a B.b B.c B.d := by
  have h := (measurePreserving_swapNoiseCoordinates k).quasiMeasurePreserving.ae_eq_comp
    (coeFn_orderedRectangleTests_tensor B.a B.b B.c B.d B.gap_pos B.ordered)
  filter_upwards [h] with z hz
  change orderedKernelOnCells B.test z =
    rectangleProductIndicator B.a B.b B.c B.d (fun j ↦ (z j).swap.swap) at hz
  simpa only [Prod.swap_swap] using hz

theorem productNoiseCellCoefficient_congr_ae {k N : ℕ} {f g : (Fin k → ℝ × ℝ) → ℝ}
    (h : f =ᵐ[volume] g) (p : Fin k → Site) :
    productNoiseCellCoefficient N f p = productNoiseCellCoefficient N g p := by
  unfold productNoiseCellCoefficient
  rw [integral_congr_ae (ae_restrict_of_ae h)]

/-- The cell coefficient of an ordered Wiener test is a linear functional. -/
@[expose] noncomputable def orderedKernelCellCoefficient {k N : ℕ} (hN : 0 < N) (p : Fin k → Site) :
    OrderedWienerTests k →ₗ[ℝ] ℝ where
  toFun F := productNoiseCellCoefficient N (orderedKernelOnCells F) p
  map_add' F G := by
    let C := productNoiseCell N p
    let μ : Measure (Fin k → ℝ × ℝ) := volume
    let : IsFiniteMeasure (μ.restrict C) := isFiniteMeasure_restrict.2 (volume_productNoiseCell_ne_top hN p)
    have h := (measurePreserving_swapNoiseCoordinates k).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_add F.val G.val)
    have hsum : orderedKernelOnCells (F + G) =ᵐ[μ]
        fun z ↦ orderedKernelOnCells F z + orderedKernelOnCells G z := by
      filter_upwards [h] with z hz
      exact hz
    rw [productNoiseCellCoefficient_congr_ae hsum, productNoiseCellCoefficient,
      integral_add (((memLp_orderedKernelOnCells F).restrict C).integrable (by norm_num))
        (((memLp_orderedKernelOnCells G).restrict C).integrable (by norm_num)), add_div]
    rfl
  map_smul' c F := by
    have h := (measurePreserving_swapNoiseCoordinates k).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_smul c F.val)
    have hsmul : orderedKernelOnCells (c • F) =ᵐ[volume] fun z ↦ c * orderedKernelOnCells F z := by
      filter_upwards [h] with z hz
      exact hz
    rw [productNoiseCellCoefficient_congr_ae hsmul, productNoiseCellCoefficient, integral_const_mul,
      mul_div_assoc]
    rfl

/-- The finite discrete ordered chaos is linear in the continuum test. -/
@[expose] noncomputable def orderedKernelChaos {k N : ℕ} (hN : 0 < N) (S : Finset (Fin k → Site)) :
    OrderedWienerTests k →ₗ[ℝ] (Environment → ℝ) where
  toFun F := finiteProductCellChaos N S (orderedKernelOnCells F)
  map_add' F G := by
    funext ω
    change (∑ p ∈ S, orderedKernelCellCoefficient hN p (F + G) * ∏ j, bulkNoise N (p j) ω) =
      (∑ p ∈ S, orderedKernelCellCoefficient hN p F * ∏ j, bulkNoise N (p j) ω) +
        ∑ p ∈ S, orderedKernelCellCoefficient hN p G * ∏ j, bulkNoise N (p j) ω
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c F := by
    funext ω
    change (∑ p ∈ S, orderedKernelCellCoefficient hN p (c • F) * ∏ j, bulkNoise N (p j) ω) =
      c * ∑ p ∈ S, orderedKernelCellCoefficient hN p F * ∏ j, bulkNoise N (p j) ω
    simp only [map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem orderedKernelChaos_apply {k N : ℕ} (hN : 0 < N) (S : Finset (Fin k → Site))
    (F : OrderedWienerTests k) :
    orderedKernelChaos hN S F = finiteProductCellChaos N S (orderedKernelOnCells F) := rfl

theorem orderedKernelChaos_rectangleProduct {k N : ℕ} (hN : 0 < N) (B : OrderedRectangleProduct k)
    (ω : Environment) :
    orderedKernelChaos hN (orderedRectangleCellTuples N B.a B.b B.c B.d) B.test ω =
      orderedRectangleCellAverageChaos N B.a B.b B.c B.d ω := by
  have heq := productNoiseCellCoefficient_congr_ae (N := N) (orderedKernelOnCells_rectangleProduct B)
  rw [orderedKernelChaos_apply]
  simp_rw [finiteProductCellChaos, heq]
  exact finiteProductCellChaos_rectangleProductIndicator hN B.a B.b B.c B.d ω

theorem orderedKernelChaos_rectangleProduct_of_subset {k N : ℕ} (hN : 0 < N)
    (B : OrderedRectangleProduct k) (S : Finset (Fin k → Site))
    (hS : orderedRectangleCellTuples N B.a B.b B.c B.d ⊆ S)
    (horder : ∀ p ∈ S, StrictMono (fun j ↦ time (p j))) (ω : Environment) :
    orderedKernelChaos hN S B.test ω = orderedRectangleCellAverageChaos N B.a B.b B.c B.d ω := by
  rw [← orderedKernelChaos_rectangleProduct hN B ω, orderedKernelChaos_apply, orderedKernelChaos_apply]
  symm
  refine finiteProductCellChaos_eq_of_subset hS (fun p hp hnot ↦ ?_) ω
  rw [productNoiseCellCoefficient_congr_ae (orderedKernelOnCells_rectangleProduct B)]
  exact productNoiseCellCoefficient_rectangleProductIndicator_eq_zero hN B.a B.b B.c B.d p
    (horder p hp) hnot

theorem integral_sq_orderedKernelChaos_le {k N : ℕ} (hN : 0 < N)
    (hlarge : 6 ≤ 2 * Real.sqrt (N : ℝ)) (S : Finset (Fin k → Site))
    (horder : ∀ p ∈ S, StrictMono (fun j ↦ time (p j))) (F : OrderedWienerTests k) :
    (∫ ω, orderedKernelChaos hN S F ω ^ 2 ∂environmentLaw (latticeTheta N)) ≤
      (bulkNoiseVariance N) ^ k * ‖F‖ ^ 2 := by
  rw [orderedKernelChaos_apply, ← integral_sq_orderedKernelOnCells F]
  exact integral_sq_finiteProductCellChaos_le hN hlarge S horder (memLp_orderedKernelOnCells F)

theorem orderedKernelChaos_linearCombination_rectangleProducts {k N : ℕ} (hN : 0 < N)
    (G : OrderedRectangleProduct k →₀ ℝ) (S : Finset (Fin k → Site))
    (hS : ∀ B ∈ G.support, orderedRectangleCellTuples N B.a B.b B.c B.d ⊆ S)
    (horder : ∀ p ∈ S, StrictMono (fun j ↦ time (p j))) (ω : Environment) :
    orderedKernelChaos hN S (Finsupp.linearCombination ℝ OrderedRectangleProduct.test G) ω =
      ∑ B ∈ G.support, G B * orderedRectangleCellAverageChaos N B.a B.b B.c B.d ω := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [orderedKernelChaos_rectangleProduct_of_subset hN B S (hS B hB) horder]

/-- A finite family of elementary ordered rectangle chaoses, possibly of
different orders and with overlapping rectangles across the family, converges
to its ordered Wiener integrals of the same white noise. -/
theorem tendstoInDistribution_orderedRectangleProduct {I : Type*} [Fintype I]
    (k : I → ℕ) (B : ∀ i, OrderedRectangleProduct (k i)) :
    TendstoInDistribution (fun N ω i ↦ orderedRectangleCellAverageChaos N (B i).a (B i).b (B i).c (B i).d ω)
      atTop (fun ω i ↦ orderedWienerIntegral (k i) (B i).test ω)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let J := Σ i : I, Fin (k i)
  have horder (i : I) {j l : Fin (k i)} (h : j < l) : (B i).b j < (B i).a l :=
    ((B i).ordered h).trans_lt (sub_lt_self _ (B i).gap_pos)
  have h := tendstoInDistribution_orderedRectangleCellAverageChaos
    (J := J) (fun j ↦ (B j.1).a j.2) (fun j ↦ (B j.1).b j.2)
    (fun j ↦ (B j.1).c j.2) (fun j ↦ (B j.1).d j.2) k (fun i j ↦ ⟨i, j⟩)
    (fun i _ _ h ↦ horder i h)
  refine TendstoInDistribution.congr (fun _ ↦ Filter.EventuallyEq.rfl) ?_ h
  filter_upwards [ae_all_iff.2 fun i ↦ coeFn_orderedWienerIntegral_rectangleTests
    (B i).a (B i).b (B i).c (B i).d (B i).gap_pos (B i).ordered] with ω hω
  funext i
  exact (hω i).symm

/-- Joint convergence of finite linear combinations of the elementary tests.
The indices of the summands may depend on the order. -/
theorem tendstoInDistribution_orderedRectangleLinearCombination {I : Type*} [Fintype I]
    (k : I → ℕ) (G : ∀ i, OrderedRectangleProduct (k i) →₀ ℝ) :
    TendstoInDistribution
      (fun N ω i ↦ ∑ B ∈ (G i).support, G i B *
        orderedRectangleCellAverageChaos N B.a B.b B.c B.d ω)
      atTop (fun ω i ↦ orderedWienerIntegral (k i)
        (Finsupp.linearCombination ℝ (OrderedRectangleProduct.test (k := k i)) (G i)) ω)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  classical
  let J := Σ i : I, {B : OrderedRectangleProduct (k i) // B ∈ (G i).support}
  let K (j : J) := k j.1
  let T (j : J) : OrderedRectangleProduct (K j) := j.2.val
  let A (x : J → ℝ) (i : I) := ∑ B : {B : OrderedRectangleProduct (k i) // B ∈ (G i).support},
    G i B.val * x ⟨i, B⟩
  have hA : Continuous A := continuous_pi fun i ↦
    continuous_finsetSum _ fun B _ ↦ (continuous_apply (⟨i, B⟩ : J)).const_mul _
  have hc := (tendstoInDistribution_orderedRectangleProduct K T).continuous_comp hA
  refine TendstoInDistribution.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) ?_ hc
  · funext i
    simp only [A, Function.comp_apply, T]
    exact Finset.sum_coe_sort (G i).support (fun B ↦ G i B *
      orderedRectangleCellAverageChaos N B.a B.b B.c B.d ω)
  · have he (i : I) : (fun ω ↦ orderedWienerIntegral (k i)
        (Finsupp.linearCombination ℝ (OrderedRectangleProduct.test (k := k i)) (G i)) ω) =ᵐ[whiteNoiseLaw]
      (fun ω ↦ ∑ B ∈ (G i).support, G i B * orderedWienerIntegral (k i) B.test ω) := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
      filter_upwards [ae_all_iff.2 fun B : ↥(G i).support ↦
        Lp.coeFn_smul (G i B.val) (orderedWienerIntegral (k i) B.val.test)] with ω hω
      exact Finset.sum_congr rfl fun B hB ↦ hω ⟨B, hB⟩
    filter_upwards [ae_all_iff.2 he] with ω hω
    funext i
    simp only [A, Function.comp_apply, K, T]
    rw [Finset.sum_coe_sort (G i).support (fun B ↦ G i B * orderedWienerIntegral (k i) B.test ω)]
    exact (hω i).symm

end HalfSpaceKPZ.Polymer
