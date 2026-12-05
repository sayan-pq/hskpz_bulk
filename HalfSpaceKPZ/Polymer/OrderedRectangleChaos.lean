module

public import HalfSpaceKPZ.Polymer.RectangleCellAverages
public import HalfSpaceKPZ.Probability.OrderedIntervalTests

/-! # Ordered discrete integrals on elementary rectangle products -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The deterministic indicator of a product of time-space rectangles. -/
@[expose] noncomputable def rectangleProductIndicator {k : ℕ} (a b c d : Fin k → ℝ)
    (z : Fin k → ℝ × ℝ) : ℝ :=
  (univ.pi fun j ↦ Ico (a j) (b j) ×ˢ Ico (c j) (d j)).indicator (fun _ ↦ 1) z

/-- Enlarge each rectangle's time interval to an open slab while keeping the
slabs ordered. The enlargement can be chosen strictly inside the time gaps. -/
noncomputable def orderedRectangleTests {k : ℕ} (a b c d : Fin k → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (horder : ∀ ⦃j l⦄, j < l → b j ≤ a l - δ) : OrderedIntervalTests k where
  lower j := a j - δ
  upper j := b j
  ordered := horder
  test j :=
    ⟨(rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val,
      (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).property.mono fun _ hz hbad ↦
        hz fun hmem ↦ hbad ⟨(sub_lt_self _ hδ).trans_le hmem.2.1, hmem.2.2⟩⟩

theorem coeFn_orderedRectangleTests_tensor {k : ℕ} (a b c d : Fin k → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (horder : ∀ ⦃j l⦄, j < l → b j ≤ a l - δ) :
    ⇑(orderedRectangleTests a b c d hδ horder).tensor =ᵐ[volume]
      fun z ↦ rectangleProductIndicator a b c d (fun j ↦ (z j).swap) := by
  classical
  let F := orderedRectangleTests a b c d hδ horder
  have ha (j : Fin k) : (fun z : Fin k → ℝ × ℝ ↦ (F.test j).val (z j)) =ᵐ[volume]
      fun z ↦ (Ico (c j) (d j) ×ˢ Ico (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) (z j) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ (volume : Measure (ℝ × ℝ))) j).ae_eq_comp
      (coeFn_rectangleWhiteNoiseTest (a j) (b j) (c j) (d j))
  filter_upwards [coeFn_slabTensor F.test, ae_all_iff.2 ha] with z hF hz
  change F.tensor z = _
  change F.tensor z = _ at hF
  rw [hF]
  simp_rw [hz]
  unfold rectangleProductIndicator
  by_cases hall : ∀ j, z j ∈ Ico (c j) (d j) ×ˢ Ico (a j) (b j)
  · have hmem : (fun j ↦ (z j).swap) ∈ univ.pi (fun j ↦ Ico (a j) (b j) ×ˢ Ico (c j) (d j)) :=
      fun j _ ↦ ⟨(hall j).2, (hall j).1⟩
    simp only [indicator_of_mem hmem, indicator_of_mem (hall _), Finset.prod_const_one]
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hmem : (fun j ↦ (z j).swap) ∉ univ.pi (fun j ↦ Ico (a j) (b j) ×ˢ Ico (c j) (d j)) := by
      intro h
      exact hj ⟨(h j (mem_univ j)).2, (h j (mem_univ j)).1⟩
    rw [indicator_of_notMem hmem]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)

theorem coeFn_orderedWienerIntegral_rectangleTests {k : ℕ} (a b c d : Fin k → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (horder : ∀ ⦃j l⦄, j < l → b j ≤ a l - δ) :
    let F := orderedRectangleTests a b c d hδ horder
    ⇑(orderedWienerIntegral k ⟨F.tensor, F.tensor_mem_orderedWienerTests⟩) =ᵐ[whiteNoiseLaw]
      fun ω ↦ ∏ j, whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val ω := by
  intro F
  rw [orderedWienerIntegral_intervalTensor]
  refine (coeFn_elementaryWienerL2 F.test F.pairwiseDisjoint_slab).trans ?_
  filter_upwards [ae_all_iff.2 fun j ↦
    (coeFn_whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val)] with ω hw
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (hw j).symm

@[expose] noncomputable def orderedRectangleCellTuples {k : ℕ}
    (N : ℕ) (a b c d : Fin k → ℝ) : Finset (Fin k → Site) := by
  classical
  exact (Fintype.piFinset (fun j ↦ rectangleNoiseSites N
    (a j - 1 / N) (b j) (c j - 2 / Real.sqrt N) (d j))).filter (fun p ↦ StrictMono (fun j ↦ time (p j)))

/-- The order-`k` discrete integral of an elementary product of rectangle
indicators. Each factor uses its exact one-cell average, and the sum is
restricted to strictly increasing lattice times. -/
@[expose] noncomputable def orderedRectangleCellAverageChaos {k : ℕ}
    (N : ℕ) (a b c d : Fin k → ℝ) (ω : Environment) : ℝ :=
  (noiseCellCoefficient N) ^ k * ∑ p ∈ orderedRectangleCellTuples N a b c d,
      ∏ j, rectangleCellAverage N (a j) (b j) (c j) (d j) (p j) * bulkNoise N (p j) ω

theorem measurable_orderedRectangleCellAverageChaos {k : ℕ}
    (N : ℕ) (a b c d : Fin k → ℝ) :
    Measurable (orderedRectangleCellAverageChaos N a b c d) := by
  unfold orderedRectangleCellAverageChaos
  exact (Finset.measurable_fun_sum _ fun p _ ↦
    Finset.measurable_fun_prod _ fun j _ ↦ (measurable_bulkNoise N (p j)).const_mul _).const_mul _

/-- Rectangles whose time intervals have positive gaps eventually use
disjoint and ordered lattice-time blocks even with the enlarged supports. -/
theorem eventually_orderedRectangleCellAverageChaos_eq_prod {k : ℕ} {a b c d : Fin k → ℝ}
    (horder : ∀ ⦃j l⦄, j < l → b j < a l) :
    ∀ᶠ N : ℕ in atTop, ∀ ω : Environment, orderedRectangleCellAverageChaos N a b c d ω =
      ∏ j, bulkRectangleCellAverageIncrement N (a j) (b j) (c j) (d j) ω := by
  classical
  have hδ : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have hgap : ∀ᶠ N : ℕ in atTop, ∀ j l, j < l → b j ≤ a l - 1 / N := by
    refine eventually_all.2 fun j ↦ eventually_all.2 fun l ↦ ?_
    by_cases hjl : j < l
    · filter_upwards [hδ.eventually_le_const (sub_pos.2 (horder hjl))] with N hN _
      exact le_sub_comm.mp hN
    · exact Eventually.of_forall fun _ h ↦ (hjl h).elim
  filter_upwards [hgap, eventually_gt_atTop (0 : ℕ)] with N hN hN₀ ω
  unfold orderedRectangleCellAverageChaos orderedRectangleCellTuples
  rw [Finset.filter_eq_self.2 (fun _ hp ↦
    strictMono_time_of_mem_rectangleSites (fun {j l} hjl ↦ hN j l hjl) hN₀ hp)]
  simp only [bulkRectangleCellAverageIncrement]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [mul_assoc, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Ordered cell-average integrals of elementary rectangle products with
positive time gaps converge jointly to the corresponding white-noise products. -/
theorem tendstoInDistribution_orderedRectangleCellAverageChaos {I J : Type*} [Fintype I] [Fintype J]
    (a b c d : J → ℝ)
    (k : I → ℕ) (labels : ∀ i, Fin (k i) → J)
    (horder : ∀ i, ∀ ⦃j l⦄, j < l → b (labels i j) < a (labels i l)) :
    TendstoInDistribution
      (fun N ω i ↦ orderedRectangleCellAverageChaos N
        (a ∘ labels i) (b ∘ labels i) (c ∘ labels i) (d ∘ labels i) ω)
      atTop (fun ω i ↦ ∏ j, whiteNoiseIntegral (rectangleWhiteNoiseTest
        (a (labels i j)) (b (labels i j)) (c (labels i j)) (d (labels i j))).val ω)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  refine tendstoInDistribution_of_eventuallyEq
    (tendstoInDistribution_finite_coordinate_products
      (tendstoInDistribution_bulkRectangleCellAverageIncrements a b c d) k labels)
    (fun N ↦ (Measurable.of_eval fun _ ↦ measurable_orderedRectangleCellAverageChaos N _ _ _ _).aemeasurable)
    ?_
  have h := eventually_all.2 fun i ↦
    eventually_orderedRectangleCellAverageChaos_eq_prod (c := c ∘ labels i) (d := d ∘ labels i) (horder i)
  filter_upwards [h] with N hN
  funext ω i
  exact (hN i ω).symm

end HalfSpaceKPZ.Polymer
