module

public import HalfSpaceKPZ.Polymer.CompactExtendedKernelLimit

/-! # Compact Eynard–Mehta identity for successive observation times -/

noncomputable section

public section

open Filter MeasureTheory Set Matrix
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

section AtomicApproximation

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [LinearOrder X] [Fintype ι] [DecidableEq ι]
variable (μ : Measure X) [IsFiniteMeasure μ] (q : SimpleFunc X X)

omit [LinearOrder X] in
private theorem map_simpleFuncRange_eq_atomic (p : X → Set.range q)
    (hp : Measurable p) (hpq : ∀ x, (p x).val = q x) :
    let _ := q.finite_range.fintype
    μ.map p = atomicWeights (fun j : Set.range q ↦ μ.real (q ⁻¹' {j.val})) := by
  classical
  let _ := q.finite_range.fintype
  change μ.map p = atomicWeights _
  rw [atomicWeights, Measure.map_eq_sum μ p hp, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  have he : p ⁻¹' {j} = q ⁻¹' {j.val} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, hpq]
  rw [he, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]

omit [LinearOrder X] [IsFiniteMeasure μ] in
private theorem simpleFunc_fibre_restrict_of_mask {T : Set X} (mT : MeasurableSet T)
    (hMask : ∀ x, q x ∈ T ↔ x ∈ T) (j : Set.range q) :
    (μ.restrict T).real (q ⁻¹' {j.val}) =
      (by classical exact if j.val ∈ T then μ.real (q ⁻¹' {j.val}) else 0) := by
  classical
  unfold Measure.real
  rw [← Measure.map_apply q.measurable (measurableSet_singleton j.val),
    map_restrict_simpleFunc_of_mask μ q mT (Eventually.of_forall hMask),
    Measure.restrict_apply (measurableSet_singleton j.val)]
  by_cases hj : j.val ∈ T
  · rw [singleton_inter_of_mem hj, Measure.map_apply q.measurable (measurableSet_singleton j.val)]
    simp [hj]
  · simp [hj, singleton_inter_of_notMem hj]

private theorem simpleFuncFredholmDet_compactExtendedKernel {T : Set X} (mT : MeasurableSet T)
    (hMask : ∀ x, q x ∈ T ↔ x ∈ T) (B : X → X → ℝ)
    (mB : Measurable (Function.uncurry B)) (k : ℕ)
    (ℓ : X → ℕ) (hℓ : ∀ x, ℓ x ≤ k) (hOrder : ∀ x y, ℓ x < ℓ y → x < y)
    (hB : ∀ x y, ℓ y ≠ ℓ x+1 → B x y = 0)
    (F G : ι → X → ℝ) (mF : ∀ i, Measurable (F i)) (mG : ∀ i, Measurable (G i))
    (hNZ : (propagationPairing (μ.map q) B k F G).det ≠ 0) :
    simpleFuncFredholmDet (μ.restrict T) q (compactExtendedKernel (μ.map q) B k F G) =
      (propagationPairing ((μ.restrict Tᶜ).map q) B k F G).det /
        (propagationPairing (μ.map q) B k F G).det := by
  classical
  let J := Set.range q
  let _ : Fintype J := q.finite_range.fintype
  let p (x : X) : J := ⟨q x, mem_range_self x⟩
  have hp : Measurable p := q.measurable.subtype_mk
  let g : J → X := Subtype.val
  let w (j : J) := μ.real (q ⁻¹' {j.val})
  let d (j : J) : ℝ := if j.val ∈ T then 1 else 0
  have hw (j : J) : 0 ≤ w j := ENNReal.toReal_nonneg
  have hd₀ (j : J) : 0 ≤ d j := by by_cases h : j.val ∈ T <;> simp [d,h]
  have hd₁ (j : J) : d j ≤ 1 := by by_cases h : j.val ∈ T <;> simp [d,h]
  have hPres : MeasurePreserving g (atomicWeights w) (μ.map q) := by
    refine ⟨measurable_subtypeVal, ?_⟩
    rw [← map_simpleFuncRange_eq_atomic μ q p hp (fun _ ↦ rfl),
      Measure.map_map measurable_subtypeVal hp]
    rfl
  have hCut (j : J) : (μ.restrict T).real (q ⁻¹' {j.val}) = w j*d j := by
    rw [simpleFunc_fibre_restrict_of_mask μ q mT hMask j]
    by_cases h : j.val ∈ T <;> simp [w,d,h]
  have hKeep (j : J) : (μ.restrict Tᶜ).real (q ⁻¹' {j.val}) = w j*(1-d j) := by
    rw [simpleFunc_fibre_restrict_of_mask μ q mT.compl
      (fun x ↦ by simpa only [mem_compl_iff, not_iff_not] using hMask x) j]
    by_cases h : j.val ∈ T <;> simp [w,d,h]
  have hKeepPres : MeasurePreserving g (atomicWeights (fun j ↦ w j*(1-d j))) ((μ.restrict Tᶜ).map q) := by
    refine ⟨measurable_subtypeVal, ?_⟩
    rw [← show _ = (fun j : J ↦ w j*(1-d j)) from funext hKeep,
      ← map_simpleFuncRange_eq_atomic (μ.restrict Tᶜ) q p hp (fun _ ↦ rfl),
      Measure.map_map measurable_subtypeVal hp]
    rfl
  let _ : IsFiniteMeasure (atomicWeights w) := by
    rw [← map_simpleFuncRange_eq_atomic μ q p hp (fun _ ↦ rfl)]
    infer_instance
  let _ : IsFiniteMeasure (atomicWeights (fun j ↦ w j*(1-d j))) := by
    rw [← show _ = (fun j : J ↦ w j*(1-d j)) from funext hKeep,
      ← map_simpleFuncRange_eq_atomic (μ.restrict Tᶜ) q p hp (fun _ ↦ rfl)]
    infer_instance
  have hCutPres : MeasurePreserving p (μ.restrict T) (atomicWeights (fun j ↦ w j*d j)) := by
    refine ⟨hp, ?_⟩
    rw [map_simpleFuncRange_eq_atomic (μ.restrict T) q p hp (fun _ ↦ rfl)]
    exact congrArg atomicWeights (funext hCut)
  let _ : IsFiniteMeasure (atomicWeights (fun j ↦ w j*d j)) := by
    rw [← hCutPres.map_eq]
    infer_instance
  have hA := propagationPairing_comp_of_measurePreserving B mB k hPres F G mF mG
  have hAK := propagationPairing_comp_of_measurePreserving B mB k hKeepPres F G mF mG
  have hKer := compactExtendedKernel_comp_of_measurePreserving B mB k hPres F G mF mG
  let L := compactExtendedKernel (atomicWeights w) (fun i j : J ↦ B (g i) (g j)) k
    (fun i ↦ F i ∘ g) (fun i ↦ G i ∘ g)
  have hAtomic := gramFredholmDet_compactExtendedKernel_finite_labelled w d hw hd₀ hd₁
    (fun i j : J ↦ B (g i) (g j)) k (ℓ ∘ g)
    (fun j ↦ hℓ (g j)) (fun i j h ↦ hOrder (g i) (g j) h)
    (fun i j h ↦ hB (g i) (g j) h) (fun i ↦ F i ∘ g) (fun i ↦ G i ∘ g)
    (by rw [hA]; exact hNZ)
  rw [hA,hAK] at hAtomic
  rw [simpleFuncFredholmDet_eq_gramFredholmDet]
  have he : (fun x y ↦ compactExtendedKernel (μ.map q) B k F G (q x) (q y)) =
      (fun x y ↦ L (p x) (p y)) := funext fun x ↦ funext fun y ↦ (hKer (p x) (p y)).symm
  rw [he, gramFredholmDet_eq_of_measurePreserving hCutPres L (measurable_of_countable _)]
  exact hAtomic

end AtomicApproximation

/-- For compact successive-time propagation, the Fredholm determinant on
a measurable gap equals the ratio of the cut and full endpoint pairings. -/
theorem gramFredholmDet_compactExtendedKernel {X ι : Type*}
    [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [LinearOrder X] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) [IsFiniteMeasure μ] {T : Set X} (mT : MeasurableSet T)
    (B : X → X → ℝ) (cB : Continuous (Function.uncurry B)) (k : ℕ)
    (ℓ : X → ℕ) (hℓ : ∀ x, ℓ x ≤ k) (hOrder : ∀ x y, ℓ x < ℓ y → x < y)
    (hB : ∀ x y, ℓ y ≠ ℓ x+1 → B x y = 0)
    (F G : ι → X → ℝ) (cF : ∀ i, Continuous (F i)) (cG : ∀ i, Continuous (G i))
    (hNZ : (propagationPairing μ B k F G).det ≠ 0) :
    gramFredholmDet (μ.restrict T) (compactExtendedKernel μ B k F G) =
      (propagationPairing (μ.restrict Tᶜ) B k F G).det / (propagationPairing μ B k F G).det := by
  obtain ⟨q,hMask,hq⟩ := exists_mask_preserving_simpleFunc (univ : Set X) T mT
  have hL (x : X) := hq x (mem_univ x)
  have hA : Tendsto (fun n ↦ (propagationPairing (μ.map (q n)) B k F G).det) atTop
      (𝓝 (propagationPairing μ B k F G).det) :=
    (show Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) from continuous_id.matrix_det).continuousAt.tendsto.comp (tendsto_propagationPairing_map μ q hL B cB k F G cF cG)
  have hAK : Tendsto (fun n ↦ (propagationPairing ((μ.restrict Tᶜ).map (q n)) B k F G).det) atTop
      (𝓝 (propagationPairing (μ.restrict Tᶜ) B k F G).det) :=
    (show Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) from continuous_id.matrix_det).continuousAt.tendsto.comp
      (tendsto_propagationPairing_map (μ.restrict Tᶜ) q hL B cB k F G cF cG)
  have hLeft := tendsto_simpleFuncFredholmDet_compactExtendedKernel μ q hL B cB k F G cF cG hNZ T
  refine tendsto_nhds_unique hLeft ((hAK.div hA hNZ).congr' ?_)
  filter_upwards [hA.eventually_ne hNZ] with n hn
  exact (simpleFuncFredholmDet_compactExtendedKernel μ (q n) mT
    (fun x ↦ (hMask n x (mem_univ x)).2) B cB.measurable k ℓ hℓ hOrder hB F G
    (fun i ↦ (cF i).measurable) (fun i ↦ (cG i).measurable) hn).symm

end HalfSpaceKPZ.Polymer
