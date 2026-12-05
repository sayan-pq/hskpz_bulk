module

public import HalfSpaceKPZ.Polymer.OrderedRectangleChaos
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith

/-! # Density of separated rectangle products among ordered Wiener tests -/

public section

open Filter MeasureTheory MeasurableSpace Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- A finite product of half-open time-space rectangles with positive time gaps. -/
structure OrderedRectangleProduct (k : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  c : Fin k → ℝ
  d : Fin k → ℝ
  δ : ℝ
  gap_pos : 0 < δ
  ordered : ∀ ⦃i j⦄, i < j → b i ≤ a j - δ

namespace OrderedRectangleProduct

variable {k : ℕ} (B : OrderedRectangleProduct k)

/-- The deterministic rectangle product as a test on the ordered simplex. -/
@[expose] noncomputable def test : OrderedWienerTests k :=
  let F := orderedRectangleTests B.a B.b B.c B.d B.gap_pos B.ordered
  ⟨F.tensor, F.tensor_mem_orderedWienerTests⟩

private def box : Set (Fin k → ℝ × ℝ) :=
  univ.pi fun i ↦ Ico (B.c i) (B.d i) ×ˢ Ico (B.a i) (B.b i)

private theorem measurableSet_box : MeasurableSet B.box :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico.prod measurableSet_Ico

private theorem volume_box_ne_top : (volume : Measure (Fin k → ℝ × ℝ)) B.box ≠ ∞ := by
  rw [box, volume_pi_pi]
  refine ENNReal.prod_ne_top fun i _ ↦ ?_
  change (volume : Measure ℝ).prod volume
    (Ico (B.c i) (B.d i) ×ˢ Ico (B.a i) (B.b i)) ≠ ∞
  rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem box_eq_swap :
    B.box = (fun z i ↦ (z i).swap) ⁻¹'
      (univ.pi fun i ↦ Ico (B.a i) (B.b i) ×ˢ Ico (B.c i) (B.d i)) := by
  ext z
  simp only [box, mem_univ_pi, mem_prod, mem_preimage, Prod.fst_swap, Prod.snd_swap]
  exact forall_congr' fun _ ↦ and_comm

private theorem coeFn_test :
    ⇑B.test.val =ᵐ[volume] B.box.indicator (fun _ ↦ (1 : ℝ)) := by
  have h := coeFn_orderedRectangleTests_tensor B.a B.b B.c B.d B.gap_pos B.ordered
  filter_upwards [h] with z hz
  exact hz.trans (by
    rw [B.box_eq_swap]
    exact (indicator_comp_right (fun w i ↦ (w i).swap) (g := fun _ ↦ (1 : ℝ)) (x := z)).symm)

end OrderedRectangleProduct

private def realIntervals : Set (Set ℝ) := {s | ∃ a b : ℝ, Ico a b = s}

private theorem realIntervals_countablySpanning : IsCountablySpanning realIntervals := by
  refine ⟨fun n : ℕ ↦ Ico (-(n : ℝ)) (n : ℝ), fun n ↦ ⟨_, _, rfl⟩, ?_⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨n, ⟨by linarith [(abs_lt.mp hn).1], (abs_lt.mp hn).2⟩⟩

private theorem realIntervals_isPiSystem : IsPiSystem realIntervals := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _
  exact ⟨max a c, min b d, Ico_inter_Ico.symm⟩

private theorem generateFrom_realIntervals : generateFrom realIntervals = (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨a, b, rfl⟩
    exact measurableSet_Ico
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ico]
    apply generateFrom_mono
    rintro _ ⟨a, b, _, rfl⟩
    exact ⟨a, b, rfl⟩

private def spacetimeRectangles : Set (Set (ℝ × ℝ)) :=
  image2 (· ×ˢ ·) realIntervals realIntervals

private def spacetimeBoxes (k : ℕ) : Set (Set (Fin k → ℝ × ℝ)) :=
  pi univ '' pi univ (fun _ : Fin k ↦ spacetimeRectangles)

private theorem spacetimeBoxes_isPiSystem (k : ℕ) : IsPiSystem (spacetimeBoxes k) :=
  IsPiSystem.pi fun _ ↦ realIntervals_isPiSystem.prod realIntervals_isPiSystem

private theorem generateFrom_spacetimeBoxes (k : ℕ) :
    generateFrom (spacetimeBoxes k) = (inferInstance : MeasurableSpace (Fin k → ℝ × ℝ)) := by
  apply generateFrom_eq_pi
  · intro i
    exact generateFrom_eq_prod generateFrom_realIntervals generateFrom_realIntervals
      realIntervals_countablySpanning realIntervals_countablySpanning
  · exact fun _ ↦ realIntervals_countablySpanning.prod realIntervals_countablySpanning

private noncomputable abbrev AmbientTests (k : ℕ) := Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))

private noncomputable def rectangleProductSpan (k : ℕ) : Submodule ℝ (AmbientTests k) :=
  Submodule.span ℝ (range fun B : OrderedRectangleProduct k ↦ B.test.val)

private theorem rectangleProductSpan_le (k : ℕ) :
    rectangleProductSpan k ≤ OrderedWienerTests k := by
  rw [rectangleProductSpan, Submodule.span_le]
  rintro _ ⟨B, rfl⟩
  exact B.test.property

private theorem setIntegral_box_eq_zero_of_orthogonal {k : ℕ} {F : AmbientTests k}
    (hF : F ∈ (rectangleProductSpan k)ᗮ) (B : OrderedRectangleProduct k) :
    ∫ z in B.box, F z = 0 := by
  have hmem : B.test.val ∈ rectangleProductSpan k :=
    Submodule.subset_span (mem_range_self B)
  have hi := (rectangleProductSpan k).inner_right_of_mem_orthogonal hmem hF
  rw [L2.inner_def] at hi
  rw [← hi, ← integral_indicator B.measurableSet_box]
  apply integral_congr_ae
  filter_upwards [B.coeFn_test] with z hz
  change B.box.indicator (⇑F) z = ⟪B.test.val z, F z⟫_ℝ
  rw [show B.test.val z = _ from hz, Real.inner_apply]
  by_cases hzmem : z ∈ B.box <;> simp [hzmem]

private theorem ae_eq_zero_restrict_box_of_orthogonal {k : ℕ} {F : AmbientTests k}
    (hF : F ∈ (rectangleProductSpan k)ᗮ) (B : OrderedRectangleProduct k) :
    ⇑F =ᵐ[(volume : Measure (Fin k → ℝ × ℝ)).restrict B.box] 0 := by
  let μ := (volume : Measure (Fin k → ℝ × ℝ)).restrict B.box
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact B.volume_box_ne_top.lt_top⟩
  have hf : Integrable (⇑F) μ := ((Lp.memLp F).restrict B.box).integrable (by norm_num)
  have hUniv : ∫ z, F z ∂μ = 0 := setIntegral_box_eq_zero_of_orthogonal hF B
  have hall (s : Set (Fin k → ℝ × ℝ)) (hs : MeasurableSet s) : ∫ z in s, F z ∂μ = 0 := by
    refine MeasurableSpace.induction_on_inter (C := fun s _ ↦ ∫ z in s, F z ∂μ = 0)
      (generateFrom_spacetimeBoxes k).symm (spacetimeBoxes_isPiSystem k)
      (by simp) ?_ ?_ ?_ s hs
    · intro s hs
      obtain ⟨R, hR, rfl⟩ := hs
      have hR' (i : Fin k) : ∃ a b c d : ℝ, Ico c d ×ˢ Ico a b = R i := by
        obtain ⟨_, ⟨c, d, rfl⟩, _, ⟨a, b, rfl⟩, h⟩ := hR i (mem_univ i)
        exact ⟨a, b, c, d, h⟩
      choose a b c d hR using hR'
      let A : OrderedRectangleProduct k :=
        ⟨fun i ↦ max (a i) (B.a i), fun i ↦ min (b i) (B.b i),
          fun i ↦ max (c i) (B.c i), fun i ↦ min (d i) (B.d i), B.δ, B.gap_pos,
          fun i j hij ↦ (min_le_right _ _).trans ((B.ordered hij).trans
            (sub_le_sub_right (le_max_right _ _) _))⟩
      have hmeas : MeasurableSet (univ.pi R) :=
        MeasurableSet.univ_pi fun i ↦ (hR i) ▸ measurableSet_Ico.prod measurableSet_Ico
      have hbox : univ.pi R ∩ B.box = A.box := by
        simp only [OrderedRectangleProduct.box, ← pi_inter_distrib]
        congr 1
        funext i
        rw [← hR i, prod_inter_prod, Ico_inter_Ico, Ico_inter_Ico]
      change ∫ z, F z ∂((volume.restrict B.box).restrict (univ.pi R)) = 0
      rw [Measure.restrict_restrict hmeas, hbox]
      exact setIntegral_box_eq_zero_of_orthogonal hF A
    · intro s hs ih
      have heq := integral_add_compl hs hf
      rw [hUniv, ih, zero_add] at heq
      exact heq
    · intro s hdisj hmeas ih
      rw [integral_iUnion hmeas hdisj hf.integrableOn]
      simp only [ih, tsum_zero]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ ↦ hf.integrableOn)
    (fun s _ _ ↦ integrable_zero (α := Fin k → ℝ × ℝ) ℝ (μ.restrict s)) fun s hs _ ↦ ?_
  rw [hall s hs, Pi.zero_def, integral_zero]

private abbrev SeparatedDyadicBox (k : ℕ) :=
  ℕ × ℕ × {m : Fin k → ℤ // ∀ ⦃i j⦄, i < j → m i + 2 ≤ m j}

private noncomputable def SeparatedDyadicBox.toRectangleProduct {k : ℕ}
    (B : SeparatedDyadicBox k) : OrderedRectangleProduct k where
  a i := (B.2.2.val i : ℝ) / 2 ^ B.1
  b i := ((B.2.2.val i : ℝ) + 1) / 2 ^ B.1
  c _ := -(B.2.1 : ℝ)
  d _ := B.2.1
  δ := 1 / 2 ^ B.1
  gap_pos := by positivity
  ordered i j hij := by
    have h : (B.2.2.val i : ℝ) + 2 ≤ (B.2.2.val j : ℝ) := by
      exact_mod_cast B.2.2.property hij
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem iUnion_separatedDyadicBox (k : ℕ) :
    (⋃ B : SeparatedDyadicBox k, B.toRectangleProduct.box) = orderedSimplex k := by
  refine subset_antisymm (iUnion_subset fun B ↦ ?_) ?_
  · intro z hz i j hij
    have hi := hz i (mem_univ i)
    have hj := hz j (mem_univ j)
    exact hi.2.2.trans_le ((B.toRectangleProduct.ordered hij).trans
      ((sub_le_self _ B.toRectangleProduct.gap_pos.le).trans hj.2.1))
  · intro z hz
    have hmono : StrictMono (fun i : Fin k ↦ (z i).2) := hz
    let m (l : ℕ) (i : Fin k) : ℤ := ⌊(2 : ℝ) ^ l * (z i).2⌋
    have hm : ∀ᶠ l : ℕ in atTop, ∀ ⦃i j : Fin k⦄, i < j → m l i + 2 ≤ m l j := by
      refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
      by_cases h : i < j
      · have hgap : 0 < (z j).2 - (z i).2 := sub_pos.mpr (hmono h)
        have hgrow := tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt
          (by norm_num : (1 : ℝ) < 2)) (2 / ((z j).2 - (z i).2))
        filter_upwards [hgrow] with l hl _
        have hle := (div_le_iff₀ hgap).mp hl
        by_contra! hfloor
        have hle' : m l j ≤ m l i + 1 := by omega
        have hc : (m l j : ℝ) ≤ (m l i : ℝ) + 1 := by exact_mod_cast hle'
        have hnext : (2 : ℝ) ^ l * (z j).2 < (m l j : ℝ) + 1 := Int.lt_floor_add_one _
        have hmi : (m l i : ℝ) ≤ (2 : ℝ) ^ l * (z i).2 := Int.floor_le _
        linarith [mul_sub ((2 : ℝ) ^ l) (z j).2 (z i).2]
      · exact Eventually.of_forall fun _ hij ↦ False.elim (h hij)
    obtain ⟨l, hl⟩ := hm.exists
    have hM : ∀ᶠ M : ℕ in atTop, ∀ i : Fin k, |(z i).1| + 1 ≤ (M : ℝ) :=
      eventually_all.mpr fun i ↦ tendsto_atTop.1 tendsto_natCast_atTop_atTop (|(z i).1| + 1)
    obtain ⟨M, hM⟩ := hM.exists
    refine mem_iUnion.mpr ⟨⟨l, M, m l, hl⟩, fun i _ ↦ ⟨?_, ?_⟩⟩
    · change (z i).1 ∈ Ico (-(M : ℝ)) (M : ℝ)
      exact ⟨(abs_le.mp ((le_add_of_nonneg_right zero_le_one).trans (hM i))).1,
        (abs_le.mp le_rfl).2.trans_lt (by linarith [hM i])⟩
    · change (z i).2 ∈ Ico ((m l i : ℝ) / 2 ^ l) (((m l i : ℝ) + 1) / 2 ^ l)
      refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (lt_div_iff₀ (by positivity)).mpr ?_⟩
      · rw [mul_comm]
        exact Int.floor_le _
      · rw [mul_comm]
        exact Int.lt_floor_add_one _

private theorem rectangleProductSpan_topologicalClosure (k : ℕ) :
    (rectangleProductSpan k).topologicalClosure = OrderedWienerTests k := by
  apply closure_eq_supportedL2_of_orthogonal volume (rectangleProductSpan_le k)
  intro F hF
  rw [← iUnion_separatedDyadicBox k]
  exact (ae_restrict_iUnion_iff _ _).mpr fun B ↦
    ae_eq_zero_restrict_box_of_orthogonal hF B.toRectangleProduct

/-- Finite linear combinations of separated rectangle products are dense among
ordered Wiener tests, including the constant test in order zero. -/
theorem denseRange_orderedRectangle_linearCombination (k : ℕ) :
    DenseRange (Finsupp.linearCombination ℝ (OrderedRectangleProduct.test (k := k))) := by
  let R := (Finsupp.linearCombination ℝ (fun B : OrderedRectangleProduct k ↦ B.test.val)).rangeRestrict
  have hspan : LinearMap.range
      (Finsupp.linearCombination ℝ (fun B : OrderedRectangleProduct k ↦ B.test.val)) =
      rectangleProductSpan k := Finsupp.range_linearCombination ℝ
  let hle := hspan ▸ rectangleProductSpan_le k
  let I := (Submodule.inclusion hle).comp R
  have hI : I = Finsupp.linearCombination ℝ (OrderedRectangleProduct.test (k := k)) := by
    apply Finsupp.lhom_ext
    intro B c
    apply Subtype.ext
    change Finsupp.linearCombination ℝ _ (Finsupp.single B c) = _
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    rfl
  rw [← hI]
  have hDense : DenseRange (Submodule.inclusion hle) := by
    change DenseRange (Set.inclusion hle)
    apply (denseRange_inclusion_iff hle).2
    rw [← Submodule.topologicalClosure_coe, hspan, rectangleProductSpan_topologicalClosure]
  exact hDense.comp (LinearMap.surjective_rangeRestrict _).denseRange
    (continuous_subtypeVal.subtype_mk _)

end HalfSpaceKPZ.Polymer
