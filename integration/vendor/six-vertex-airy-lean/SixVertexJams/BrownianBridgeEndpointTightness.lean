import SixVertexJams.BrownianBridgeMonotonicity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniform oscillation near free Brownian bridge endpoints
-/

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory Brownian Dyson
open scoped ENNReal Topology

noncomputable section

def freeBridgeRaise {m : ℕ} (x : Fin (m + 1) → ℝ) (δ : ℝ) (j : Fin (m + 1)) : ℝ :=
  x j + ((m : ℝ) + 1 - j.val) * δ

def freeBridgeLower {m : ℕ} (x : Fin (m + 1) → ℝ) (δ : ℝ) (j : Fin (m + 1)) : ℝ :=
  x j - ((j.val : ℝ) + 1) * δ

theorem strictAnti_freeBridgeRaise {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : Antitone x) {δ : ℝ} (hδ : 0 < δ) : StrictAnti (freeBridgeRaise x δ) := by
  intro i j hij
  apply add_lt_add_of_le_of_lt (hx hij.le)
  apply mul_lt_mul_of_pos_right _ hδ
  exact sub_lt_sub_left (by exact_mod_cast (show i.val < j.val from hij)) _

theorem strictAnti_freeBridgeLower {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : Antitone x) {δ : ℝ} (hδ : 0 < δ) : StrictAnti (freeBridgeLower x δ) := by
  intro i j hij
  have hj : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  have h := mul_lt_mul_of_pos_right (add_lt_add_left hj 1) hδ
  simpa only [freeBridgeLower, sub_eq_add_neg] using
    add_lt_add_of_le_of_lt (hx hij.le) (neg_lt_neg h)

theorem freeBrownianBlockLaw_endpoints_ae {m : ℕ} {x y : Fin (m + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    ∀ᵐ Z ∂(freeBrownianBlockLaw x y hx hy : Measure (Block m)), ∀ j : Fin (m + 1),
      Z j unitTimeZero = x j ∧ Z j unitTimeOne = y j := by
  let μ := independentUnitBridges x y
  have hE : ∀ᵐ Z ∂μ, ∀ j : Fin (m + 1), Z j unitTimeZero = x j ∧ Z j unitTimeOne = y j := by
    apply ae_all_iff.mpr
    intro j
    let Q : UnitPath → Prop := fun z => z unitTimeZero = x j ∧ z unitTimeOne = y j
    have hQ : MeasurableSet {z | Q z} :=
      (measurableSet_eq_fun ((continuous_eval_const _).measurable) measurable_const).inter
        (measurableSet_eq_fun ((continuous_eval_const _).measurable) measurable_const)
    have h := (ae_map_iff (μ := μ) (p := Q) (measurable_pi_apply (X := fun _ => UnitPath) j).aemeasurable hQ)
    have hmap : μ.map (fun z : Block m => z j) = brownianUnitBridgeFromTo (x j) (y j) :=
      (measurePreserving_eval (fun i => brownianUnitBridgeFromTo (x i) (y i)) j).map_eq
    exact h.mp (hmap.symm ▸ brownianUnitBridgeFromTo_endpoints_ae (x j) (y j))
  let ρ : FiniteMeasure (Block m) := ⟨μ.restrict (freeBlockOrdered m), inferInstance⟩
  have hρ : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun f : FiniteMeasure (Block m) => (f : Measure (Block m)) univ) h
    change (μ.restrict (freeBlockOrdered m)) univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact (independentUnitBridges_freeBlockOrdered_pos hx hy).ne' he
  change ∀ᵐ Z ∂(ρ.normalize : Measure (Block m)), _
  rw [ρ.toMeasure_normalize_eq_of_nonzero hρ]
  exact Measure.ae_smul_measure (hE.filter_mono ae_restrict_le) _

def endpointOscillationBad {m : ℕ} (e : UnitTime) (reference : Fin (m + 1) → ℝ)
    (δ ε : ℝ) : Set (Block m) :=
  {Z | ∃ (j : Fin (m + 1)) (t : UnitTime), dist t e < δ ∧ ε < |Z j t - reference j|}

theorem isOpen_endpointOscillationBad {m : ℕ} (e : UnitTime) (x : Fin (m + 1) → ℝ)
    (δ ε : ℝ) : IsOpen (endpointOscillationBad e x δ ε) := by
  let E := Metric.ball e δ
  have he : endpointOscillationBad e x δ ε =
      ⋃ (j : Fin (m + 1)) (t : E), {Z : Block m | ε < |Z j t.val - x j|} := by
    ext Z
    simp only [endpointOscillationBad, mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨j, t, ht, hz⟩ => ⟨j, ⟨t, ht⟩, hz⟩, fun ⟨j, t, hz⟩ => ⟨j, t.val, t.prop, hz⟩⟩
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt continuous_const (by fun_prop)

private theorem exists_small_endpointOscillationBad {m : ℕ} (ν : ProbabilityMeasure (Block m))
    (e : UnitTime) (x : Fin (m + 1) → ℝ) {ε : ℝ}
    (hEnd : ∀ᵐ Z ∂(ν : Measure (Block m)), ∀ j, |Z j e - x j| < ε)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, (ν : Measure (Block m)) (endpointOscillationBad e x δ ε) ≤ η := by
  let r (k : ℕ) := 1 / (k + 1 : ℝ)
  let G (k : ℕ) := endpointOscillationBad e x (r k) ε
  have hA : Antitone G := by
    intro k l hkl Z hZ
    obtain ⟨j, t, ht, h⟩ := hZ
    exact ⟨j, t, ht.trans_le (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hkl) 1)), h⟩
  have h0 : (ν : Measure (Block m)) (⋂ k, G k) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hEnd] with Z hZ
    have hgood : ∀ᶠ t in 𝓝 e, ∀ j, |Z j t - x j| < ε := by
      apply eventually_all.mpr
      intro j
      have hcont : Continuous (fun t : UnitTime => |Z j t - x j|) :=
        ((Z j).continuous.sub continuous_const).abs
      exact (hcont.tendsto e).eventually_lt_const (hZ j)
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hgood
    have hR : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨k, hk⟩ := (hR.eventually_lt_const hδ).exists
    intro h
    obtain ⟨j, t, ht, hz⟩ := mem_iInter.mp h k
    exact (not_lt_of_ge ((hb (show t ∈ Metric.ball e δ from ht.trans hk)) j).le) hz
  have hlim := tendsto_measure_iInter_atTop
    (μ := (ν : Measure (Block m))) (s := G)
    (fun k => (isOpen_endpointOscillationBad e x (r k) ε).measurableSet.nullMeasurableSet)
    hA ⟨0, measure_ne_top _ _⟩
  rw [h0] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hη).exists
  exact ⟨r k, by unfold r; positivity, hk.le⟩

private theorem measure_endpointOscillationBad_of_order_bounds {m : ℕ}
    {L M U : ProbabilityMeasure (Block m)}
    (κl κu : ProbabilityMeasure (Block m × Block m))
    (hl₁ : κl.map Prod.fst = L)
    (hl₂ : κl.map Prod.snd = M)
    (hu₁ : κu.map Prod.fst = M)
    (hu₂ : κu.map Prod.snd = U)
    (hOl : ∀ᵐ z ∂(κl : Measure (Block m × Block m)), ∀ j t, z.1 j t ≤ z.2 j t)
    (hOu : ∀ᵐ z ∂(κu : Measure (Block m × Block m)), ∀ j t, z.1 j t ≤ z.2 j t)
    (e : UnitTime) (x : Fin (m + 1) → ℝ) (δ ε : ℝ) :
    (M : Measure (Block m)) (endpointOscillationBad e x δ ε) ≤
      (L : Measure (Block m)) (endpointOscillationBad e x δ ε) +
        (U : Measure (Block m)) (endpointOscillationBad e x δ ε) := by
  let A := endpointOscillationBad e x δ ε
  let Aₗ : Set (Block m) := {Z | ∃ (j : Fin (m + 1)) (t : UnitTime), dist t e < δ ∧
    Z j t - x j < -ε}
  let Aᵤ : Set (Block m) := {Z | ∃ (j : Fin (m + 1)) (t : UnitTime), dist t e < δ ∧
    ε < Z j t - x j}
  have hMeas (f : Fin (m + 1) → UnitTime → Block m → ℝ) (hf : ∀ j t, Continuous (f j t)) :
      MeasurableSet {Z : Block m | ∃ (j : Fin (m + 1)) (t : UnitTime), dist t e < δ ∧ f j t Z < 0} := by
    let E := Metric.ball e δ
    have he : {Z : Block m | ∃ (j : Fin (m + 1)) (t : UnitTime), dist t e < δ ∧ f j t Z < 0} =
        ⋃ (j : Fin (m + 1)) (t : E), {Z : Block m | f j t.val Z < 0} := by
      ext Z
      simp only [mem_setOf_eq, mem_iUnion]
      exact ⟨fun ⟨j, t, ht, hz⟩ => ⟨j, ⟨t, ht⟩, hz⟩,
        fun ⟨j, t, hz⟩ => ⟨j, t.val, t.prop, hz⟩⟩
    rw [he]
    exact (isOpen_iUnion fun j => isOpen_iUnion fun (t : E) =>
      isOpen_lt (hf j t.val) continuous_const).measurableSet
  have hl : MeasurableSet Aₗ := by
    simpa only [Aₗ, sub_lt_zero] using
      hMeas (fun j t Z => Z j t - x j - (-ε)) (fun j t => by fun_prop)
  have hu : MeasurableSet Aᵤ := by
    simpa only [Aᵤ, sub_lt_zero] using
      hMeas (fun j t Z => ε - (Z j t - x j)) (fun j t => by fun_prop)
  have hA : MeasurableSet A := (isOpen_endpointOscillationBad e x δ ε).measurableSet
  have hML : (M : Measure (Block m)) Aₗ ≤ (L : Measure (Block m)) A := by
    rw [← hl₂, ← hl₁, ProbabilityMeasure.map_apply' _ continuous_snd.measurable.aemeasurable hl,
      ProbabilityMeasure.map_apply' _ continuous_fst.measurable.aemeasurable hA]
    apply measure_mono_ae
    filter_upwards [hOl] with z hz h
    obtain ⟨j, t, ht, h⟩ := h
    exact ⟨j, t, ht, lt_abs.mpr (Or.inr (by linarith only [h, hz j t]))⟩
  have hMU : (M : Measure (Block m)) Aᵤ ≤ (U : Measure (Block m)) A := by
    rw [← hu₁, ← hu₂, ProbabilityMeasure.map_apply' _ continuous_fst.measurable.aemeasurable hu,
      ProbabilityMeasure.map_apply' _ continuous_snd.measurable.aemeasurable hA]
    apply measure_mono_ae
    filter_upwards [hOu] with z hz h
    obtain ⟨j, t, ht, h⟩ := h
    exact ⟨j, t, ht, lt_abs.mpr (Or.inl (by linarith only [h, hz j t]))⟩
  have hSub : A ⊆ Aₗ ∪ Aᵤ := by
    rintro Z ⟨j, t, ht, hz⟩
    rcases lt_abs.mp hz with h | h
    · exact Or.inr ⟨j, t, ht, h⟩
    · exact Or.inl ⟨j, t, ht, by linarith only [h]⟩
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hML hMU))

set_option maxHeartbeats 2400000 in
/-- Each endpoint is uniformly continuous in probability along strictly
ordered bridge endpoints approaching a possibly coalescing pair. -/
theorem exists_uniform_endpointOscillation_bound {m : ℕ} (W : Weights) (hW : W.admissible)
    {x y : Fin (m + 1) → ℝ} (hx : Antitone x) (hy : Antitone y)
    (xs ys : ℕ → Fin (m + 1) → ℝ) (hxs : ∀ j, StrictAnti (xs j)) (hys : ∀ j, StrictAnti (ys j))
    (hxT : Tendsto xs atTop (𝓝 x)) (hyT : Tendsto ys atTop (𝓝 y))
    (e : UnitTime) (he : e = unitTimeZero ∨ e = unitTimeOne)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    let w := if e = unitTimeZero then x else y
    ∃ δ > 0, ∀ᶠ j in atTop, (freeBrownianBlockLaw (xs j) (ys j) (hxs j) (hys j) : Measure (Block m))
      (endpointOscillationBad e w δ ε) ≤ η := by
  classical
  let d := ε / (2 * (m + 1 : ℝ))
  let w := if e = unitTimeZero then x else y
  have hd : 0 < d := by unfold d; positivity
  have hUp (j : Fin (m + 1)) : 0 < ((m : ℝ) + 1 - j.val) * d :=
    mul_pos (sub_pos.mpr (by exact_mod_cast j.isLt)) hd
  have hLo (j : Fin (m + 1)) : 0 < ((j.val : ℝ) + 1) * d := by positivity
  have hV {z : Fin (m + 1) → ℝ} (zs : ℕ → Fin (m + 1) → ℝ)
      (hT : Tendsto zs atTop (𝓝 z)) :
      ∀ᶠ i in atTop, freeBridgeLower z d ≤ zs i ∧ zs i ≤ freeBridgeRaise z d := by
    have h : ∀ᶠ i in atTop, ∀ j, freeBridgeLower z d j < zs i j ∧ zs i j < freeBridgeRaise z d j := by
      apply eventually_all.mpr
      intro j
      have hC := ((continuous_apply j).tendsto z).comp hT
      exact (hC.eventually_const_lt (sub_lt_self _ (hLo j))).and
        (hC.eventually_lt_const (lt_add_of_pos_right _ (hUp j)))
    exact h.mono fun i hi => ⟨fun j => (hi j).1.le, fun j => (hi j).2.le⟩
  let L := freeBrownianBlockLaw (freeBridgeLower x d) (freeBridgeLower y d)
    (strictAnti_freeBridgeLower hx hd) (strictAnti_freeBridgeLower hy hd)
  let U := freeBrownianBlockLaw (freeBridgeRaise x d) (freeBridgeRaise y d)
    (strictAnti_freeBridgeRaise hx hd) (strictAnti_freeBridgeRaise hy hd)
  have hLo' (z : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : |freeBridgeLower z d j - z j| < ε := by
    rw [freeBridgeLower, sub_sub_cancel_left, abs_neg, abs_of_pos (hLo j)]
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have heq : ((m : ℝ) + 1) * d = ε / 2 := by
      dsimp only [d]
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_left hj 1) hd.le)
      (heq.trans_lt (half_lt_self hε))
  have hUp' (z : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : |freeBridgeRaise z d j - z j| < ε := by
    rw [freeBridgeRaise, add_sub_cancel_left, abs_of_pos (hUp j)]
    have heq : ((m : ℝ) + 1) * d = ε / 2 := by
      dsimp only [d]
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hd.le)
      (heq.trans_lt (half_lt_self hε))
  have hZeroOne : unitTimeOne ≠ unitTimeZero := by
    intro h
    have hh : (1 : ℝ) = 0 := congrArg Subtype.val h
    exact one_ne_zero hh
  have hLE : ∀ᵐ Z ∂(L : Measure (Block m)), ∀ j, |Z j e - w j| < ε := by
    filter_upwards [freeBrownianBlockLaw_endpoints_ae
      (strictAnti_freeBridgeLower hx hd) (strictAnti_freeBridgeLower hy hd)] with Z hZ j
    rcases he with he | he
    · rw [he, (hZ j).1]
      simpa [w, he] using hLo' x j
    · rw [he, (hZ j).2]
      simpa [w, he, hZeroOne] using hLo' y j
  have hUE : ∀ᵐ Z ∂(U : Measure (Block m)), ∀ j, |Z j e - w j| < ε := by
    filter_upwards [freeBrownianBlockLaw_endpoints_ae
      (strictAnti_freeBridgeRaise hx hd) (strictAnti_freeBridgeRaise hy hd)] with Z hZ j
    rcases he with he | he
    · rw [he, (hZ j).1]
      simpa [w, he] using hUp' x j
    · rw [he, (hZ j).2]
      simpa [w, he, hZeroOne] using hUp' y j
  obtain ⟨δₗ, hδₗ, hL⟩ := exists_small_endpointOscillationBad L e w hLE (ENNReal.half_pos hη.ne')
  obtain ⟨δᵤ, hδᵤ, hU⟩ := exists_small_endpointOscillationBad U e w hUE (ENNReal.half_pos hη.ne')
  let δ := min δₗ δᵤ
  have hBad_mono {s t : ℝ} (h : s ≤ t) :
      endpointOscillationBad e w s ε ⊆ endpointOscillationBad e w t ε := by
    rintro Z ⟨j, q, hq, hq'⟩
    exact ⟨j, q, hq.trans_le h, hq'⟩
  refine ⟨δ, lt_min hδₗ hδᵤ, ?_⟩
  filter_upwards [hV xs hxT, hV ys hyT] with i hxi hyi
  obtain ⟨κl, hl₁, hl₂, hOl⟩ := freeBrownianBlockLaw_exists_orderedCoupling W hW
    (strictAnti_freeBridgeLower hx hd) (strictAnti_freeBridgeLower hy hd) (hxs i) (hys i) hxi.1 hyi.1
  obtain ⟨κu, hu₁, hu₂, hOu⟩ := freeBrownianBlockLaw_exists_orderedCoupling W hW
    (hxs i) (hys i) (strictAnti_freeBridgeRaise hx hd) (strictAnti_freeBridgeRaise hy hd) hxi.2 hyi.2
  calc
    _ ≤ (L : Measure (Block m)) (endpointOscillationBad e w δ ε) +
        (U : Measure (Block m)) (endpointOscillationBad e w δ ε) :=
      measure_endpointOscillationBad_of_order_bounds κl κu hl₁ hl₂ hu₁ hu₂ hOl hOu e w δ ε
    _ ≤ η / 2 + η / 2 := add_le_add
      ((measure_mono (hBad_mono (min_le_left _ _))).trans hL)
      ((measure_mono (hBad_mono (min_le_right _ _))).trans hU)
    _ = η := ENNReal.add_halves η

end

end SixVertexJams.LineEnsemble
