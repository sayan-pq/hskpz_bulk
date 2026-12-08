import AggarwalHuang.MidpointHeightBands
import Mathlib.Data.Fin.Rev

/-!
# Midpoint gap comparisons with two finite walls

Negating and reversing the ranks interchanges the two wall clearances.
The equal-upper-wall comparison then gives the equal-lower-wall case.
Gluing the two comparisons proves Proposition 5.11 for finite walls.
-/

namespace AggarwalHuang

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Replace a midpoint vector by its vertically reflected,
top-to-bottom ordered vector. -/
def reflectMidpoints {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -x i.rev

theorem measurable_reflectMidpoints (n : ℕ) :
    Measurable (reflectMidpoints (n := n)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i.rev).neg

@[simp] theorem reflectMidpoints_reflectMidpoints {n : ℕ} (x : Fin n → ℝ) :
    reflectMidpoints (reflectMidpoints x) = x := by
  funext i
  simp [reflectMidpoints]

theorem strictAnti_reflectMidpoints {n : ℕ} {x : Fin n → ℝ} (hx : StrictAnti x) :
    StrictAnti (reflectMidpoints x) := by
  intro i j hij
  exact neg_lt_neg (hx (Fin.rev_lt_rev.mpr hij))

private theorem reflected_mem_region {n : ℕ} {l u : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ orderedMidpointRegion l u) :
    reflectMidpoints x ∈ orderedMidpointRegion (-u) (-l) :=
  ⟨strictAnti_reflectMidpoints hx.1, fun j =>
    ⟨neg_lt_neg (hx.2 j.rev).2, neg_lt_neg (hx.2 j.rev).1⟩⟩

private theorem preimage_reflectMidpoints_orderedMidpointRegion {n : ℕ} (l u : ℝ) :
    reflectMidpoints (n := n) ⁻¹' orderedMidpointRegion (-u) (-l) =
      orderedMidpointRegion l u := by
  ext x
  constructor
  · intro h
    simpa only [neg_neg, reflectMidpoints_reflectMidpoints] using reflected_mem_region h
  · exact reflected_mem_region

theorem independentMidpointLaw_map_reflect {n : ℕ} (means : Fin n → ℝ) (variance : NNReal) :
    (independentMidpointLaw means variance).map reflectMidpoints =
      independentMidpointLaw (reflectMidpoints means) variance := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) Fin.revPerm
  have he (x : Fin n → ℝ) (i : Fin n) : e x i = x i.rev := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ)
      Fin.revPerm x i.rev
    simpa [e] using h
  have hNeg : Measurable (fun (x : Fin n → ℝ) i => -x i) :=
    Measurable.of_eval fun i =>
      (show Measurable (fun x : Fin n → ℝ => x i) from measurable_pi_apply i).neg
  have hSplit : reflectMidpoints (n := n) = (fun (x : Fin n → ℝ) i => -x i) ∘ e := by
    funext x i
    simp only [reflectMidpoints, Function.comp_apply, he]
  have hPerm := Measure.pi_map_piCongrLeft Fin.revPerm
    (fun i => gaussianReal (means i.rev) variance)
  have hMap : (independentMidpointLaw means variance).map e =
      independentMidpointLaw (fun i => means i.rev) variance := by
    simpa [e, independentMidpointLaw] using hPerm
  let μ (i : Fin n) : Measure ℝ := gaussianReal (means i.rev) variance
  let neg (x : ℝ) := -x
  haveI (i : Fin n) : SigmaFinite ((μ i).map neg) := by
    change SigmaFinite ((gaussianReal (means i.rev) variance).map (fun x => -x))
    rw [gaussianReal_map_neg]
    infer_instance
  have hNegReal : Measurable neg := measurable_id.neg
  have hNegMap :
      (independentMidpointLaw (fun i => means i.rev) variance).map
        (fun (x : Fin n → ℝ) i => -x i) =
        independentMidpointLaw (reflectMidpoints means) variance := by
    change (Measure.pi μ).map (fun x i => neg (x i)) = _
    calc
      _ = Measure.pi (fun i => (μ i).map neg) :=
        Measure.pi_map_pi (μ := μ) (f := fun _ => neg) (fun i =>
          hNegReal.aemeasurable (μ := μ i))
      _ = _ := by
        apply congrArg Measure.pi
        funext i
        exact gaussianReal_map_neg
  calc
    _ = ((independentMidpointLaw means variance).map e).map
        (fun (x : Fin n → ℝ) i => -x i) := by
      rw [Measure.map_map hNeg e.measurable, ← hSplit]
    _ = _ := by
      rw [hMap]
      exact hNegMap

theorem orderedMidpointLaw_map_reflect {n : ℕ} (means : Fin n → ℝ) (variance : NNReal)
    (l u : ℝ) :
    (orderedMidpointLaw means variance l u).map reflectMidpoints =
      orderedMidpointLaw (reflectMidpoints means) variance (-u) (-l) := by
  let hm := measurable_reflectMidpoints n
  unfold orderedMidpointLaw
  rw [← independentMidpointLaw_map_reflect]
  ext s hs
  rw [Measure.map_apply hm hs, cond_apply' (hm hs), cond_apply' hs,
    Measure.map_apply hm (measurableSet_orderedMidpointRegion _ _),
    Measure.map_apply hm ((measurableSet_orderedMidpointRegion _ _).inter hs),
    preimage_inter, preimage_reflectMidpoints_orderedMidpointRegion]

/-- Reflection interchanges the wall clearances and reverses the gap
indices. -/
theorem midpointGapOrder_reflect {n : ℕ} {l u l' u' : ℝ} {x y : Fin (n+1) → ℝ}
    (hxy : MidpointGapOrder l u l' u' x y) :
    MidpointGapOrder (-u) (-l) (-u') (-l') (reflectMidpoints x) (reflectMidpoints y) := by
  obtain ⟨hLow, hUp, hGap⟩ := hxy
  refine ⟨?_, ?_, ?_⟩
  · simp only [reflectMidpoints, Fin.rev_last]
    linarith only [hUp]
  · simp only [reflectMidpoints, Fin.rev_zero]
    linarith only [hLow]
  · intro j
    simp only [endpointGap, reflectMidpoints, Fin.rev_castSucc, Fin.rev_succ]
    unfold endpointGap at hGap
    linarith only [hGap j.rev]

theorem exists_midpointUpperWallCoupling {n : ℕ} (means : Fin (n+1) → ℝ)
    (hMeans : StrictAnti means) {variance : NNReal} (hv : variance ≠ 0)
    {l u u' : ℝ} (hOrder : u ≤ u') (hWalls : l < u) :
    ∃ ξ : Measure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      ξ.fst = orderedMidpointLaw means variance l u ∧
      ξ.snd = orderedMidpointLaw means variance l u' ∧
      ∀ᵐ p ∂ξ, MidpointGapOrder l u l u' p.1 p.2 := by
  obtain ⟨η, hL, hR, hGap⟩ := exists_midpointLowerWallCoupling
    (reflectMidpoints means) (strictAnti_reflectMidpoints hMeans) hv
    (neg_le_neg hOrder) (neg_lt_neg hWalls)
  let g := reflectMidpoints (n := n+1)
  have hg : Measurable g := measurable_reflectMidpoints _
  have hMap : Measurable (Prod.map g g) := hg.prodMap hg
  refine ⟨η.map (Prod.map g g), ?_, ?_, ?_⟩
  · change (η.map (Prod.map g g)).map Prod.fst = _
    rw [Measure.map_map measurable_fst hMap]
    change η.map (g ∘ Prod.fst) = _
    rw [← Measure.map_map hg measurable_fst]
    change η.fst.map reflectMidpoints = _
    rw [hL, orderedMidpointLaw_map_reflect, reflectMidpoints_reflectMidpoints, neg_neg, neg_neg]
  · change (η.map (Prod.map g g)).map Prod.snd = _
    rw [Measure.map_map measurable_snd hMap]
    change η.map (g ∘ Prod.snd) = _
    rw [← Measure.map_map hg measurable_snd]
    change η.snd.map reflectMidpoints = _
    rw [hR, orderedMidpointLaw_map_reflect, reflectMidpoints_reflectMidpoints, neg_neg, neg_neg]
  · apply (ae_map_iff hMap.aemeasurable (measurableSet_midpointGapOrder l u l u')).mpr
    filter_upwards [hGap] with p hp
    simpa only [g, Prod.map_fst, Prod.map_snd, neg_neg] using! midpointGapOrder_reflect hp

/-- Proposition 5.11 for two finite walls. Widening either wall widens
every adjacent gap and both wall clearances in the coupling. -/
theorem exists_midpointTwoWallCoupling {n : ℕ} (means : Fin (n+1) → ℝ)
    (hMeans : StrictAnti means) {variance : NNReal} (hv : variance ≠ 0)
    {l u l' u' : ℝ} (hl : l' ≤ l) (hu : u ≤ u') (hWalls : l < u) :
    ∃ ξ : Measure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      ξ.fst = orderedMidpointLaw means variance l u ∧
      ξ.snd = orderedMidpointLaw means variance l' u' ∧
      ∀ᵐ p ∂ξ, MidpointGapOrder l u l' u' p.1 p.2 := by
  obtain ⟨η, hηL, hηR, hη⟩ := exists_midpointLowerWallCoupling means hMeans hv hl hWalls
  obtain ⟨ζ, hζL, hζR, hζ⟩ :=
    exists_midpointUpperWallCoupling means hMeans hv hu (hl.trans_lt hWalls)
  letI := orderedMidpointLaw_isProbability means hv hWalls
  letI := orderedMidpointLaw_isProbability means hv (hl.trans_lt hWalls)
  letI : IsFiniteMeasure η := by
    constructor
    have hFst : η.fst univ = η univ := by rw [Measure.fst_apply MeasurableSet.univ, preimage_univ]
    rw [← hFst, hηL]
    exact measure_lt_top _ _
  letI : IsFiniteMeasure ζ := by
    constructor
    have hFst : ζ.fst univ = ζ univ := by rw [Measure.fst_apply MeasurableSet.univ, preimage_univ]
    rw [← hFst, hζL]
    exact measure_lt_top _ _
  obtain ⟨ξ, hL, hR, hGap⟩ := exists_composed_coupling (hηR.trans hζL.symm) hη hζ
    (measurableSet_midpointGapOrder l u l' u') (fun _ _ _ hx hy =>
      ⟨hx.1.trans hy.1, hx.2.1.trans hy.2.1, fun j => (hx.2.2 j).trans (hy.2.2 j)⟩)
  exact ⟨ξ, hL.trans hηL, hR.trans hζR, hGap⟩

end

end AggarwalHuang
