module

public import HalfSpaceKPZ.Polymer.BrownianBridgeGridSegments
public import HalfSpaceKPZ.Polymer.BrownianKarlinMcGregor

/-! # Ordered Brownian bridge resampling on an observation grid -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {m n : ℕ}

abbrev BrownianGridPaths (n : ℕ) := Fin n → C(ℝ≥0,ℝ)
abbrev BrownianGridKnots (n m : ℕ) := Fin n → Fin (m+1) → ℝ

@[expose] def gridBridgeKnots (τ : Fin (m+1) → ℝ≥0) (T : ℝ≥0) (x y : Fin n → ℝ)
    (p : BrownianGridPaths n) : BrownianGridKnots n m := fun i j ↦ brownianBridgePath T (x i) (y i) (p i) (τ j)

theorem measurable_gridBridgeKnots (τ : Fin (m+1) → ℝ≥0) (T : ℝ≥0) (x y : Fin n → ℝ) :
    Measurable (gridBridgeKnots τ T x y) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (ContinuousMap.measurable_eval (τ j)).comp ((measurable_brownianBridgePath T (x i) (y i)).comp
        (measurable_pi_apply i))

@[expose] def gridBridgeResiduals (τ : Fin (m+1) → ℝ≥0) (p : BrownianGridPaths n) : Fin m → BrownianGridPaths n :=
  fun j i ↦ gridCenteredBrownianSegment τ j (p i)

theorem measurable_gridBridgeResiduals (τ : Fin (m+1) → ℝ≥0) :
    Measurable (gridBridgeResiduals (n := n) τ) := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      (measurable_gridCenteredBrownianSegment τ j).comp (measurable_pi_apply i)

@[expose] def segmentAtKnots (τ : Fin (m+1) → ℝ≥0) (j : Fin m) (q : BrownianGridKnots n m × BrownianGridPaths n)
    (i : Fin n) : C(ℝ≥0,ℝ) where
  toFun u := q.2 i u + q.1 i j.castSucc + (u:ℝ)/((τ j.succ-τ j.castSucc : ℝ≥0):ℝ)*
    (q.1 i j.succ-q.1 i j.castSucc)
  continuous_toFun := ((q.2 i).continuous.add continuous_const).add
    ((NNReal.continuous_coe.div_const _).mul_const _)

theorem measurable_segmentAtKnots (τ : Fin (m+1) → ℝ≥0) (j : Fin m) :
    Measurable (segmentAtKnots (n := n) τ j) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have mV (k : Fin (m+1)) : Measurable (fun q : BrownianGridKnots n m × BrownianGridPaths n ↦ q.1 i k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
  exact ((((ContinuousMap.measurable_eval u).comp ((measurable_pi_apply i).comp measurable_snd)).add
    (mV j.castSucc)).add (((mV j.succ).sub (mV j.castSucc)).const_mul _))

private def intervalSurvives (τ : Fin (m+1) → ℝ≥0) (j : Fin m) : Set (BrownianGridKnots n m × BrownianGridPaths n) :=
  segmentAtKnots τ j ⁻¹' brownianChamberSurvival 0 (τ j.succ-τ j.castSucc)

private theorem measurableSet_intervalSurvives (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) (j : Fin m) :
    MeasurableSet (intervalSurvives (n := n) τ j) :=
  (measurableSet_brownianChamberSurvival 0 (tsub_pos_of_lt (hτ Fin.castSucc_lt_succ))).preimage
    (measurable_segmentAtKnots _ _)

private theorem mem_intervalSurvives_iff (τ : Fin (m+1) → ℝ≥0) (j : Fin m) (q : BrownianGridKnots n m × BrownianGridPaths n) :
    q ∈ intervalSurvives τ j ↔ ∀ u ≤ τ j.succ-τ j.castSucc, StrictMono (fun i ↦ segmentAtKnots τ j q i u) := by
  simp only [intervalSurvives,mem_preimage,brownianChamberSurvival,mem_ofPred_eq,Pi.zero_apply,zero_add]

private theorem measure_intervalSurvives_fiber (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) (j : Fin m)
    (z : BrownianGridKnots n m) :
    (Measure.pi fun _ : Fin n ↦ brownianPathLaw.map (continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc)))
      ((Prod.mk z) ⁻¹' intervalSurvives τ j) =
      ENNReal.ofReal (brownianBridgeChamberSurvivalProbability (τ j.succ-τ j.castSucc)
        (fun i ↦ z i j.castSucc) (fun i ↦ z i j.succ)) := by
  let Δ := τ j.succ-τ j.castSucc
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let F (p : BrownianGridPaths n) (i : Fin n) := continuousCenteredBrownianBridge Δ (p i)
  have mF : Measurable F := Measurable.of_eval fun i ↦
    (measurable_continuousCenteredBrownianBridge _).comp (measurable_pi_apply i)
  have hP : IsProbabilityMeasure (brownianPathLaw.map (continuousCenteredBrownianBridge Δ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_continuousCenteredBrownianBridge _).aemeasurable).2 inferInstance
  have hm : μ.map F = Measure.pi fun _ : Fin n ↦ brownianPathLaw.map (continuousCenteredBrownianBridge Δ) :=
    Measure.pi_map_pi fun _ ↦ (measurable_continuousCenteredBrownianBridge _).aemeasurable
  change _ = ENNReal.ofReal (μ.real (brownianBridgeChamberSurvival Δ _ _))
  rw [← hm,Measure.map_apply mF (measurable_prodMk_left (measurableSet_intervalSurvives τ hτ j)),ofReal_measureReal]
  congr 1
  ext p
  change (z,F p) ∈ intervalSurvives τ j ↔ _
  rw [mem_intervalSurvives_iff]
  have he (i : Fin n) (t : ℝ≥0) (ht : t ≤ Δ) : segmentAtKnots τ j (z,F p) i t =
      brownianBridgePath Δ (z i j.castSucc) (z i j.succ) (p i) t := by
    simp only [segmentAtKnots,F,continuousCenteredBrownianBridge,brownianBridgePath,ContinuousMap.coe_mk,
      bridge,centeredBridge,min_eq_left ht]
    ring
  change (∀ t ≤ Δ, StrictMono (fun i ↦ segmentAtKnots τ j (z,F p) i t)) ↔
    ∀ t ≤ Δ, StrictMono (fun i ↦ brownianBridgePath Δ (z i j.castSucc) (z i j.succ) (p i) t)
  exact forall_congr' fun t ↦ imp_congr_right fun ht ↦ by simp only [he _ _ ht]

private theorem mem_brownianBridgeChamberSurvival_iff_intervals (τ : Fin (m+1) → ℝ≥0)
    (hτ : StrictMono τ) {T : ℝ≥0} (hLast : τ (Fin.last m) = T)
    (hCover : ∀ t ≤ T, ∃ j : Fin m, τ j.castSucc ≤ t ∧ t ≤ τ j.succ)
    (x y : Fin n → ℝ) (p : BrownianGridPaths n) : p ∈ brownianBridgeChamberSurvival T x y ↔
      ∀ j : Fin m, (gridBridgeKnots τ T x y p,gridBridgeResiduals τ p j) ∈ intervalSurvives τ j := by
  have he (j : Fin m) (i : Fin n) (u : ℝ≥0) (hu : u ≤ τ j.succ-τ j.castSucc) :
      segmentAtKnots τ j (gridBridgeKnots τ T x y p,gridBridgeResiduals τ p j) i u =
      brownianBridgePath T (x i) (y i) (p i) (τ j.castSucc+u) :=
    (brownianBridgePath_eq_gridCenteredBrownianSegment_add_affine τ hτ j T _ _ _ hu).symm
  constructor
  · intro h j
    rw [mem_intervalSurvives_iff]
    intro u hu
    simp only [he _ _ _ hu]
    apply h
    calc
      τ j.castSucc+u ≤ τ j.castSucc+(τ j.succ-τ j.castSucc) := by gcongr
      _ = τ j.succ := add_tsub_cancel_of_le (hτ Fin.castSucc_lt_succ).le
      _ ≤ T := hLast ▸ hτ.monotone (Fin.le_last _)
  · intro h t ht
    obtain ⟨j,hleft,hright⟩ := hCover t ht
    have hu : t-τ j.castSucc ≤ τ j.succ-τ j.castSucc := tsub_le_tsub_right hright _
    have hp := (mem_intervalSurvives_iff τ j _).1 (h j) (t-τ j.castSucc) hu
    simpa only [he _ _ _ hu,add_tsub_cancel_of_le hleft] using hp

/-- The surviving pinned grid law equals the free grid law weighted by the
product of the surviving bridge probabilities on each adjacent interval. -/
theorem map_brownianBridgeGrid_restrict_survival_eq_weighted
    (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) {T : ℝ≥0} (hLast : τ (Fin.last m) = T)
    (hCover : ∀ t ≤ T, ∃ j : Fin m, τ j.castSucc ≤ t ∧ t ≤ τ j.succ) (x y : Fin n → ℝ) :
    ((Measure.pi fun _ : Fin n ↦ brownianPathLaw).restrict (brownianBridgeChamberSurvival T x y)).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i j ↦ brownianBridgePath T (x i) (y i) (p i) (τ j)) =
      ((Measure.pi fun _ : Fin n ↦ brownianPathLaw).map
        (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i j ↦ brownianBridgePath T (x i) (y i) (p i) (τ j))).withDensity
        (fun z ↦ ∏ j : Fin m, ENNReal.ofReal (brownianBridgeChamberSurvivalProbability (τ j.succ-τ j.castSucc)
          (fun i ↦ z i j.castSucc) (fun i ↦ z i j.succ))) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let V := gridBridgeKnots τ T x y
  let C := gridBridgeResiduals (n := n) τ
  let ν (j : Fin m) := Measure.pi fun _ : Fin n ↦ brownianPathLaw.map
    (continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc))
  let w (z : BrownianGridKnots n m) := ∏ j : Fin m, ENNReal.ofReal (brownianBridgeChamberSurvivalProbability
    (τ j.succ-τ j.castSucc) (fun i ↦ z i j.castSucc) (fun i ↦ z i j.succ))
  have mV : Measurable V := measurable_gridBridgeKnots τ T x y
  have mC : Measurable C := measurable_gridBridgeResiduals τ
  have hν (j : Fin m) : IsProbabilityMeasure (ν j) := by
    have : IsProbabilityMeasure (brownianPathLaw.map (continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_continuousCenteredBrownianBridge _).aemeasurable).2 inferInstance
    unfold ν
    infer_instance
  have hMap : μ.map (fun p ↦ (V p,C p)) = (μ.map V).prod (Measure.pi ν) :=
    map_brownianBridgeFamilyGrid_knots_and_centeredSegments τ hτ hLast x y
  change (μ.restrict _).map V = (μ.map V).withDensity w
  ext S mS
  let D : Set (BrownianGridKnots n m × (Fin m → BrownianGridPaths n)) :=
    Prod.fst ⁻¹' S ∩ ⋂ j : Fin m, (fun p ↦ (p.1,p.2 j)) ⁻¹' intervalSurvives τ j
  have mD : MeasurableSet D := (mS.preimage measurable_fst).inter (MeasurableSet.iInter fun j ↦
    (measurableSet_intervalSurvives τ hτ j).preimage (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have he : V ⁻¹' S ∩ brownianBridgeChamberSurvival T x y = (fun p ↦ (V p,C p)) ⁻¹' D := by
    ext p
    simp only [mem_inter_iff,mem_preimage,D,mem_iInter]
    exact and_congr_right fun _ ↦ mem_brownianBridgeChamberSurvival_iff_intervals τ hτ hLast hCover x y p
  rw [Measure.map_apply mV mS,Measure.restrict_apply (mS.preimage mV),he,
    ← Measure.map_apply (mV.prodMk mC) mD,hMap,Measure.prod_apply mD,withDensity_apply _ mS,
    ← lintegral_indicator mS]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    have hFiber : (Prod.mk z) ⁻¹' D = univ.pi (fun j ↦ (Prod.mk z) ⁻¹' intervalSurvives τ j) := by
      ext v
      simp [D,hz]
    rw [hFiber,Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ ↦ measure_intervalSurvives_fiber τ hτ j z
  · rw [indicator_of_notMem hz]
    have hEmpty : (Prod.mk z) ⁻¹' D = ∅ := by ext v; simp [D,hz]
    rw [hEmpty,measure_empty]

end HalfSpaceKPZ.Polymer
