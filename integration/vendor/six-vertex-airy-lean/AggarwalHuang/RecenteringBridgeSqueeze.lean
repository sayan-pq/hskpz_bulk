import AggarwalHuang.RecenteringBridgeLimit
import AggarwalHuang.TimeScaleGibbs
import AggarwalHuang.BridgeAssociation
import SixVertexJams.AiryPointCounts
import SixVertexJams.OrthantTightness

/-!
# The finite-dimensional squeeze in Section 20.3

The bridge law between the two moved Airy boundary profiles converges
weakly on finite evaluations. It suffices to compare expectations of
bounded increasing continuous cylinders, with a vanishing exceptional
probability.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Airy SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology BigOperators

noncomputable section

/-- The one-point correlation density rules out atoms at every line
index. -/
theorem measure_Airy_height_eq_zero {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (i : ℕ) (t x : ℝ) : μ {L | L i t = x} = 0 := by
  let T : Finset ℝ := {t}
  let t₀ : T := ⟨t, Finset.mem_singleton_self _⟩
  let V : Set (T × ℝ) := Set.univ ×ˢ {x}
  have hV : MeasurableSet V := MeasurableSet.univ.prod (measurableSet_singleton _)
  have hVol : finiteTimeIntensity T V = 0 := by
    simp [finiteTimeIntensity, V, Measure.prod_prod]
  letI : SigmaFinite (finiteTimeIntensity T) := by unfold finiteTimeIntensity; infer_instance
  let ν := Measure.pi (fun _ : Fin 1 => finiteTimeIntensity T)
  let A : Set (Fin 1 → T × ℝ) := Set.univ.pi (fun _ => V)
  have hZero : ν A = 0 := by
    change Measure.pi _ (Set.univ.pi _) = _
    rw [Measure.pi_pi]
    simp [hVol]
  have hI : (∫⁻ L, regionCount T V L ∂μ) = 0 := by
    simp_rw [← sumDistinctPoints_region_one T V]
    rw [(hμ.2.2 T 1).2 _ (measurable_regionTupleTest T V hV 1)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZero] with z hz
    change A.indicator (fun _ => 1) z * ENNReal.ofReal (correlationDensity T 1 z) = 0
    rw [Set.indicator_of_notMem hz, zero_mul]
  let E : Set Ensemble := {L | L i t = x}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_eval i t) measurable_const
  have hLe (L : Ensemble) : E.indicator (fun _ => (1 : ℝ≥0∞)) L ≤ regionCount T V L := by
    by_cases hL : L ∈ E
    · rw [Set.indicator_of_mem hL]
      have hm : ({(t₀, i)} : Set (T × ℕ)) ⊆ regionLabels T V L := by
        rintro _ rp
        rcases mem_singleton_iff.mp rp with rfl
        exact ⟨mem_univ _, hL⟩
      exact (Measure.count_singleton _).ge.trans (measure_mono hm)
    · rw [Set.indicator_of_notMem hL]
      exact zero_le
  have he := lintegral_mono (μ := μ) hLe
  rw [lintegral_indicator hE, setLIntegral_one, hI] at he
  exact le_antisymm he bot_le

theorem measure_scaledParabolicAiry_height_eq_zero {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (i : ℕ) (t x : ℝ) :
    (μ.map scaledParabolicAiry) {L | L i t = x} = 0 := by
  rw [Measure.map_apply measurable_scaledParabolicAiry
    (measurableSet_eq_fun (measurable_eval i t) measurable_const)]
  have h : scaledParabolicAiry ⁻¹' {L : Ensemble | L i t = x} =
      {L : Ensemble | L i t = Real.sqrt 2 * x + t ^ 2} := by
    ext L
    simp only [mem_preimage, mem_setOf_eq, scaledParabolicAiry, affineParabolicAiry,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, ContinuousMap.id_apply, smul_eq_mul, parabola,
      ContinuousMap.coe_mk, zero_mul, add_zero]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    constructor
    · intro hx
      field_simp at hx
      linarith
    · intro hx
      rw [hx, add_sub_cancel_right, inv_mul_cancel_left₀ hs]
  rw [h]
  exact measure_Airy_height_eq_zero hμ i t _

private theorem lowerOrthant_null_boundary {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (r : Fin k → ℝ) (h : ∀ i, μ {x | x i = r i} = 0) :
    μ (frontier (Iic r)) = 0 := by
  apply measure_mono_null _ (measure_iUnion_null h)
  intro x hx
  rw [frontier, isClosed_Iic.closure_eq] at hx
  by_contra hx'
  have hOpen : IsOpen (⋂ i : Fin k, {y : Fin k → ℝ | y i < r i}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  apply hx.2
  refine mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hOpen.mem_nhds ?_) ?_)
  · refine mem_iInter.mpr fun i => lt_of_le_of_ne (hx.1 i) ?_
    exact fun hEq => hx' (mem_iUnion.mpr ⟨i, hEq⟩)
  · exact fun y hy i => ((mem_iInter.mp hy) i).le

def perturbedEvaluation {k : ℕ} (sites : Fin k → ℕ × ℝ) (q c : ℝ) (L : Ensemble) :
    Fin k → ℝ :=
  finiteEval sites (affineShift 0 c (parabolicRescale q L))

theorem measurable_perturbedEvaluation {k : ℕ} (sites : Fin k → ℕ × ℝ) (q c : ℝ) :
    Measurable (perturbedEvaluation sites q c) :=
  (measurable_finiteEval sites).comp ((measurable_affineShift 0 c).comp (measurable_parabolicRescale q))

theorem tendsto_perturbedEvaluationLaw {k : ℕ} (sites : Fin k → ℕ × ℝ)
    (S : ProbabilityMeasure Ensemble) {q c : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => S.map (perturbedEvaluation sites (q n) (c n)))
      atTop (𝓝 (S.map (finiteEval sites))) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  change Tendsto (fun n => ∫ z, f z ∂((S : Measure Ensemble).map
    (perturbedEvaluation sites (q n) (c n)))) atTop
    (𝓝 (∫ z, f z ∂((S : Measure Ensemble).map (finiteEval sites))))
  simp only [integral_map (measurable_perturbedEvaluation sites _ _).aemeasurable
    f.continuous.measurable.aestronglyMeasurable,
    integral_map (measurable_finiteEval sites).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp
      (measurable_perturbedEvaluation sites (q n) (c n))).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun L => f.norm_coe_le_norm _) ?_
  apply ae_of_all
  intro L
  apply f.continuous.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  have ht : Tendsto (fun n => (q n)^2 * (sites i).2) atTop (𝓝 ((sites i).2)) := by
    simpa using (hq.pow 2).mul_const (sites i).2
  have hv := (L (sites i).1).continuous.continuousAt.tendsto.comp ht
  simpa only [perturbedEvaluation, finiteEval, affineShift_apply, parabolicRescale_apply,
    Function.comp_def, inv_one, one_mul, zero_mul, zero_add, add_zero] using
    ((hq.inv₀ one_ne_zero).mul hv).add hc

private def lowerOrthantRamp {k : ℕ} (r : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) : ℝ :=
  1 - ∏ i, closedRamp j (r i - z i)

private theorem continuous_lowerOrthantRamp {k : ℕ} (r : Fin k → ℝ) (j : ℕ) :
    Continuous (lowerOrthantRamp r j) := by
  unfold lowerOrthantRamp
  apply continuous_const.sub
  change Continuous (fun z : Fin k → ℝ => ∏ i, closedRamp j (r i - z i))
  refine continuous_finsetProd Finset.univ fun i _ => ?_
  unfold closedRamp clipUnit
  fun_prop

private theorem monotone_lowerOrthantRamp {k : ℕ} (r : Fin k → ℝ) (j : ℕ) :
    Monotone (lowerOrthantRamp r j) := by
  intro z w h
  apply sub_le_sub_left
  apply Finset.prod_le_prod₀ (fun _ _ => clipUnit_nonneg _)
  intro i _
  exact clipUnit_mono (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (h i) _) (Nat.cast_nonneg j)) _)

private theorem lowerOrthantRamp_mem_Icc {k : ℕ} (r : Fin k → ℝ) (j : ℕ) (z : Fin k → ℝ) :
    lowerOrthantRamp r j z ∈ Icc 0 1 := by
  constructor
  · apply sub_nonneg.mpr
    exact Finset.prod_le_one₀ (fun _ _ => clipUnit_nonneg _) (fun _ _ => clipUnit_le_one _)
  · exact sub_le_self _ (Finset.prod_nonneg fun _ _ => clipUnit_nonneg _)

private theorem tendsto_lowerOrthantRamp_integral {k : ℕ} (μ : ProbabilityMeasure (Fin k → ℝ))
    (r : Fin k → ℝ) :
    Tendsto (fun j => ∫ z, lowerOrthantRamp r j z ∂(μ : Measure (Fin k → ℝ))) atTop
      (𝓝 (1 - (μ : Measure (Fin k → ℝ)).real (Iic r))) := by
  let ν : Measure (Fin k → ℝ) := μ
  have hI : Integrable ((Iic r).indicator (fun _ => (1 : ℝ))) ν :=
    (integrable_const _).indicator measurableSet_Iic
  have hEval : (∫ z, 1 - (Iic r).indicator (fun _ => (1 : ℝ)) z ∂ν) = 1 - ν.real (Iic r) := by
    rw [integral_sub (integrable_const _) hI]
    change (∫ z, (1 : ℝ) ∂ν) - (∫ z, (Iic r).indicator (1 : (Fin k → ℝ) → ℝ) z ∂ν) = _
    rw [integral_indicator_one measurableSet_Iic]
    simp [ν]
  rw [← hEval]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun j => (continuous_lowerOrthantRamp r j).measurable.aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun z => ?_) ?_
  · have hz := lowerOrthantRamp_mem_Icc r j z
    simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2
  · apply ae_of_all
    intro z
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_finsetProd Finset.univ fun i _ => tendsto_closedRamp (r i - z i))
    have he : (∏ i, if 0 ≤ r i - z i then (1 : ℝ) else 0) =
        (Iic r).indicator (fun _ => (1 : ℝ)) z := by
      by_cases hz : z ∈ Iic r
      · rw [indicator_of_mem hz]
        exact Finset.prod_eq_one fun i _ => if_pos (sub_nonneg.mpr (hz i))
      · rw [indicator_of_notMem hz]
        obtain ⟨i, hi⟩ : ∃ i, ¬ z i ≤ r i := not_forall.mp hz
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (mt sub_nonneg.mp hi))
    rwa [he] at h

/-- Convergence of increasing tests under a bounded-error comparison, with both
comparison laws weakly converging to the same coordinate-atomless law. -/
theorem tendsto_probabilityMeasure_of_cylinder_sandwich
    {k : ℕ} {P L U : ℕ → ProbabilityMeasure (Fin k → ℝ)}
    {μ : ProbabilityMeasure (Fin k → ℝ)} {eL eU : ℕ → ℝ}
    (hL : Tendsto L atTop (𝓝 μ)) (hU : Tendsto U atTop (𝓝 μ))
    (heL : Tendsto eL atTop (𝓝 0)) (heU : Tendsto eU atTop (𝓝 0))
    (hμ : ∀ i x, (μ : Measure (Fin k → ℝ)) {z | z i = x} = 0)
    (hOrder : ∀ᶠ n in atTop, ∀ F : (Fin k → ℝ) → ℝ, Continuous F → Monotone F →
      (∀ z, F z ∈ Icc 0 1) →
      (∫ z, F z ∂(L n : Measure (Fin k → ℝ))) ≤
        (∫ z, F z ∂(P n : Measure (Fin k → ℝ))) + eL n ∧
      (∫ z, F z ∂(P n : Measure (Fin k → ℝ))) ≤
        (∫ z, F z ∂(U n : Measure (Fin k → ℝ))) + eU n) :
    Tendsto P atTop (𝓝 μ) := by
  apply tendsto_probabilityMeasure_of_jointCDF
  intro r
  have hNull := lowerOrthant_null_boundary r (fun i => hμ i (r i))
  have hLl := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hL hNull
  have hUl := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hU hNull
  have hCont := (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure (Fin k → ℝ)) (Iic r))).tendsto
  have hLower := (hCont.comp hUl).sub heU
  have hUpper := (hCont.comp hLl).add heL
  simp only [Function.comp_def, sub_zero, add_zero] at hLower hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper ?_ ?_
  · filter_upwards [hOrder] with n hn
    have h := le_of_tendsto_of_tendsto (tendsto_lowerOrthantRamp_integral (P n) r)
      ((tendsto_lowerOrthantRamp_integral (U n) r).add tendsto_const_nhds)
      (Eventually.of_forall fun j => (hn _ (continuous_lowerOrthantRamp r j)
        (monotone_lowerOrthantRamp r j) (lowerOrthantRamp_mem_Icc r j)).2)
    change (U n : Measure (Fin k → ℝ)).real (Iic r) - eU n ≤ _
    simp only [measureReal_def] at h ⊢
    linarith only [h]
  · filter_upwards [hOrder] with n hn
    have h := le_of_tendsto_of_tendsto (tendsto_lowerOrthantRamp_integral (L n) r)
      ((tendsto_lowerOrthantRamp_integral (P n) r).add tendsto_const_nhds)
      (Eventually.of_forall fun j => (hn _ (continuous_lowerOrthantRamp r j)
        (monotone_lowerOrthantRamp r j) (lowerOrthantRamp_mem_Icc r j)).1)
    change _ ≤ (L n : Measure (Fin k → ℝ)).real (Iic r) + eL n
    simp only [measureReal_def] at h ⊢
    linarith only [h]


/-- The finite-dimensional consequences of the two good-boundary comparisons
in §20.3. Errors bound the discarded Airy and bridge boundary events. -/
def HasProp20CylinderSandwich (S : Measure Ensemble)
    (qL qU cL cU eL eU : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (sites : Fin k → ℕ × ℝ), ∀ᶠ n in atTop,
    ∀ (hW : SitesInBlock (prop20Bottom n) (prop20Radius n) sites) (L : Ensemble),
      FitsProp20Boundary n L →
      0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L
        {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L Z} →
      ∀ F : (Fin k → ℝ) → ℝ, Continuous F → Monotone F → (∀ z, F z ∈ Icc 0 1) →
        let J := ∫ Z, F (evalTopBlock (pos_prop20Radius n) sites hW Z)
          ∂(avoidanceBlockMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L)
        (∫ L', F (perturbedEvaluation sites (qL n) (cL n) L') ∂S) ≤ J + eL n ∧
          J ≤ (∫ L', F (perturbedEvaluation sites (qU n) (cU n) L') ∂S) + eU n

set_option maxHeartbeats 700000 in
/-- The two ordered Airy comparisons imply the uniform deterministic
bounded-continuous test limit of Proposition 20.1. -/
theorem hasProp20BridgeLimit_of_cylinderSandwich
    {A : ProbabilityMeasure Ensemble} (hA : IsStationaryAiryLaw (A : Measure Ensemble))
    {qL qU cL cU eL eU : ℕ → ℝ}
    (hqL : Tendsto qL atTop (𝓝 1)) (hqU : Tendsto qU atTop (𝓝 1))
    (hcL : Tendsto cL atTop (𝓝 0)) (hcU : Tendsto cU atTop (𝓝 0))
    (heL : Tendsto eL atTop (𝓝 0)) (heU : Tendsto eU atTop (𝓝 0))
    (hSandwich : HasProp20CylinderSandwich ((A : Measure Ensemble).map scaledParabolicAiry)
      qL qU cL cU eL eU) :
    HasProp20BridgeLimit ((A : Measure Ensemble).map scaledParabolicAiry) := by
  let S : ProbabilityMeasure Ensemble := A.map scaledParabolicAiry
  intro k sites f ε hε
  change ∀ᶠ n in atTop,
    ∀ (hW : SitesInBlock (prop20Bottom n) (prop20Radius n) sites) (L : Ensemble),
      FitsProp20Boundary n L →
      0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L
        {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L Z} →
      ‖(∫ Z, f (evalTopBlock (pos_prop20Radius n) sites hW Z)
        ∂(avoidanceBlockMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L)) -
        (∫ L', f (finiteEval sites L') ∂(S : Measure Ensemble))‖ ≤ ε
  by_contra! h
  rw [frequently_atTop] at h
  choose N hN hW L hFit hAcc hBad using h
  have hNs : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  let B (i : ℕ) : ProbabilityMeasure (Block (prop20Bottom (N i))) :=
    ⟨_, avoidanceBlockMeasure_isProbability 1 _ _ 0 _ (L i) (hAcc i)⟩
  let E (i : ℕ) := evalTopBlock (pos_prop20Radius (N i)) sites (hW i)
  let P (i : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
    (B i).map (E i)
  let μ := S.map (finiteEval sites)
  have hNull (i : Fin k) (x : ℝ) : (μ : Measure (Fin k → ℝ)) {z | z i = x} = 0 := by
    change ((S : Measure Ensemble).map (finiteEval sites)) {z | z i = x} = 0
    rw [Measure.map_apply (measurable_finiteEval sites)
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
    exact measure_scaledParabolicAiry_height_eq_zero hA (sites i).1 (sites i).2 x
  have hWeak : Tendsto P atTop (𝓝 μ) := by
    refine tendsto_probabilityMeasure_of_cylinder_sandwich
      ((tendsto_perturbedEvaluationLaw sites S hqL hcL).comp hNs)
      ((tendsto_perturbedEvaluationLaw sites S hqU hcU).comp hNs)
      (heL.comp hNs) (heU.comp hNs) hNull ?_
    filter_upwards [hNs.eventually (hSandwich k sites)] with i hi F hF hFm hFI
    change ((∫ z, F z ∂((S : Measure Ensemble).map
        (perturbedEvaluation sites (qL (N i)) (cL (N i))))) ≤
      (∫ z, F z ∂((B i : Measure (Block (prop20Bottom (N i)))).map (E i))) + eL (N i)) ∧
      (∫ z, F z ∂((B i : Measure (Block (prop20Bottom (N i)))).map (E i))) ≤
      (∫ z, F z ∂((S : Measure Ensemble).map
        (perturbedEvaluation sites (qU (N i)) (cU (N i))))) + eU (N i)
    simp only [integral_map (measurable_perturbedEvaluation sites _ _).aemeasurable
      hF.measurable.aestronglyMeasurable,
      integral_map (E i).continuous.measurable.aemeasurable hF.measurable.aestronglyMeasurable]
    exact hi (hW i) (L i) (hFit i) (hAcc i) F hF hFm hFI
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  change Tendsto (fun i => ∫ z, f z ∂((B i : Measure (Block (prop20Bottom (N i)))).map (E i)))
    atTop (𝓝 (∫ z, f z ∂((S : Measure Ensemble).map (finiteEval sites)))) at hT
  simp only [integral_map (E _).continuous.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable, integral_map
    (measurable_finiteEval sites).aemeasurable f.continuous.measurable.aestronglyMeasurable] at hT
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp hT ε hε).exists
  exact (not_lt_of_ge (hBad i).le) (by simpa only [dist_eq_norm] using! hi)

end

end AggarwalHuang
