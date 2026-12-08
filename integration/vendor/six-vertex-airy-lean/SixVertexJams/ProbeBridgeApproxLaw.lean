import SixVertexJams.ProbeBridgeCut

/-!
# Weak limits of completed prefix laws
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology ENNReal

noncomputable section

def pointLaw {X : Type*} [MeasurableSpace X] (x : X) : ProbabilityMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

theorem continuous_pointLaw {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] : Continuous (pointLaw : X → ProbabilityMeasure X) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  have hf (y : X) : (∫⁻ z, (f z : ℝ≥0∞) ∂(pointLaw y).toMeasure) = (f y : ℝ≥0∞) := by
    change (∫⁻ z, (f z : ℝ≥0∞) ∂Measure.dirac y) = _
    exact lintegral_dirac' y (ENNReal.continuous_coe.comp f.continuous).measurable
  simp only [hf]
  exact (ENNReal.continuous_coe.comp f.continuous).continuousAt

private def completionMap (z : (Ioo (0 : ℝ) 1 × ℝ) × UnitPath) : UnitPath :=
  completePrefix z.1.1 z.1.2 (Real.sqrt z.1.1 • z.2)

private theorem continuous_completionMap : Continuous completionMap := by
  have ha : Continuous (fun z : (Ioo (0 : ℝ) 1 × ℝ) × UnitPath => z.1.1) :=
    continuous_fst.comp continuous_fst
  have hb : Continuous (fun z : (Ioo (0 : ℝ) 1 × ℝ) × UnitPath => z.1.2) :=
    continuous_snd.comp continuous_fst
  let X := (Ioo (0 : ℝ) 1 × ℝ) × UnitPath
  let k (z : X) := (z.1.1, z.1.2, Real.sqrt z.1.1 • z.2)
  have harg : Continuous (fun z : X => Real.sqrt (z.1.1 : ℝ)) :=
    Real.continuous_sqrt.comp (continuous_subtype_val.comp ha)
  have hk : Continuous k := ha.prodMk (hb.prodMk (harg.smul continuous_snd))
  change Continuous ((fun x : Ioo (0 : ℝ) 1 × ℝ × UnitPath => completePrefix x.1 x.2.1 x.2.2) ∘ k)
  exact continuous_completePrefix.comp hk

private theorem completedProb_toMeasure (μ : ProbabilityMeasure UnitPath) (a : Ioo (0 : ℝ) 1) (b : ℝ) :
    (((pointLaw (a, b)).prod μ).map completionMap).toMeasure =
      μ.toMeasure.map (fun p : UnitPath => completePrefix a b (Real.sqrt a • p)) := by
  change ((Measure.dirac (a, b)).prod μ.toMeasure).map completionMap = _
  rw [Measure.dirac_prod, Measure.map_map continuous_completionMap.measurable measurable_prodMk_left]
  rfl

private theorem continuous_completePrefix_const (a : Ioo (0 : ℝ) 1) (b : ℝ) :
    Continuous (completePrefix a b) := by
  let k (p : UnitPath) := (a, b, p)
  have hk : Continuous k := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  change Continuous ((fun x : Ioo (0 : ℝ) 1 × ℝ × UnitPath => completePrefix x.1 x.2.1 x.2.2) ∘ k)
  exact continuous_completePrefix.comp hk

/-- The centered Brownian bridge from zero to (b) as a probability measure. -/
def brownianBridgeLaw (b : ℝ) : ProbabilityMeasure UnitPath :=
  ⟨brownianUnitBridgeFromTo 0 b, inferInstance⟩

/-- The Brownian bridge prefix followed by a straight line to its endpoint. -/
def completedBrownianBridgeLaw (a : Ioo (0 : ℝ) 1) (b : ℝ) : ProbabilityMeasure UnitPath :=
  (brownianBridgeLaw b).map
    (completePrefix a b ∘ brownianPrefixPath a a.property.1.le a.property.2.le)

/-- Replace the discarded suffix of the bridge by a straight segment to the endpoint. -/
def completedProbeBridgeLaw (W : Weights) {lam : ℝ} (hlam : 0 < lam) {l m : ℕ}
    (hn : 0 < l + m) (d : ℕ) (ha : (l : ℝ) / ((l + m : ℕ) : ℝ) ∈ Ioo 0 1) :
    ProbabilityMeasure UnitPath :=
  (scaledScalarBridgeLaw W hlam hn d).map
    (completePrefix ((l : ℝ) / ((l + m : ℕ) : ℝ)) (standardizedEndpoint W lam (l + m) d) ∘
      brownianPrefixPath _ ha.1.le ha.2.le)

theorem completedProbeBridgeLaw_toMeasure (W : Weights) {lam : ℝ} (hlam : 0 < lam) {l m : ℕ}
    (hn : 0 < l + m) (d : ℕ) (ha : (l : ℝ) / ((l + m : ℕ) : ℝ) ∈ Ioo 0 1) :
    (completedProbeBridgeLaw W hlam hn d ha).toMeasure =
      (scalarBridgeMeasure W hlam (l + m) d).map
        (fun x => completePrefix ((l : ℝ) / ((l + m : ℕ) : ℝ)) (standardizedEndpoint W lam (l + m) d)
          (brownianPrefixPath _ ha.1.le ha.2.le (scaledProbePath W lam x))) := by
  let a : Ioo (0 : ℝ) 1 := ⟨_, ha⟩
  let b := standardizedEndpoint W lam (l + m) d
  have hc := (continuous_completePrefix_const a b).comp
    (continuous_brownianPrefixPath _ ha.1.le ha.2.le)
  change ((scalarBridgeMeasure W hlam (l + m) d).map (scaledProbePath W lam)).map
    (completePrefix a b ∘ brownianPrefixPath a ha.1.le ha.2.le) = _
  exact Measure.map_map hc.measurable (measurable_scaledProbePath _ _ _)

set_option maxHeartbeats 800000 in
theorem tendsto_completedProbeBridgeLaw (W : Weights) {K : Set ℝ} (hK : IsCompact K)
    (hPos : K ⊆ Ioi 0) (lam : ℕ → ℝ) (l m d : ℕ → ℕ) (hlam : ∀ j, 0 < lam j)
    (hn : ∀ j, 0 < l j + m j) (hl : ∀ j, 0 < l j)
    (hFrac : ∀ j, (l j : ℝ) / ((l j + m j : ℕ) : ℝ) ∈ Ioo 0 1)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hL : Tendsto l atTop atTop) (hM : Tendsto m atTop atTop)
    {b : ℝ} (a : Ioo (0 : ℝ) 1)
    (hA : Tendsto (fun j => (l j : ℝ) / ((l j + m j : ℕ) : ℝ)) atTop (𝓝 (a : ℝ)))
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (l j + m j) (d j)) atTop (𝓝 b)) :
    Tendsto (fun j => completedProbeBridgeLaw W (hlam j) (hn j) (d j) (hFrac j))
      atTop (𝓝 (completedBrownianBridgeLaw a b)) := by
  let a' (j : ℕ) : Ioo (0 : ℝ) 1 := ⟨_, hFrac j⟩
  let b' (j : ℕ) := standardizedEndpoint W (lam j) (l j + m j) (d j)
  have hA' : Tendsto a' atTop (𝓝 a) := tendsto_subtype_rng.mpr hA
  have hr : 1 - (a : ℝ) ∈ Ioo 0 1 := ⟨sub_pos.mpr a.property.2, by linarith only [a.property.1]⟩
  have hR : Tendsto (fun j => (m j : ℝ) / ((l j + m j : ℕ) : ℝ)) atTop (𝓝 (1 - (a : ℝ))) := by
    refine (hA.const_sub 1).congr fun j => ?_
    have hN : ((l j + m j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hn j).ne'
    field_simp [hN]
    push_cast
    ring
  let μ (j : ℕ) := scaledScalarBridgePrefixLaw W (hlam j) (hn j) (d j)
  let ν := brownianStandardPrefixLaw b hr
  have hν : Tendsto μ atTop (𝓝 ν) :=
    tendsto_scaledScalarBridgePrefixLaw W hK hPos lam l m d hlam hn hLam hL hM hr hR hB
  have hD := continuous_pointLaw.continuousAt.tendsto.comp (hA'.prodMk_nhds hB)
  have hP := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hD.prodMk_nhds hν)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_completionMap
  have hF (j : ℕ) :
      (((pointLaw (a' j, b' j)).prod (μ j)).map completionMap) =
      completedProbeBridgeLaw W (hlam j) (hn j) (d j) (hFrac j) := by
    apply Subtype.ext
    change (((pointLaw (a' j, b' j)).prod (μ j)).map completionMap).toMeasure =
      (completedProbeBridgeLaw W (hlam j) (hn j) (d j) (hFrac j)).toMeasure
    rw [completedProb_toMeasure (μ j) (a' j) (b' j), completedProbeBridgeLaw_toMeasure]
    let p (x : Fin (l j + m j) → ℕ) := scaledProbePath W (lam j)
      (fun i : Fin (l j) => x (Fin.castAdd (m j) i))
    have hM₁ : Measurable (fun p : UnitPath => completePrefix (a' j) (b' j) (Real.sqrt (a' j) • p)) :=
      ((continuous_completePrefix_const (a' j) (b' j)).comp
        (continuous_id.const_smul (Real.sqrt (a' j : ℝ)))).measurable
    change ((scalarBridgeMeasure W (hlam j) (l j + m j) (d j)).map p).map _ = _
    rw [Measure.map_map hM₁ (measurable_of_countable p)]
    congr 1
    funext x
    rw [Function.comp_apply, ← scaledProbePath_prefix W (hlam j) (hl j) x]
  have hF₀ :
      (((pointLaw (a, b)).prod ν).map completionMap) =
      completedBrownianBridgeLaw a b := by
    apply Subtype.ext
    change (((pointLaw (a, b)).prod ν).map completionMap).toMeasure =
      (completedBrownianBridgeLaw a b).toMeasure
    rw [completedProb_toMeasure ν a b]
    have hT : 1 - (1 - (a : ℝ)) = (a : ℝ) := by ring
    have hMap := brownianWeightedPrefix_map_scale b hr.1
    rw [hT] at hMap
    have hc := continuous_completePrefix_const a b
    have hp := continuous_brownianPrefixPath a a.property.1.le a.property.2.le
    have hs : Continuous (fun p : UnitPath => Real.sqrt a • p) := continuous_id.const_smul (Real.sqrt (a : ℝ))
    change (brownianWeightedPrefix b (1 - (a : ℝ))).map (completePrefix a b ∘ (fun p : UnitPath => Real.sqrt a • p)) =
      (brownianUnitBridgeFromTo 0 b).map (completePrefix a b ∘ brownianPrefixPath a a.property.1.le a.property.2.le)
    rw [← Measure.map_map hc.measurable hs.measurable, ← Measure.map_map hc.measurable hp.measurable,
      hMap, brownianUnitBridgeFromTo_prefix_law a.property.1.le a.property.2]
  rw [← hF₀]
  exact h.congr hF

private theorem tendsto_completePrefix_brownianPrefixPath {a : ℕ → Ioo (0 : ℝ) 1}
    (hA : Tendsto (fun j => (a j : ℝ)) atTop (𝓝 1)) {p : UnitPath} {b : ℝ}
    (hb : p unitTimeOne = b) :
    Tendsto (fun j => completePrefix (a j) b
      (brownianPrefixPath (a j) (a j).property.1.le (a j).property.2.le p)) atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hE : 0 < ε / 3 := by positivity
  have hP : ContinuousAt p unitTimeOne := p.continuous.continuousAt
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp hP (ε / 3) hE
  have hNear : ∀ᶠ j in atTop, 1 - δ < (a j : ℝ) :=
    hA (Ioi_mem_nhds (sub_lt_self 1 hδ))
  filter_upwards [hNear] with j hj
  rw [dist_comm]
  apply (dist_completePrefix_prefixPath_le (a j).property p hE.le ?_).trans_lt
  · linarith only [hε]
  intro s hs
  have hD : dist s unitTimeOne < δ := by
    change dist (s : ℝ) 1 < δ
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr s.property.2)]
    linarith only [hs, hj]
  have h := hClose hD
  rw [Real.dist_eq, hb] at h
  exact h.le

theorem tendsto_completedBrownianBridgeLaw {a : ℕ → Ioo (0 : ℝ) 1}
    (hA : Tendsto (fun j => (a j : ℝ)) atTop (𝓝 1)) (b : ℝ) :
    Tendsto (fun j => completedBrownianBridgeLaw (a j) b) atTop (𝓝 (brownianBridgeLaw b)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let μ := brownianUnitBridgeFromTo 0 b
  let F (j : ℕ) := completePrefix (a j) b ∘
    brownianPrefixPath (a j) (a j).property.1.le (a j).property.2.le
  have hC (j : ℕ) : Continuous (F j) := (continuous_completePrefix_const (a j) b).comp
    (continuous_brownianPrefixPath _ _ _)
  have he (j : ℕ) : (∫ p, f p ∂(completedBrownianBridgeLaw (a j) b).toMeasure) =
      ∫ p, f (F j p) ∂μ := by
    change (∫ p, f p ∂μ.map (F j)) = _
    rw [integral_map (hC j).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  simp only [he]
  change Tendsto (fun j => ∫ p, f (F j p) ∂μ) atTop (𝓝 (∫ p, f p ∂μ))
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun j => (f.continuous.measurable.comp (hC j).measurable).aestronglyMeasurable
  · exact ⟨‖f‖, Eventually.of_forall fun j => ae_of_all _ fun p => f.norm_coe_le_norm (F j p)⟩
  · filter_upwards [brownianUnitBridgeFromTo_endpoints_ae 0 b] with p hp
    exact f.continuous.continuousAt.tendsto.comp (tendsto_completePrefix_brownianPrefixPath hA hp.2)

end

end SixVertexJams.Probe
