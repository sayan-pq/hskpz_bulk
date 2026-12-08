import AggarwalHuang.WeakClosedCouplings
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Integrating pointwise couplings of continuous families

A closed relation lifts to the mixture of the marginals. A countable
discretization of the input permits measurable transitions before
taking a weak limit.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Metric TopologicalSpace
open scoped Topology ENNReal ProbabilityTheory

noncomputable section

private def nearDenseIndex {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (r : ℝ) (hr : 0 < r) (x : X) : ℕ :=
  Nat.find (Metric.denseRange_iff.mp hd x r hr)

private theorem nearDenseIndex_dist {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (r : ℝ) (hr : 0 < r) (x : X) :
    dist (d (nearDenseIndex hd r hr x)) x < r :=
  by unfold nearDenseIndex; simpa only [dist_comm] using Nat.find_spec (Metric.denseRange_iff.mp hd x r hr)

private theorem measurable_nearDenseIndex {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℕ → X}
    (hd : DenseRange d) (r : ℝ) (hr : 0 < r) :
    Measurable (nearDenseIndex hd r hr) := by
  apply measurable_to_countable'
  intro k
  have he : (nearDenseIndex hd r hr) ⁻¹' {k} =
      {x | dist (d k) x < r} ∩ ⋂ n < k, {x | r ≤ dist (d n) x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_iInter, nearDenseIndex, Nat.find_eq_iff, not_lt]
    exact and_congr (by rw [dist_comm]) (forall_congr' fun _ => imp_congr_right fun _ => by rw [dist_comm])
  rw [he]
  exact (measurableSet_lt (continuous_const.dist continuous_id).measurable measurable_const).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable)

private theorem tendsto_nearDense {X : Type*} [PseudoMetricSpace X] {d : ℕ → X}
    (hd : DenseRange d) (x : X) :
    Tendsto (fun j : ℕ => d (nearDenseIndex hd (1/((j : ℝ)+1)) (by positivity) x))
      atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h : Tendsto (fun j : ℕ => 1 / ((j : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h.eventually (gt_mem_nhds hε)] with j hj
  exact (nearDenseIndex_dist hd _ (by positivity) x).trans hj

def probKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : X → ProbabilityMeasure Y) (hK : Measurable fun x => (K x : Measure Y)) : Kernel X Y :=
  ⟨fun x => K x, hK⟩

instance probKernel_isMarkov {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : X → ProbabilityMeasure Y) (hK : Measurable fun x => (K x : Measure Y)) :
    IsMarkovKernel (probKernel K hK) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (K x : Measure Y))⟩

theorem continuous_probMeasurable {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [HasOuterApproxClosed Y]
    (K : X → ProbabilityMeasure Y) (hK : Continuous K) :
    Measurable (fun x => (K x : Measure Y)) :=
  Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen
    (fun s hs => by
      apply LowerSemicontinuous.measurable
      apply lowerSemicontinuous_iff_le_liminf.mpr
      intro x
      exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hK.tendsto x) hs)

def mixtureProbability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] : ProbabilityMeasure Y :=
  ⟨κ ∘ₘ (μ : Measure X), inferInstance⟩

theorem tendsto_mixtureProbability {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure X)
    (κ : ℕ → Kernel X Y) [∀ j, IsMarkovKernel (κ j)] (η : Kernel X Y) [IsMarkovKernel η]
    (h : ∀ x, Tendsto (fun j => (⟨κ j x,inferInstance⟩ : ProbabilityMeasure Y)) atTop
      (nhds (X := ProbabilityMeasure Y) ⟨η x,inferInstance⟩)) :
    Tendsto (fun j => mixtureProbability μ (κ j)) atTop (𝓝 (mixtureProbability μ η)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  have hf : Measurable (fun y => (f y : ℝ≥0∞)) := f.measurable_coe_ennreal_comp
  change Tendsto (fun j => ∫⁻ y, f y ∂(κ j ∘ₘ (μ : Measure X))) atTop
    (𝓝 (∫⁻ y, f y ∂(η ∘ₘ (μ : Measure X))))
  have hI (ξ : Kernel X Y) [IsMarkovKernel ξ] :
      ∫⁻ y, f y ∂(ξ ∘ₘ (μ : Measure X)) = ∫⁻ x, ∫⁻ y, f y ∂ξ x ∂(μ : Measure X) :=
    Measure.lintegral_bind ξ.aemeasurable hf.aemeasurable
  simp_rw [hI]
  apply MeasureTheory.tendsto_lintegral_of_dominated_convergence
    (fun _ : X => (nndist 0 f : ℝ≥0∞))
  · intro j
    exact (Measure.measurable_lintegral hf).comp (κ j).measurable
  · intro j
    apply ae_of_all
    intro x
    exact (f.lintegral_le_edist_mul ((κ j) x)).trans_eq (by
      rw [measure_univ, mul_one]
      rfl)
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.coe_ne_top
  · exact ae_of_all _ fun x => (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (h x)) f

private theorem mixture_map_marginal {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X)
    (κ : Kernel X (Y × Z)) [IsMarkovKernel κ] (η : Kernel X Y) [IsMarkovKernel η]
    (h : ∀ x, (κ x).fst = η x) :
    (mixtureProbability μ κ).toMeasure.map Prod.fst = (mixtureProbability μ η).toMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  change (κ ∘ₘ (μ : Measure X)) (Prod.fst ⁻¹' s) = (η ∘ₘ (μ : Measure X)) s
  rw [Measure.bind_apply (measurable_fst hs) κ.aemeasurable, Measure.bind_apply hs η.aemeasurable]
  apply lintegral_congr
  intro x
  rw [← h x, Measure.fst_apply hs]

private theorem mixture_map_marginal_snd {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X)
    (κ : Kernel X (Y × Z)) [IsMarkovKernel κ] (η : Kernel X Z) [IsMarkovKernel η]
    (h : ∀ x, (κ x).snd = η x) :
    (mixtureProbability μ κ).toMeasure.map Prod.snd = (mixtureProbability μ η).toMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  change (κ ∘ₘ (μ : Measure X)) (Prod.snd ⁻¹' s) = (η ∘ₘ (μ : Measure X)) s
  rw [Measure.bind_apply (measurable_snd hs) κ.aemeasurable, Measure.bind_apply hs η.aemeasurable]
  apply lintegral_congr
  intro x
  rw [← h x, Measure.snd_apply hs]

/-- Existence of pointwise couplings supported on a fixed closed set
suffices to couple the mixtures of a continuous pair of probability laws. -/
theorem exists_coupling_of_continuous_mixtures
    {X Y Z : Type*} [PseudoMetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y] [HasOuterApproxClosed Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] [HasOuterApproxClosed Z]
    (μ : ProbabilityMeasure X)
    (F : X → ProbabilityMeasure Y) (hF : Continuous F)
    (G : X → ProbabilityMeasure Z) (hG : Continuous G)
    (C : Set (Y × Z)) (hC : IsClosed C)
    (h : ∀ x, ∃ π : ProbabilityMeasure (Y × Z),
      π.toMeasure.fst = (F x).toMeasure ∧ π.toMeasure.snd = (G x).toMeasure ∧
      ∀ᵐ p ∂π.toMeasure, p ∈ C) :
    ∃ π : ProbabilityMeasure (Y × Z),
      π.toMeasure.fst = (probKernel F (continuous_probMeasurable F hF)) ∘ₘ μ.toMeasure ∧
      π.toMeasure.snd = (probKernel G (continuous_probMeasurable G hG)) ∘ₘ μ.toMeasure ∧
      ∀ᵐ p ∂π.toMeasure, p ∈ C := by
  let d := denseSeq X
  have hd : DenseRange d := denseRange_denseSeq _
  let N (j : ℕ) := nearDenseIndex hd (1/((j : ℝ)+1)) (by positivity)
  have hN (j : ℕ) : Measurable (N j) := measurable_nearDenseIndex hd _ _
  choose π hπL hπR hπC using fun k => h (d k)
  have hKMeas (j : ℕ) : Measurable (fun x : X => (π (N j x) : Measure (Y×Z))) :=
    (show Measurable (fun k : ℕ => (π k : Measure (Y×Z))) from Measurable.of_discrete).comp (hN j)
  have hLMeas (j : ℕ) : Measurable (fun x : X => (F (d (N j x)) : Measure Y)) :=
    (show Measurable (fun k : ℕ => (F (d k) : Measure Y)) from Measurable.of_discrete).comp (hN j)
  have hRMeas (j : ℕ) : Measurable (fun x : X => (G (d (N j x)) : Measure Z)) :=
    (show Measurable (fun k : ℕ => (G (d k) : Measure Z)) from Measurable.of_discrete).comp (hN j)
  let K (j : ℕ) := probKernel (fun x => π (N j x)) (hKMeas j)
  let L (j : ℕ) := probKernel (fun x => F (d (N j x))) (hLMeas j)
  let R (j : ℕ) := probKernel (fun x => G (d (N j x))) (hRMeas j)
  let FL := probKernel F (continuous_probMeasurable F hF)
  let FR := probKernel G (continuous_probMeasurable G hG)
  let Q (j : ℕ) := mixtureProbability μ (K j)
  have hL : Tendsto (fun j => mixtureProbability μ (L j)) atTop (𝓝 (mixtureProbability μ FL)) :=
    tendsto_mixtureProbability μ L FL fun x => (hF.tendsto _).comp (tendsto_nearDense hd x)
  have hR : Tendsto (fun j => mixtureProbability μ (R j)) atTop (𝓝 (mixtureProbability μ FR)) :=
    tendsto_mixtureProbability μ R FR fun x => (hG.tendsto _).comp (tendsto_nearDense hd x)
  have hLT : Tendsto (fun j => (Q j).map Prod.fst) atTop
      (𝓝 (mixtureProbability μ FL)) := by
    apply hL.congr
    intro j
    apply Subtype.ext
    exact (mixture_map_marginal μ (K j) (L j) (fun x => hπL (N j x))).symm
  have hRT : Tendsto (fun j => (Q j).map Prod.snd) atTop
      (𝓝 (mixtureProbability μ FR)) := by
    apply hR.congr
    intro j
    apply Subtype.ext
    exact (mixture_map_marginal_snd μ (K j) (R j) (fun x => hπR (N j x))).symm
  have hRel (j : ℕ) : ∀ᵐ p ∂(Q j).toMeasure, p ∈ C := by
    apply ae_iff.mpr
    change (K j ∘ₘ μ.toMeasure) Cᶜ = 0
    rw [Measure.bind_apply hC.measurableSet.compl (K j).aemeasurable, ← lintegral_zero]
    exact lintegral_congr fun x => ae_iff.mp (hπC (N j x))
  obtain ⟨ρ,hρL,hρR,hρ⟩ := exists_coupling_of_weak_marginals Q hLT hRT
    (fun _ : Unit => C) (fun _ => hC) (fun _ => Eventually.of_forall hRel)
  exact ⟨ρ,congrArg Subtype.val hρL,congrArg Subtype.val hρR,hρ ()⟩

end
end AggarwalHuang
