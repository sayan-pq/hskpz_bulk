import SixVertexJams.ArcticFiniteBlockTests
import SixVertexJams.ArcticEdgeLimits
import SixVertexJams.WeakVaryingMaps
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Passage of the exact finite arctic Gibbs tests to a weak limit
-/

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory Spectral Probe WindowLowerTail ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

private theorem tendsto_integral_block_section {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀))
    {νs : ℕ → ProbabilityMeasure (Block m)} {ν : ProbabilityMeasure (Block m)}
    (hν : Tendsto νs atTop (𝓝 ν)) (ψ : (X × Block m) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, ψ (x n, z) ∂(νs n : Measure (Block m))) atTop
      (𝓝 (∫ z, ψ (x₀, z) ∂(ν : Measure (Block m)))) := by
  have hd := continuous_diracProba.continuousAt.tendsto.comp hx
  have hProd : Tendsto (fun n => (diracProba (x n)).prod (νs n)) atTop
      (𝓝 ((diracProba x₀).prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hd.prodMk_nhds hν)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hProd ψ
  have he (a : X) (μ : ProbabilityMeasure (Block m)) :
      (∫ z, ψ z ∂((diracProba a).prod μ : Measure (X × Block m))) =
        ∫ z, ψ (a, z) ∂(μ : Measure (Block m)) := by
    letI : IsFiniteMeasure (μ : Measure (Block m)) :=
      ⟨lt_of_eq_of_lt μ.prop.measure_univ ENNReal.one_lt_top⟩
    letI : SigmaFinite (μ : Measure (Block m)) := IsFiniteMeasure.toSigmaFinite _
    letI : SFinite (μ : Measure (Block m)) := inferInstance
    change (∫ z, ψ z ∂(Measure.dirac a).prod (μ : Measure (Block m))) = _
    rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
      ψ.continuous.measurable.aestronglyMeasurable]
  simp_rw [he] at h
  exact h

set_option maxHeartbeats 4500000 in
theorem arcticBlock_weakTestLimit (P : Parameters) {k m : ℕ}
    {N d : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) {v : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v))
    (B : ∀ n, Resampling.Block (N n + 1) m (d n))
    (hK : ∀ n, (B n).firstRank = k) (hBot : ∀ n, (B n).lowerRank < (B n).firstRow)
    (hd : ∀ n, 0 < d n) {a b : ℝ} (hab : a < b)
    (hLeft : Tendsto (fun n => arcticGridTime P (N n) (u n) (B n).firstRow) atTop (𝓝 a))
    (hRight : Tendsto (fun n => arcticGridTime P (N n) (u n) (B n).endRow) atTop (𝓝 b))
    {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun n => arcticEnsembleLaw P (N n) (u n)) atTop (𝓝 μ))
    (hOrder : ∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L)
    (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ)
    (hFinite : ∀ n,
      let E (σ : Configuration (N n + 1)) := exteriorEvaluations I (arcticEnsemble P σ (u n))
      let a' := arcticGridTime P (N n) (u n) (B n).firstRow
      let b' := arcticGridTime P (N n) (u n) (B n).endRow
      (∫ σ, ψ (E σ, extractBlock a' b' k m (arcticEnsemble P σ (u n)))
        ∂Configuration.probabilityMeasure P.weights (N n + 1)) =
      ∫ σ, (∫ z, ψ (E σ, z) ∂(arcticBlockBridgeLaw (B n) P σ (u n) : Measure (Block m)))
        ∂Configuration.probabilityMeasure P.weights (N n + 1)) :
    (∫ L, ψ (exteriorEvaluations I L, extractBlock a b k m L) ∂(μ : Measure Ensemble)) =
      ∫ L, (∫ z, ψ (exteriorEvaluations I L, z) ∂avoidanceBlockMeasure 2 a b k m L)
        ∂(μ : Measure Ensemble) := by
  classical
  letI : MetricSpace Ensemble := TopologicalSpace.metrizableSpaceMetric Ensemble
  let μs (n : ℕ) := arcticEnsembleLaw P (N n) (u n)
  let fs (n : ℕ) (σ : Configuration (N n + 1)) := arcticEnsemble P σ (u n)
  let S (n : ℕ) := range (fs n)
  let a' (n : ℕ) := arcticGridTime P (N n) (u n) (B n).firstRow
  let b' (n : ℕ) := arcticGridTime P (N n) (u n) (B n).endRow
  let E := exteriorEvaluations I
  let ℓ (n : ℕ) (L : Ensemble) := ψ (E L, extractBlock (a' n) (b' n) k m L)
  let g (n : ℕ) (L : Ensemble) := if h : L ∈ S n then
    ∫ z, ψ (E L, z) ∂(arcticBlockBridgeLaw (B n) P h.choose (u n) : Measure (Block m))
    else 0
  let limℓ (L : Ensemble) := ψ (E L, extractBlock a b k m L)
  let κ := avoidanceKernel 2 a b k m
  let limg (L : Ensemble) := ∫ z, ψ (E L, z) ∂κ L
  have hE : Continuous E := continuous_exteriorEvaluations I
  have hℓ (n : ℕ) : Measurable (ℓ n) :=
    (ψ.continuous.comp (hE.prodMk (continuous_extractBlock _ _ k m))).measurable
  have hlimℓ : Measurable limℓ :=
    (ψ.continuous.comp (hE.prodMk (continuous_extractBlock _ _ k m))).measurable
  have hg (n : ℕ) : Measurable (g n) := by
    apply (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne
    apply (finite_range (fs n)).countable.mono
    intro L h
    by_contra hL
    have hL' : L ∉ S n := hL
    have he : g n L = 0 := dif_neg hL'
    exact h he.symm
  have hLimg : Measurable limg := by
    have hf : Measurable (fun z : Ensemble × Block m => ψ (E z.1, z.2)) :=
      ψ.continuous.measurable.comp ((hE.measurable.comp measurable_fst).prodMk measurable_snd)
    exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hFs (n : ℕ) : Measurable (fs n) := measurable_of_countable _
  have hS (n : ℕ) : ∀ᵐ L ∂(μs n : Measure Ensemble), L ∈ S n := by
    change ∀ᵐ L ∂((Configuration.probabilityMeasure P.weights (N n + 1)).map (fs n)), L ∈ S n
    apply (ae_map_iff (hFs n).aemeasurable (finite_range (fs n)).measurableSet).mpr
    exact Eventually.of_forall mem_range_self
  have hG_exact (n : ℕ) (σ : Configuration (N n + 1)) :
      g n (fs n σ) = ∫ z, ψ (E (fs n σ), z) ∂(arcticBlockBridgeLaw (B n) P σ (u n) : Measure (Block m)) := by
    have h : fs n σ ∈ S n := mem_range_self σ
    have he : h.choose = σ := arcticEnsemble_injective P (N n) (hu n) h.choose_spec
    simp only [g, dif_pos h, he]
  have hBound {η : Measure (Block m)} [IsProbabilityMeasure η] (x : I → ℝ) :
      |∫ z, ψ (x, z) ∂η| ≤ ‖ψ‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := η)
      (Eventually.of_forall fun z => ψ.norm_coe_le_norm (x, z))
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] using h
  have hBg (n : ℕ) : ∀ᵐ L ∂(μs n : Measure Ensemble), |g n L| ≤ ‖ψ‖ := by
    filter_upwards [hS n] with L hL
    simp only [g, dif_pos hL]
    exact hBound (E L)
  have hBLim : ∀ᵐ L ∂(μ : Measure Ensemble), |limg L| ≤ ‖ψ‖ := by
    filter_upwards [hOrder] with L hL
    letI : IsProbabilityMeasure (κ L) := avoidanceBlockMeasure_isProbability 2 a b k m L
      (blockBridgeMeasure_acceptance_pos (by norm_num) hab k m L hL)
    exact hBound (E L)
  have hApproxLeft : ∀ᵐ L ∂(μ : Measure Ensemble), ∀ M : ℕ → ℕ, Tendsto M atTop atTop →
      ∀ z : ℕ → Ensemble, (∀ n, z n ∈ S (M n)) → Tendsto z atTop (𝓝 L) →
      Tendsto (fun n => ℓ (M n) (z n)) atTop (𝓝 (limℓ L)) := by
    refine Eventually.of_forall fun L M hM z _ hz => ?_
    have hX : Tendsto (fun n => extractBlock (a' (M n)) (b' (M n)) k m (z n)) atTop
        (𝓝 (extractBlock a b k m L)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact tendsto_rank_at_interval hz (k + i.val) (hLeft.comp hM) (hRight.comp hM)
    exact ψ.continuous.continuousAt.tendsto.comp ((hE.continuousAt.tendsto.comp hz).prodMk_nhds hX)
  have hApproxRight : ∀ᵐ L ∂(μ : Measure Ensemble), ∀ M : ℕ → ℕ, Tendsto M atTop atTop →
      ∀ z : ℕ → Ensemble, (∀ n, z n ∈ S (M n)) → Tendsto z atTop (𝓝 L) →
      Tendsto (fun n => g (M n) (z n)) atTop (𝓝 (limg L)) := by
    filter_upwards [hOrder] with L hL M hM z hz hZ
    let σ (n : ℕ) : Configuration (N (M n) + 1) := (hz n).choose
    have hσ (n : ℕ) : fs (M n) (σ n) = z n := (hz n).choose_spec
    have hσZ : Tendsto (fun n => arcticEnsemble P (σ n) (u (M n))) atTop (𝓝 L) :=
      hZ.congr fun n => (hσ n).symm
    have hW := tendsto_arcticBlockBridgeLaw P (N ∘ M) (d ∘ M) (hN.comp hM) σ
      (fun n => B (M n)) (fun n => hK (M n)) (fun n => hBot (M n)) (fun n => hd (M n))
      (u ∘ M) (fun n => hu (M n)) hv (hU.comp hM) hL hσZ hab (hLeft.comp hM) (hRight.comp hM)
    have h := tendsto_integral_block_section (hE.continuousAt.tendsto.comp hZ) hW ψ
    apply h.congr
    intro n
    simp only [g, dif_pos (hz n), σ, Function.comp_apply]
  have hℓConv := tendsto_integral_of_supported_sequences hμ hS hℓ hlimℓ hApproxLeft (norm_nonneg ψ)
    (fun _ => Eventually.of_forall fun _ => by rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm _)
    (Eventually.of_forall fun _ => by rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm _)
  have hgConv := tendsto_integral_of_supported_sequences hμ hS hg hLimg hApproxRight (norm_nonneg ψ) hBg hBLim
  have hExact (n : ℕ) : (∫ L, ℓ n L ∂(μs n : Measure Ensemble)) =
      ∫ L, g n L ∂(μs n : Measure Ensemble) := by
    change (∫ L, ℓ n L ∂(Configuration.probabilityMeasure P.weights (N n + 1)).map (fs n)) =
      ∫ L, g n L ∂(Configuration.probabilityMeasure P.weights (N n + 1)).map (fs n)
    rw [integral_map (hFs n).aemeasurable (hℓ n).aestronglyMeasurable,
      integral_map (hFs n).aemeasurable (hg n).aestronglyMeasurable]
    simp_rw [hG_exact]
    exact hFinite n
  exact tendsto_nhds_unique hℓConv (hgConv.congr fun n => (hExact n).symm)

end

end SixVertexJams.LineEnsemble
