module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Probability limits on the directed space-time domain -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- A space-time position, with space in the first coordinate. -/
abbrev SpaceTime := ℝ × ℝ

/-- Start and end positions with strictly increasing times. -/
@[expose] def directedEndpoints : Set (SpaceTime × SpaceTime) :=
  {e | e.1.2 < e.2.2}

theorem isOpen_directedEndpoints : IsOpen directedEndpoints :=
  isOpen_lt (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)

/-- The natural domain for a continuous two-endpoint field. -/
abbrev DirectedEndpoints := ↥directedEndpoints

instance : LocallyCompactSpace DirectedEndpoints :=
  isOpen_directedEndpoints.locallyCompactSpace

/-- A countable exhaustion for testing local uniform convergence of the fields. -/
noncomputable def directedExhaustion : CompactExhaustion DirectedEndpoints :=
  CompactExhaustion.choice _

theorem exists_subset_directedExhaustion {K : Set DirectedEndpoints} (hK : IsCompact K) :
    ∃ n, K ⊆ directedExhaustion n :=
  directedExhaustion.exists_superset_of_isCompact hK

/-- Pointwise almost-sure inequalities on a countable dense set extend to a single
almost-sure inequality everywhere for continuous sample paths. -/
theorem ae_forall_le_of_dense {D Ω : Type*} [TopologicalSpace D] [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : D → Ω → ℝ} {S : Set D}
    (hc : S.Countable) (hd : Dense S)
    (hX : ∀ᵐ ω ∂μ, Continuous (fun d ↦ X d ω))
    (hY : ∀ᵐ ω ∂μ, Continuous (fun d ↦ Y d ω))
    (hle : ∀ d ∈ S, ∀ᵐ ω ∂μ, X d ω ≤ Y d ω) :
    ∀ᵐ ω ∂μ, ∀ d, X d ω ≤ Y d ω := by
  have := hc.to_subtype
  have ha : ∀ᵐ ω ∂μ, ∀ d : S, X d ω ≤ Y d ω :=
    ae_all_iff.mpr fun d ↦ hle d d.property
  filter_upwards [hX, hY, ha] with ω hcontX hcontY hgood d
  have hclosed : IsClosed {z : D | X z ω ≤ Y z ω} := isClosed_le hcontX hcontY
  have hsub : S ⊆ {z : D | X z ω ≤ Y z ω} := fun z hz ↦ hgood ⟨z, hz⟩
  exact closure_minimal hsub hclosed (hd d)

/-- A closed constraint satisfied eventually almost surely is inherited by a distributional
limit. The source probability spaces may vary with the index. -/
theorem ae_mem_closed_of_tendstoInDistribution
    {ι E Ω₀ : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    [MeasurableSpace Ω₀] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X : (i : ι) → Ω i → E} {Y : Ω₀ → E} {l : Filter ι} [l.NeBot]
    {F : Set E} (hF : IsClosed F) (h : TendstoInDistribution X l Y μ μ₀)
    (hX : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω ∈ F) :
    ∀ᵐ ω ∂μ₀, Y ω ∈ F := by
  have hmeasure : ∀ᶠ i in l, (μ i).map (X i) F = 1 := by
    filter_upwards [hX] with i hi
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hF.measurableSet]
    exact (mem_ae_iff_prob_eq_one₀
      ((h.forall_aemeasurable i).nullMeasurableSet_preimage hF.measurableSet)).mp hi
  have hle : (1 : ℝ≥0∞) ≤ μ₀.map Y F := by
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
    change (l.limsup fun i ↦ (μ i).map (X i) F) ≤ μ₀.map Y F at hport
    rwa [limsup_congr hmeasure, limsup_const] at hport
  have hone : μ₀.map Y F = 1 := by
    exact le_antisymm prob_le_one hle
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hF.measurableSet] at hone
  exact (mem_ae_iff_prob_eq_one₀
    (h.aemeasurable_limit.nullMeasurableSet_preimage hF.measurableSet)).mpr hone

/-- A bounded Lipschitz test controls the difference of the laws of coupled
random variables by their distance-in-probability tail. -/
theorem abs_integral_map_sub_le_of_coupling {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nonempty E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    {F : E → ℝ} {M : ℝ} (hM : ∀ x y, dist (F x) (F y) ≤ M) {L : NNReal} (hL : LipschitzWith L F)
    {δ : ℝ} (hδ : 0 < δ) :
    |(∫ u, F u ∂μ.map Y) - ∫ u, F u ∂μ.map X| ≤
      (L : ℝ) * δ + M * μ.real {ω | δ ≤ dist (X ω) (Y ω)} := by
  classical
  let x₀ : E := Classical.choice ‹Nonempty E›
  have hF := hL.continuous
  have hint (A : Ω → E) (hA : Measurable A) :
      Integrable (fun ω ↦ F (A ω)) μ := by
    apply Integrable.of_bound (hF.measurable.comp hA).aestronglyMeasurable (‖F x₀‖ + M)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub _ _).trans (by simpa [Real.dist_eq] using hM (A ω) x₀)
  let A : Set Ω := {ω | δ ≤ dist (X ω) (Y ω)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hX.dist hY)
  have hC : Integrable (A.indicator (fun _ ↦ M)) μ :=
    (integrableOn_const (measure_ne_top μ A)).integrable_indicator hA
  have hXY := (hint Y hY).sub (hint X hX)
  rw [integral_map hY.aemeasurable hF.measurable.aestronglyMeasurable,
    integral_map hX.aemeasurable hF.measurable.aestronglyMeasurable,
    ← integral_sub (hint Y hY) (hint X hX)]
  calc
    _ ≤ ∫ ω, ‖F (Y ω) - F (X ω)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (L : ℝ) * δ + A.indicator (fun _ ↦ M) ω ∂μ := by
      apply integral_mono hXY.norm ((integrable_const _).add hC)
      intro ω
      change ‖F (Y ω) - F (X ω)‖ ≤ (L : ℝ) * δ + A.indicator (fun _ ↦ M) ω
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        have hm := hM (Y ω) (X ω)
        rw [Real.dist_eq] at hm
        exact hm.trans (le_add_of_nonneg_left (by positivity))
      · rw [indicator_of_notMem hω, add_zero]
        have hω' : dist (Y ω) (X ω) ≤ δ := by
          rw [dist_comm]
          exact (lt_of_not_ge hω).le
        rw [← dist_eq_norm]
        exact hL.dist_le_mul_of_le hω'
    _ = _ := by
      rw [integral_add (integrable_const _) hC, integral_const, integral_indicator hA,
        integral_const, measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter, smul_eq_mul, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul, mul_comm (μ.real A) M]

/-- Replacing a random field by one at vanishing distance in probability preserves
its distributional limit, even when the coupled probability spaces vary. -/
theorem tendstoInDistribution_of_coupled_dist
    {ι E Ω₀ : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    [MeasurableSpace Ω₀] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X Y : (i : ι) → Ω i → E} {Z : Ω₀ → E} {l : Filter ι} [l.IsCountablyGenerated]
    (h : TendstoInDistribution X l Z μ μ₀)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hnear : ∀ δ > 0, Tendsto (fun i ↦ (μ i).real {ω | δ ≤ dist (X i ω) (Y i ω)}) l (𝓝 0)) :
    TendstoInDistribution Y l Z μ μ₀ := by
  classical
  refine ⟨fun i ↦ (hY i).aemeasurable, h.aemeasurable_limit, ?_⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hXZ := (tendsto_iff_forall_lipschitz_integral_tendsto.mp h.tendsto) F ⟨M, hM⟩ ⟨L, hL⟩
  rw [Metric.tendsto_nhds] at hXZ ⊢
  intro ε hε
  let δ : ℝ := ε / (4 * ((L : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : (L : ℝ) * δ ≤ ε / 4 := by
    have hL' : 0 ≤ (L : ℝ) := L.coe_nonneg
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hL', hε]
  have ht := (hnear δ hδ).const_mul M
  rw [mul_zero] at ht
  filter_upwards [hXZ (ε / 2) (by positivity), ht.eventually_lt_const (show 0 < ε / 4 by positivity)]
    with i hi hnear
  rw [Real.dist_eq] at hi ⊢
  change |(∫ u, F u ∂(μ i).map (X i)) - ∫ u, F u ∂μ₀.map Z| < ε / 2 at hi
  calc
    _ ≤ |(∫ u, F u ∂(μ i).map (Y i)) - ∫ u, F u ∂(μ i).map (X i)| +
        |(∫ u, F u ∂(μ i).map (X i)) - ∫ u, F u ∂μ₀.map Z| :=
      abs_sub_le _ _ _
    _ < ε := by
      linarith only [abs_integral_map_sub_le_of_coupling (μ := μ i) (hX i) (hY i) hM hL hδ,
        hsmall, hi, hnear]

/-- Convergence together for a two-stage approximation on varying probability
spaces. The approximation must be close in probability after first taking the
main limit and then removing the approximation. -/
theorem tendstoInDistribution_of_convergenceTogether
    {ι κ E Ω₀ : Type*} {Ω : ι → Type*} {A : κ → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {mA : ∀ j, MeasurableSpace (A j)}
    [MeasurableSpace Ω₀] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : ∀ j, Measure (A j)} [∀ j, IsProbabilityMeasure (ν j)]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X : ∀ i, Ω i → E} {X' : κ → ∀ i, Ω i → E} {Z : ∀ j, A j → E} {Y : Ω₀ → E}
    {l : Filter ι} [l.IsCountablyGenerated] {k : Filter κ} [k.IsCountablyGenerated] [k.NeBot]
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ j i, Measurable (X' j i))
    (hX'Z : ∀ j, TendstoInDistribution (X' j) l (Z j) μ (ν j))
    (hZY : TendstoInDistribution Z k Y ν μ₀)
    (hclose : ∀ δ > 0, ∀ η > 0, ∀ᶠ j in k, ∀ᶠ i in l,
      (μ i).real {ω | δ ≤ dist (X' j i ω) (X i ω)} ≤ η) :
    TendstoInDistribution X l Y μ μ₀ := by
  classical
  refine ⟨fun i ↦ (hX i).aemeasurable, hZY.aemeasurable_limit, ?_⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  let B (i : ι) := ∫ u, F u ∂(μ i).map (X i)
  let C (j : κ) (i : ι) := ∫ u, F u ∂(μ i).map (X' j i)
  let D (j : κ) := ∫ u, F u ∂(ν j).map (Z j)
  let R := ∫ u, F u ∂μ₀.map Y
  change Tendsto B l (𝓝 R)
  have h₁ (j) : Tendsto (C j) l (𝓝 (D j)) :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.mp (hX'Z j).tendsto) F ⟨M, hM⟩ ⟨L, hL⟩
  have h₂ : Tendsto D k (𝓝 R) :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.mp hZY.tendsto) F ⟨M, hM⟩ ⟨L, hL⟩
  rw [Metric.tendsto_nhds] at h₂ ⊢
  intro ε hε
  let x₀ : E := Classical.choice ‹Nonempty E›
  have hM₀ : 0 ≤ M := dist_nonneg.trans (hM x₀ x₀)
  let δ := ε / (8 * ((L : ℝ) + M + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hSmall : ((L : ℝ) + M) * δ ≤ ε / 8 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  obtain ⟨j, hj, hnear⟩ := ((h₂ (ε / 4) (by positivity)).and (hclose δ hδ δ hδ)).exists
  filter_upwards [(Metric.tendsto_nhds.mp (h₁ j)) (ε / 4) (by positivity), hnear] with i hi hnear
  rw [Real.dist_eq] at hi hj ⊢
  have hBC : |B i - C j i| ≤ ((L : ℝ) + M) * δ := by
    calc
      _ ≤ (L : ℝ) * δ + M * (μ i).real {ω | δ ≤ dist (X' j i ω) (X i ω)} :=
        abs_integral_map_sub_le_of_coupling (μ := μ i) (hX' j i) (hX i) hM hL hδ
      _ ≤ (L : ℝ) * δ + M * δ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hnear hM₀)
      _ = _ := (add_mul _ _ _).symm
  calc
    _ ≤ |B i - C j i| + |C j i - D j| + |D j - R| := by
      exact (abs_sub_le (B i) (D j) R).trans (add_le_add (abs_sub_le _ _ _) (le_refl _))
    _ < ε := by linarith only [hBC, hSmall, hi, hj, hε]

end HalfSpaceKPZ
