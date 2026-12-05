module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space

/-! # Stability of distributional limits under mean-square errors -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A change on finitely many rows does not affect the distributional limit. -/
theorem tendstoInDistribution_of_eventuallyEq {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z μ ν) (hY : ∀ N, AEMeasurable (Y N) (μ N))
    (hXY : X =ᶠ[atTop] Y) : TendstoInDistribution Y atTop Z μ ν := by
  refine ⟨hY, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  exact hXY.mono fun N hn ↦ by
    dsimp only
    rw [hn]

private theorem integral_norm_le_sqrt_integral_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → E}
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) :
    (∫ ω, ‖f ω‖ ∂μ) ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  have hnorm := (memLp_two_iff_integrable_sq hf.norm).2 hi
  have hvar := variance_nonneg (fun ω ↦ ‖f ω‖) μ
  rw [variance_eq_sub hnorm] at hvar
  exact Real.le_sqrt_of_sq_le (sub_nonneg.1 hvar)

private theorem norm_integral_map_sub_le_of_lipschitz_l1 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → E}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {f : E → ℝ} {L : ℝ≥0}
    (hf : ∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) (hL : LipschitzWith L f)
    (hi : Integrable (fun ω ↦ ‖Y ω - X ω‖) μ) :
    ‖(∫ x, f x ∂μ.map Y) - ∫ x, f x ∂μ.map X‖ ≤
      (L : ℝ) * ∫ ω, ‖Y ω - X ω‖ ∂μ := by
  let g : BoundedContinuousFunction E ℝ := ⟨⟨f, hL.continuous⟩, hf⟩
  have hg : StronglyMeasurable f := hL.continuous.stronglyMeasurable
  have iX : Integrable (fun ω ↦ f (X ω)) μ :=
    (integrable_map_measure hg.aestronglyMeasurable hX).1 (g.integrable _)
  have iY : Integrable (fun ω ↦ f (Y ω)) μ :=
    (integrable_map_measure hg.aestronglyMeasurable hY).1 (g.integrable _)
  rw [integral_map hY hg.aestronglyMeasurable, integral_map hX hg.aestronglyMeasurable, ← integral_sub iY iX]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  exact Eventually.of_forall fun ω ↦ by
    simpa only [dist_eq_norm] using hL.dist_le_mul (Y ω) (X ω)

private theorem norm_integral_map_sub_le_of_lipschitz {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → E}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {f : E → ℝ} {L : ℝ≥0}
    (hf : ∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) (hL : LipschitzWith L f)
    (hi : Integrable (fun ω ↦ ‖Y ω - X ω‖ ^ 2) μ) :
    ‖(∫ x, f x ∂μ.map Y) - ∫ x, f x ∂μ.map X‖ ≤
      (L : ℝ) * Real.sqrt (∫ ω, ‖Y ω - X ω‖ ^ 2 ∂μ) := by
  have hmeas := (hY.sub hX).aestronglyMeasurable
  have hLp := (memLp_two_iff_integrable_sq hmeas.norm).2 hi
  exact (norm_integral_map_sub_le_of_lipschitz_l1 hX hY hf hL (hLp.integrable (by norm_num))).trans
    (mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_integral_sq hmeas hi) L.coe_nonneg)

/-- Mean-square comparison preserves a distributional limit even when the law
of the underlying environment changes with the row. -/
theorem tendstoInDistribution_of_integral_sq_norm_sub {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X atTop Z μ ν) (hY : ∀ N, AEMeasurable (Y N) (μ N))
    (hi : ∀ᶠ N in atTop, Integrable (fun ω ↦ ‖Y N ω - X N ω‖ ^ 2) (μ N))
    (hmean : Tendsto (fun N ↦ ∫ ω, ‖Y N ω - X N ω‖ ^ 2 ∂(μ N)) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z μ ν := by
  refine ⟨hY, hX.aemeasurable_limit, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hf ⟨L, hL⟩
  have hconv := tendsto_iff_forall_lipschitz_integral_tendsto.mp hX.tendsto f hf ⟨L, hL⟩
  let A (N : ℕ) := ∫ x, f x ∂(μ N).map (X N)
  let B (N : ℕ) := ∫ x, f x ∂(μ N).map (Y N)
  change Tendsto A atTop (𝓝 (∫ x, f x ∂ν.map Z)) at hconv
  change Tendsto B atTop (𝓝 (∫ x, f x ∂ν.map Z))
  have hsmall : Tendsto (fun N ↦ ‖B N - A N‖) atTop (𝓝 0) := by
    have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hmean
    have hupper : Tendsto (fun N ↦ (L : ℝ) * Real.sqrt (∫ ω, ‖Y N ω - X N ω‖ ^ 2 ∂(μ N)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using hroot.const_mul (L : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [hi] with N hN
    exact norm_integral_map_sub_le_of_lipschitz (hX.forall_aemeasurable N) (hY N) hf hL hN
  have hdiff : Tendsto (fun N ↦ B N - A N) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hsmall
  simpa only [sub_add_cancel, zero_add] using hdiff.add hconv

/-- A convergent deterministic shift preserves the distributional limit
with the corresponding shift, even for varying row measures. -/
theorem tendstoInDistribution_add_deterministic {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Z : Ω' → E} {d : ℕ → E} {c : E}
    (h : TendstoInDistribution X atTop Z μ ν) (hd : Tendsto d atTop (𝓝 c)) :
    TendstoInDistribution (fun N ω ↦ X N ω + d N) atTop (fun ω ↦ Z ω + c) μ ν := by
  have hc := h.continuous_comp (g := fun x ↦ x+c) (continuous_id.add continuous_const)
  have he (N : ℕ) (ω : Ω) :
      (X N ω + d N) - ((fun x ↦ x+c) ∘ X N) ω = d N - c := by
    simp only [Function.comp_apply]
    abel
  refine tendstoInDistribution_of_integral_sq_norm_sub hc
    (fun N ↦ (h.forall_aemeasurable N).add aemeasurable_const) ?_ ?_
  · exact Eventually.of_forall fun N ↦ by simpa only [he] using integrable_const (‖d N-c‖^2)
  · simp only [he,integral_const,probReal_univ,one_smul]
    have hC : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((hd.sub hC).norm.pow 2)

/-- Distributional limits can be determined by approximants with arbitrarily
small mean norm errors, even when the row probability measures vary. -/
theorem tendstoInDistribution_of_meanNorm_approximation {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Z : Ω' → E} (hX : ∀ N, AEMeasurable (X N) (μ N)) (hZ : AEMeasurable Z ν)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (X' : ℕ → Ω → E) (Z' : Ω' → E),
      TendstoInDistribution X' atTop Z' μ ν ∧
      (∀ᶠ N in atTop, Integrable (fun ω ↦ ‖X N ω - X' N ω‖) (μ N) ∧
        (∫ ω, ‖X N ω - X' N ω‖ ∂(μ N)) ≤ ε) ∧
      Integrable (fun ω ↦ ‖Z' ω - Z ω‖) ν ∧ (∫ ω, ‖Z' ω - Z ω‖ ∂ν) ≤ ε) :
    TendstoInDistribution X atTop Z μ ν := by
  refine ⟨hX, hZ, tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  intro f hf ⟨L, hL⟩
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let δ := ε / (3 * ((L : ℝ) + 1))
  have hd : 0 < δ := div_pos hε (by positivity)
  obtain ⟨X', Z', hconv, ha, hi, hb⟩ := happrox δ hd
  have hclt := tendsto_iff_forall_lipschitz_integral_tendsto.1 hconv.tendsto f hf ⟨L, hL⟩
  have hz := (norm_integral_map_sub_le_of_lipschitz_l1 hZ hconv.aemeasurable_limit hf hL hi).trans
    (mul_le_mul_of_nonneg_left hb L.coe_nonneg)
  filter_upwards [ha, Metric.tendsto_nhds.1 hclt δ hd] with N hN hn
  have hx := (norm_integral_map_sub_le_of_lipschitz_l1 (hconv.forall_aemeasurable N) (hX N) hf hL hN.1).trans
    (mul_le_mul_of_nonneg_left hN.2 L.coe_nonneg)
  simp only [dist_eq_norm, Measure.coe_toProbabilityMeasure] at hn ⊢
  let A := ∫ x, f x ∂(μ N).map (X N)
  let B := ∫ x, f x ∂(μ N).map (X' N)
  let C := ∫ x, f x ∂ν.map Z'
  let D := ∫ x, f x ∂ν.map Z
  calc
    ‖A - D‖ ≤ ‖A - B‖ + (‖B - C‖ + ‖C - D‖) := by
      have htri : dist A D ≤ dist A B + (dist B C + dist C D) :=
        (dist_triangle A B D).trans (add_le_add_right (dist_triangle B C D) (dist A B))
      simpa only [dist_eq_norm] using htri
    _ ≤ (L : ℝ) * δ + (δ + (L : ℝ) * δ) := add_le_add hx (add_le_add hn.le hz)
    _ < ε := by
      have heq : δ * (3 * ((L : ℝ) + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg hd.le L.coe_nonneg]

/-- A square-moment bound implies the corresponding mean-norm bound. -/
theorem integrable_norm_of_integral_sq_le {Ω₀ E : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω₀] {ρ : Measure Ω₀} [IsProbabilityMeasure ρ]
      {ε : ℝ} (hε : 0 ≤ ε) {f : Ω₀ → E} (hf : AEStronglyMeasurable f ρ)
      (h : Integrable (fun ω ↦ ‖f ω‖ ^ 2) ρ ∧ (∫ ω, ‖f ω‖ ^ 2 ∂ρ) ≤ ε ^ 2) :
      Integrable (fun ω ↦ ‖f ω‖) ρ ∧ (∫ ω, ‖f ω‖ ∂ρ) ≤ ε :=
    ⟨((memLp_two_iff_integrable_sq hf.norm).2 h.1).integrable (by norm_num),
      (integral_norm_le_sqrt_integral_sq hf h.1).trans
        ((Real.sqrt_le_sqrt h.2).trans_eq (Real.sqrt_sq hε))⟩

/-- A sequence has the prescribed distributional limit if it and the limit
variable admit arbitrarily accurate mean-square approximations by pairs with
known convergence in distribution. The row measures may vary. -/
theorem tendstoInDistribution_of_meanSquare_approximation {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Z : Ω' → E} (hX : ∀ N, AEMeasurable (X N) (μ N)) (hZ : AEMeasurable Z ν)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (X' : ℕ → Ω → E) (Z' : Ω' → E),
      TendstoInDistribution X' atTop Z' μ ν ∧
      (∀ᶠ N in atTop, Integrable (fun ω ↦ ‖X N ω - X' N ω‖ ^ 2) (μ N) ∧
        (∫ ω, ‖X N ω - X' N ω‖ ^ 2 ∂(μ N)) ≤ ε ^ 2) ∧
      Integrable (fun ω ↦ ‖Z' ω - Z ω‖ ^ 2) ν ∧ (∫ ω, ‖Z' ω - Z ω‖ ^ 2 ∂ν) ≤ ε ^ 2) :
    TendstoInDistribution X atTop Z μ ν := by
  refine tendstoInDistribution_of_meanNorm_approximation hX hZ fun ε hε ↦ ?_
  obtain ⟨X', Z', hc, hrow, hi, hlim⟩ := happrox ε hε
  refine ⟨X', Z', hc, ?_, integrable_norm_of_integral_sq_le hε.le (hc.aemeasurable_limit.sub hZ).aestronglyMeasurable ⟨hi,hlim⟩⟩
  exact hrow.mono fun N hN ↦ integrable_norm_of_integral_sq_le hε.le ((hX N).sub (hc.forall_aemeasurable N)).aestronglyMeasurable hN

end HalfSpaceKPZ.Polymer
