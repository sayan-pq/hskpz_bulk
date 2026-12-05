module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-! # Passing between measurable (L²)-valued maps and pointwise versions -/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace HalfSpaceKPZ

variable {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure Ω}

private theorem measurable_dist_toLp {f : D → Ω → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ d, MemLp (f d) 2 μ)
    (g : Lp ℝ 2 μ) [SigmaFinite μ] :
    Measurable (fun d ↦ dist ((hf d).toLp (f d)) g) := by
  let q (d : D) := (hf d).toLp (f d)
  have hnorm (d : D) : dist (q d) g ^ 2 = ∫ ω, (f d ω - g ω) ^ 2 ∂μ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (q d) g, (hf d).coeFn_toLp] with ω h₁ h₂
    rw [h₁, Pi.sub_apply, show q d ω = _ from h₂, Real.inner_apply, pow_two]
  have hm' : Measurable (fun dω : D × Ω ↦ (f dω.1 dω.2 - g dω.2) ^ 2) :=
    (hm.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).pow_const 2
  have hcore : Measurable (fun d ↦ ∫ ω, (f d ω - g ω) ^ 2 ∂μ) :=
    hm'.stronglyMeasurable.integral_prod_right'.measurable
  have hEq : (fun d ↦ dist (q d) g) = fun d ↦ √(∫ ω, (f d ω - g ω) ^ 2 ∂μ) := by
    funext d
    rw [← hnorm, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]
  exact hEq.symm ▸ hcore.sqrt

/-- A jointly measurable function whose sections are square integrable gives a
strongly measurable map into (L²) when the control measure is separable. -/
theorem stronglyMeasurable_toLp_of_uncurry {f : D → Ω → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ d, MemLp (f d) 2 μ)
    [SigmaFinite μ] [IsSeparable μ] :
    StronglyMeasurable (fun d ↦ (hf d).toLp (f d)) := by
  let E := Lp ℝ 2 μ
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology E := inferInstanceAs (SecondCountableTopology (Lp ℝ 2 μ))
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let q (d : D) : E := (hf d).toLp (f d)
  suffices Measurable q from this.stronglyMeasurable
  apply measurable_of_isOpen
  intro U hU
  let S := {p : E × ℝ // Metric.ball p.1 p.2 ⊆ U}
  have hEq : (⋃ p : S, Metric.ball p.val.1 p.val.2) = U := by
    refine subset_antisymm (iUnion_subset fun p ↦ p.property) fun u hu ↦ ?_
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU u hu
    exact mem_iUnion.mpr ⟨⟨(u,r), hb⟩, Metric.mem_ball_self hr⟩
  obtain ⟨T, hT, hT'⟩ := isOpen_iUnion_countable
    (fun p : S ↦ Metric.ball p.val.1 p.val.2) fun _ ↦ Metric.isOpen_ball
  rw [← hEq, ← hT']
  simp_rw [preimage_iUnion]
  exact MeasurableSet.biUnion hT fun p _ ↦
    measurableSet_lt (measurable_dist_toLp hm hf p.val.1) measurable_const

/-- A strongly measurable (L²)-valued family admits a jointly measurable
representative that agrees almost everywhere for each parameter. -/
theorem exists_measurable_version_of_stronglyMeasurable_L2 {F : D → Lp ℝ 2 μ}
    (hF : StronglyMeasurable F) :
    ∃ G : D × Ω → ℝ, Measurable G ∧ ∀ d, (fun ω ↦ G (d, ω)) =ᵐ[μ] ⇑(F d) := by
  classical
  let E := Lp ℝ 2 μ
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let S := range F ∪ ({0} : Set E)
  have : Nonempty S := ⟨⟨0, Or.inr rfl⟩⟩
  have : SeparableSpace S := hF.separableSpace_range_union_singleton
  let e (j : ℕ) : E := (denseSeq S j).val
  let r (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hE (n : ℕ) (d : D) : ∃ j, dist (e j) (F d) < r n := by
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq S)
      ⟨F d, Or.inl (mem_range_self d)⟩ (r n) (hr n)
    exact ⟨j, by simpa only [Subtype.dist_eq, e, dist_comm] using hj⟩
  let j (n : ℕ) (d : D) := Nat.find (hE n d)
  have hmj (n : ℕ) : Measurable (j n) := by
    apply measurable_find (hE n)
    intro k
    have hm : Measurable (fun y : E ↦ dist (e k) y) := (continuous_const.dist continuous_id).measurable
    exact measurableSet_lt (hm.comp hF.measurable) measurable_const
  let V (n : ℕ) (d : D) := e (j n d)
  let X (n : ℕ) (p : D × Ω) := V n p.1 p.2
  have hmX (n : ℕ) : Measurable (X n) := by
    have hN : Measurable (fun w : ℕ × Ω ↦ e w.1 w.2) :=
      measurable_from_prod_countable_right fun k ↦ (Lp.stronglyMeasurable (e k)).measurable
    exact hN.comp (((hmj n).comp measurable_fst).prodMk measurable_snd)
  let G (p : D × Ω) := X 0 p + ∑' n, (X (n + 1) p - X n p)
  refine ⟨G, (hmX 0).add (Measurable.tsum fun n ↦ (hmX (n + 1)).sub (hmX n)), fun d ↦ ?_⟩
  let Δ (n : ℕ) := V (n + 1) d - V n d
  have hdist (n : ℕ) : dist (V n d) (F d) ≤ r n := (Nat.find_spec (hE n d)).le
  have hsum : Summable (fun n ↦ ‖Δ n‖) := by
    have hrS : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (((summable_nat_add_iff 1).2 hrS).add hrS)
    intro n
    change ‖V (n + 1) d - V n d‖ ≤ r (n + 1) + r n
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ (F d)).trans (add_le_add (hdist (n + 1)) (hdist n))
  have hlim : Tendsto (fun n ↦ V n d) atTop (𝓝 (F d)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hr0.eventually_lt_const hε)
    exact ⟨N, fun n hn ↦ (hdist n).trans_lt (hN n hn)⟩
  have hΔ : ∑' n, Δ n = F d - V 0 d := by
    have h₁ := hsum.of_norm.tendsto_sum_tsum_nat
    have h₂ : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Δ k) atTop (𝓝 (F d - V 0 d)) := by
      simp only [Δ, Finset.sum_range_sub (fun k ↦ V k d)]
      exact hlim.sub_const _
    exact tendsto_nhds_unique h₁ h₂
  have hG :=
    Lp.coeFn_tsum ((tsum_eNorm_ne_top_iff_summable_norm).mpr hsum)
  filter_upwards [hG, Lp.coeFn_sub (F d) (V 0 d),
    ae_all_iff.mpr (fun n ↦ Lp.coeFn_sub (V (n + 1) d) (V n d))] with ω hω h₁ h₂
  have hω' : (F d - V 0 d) ω = ∑' n, Δ n ω := by rwa [hΔ] at hω
  have hsω : (∑' n, (V (n + 1) d ω - V n d ω)) = ∑' n, Δ n ω :=
    tsum_congr fun n ↦ (h₂ n).symm
  change V 0 d ω + (∑' n, (V (n + 1) d ω - V n d ω)) = F d ω
  rw [hsω, ← hω', h₁, Pi.sub_apply, add_comm, sub_add_cancel]

private theorem integrableOn_L2_of_measure_lt_top (F : Lp ℝ 2 μ) {A : Set Ω} (hA : μ A < ∞) :
    IntegrableOn (⇑F) A μ := by
  have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa only [Measure.restrict_apply_univ] using hA⟩
  exact ((Lp.memLp F).restrict A).integrable (by norm_num)

private theorem setIntegral_norm_L2_le (F : Lp ℝ 2 μ) {A : Set Ω} (hA : μ A < ∞) :
    (∫ w in A, ‖F w‖ ∂μ) ≤ ‖F‖ * (μ A ^ (1 / 2 : ℝ)).toReal := by
  have hm := ((Lp.memLp F).restrict A).aestronglyMeasurable
  rw [integral_norm_eq_lintegral_eNorm hm, ← eLpNorm_one_eq_lintegral_eNorm hm, Lp.norm_def,
    ← ENNReal.toReal_mul]
  have hC : μ A ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA.ne
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp F).eLpNorm_lt_top.ne hC)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
  simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (eLpNorm_mono_measure (p := 2) (⇑F) (Measure.restrict_le_self (μ := μ) (s := A)))
    (by positivity))

private noncomputable def setIntegralL2 (A : Set Ω) (hA : MeasurableSet A) (hfinite : μ A ≠ ∞) :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 hA hfinite 1)

private theorem setIntegralL2_apply {A : Set Ω} (hA : MeasurableSet A) (hfinite : μ A ≠ ∞)
    (F : Lp ℝ 2 μ) : setIntegralL2 A hA hfinite F = ∫ w in A, F w ∂μ := by
  rw [setIntegralL2, innerSL_apply_apply, L2.inner_def, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hfinite) (c := (1 : ℝ))]
    with w hw
  rw [Real.inner_apply, hw]
  by_cases h : w ∈ A <;> simp [h]

private theorem integrable_prod_restrict_of_integrable_L2 {η : Measure D} [SigmaFinite η]
    {F : D → Lp ℝ 2 μ} {X : D × Ω → ℝ} (hm : Measurable X)
    (hX : ∀ d, (fun ω ↦ X (d, ω)) =ᵐ[μ] ⇑(F d)) (hF : Integrable F η)
    (A : Set Ω) (hA : μ A < ∞) : Integrable X (η.prod (μ.restrict A)) := by
  have : IsFiniteMeasure (μ.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ ?_, ?_⟩
  · intro d
    exact (integrableOn_L2_of_measure_lt_top (F d) hA).congr ((hX d).filter_mono
      (ae_mono Measure.restrict_le_self)).symm
  · refine (hF.norm.mul_const (μ A ^ (1 / 2 : ℝ)).toReal).mono'
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h := (hX d).filter_mono (ae_mono (Measure.restrict_le_self (s := A) (μ := μ)))
    rw [integral_congr_ae (h.mono fun _ hx ↦ congrArg norm hx)]
    exact setIntegral_norm_L2_le (F d) hA

/-- On a finite sample space, a jointly measurable representative of an
integrable family of `L²` functions is integrable on the product space. -/
theorem integrable_prod_of_integrable_L2 {η : Measure D} [SigmaFinite η] [IsFiniteMeasure μ]
    {F : D → Lp ℝ 2 μ} {X : D × Ω → ℝ} (hm : Measurable X)
    (hX : ∀ d, (fun ω ↦ X (d, ω)) =ᵐ[μ] ⇑(F d)) (hF : Integrable F η) :
    Integrable X (η.prod μ) := by
  simpa only [Measure.restrict_univ] using
    integrable_prod_restrict_of_integrable_L2 hm hX hF univ (measure_lt_top μ univ)

/-- The Bochner integral of a family of (L²) random variables agrees almost
everywhere with integrating a jointly measurable representative pointwise. -/
theorem coeFn_integral_L2_eq_integral_pointwise {η : Measure D} [SigmaFinite η] [SigmaFinite μ]
    {F : D → Lp ℝ 2 μ} {X : D × Ω → ℝ} (hm : Measurable X)
    (hX : ∀ d, (fun ω ↦ X (d, ω)) =ᵐ[μ] ⇑(F d)) (hF : Integrable F η) :
    ⇑(∫ d, F d ∂η) =ᵐ[μ] fun ω ↦ ∫ d, X (d, ω) ∂η := by
  have hProd := integrable_prod_restrict_of_integrable_L2 hm hX hF
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ hA ↦ integrableOn_L2_of_measure_lt_top _ hA)
    (fun A _ hA ↦ (hProd A hA).integral_prod_right) ?_
  intro A hA hfinite
  let L := setIntegralL2 A hA hfinite.ne
  calc
    _ = L (∫ d, F d ∂η) := (setIntegralL2_apply hA hfinite.ne _).symm
    _ = ∫ d, L (F d) ∂η := (L.integral_comp_comm hF).symm
    _ = ∫ d, ∫ w in A, X (d, w) ∂μ ∂η := by
      apply integral_congr_ae
      refine ae_of_all _ fun d ↦ (setIntegralL2_apply hA hfinite.ne (F d)).trans ?_
      exact integral_congr_ae ((hX d).filter_mono (ae_mono Measure.restrict_le_self)).symm
    _ = _ := (integral_prod X (hProd A hfinite)).symm.trans (integral_prod_symm X (hProd A hfinite))

end HalfSpaceKPZ
