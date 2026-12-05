module

public import HalfSpaceKPZ.Polymer.ArrayApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Algebra.Monoid

/-! # Passing finite-dimensional limits through spatial integration -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem norm_integral_sub_integral_min_norm_le {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure Ω₀}
    [IsProbabilityMeasure ρ] {C : ℝ} {Y : Ω₀ → E} (hY : AEMeasurable Y ρ)
    (hY₂ : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) ρ)
    (hb : (∫ ω, ‖Y ω‖ ^ 2 ∂ρ) ≤ C) {R : ℝ} (hR : 0 < R) :
    ‖(∫ ω, ‖Y ω‖ ∂ρ) - ∫ ω, min ‖Y ω‖ R ∂ρ‖ ≤ C / R := by
  have hnorm := ((memLp_two_iff_integrable_sq hY.norm.aestronglyMeasurable).mpr hY₂).integrable
    (by norm_num)
  have hcut : Integrable (fun ω ↦ min ‖Y ω‖ R) ρ :=
    (integrable_const R).mono (hY.norm.min aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) hR.le), Real.norm_of_nonneg hR.le]
        exact min_le_right _ _)
  rw [← integral_sub hnorm hcut]
  calc
    _ ≤ ∫ ω, ‖Y ω‖ ^ 2 / R ∂ρ := by
      refine norm_integral_le_of_norm_le (hY₂.div_const R) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      by_cases hw : ‖Y ω‖ ≤ R
      · rw [min_eq_left hw, sub_self]
        positivity
      · rw [min_eq_right (le_of_not_ge hw)]
        apply (le_div_iff₀ hR).mpr
        have hnr := mul_le_mul_of_nonneg_left (le_of_not_ge hw) (norm_nonneg (Y ω))
        nlinarith [sq_nonneg R]
    _ ≤ C / R := by
      rw [integral_div]
      exact div_le_div_of_nonneg_right hb hR.le

private theorem tendsto_integral_norm_of_tendstoInDistribution {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {μ : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z μ ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖ ^ 2) (μ n) ∧
      (∫ ω, ‖X n ω‖ ^ 2 ∂(μ n)) ≤ C)
    (hZ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ν ∧ (∫ ω, ‖Z ω‖ ^ 2 ∂ν) ≤ C) :
    Tendsto (fun n ↦ ∫ ω, ‖X n ω‖ ∂(μ n)) atTop (𝓝 (∫ ω, ‖Z ω‖ ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let R := (C + 1) * 4 / ε
  have hR : 0 < R := div_pos (by linarith) hε
  have hsmall : C / R < ε / 4 := by
    apply (div_lt_iff₀ hR).mpr
    dsimp [R]
    field_simp
    nlinarith
  let test : BoundedContinuousFunction E ℝ := ⟨⟨fun x ↦ min ‖x‖ R, continuous_norm.min continuous_const⟩, R,
    fun x y ↦ by
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [le_min (norm_nonneg x) hR.le, min_le_right ‖y‖ R],
        by linarith [min_le_right ‖x‖ R, le_min (norm_nonneg y) hR.le]⟩⟩
  have hc := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h test
  filter_upwards [hX, Metric.tendsto_nhds.mp hc (ε / 2) (by linarith)] with n hn he
  have hn' := (norm_integral_sub_integral_min_norm_le (h.forall_aemeasurable n) hn.1 hn.2 hR).trans_lt hsmall
  have hz' := (norm_integral_sub_integral_min_norm_le h.aemeasurable_limit hZ.1 hZ.2 hR).trans_lt hsmall
  let A := ∫ ω, ‖X n ω‖ ∂(μ n)
  let B := ∫ ω, min ‖X n ω‖ R ∂(μ n)
  let D := ∫ ω, ‖Z ω‖ ∂ν
  let E := ∫ ω, min ‖Z ω‖ R ∂ν
  change dist A D < ε
  have hab : dist A B < ε / 4 := by simpa only [dist_eq_norm] using hn'
  have hde : dist D E < ε / 4 := by simpa only [dist_eq_norm] using hz'
  have hbe : dist B E < ε / 2 := he
  have htri := (dist_triangle A B D).trans (add_le_add_right (dist_triangle B E D) (dist A B))
  rw [dist_comm E D] at htri
  linarith

private theorem integral_simpleFunc_comp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ρ : Measure X) [IsFiniteMeasure ρ] (g : SimpleFunc X X) (f : X → E) :
    (∫ x, f (g x) ∂ρ) = ∑ y ∈ g.range, (ρ (g ⁻¹' {y})).toReal • f y := by
  classical
  let a (y : X) := (g ⁻¹' {y}).indicator (fun _ ↦ f y)
  have ha (y : X) : MeasurableSet (g ⁻¹' {y}) := g.measurableSet_fiber y
  have he : (fun x ↦ f (g x)) = fun x ↦ ∑ y ∈ g.range, a y x := by
    funext x
    rw [Finset.sum_eq_single (g x)]
    · simp [a]
    · intro y _ hy
      simp [a, Ne.symm hy]
    · exact fun h ↦ (h (g.mem_range_self x)).elim
  rw [he, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro y _
    rw [integral_indicator (ha y), setIntegral_const]
    rfl
  · exact fun y _ ↦ (integrable_const (f y)).indicator (ha y)

private theorem integrable_uncurry_of_uniform_sq {X Ω E : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] (ρ : Measure X) [IsFiniteMeasure ρ]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : X → Ω → E}
    (hf : Measurable (Function.uncurry f)) {C : ℝ}
    (hs : ∀ x, Integrable (fun ω ↦ ‖f x ω‖ ^ 2) μ ∧ (∫ ω, ‖f x ω‖ ^ 2 ∂μ) ≤ C) :
    Integrable (Function.uncurry f) (ρ.prod μ) := by
  have hmeas (x : X) : Measurable (f x) := hf.comp measurable_prodMk_left
  have hnorm (x : X) := integrable_norm_of_integral_sq_le (Real.sqrt_nonneg C)
    (hmeas x).aestronglyMeasurable
    ⟨(hs x).1, (hs x).2.trans (by rw [Real.sq_sqrt (le_trans
      (integral_nonneg fun _ ↦ sq_nonneg _) (hs x).2)])⟩
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x ↦ (integrable_norm_iff (hmeas x).aestronglyMeasurable).mp (hnorm x).1, ?_⟩
  refine (integrable_const (Real.sqrt C)).mono hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (hnorm x).2

private theorem integrable_sq_sub_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f g : Ω → E} (hf : Measurable f) (hg : Measurable g) {C : ℝ}
    (hf₂ : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ ∧ (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ C)
    (hg₂ : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ ∧ (∫ ω, ‖g ω‖ ^ 2 ∂μ) ≤ C) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) μ ∧ (∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ) ≤ 4 * C := by
  have hpt (ω : Ω) : ‖f ω - g ω‖ ^ 2 ≤ 2 * (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) := by
    calc
      _ ≤ (‖f ω‖ + ‖g ω‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]
  have hi := (hf₂.1.add hg₂.1).const_mul 2
  have hj : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) μ :=
    hi.mono' ((hf.sub hg).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt ω)
  refine ⟨hj, (integral_mono hj hi hpt).trans ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hf₂.1 hg₂.1]
  linarith [hf₂.2, hg₂.2]

private theorem integral_norm_integral_sub_le {X Ω E : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] (ρ : Measure X) [IsFiniteMeasure ρ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : X → Ω → E}
    (hf : Integrable (Function.uncurry f) (ρ.prod μ)) (hg : Integrable (Function.uncurry g) (ρ.prod μ)) :
    Integrable (fun ω ↦ ‖(∫ x, f x ω ∂ρ) - ∫ x, g x ω ∂ρ‖) μ ∧
    (∫ ω, ‖(∫ x, f x ω ∂ρ) - ∫ x, g x ω ∂ρ‖ ∂μ) ≤ ∫ x, ∫ ω, ‖f x ω - g x ω‖ ∂μ ∂ρ := by
  have hi := (hf.integral_prod_right.sub hg.integral_prod_right).norm
  have hj := (hf.sub hg).norm.integral_prod_right
  refine ⟨hi, (integral_mono_ae hi hj ?_).trans_eq ?_⟩
  · filter_upwards [hf.prod_left_ae, hg.prod_left_ae] with ω hfω hgω
    simp only [Pi.sub_apply, Function.uncurry_apply_pair] at hfω hgω ⊢
    rw [← integral_sub hfω hgω]
    exact norm_integral_le_integral_norm _
  · exact (integral_integral_swap (hf.sub hg).norm).symm

universe u

/-- Integrals over a finite spatial window converge in distribution from
finite-dimensional convergence, spatial continuity of the limiting field
and a uniform bound on the second moments. The row laws may vary. -/
theorem tendstoInDistribution_spatial_integral {X : Type u} [MeasurableSpace X] [MetricSpace X]
    [SecondCountableTopology X] [BorelSpace X] [Nonempty X] (ρ : Measure X) [IsFiniteMeasure ρ]
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {U : ℕ → X → Ω → E} {V : X → Ω' → E}
    (hU : ∀ n, Measurable (Function.uncurry (U n))) (hV : Measurable (Function.uncurry V))
    (hc : ∀ᵐ ω ∂ν, Continuous (fun x ↦ V x ω))
    (hfd : ∀ (I : Type u) [Fintype I] (x : I → X),
      TendstoInDistribution (fun n ω ↦ WithLp.toLp 2 (fun j ↦ U n (x j) ω)) atTop
        (fun ω ↦ WithLp.toLp 2 (fun j ↦ V (x j) ω)) μ ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hsU : ∀ᶠ n in atTop, ∀ x, Integrable (fun ω ↦ ‖U n x ω‖ ^ 2) (μ n) ∧
      (∫ ω, ‖U n x ω‖ ^ 2 ∂(μ n)) ≤ C)
    (hsV : ∀ x, Integrable (fun ω ↦ ‖V x ω‖ ^ 2) ν ∧ (∫ ω, ‖V x ω‖ ^ 2 ∂ν) ≤ C) :
    TendstoInDistribution (fun n ω ↦ ∫ x, U n x ω ∂ρ) atTop (fun ω ↦ ∫ x, V x ω ∂ρ) μ ν := by
  classical
  let x₀ : X := Classical.choice inferInstance
  let g (m : ℕ) := SimpleFunc.approxOn id measurable_id univ x₀ (mem_univ x₀) m
  have hg (x : X) : Tendsto (fun m ↦ g m x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ x₀) (subset_closure (mem_univ x))
  have hUg n m : Measurable (Function.uncurry fun x ↦ U n (g m x)) :=
    (hU n).comp ((g m).measurable.comp measurable_fst |>.prodMk measurable_snd)
  have hVg m : Measurable (Function.uncurry fun x ↦ V (g m x)) :=
    hV.comp ((g m).measurable.comp measurable_fst |>.prodMk measurable_snd)
  have hUB n x : Measurable (U n x) := (hU n).comp measurable_prodMk_left
  have hVB x : Measurable (V x) := hV.comp measurable_prodMk_left
  have hVprod := integrable_uncurry_of_uniform_sq ρ ν hV hsV
  have hVgprod m := integrable_uncurry_of_uniform_sq ρ ν (hVg m) fun x ↦ hsV (g m x)
  let D m x := ∫ ω, ‖V (g m x) ω - V x ω‖ ∂ν
  have hDto : Tendsto (fun m ↦ ∫ x, D m x ∂ρ) atTop (𝓝 0) := by
    have hzero : (∫ _ : X, (0 : ℝ) ∂ρ) = 0 := integral_zero _ _ 
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.sqrt (4*C))
      (fun m ↦ ((hVgprod m).sub hVprod).norm.integral_prod_left.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro m
      refine Eventually.of_forall fun x ↦ ?_
      have hb := integrable_sq_sub_le (hVB (g m x)) (hVB x) (hsV (g m x)) (hsV x)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (integrable_norm_of_integral_sq_le (Real.sqrt_nonneg _)
        ((hVB (g m x)).sub (hVB x)).aestronglyMeasurable
        ⟨hb.1,hb.2.trans_eq (Real.sq_sqrt (by positivity)).symm⟩).2
    · refine Eventually.of_forall fun x ↦ ?_
      have hd := tendstoInDistribution_of_ae_tendsto
        (μ' := ν) (fun m ↦ ((hVB (g m x)).sub (hVB x)).aemeasurable)
        (aemeasurable_const (b := (0 : E))) (by
          filter_upwards [hc] with ω hw
          simpa using ((hw.continuousAt.tendsto.comp (hg x)).sub tendsto_const_nhds :
            Tendsto (fun m ↦ V (g m x) ω - V x ω) atTop (𝓝 (V x ω - V x ω))))
      simpa [D] using tendsto_integral_norm_of_tendstoInDistribution hd (show 0 ≤ 4*C by positivity)
        (Eventually.of_forall fun m ↦ integrable_sq_sub_le (hVB (g m x)) (hVB x) (hsV (g m x)) (hsV x))
        ⟨by simp, by simp [hC]⟩
  refine tendstoInDistribution_of_meanNorm_approximation
    (fun n ↦ (hU n).stronglyMeasurable.integral_prod_left'.aemeasurable)
    hVprod.integral_prod_right.aemeasurable fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (hDto.eventually_lt_const (show 0 < ε / 2 by positivity)).exists
  let W n ω := ∫ x, U n (g m x) ω ∂ρ
  let Z ω := ∫ x, V (g m x) ω ∂ρ
  refine ⟨W,Z,?_,?_,?_,?_⟩
  · let S := (g m).range
    let L (z : PiLp 2 (fun _ : S ↦ E)) := ∑ y : S, (ρ (g m ⁻¹' {y.val})).toReal • z y
    have hL : Continuous L := continuous_finsetSum _ fun y _ ↦
      (PiLp.continuous_apply 2 (fun _ : S ↦ E) y).const_smul _
    have hlaw := (hfd S Subtype.val).continuous_comp hL
    refine hlaw.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · change (∑ y ∈ S.attach, (ρ (g m ⁻¹' {y.val})).toReal • U n y.val ω) =
        ∫ x, U n (g m x) ω ∂ρ
      rw [Finset.sum_attach S (fun y : X ↦ (ρ (g m ⁻¹' {y})).toReal • U n y ω)]
      exact (integral_simpleFunc_comp ρ (g m) (fun y ↦ U n y ω)).symm
    · change (∑ y ∈ S.attach, (ρ (g m ⁻¹' {y.val})).toReal • V y.val ω) =
        ∫ x, V (g m x) ω ∂ρ
      rw [Finset.sum_attach S (fun y : X ↦ (ρ (g m ⁻¹' {y})).toReal • V y ω)]
      exact (integral_simpleFunc_comp ρ (g m) (fun y ↦ V y ω)).symm
  · let error n x := ∫ ω, ‖U n x ω - U n (g m x) ω‖ ∂(μ n)
    have he : Tendsto (fun n ↦ ∫ x, error n x ∂ρ) atTop (𝓝 (∫ x, D m x ∂ρ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.sqrt (4*C)) ?_ ?_
        (integrable_const _) ?_
      · filter_upwards [hsU] with n hn
        have hi := (integrable_uncurry_of_uniform_sq ρ (μ n) (hU n) hn).sub
          (integrable_uncurry_of_uniform_sq ρ (μ n) (hUg n m) (fun x ↦ hn (g m x)))
        exact hi.norm.integral_prod_left.aestronglyMeasurable
      · filter_upwards [hsU] with n hn
        refine Eventually.of_forall fun x ↦ ?_
        have hb := integrable_sq_sub_le (hUB n x) (hUB n (g m x)) (hn x) (hn (g m x))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact (integrable_norm_of_integral_sq_le (Real.sqrt_nonneg _)
          ((hUB n x).sub (hUB n (g m x))).aestronglyMeasurable
          ⟨hb.1,hb.2.trans_eq (Real.sq_sqrt (by positivity)).symm⟩).2
      · refine Eventually.of_forall fun x ↦ ?_
        let x' (j : ULift.{u} Bool) := if j.down then x else g m x
        let L (z : PiLp 2 (fun _ : ULift.{u} Bool ↦ E)) := z ⟨true⟩ - z ⟨false⟩
        have hL : Continuous L := (PiLp.continuous_apply 2 _ _).sub (PiLp.continuous_apply 2 _ _)
        have hd := (hfd (ULift.{u} Bool) x').continuous_comp hL
        have hds : TendstoInDistribution (fun n ω ↦ U n x ω - U n (g m x) ω) atTop
            (fun ω ↦ V x ω - V (g m x) ω) μ ν := hd
        simpa [error, D, norm_sub_rev] using tendsto_integral_norm_of_tendstoInDistribution hds
          (show 0 ≤ 4*C by positivity) (hsU.mono fun n hn ↦
            integrable_sq_sub_le (hUB n x) (hUB n (g m x)) (hn x) (hn (g m x)))
          (integrable_sq_sub_le (hVB x) (hVB (g m x)) (hsV x) (hsV (g m x)))
    filter_upwards [hsU, he.eventually_lt_const (hm.trans (by linarith : ε / 2 < ε))] with n hn hne
    obtain ⟨hi,hb⟩ := integral_norm_integral_sub_le ρ (μ n)
      (integrable_uncurry_of_uniform_sq ρ (μ n) (hU n) hn)
      (integrable_uncurry_of_uniform_sq ρ (μ n) (hUg n m) fun x ↦ hn (g m x))
    exact ⟨hi,hb.trans hne.le⟩
  · exact (integral_norm_integral_sub_le ρ ν (hVgprod m) hVprod).1
  · exact (integral_norm_integral_sub_le ρ ν (hVgprod m) hVprod).2.trans (hm.le.trans (by linarith))

end HalfSpaceKPZ.Polymer
