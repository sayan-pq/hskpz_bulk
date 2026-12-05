module

public import HalfSpaceKPZ.Polymer.StationaryProfileMesh
public import HalfSpaceKPZ.Polymer.PolymerWindowTail
public import HalfSpaceKPZ.Polymer.SpatialGaussianTail

/-! # Gaussian envelopes for the stationary superpositions -/

public section

open Filter MeasureTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

local notation "d(" α ")" => (4*(|α|+1))

/-- The lattice stationary integrand at a spatial source. -/
@[expose] noncomputable def stationaryRoundedIntegrand (N : ℕ) (α t : ℝ) (x y : ℝ≥0)
    (z : StationaryGammaSample) : ℝ :=
  stationaryRoundedInitialWeight N x z.1 * stationaryRoundedRobinKernel N α t x y z.2

/-- The Robin SHE integrand with independent Brownian initial data of drift `α`. -/
@[expose] noncomputable def stationaryContinuumIntegrand {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (x y : ℝ≥0)
    (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) : ℝ :=
  brownianInitialWeight (-α) x z.1 * stationaryRobinSHEKernel ht R x y z.2

theorem measurable_stationaryRoundedIntegrand (N : ℕ) (α t : ℝ) (y : ℝ≥0) :
    Measurable (Function.uncurry (fun x : ℝ ↦ stationaryRoundedIntegrand N α t x.toNNReal y)) := by
  have hA : Measurable (fun w : ℝ × StationaryGammaSample ↦ stationaryRoundedInitialWeight N w.1.toNNReal w.2.1) := by
    change Measurable (Function.uncurry (stationaryRoundedInitialWeight N) ∘
      (fun w : ℝ × StationaryGammaSample ↦ (w.1.toNNReal,w.2.1)))
    exact (measurable_stationaryRoundedInitialWeight N).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd.fst)
  have hK : Measurable (fun w : ℝ × Environment ↦ stationaryRoundedRobinKernel N α t w.1.toNNReal y w.2) := by
    change Measurable (fun w : ℝ × Environment ↦ normalizedRobinPartitionAfterStart N α
      (approximateEvenSite N ((w.1.toNNReal : ℝ),0)) (approximateEvenSite N ((y : ℝ),t)) w.2)
    simp_rw [Real.coe_toNNReal']
    exact measurable_rounded_partition_of N 0 t
      (measurable_normalizedRobinPartitionAfterStart N α)
      (x := fun x : ℝ ↦ max x 0) (y := fun _ ↦ (y : ℝ)) (measurable_id.max measurable_const) measurable_const
  have hF : Measurable (fun w : ℝ × StationaryGammaSample ↦ (w.1,w.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hm : Measurable (fun w : ℝ × StationaryGammaSample ↦ stationaryRoundedRobinKernel N α t w.1.toNNReal y w.2.2) := by
    change Measurable ((fun w : ℝ × Environment ↦ stationaryRoundedRobinKernel N α t w.1.toNNReal y w.2) ∘
      (fun w : ℝ × StationaryGammaSample ↦ (w.1,w.2.2)))
    exact hK.comp hF
  change Measurable (fun w : ℝ × StationaryGammaSample ↦
    stationaryRoundedInitialWeight N w.1.toNNReal w.2.1 *
      stationaryRoundedRobinKernel N α t w.1.toNNReal y w.2.2)
  exact hA.mul hm

theorem measurable_stationaryContinuumIntegrand {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (y : ℝ≥0) :
    Measurable (Function.uncurry (fun x : ℝ ↦ stationaryContinuumIntegrand ht R x.toNNReal y)) := by
  let e (x : ℝ) : SHEEndpointDomain (Ici (0 : ℝ)) :=
    ⟨(((x.toNNReal : ℝ),0),((y : ℝ),t)),x.toNNReal.property,y.property,ht⟩
  have he : Continuous e :=
    (((continuous_subtypeVal.comp continuous_real_toNNReal).prodMk continuous_const).prodMk
      continuous_const).subtype_mk _
  let Ω := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  have hA : Measurable (fun w : ℝ × Ω ↦ brownianInitialWeight (-α) w.1.toNNReal w.2.1) := by
    change Measurable (Function.uncurry (brownianInitialWeight (-α)) ∘
      (fun w : ℝ × Ω ↦ (w.1.toNNReal,w.2.1)))
    exact (measurable_brownianInitialWeight (-α)).comp (measurable_fst.real_toNNReal.prodMk measurable_snd.fst)
  have hZ : Measurable (fun w : ℝ × Ω ↦ R.kernel (e w.1) w.2.2) :=
    mR.comp ((he.measurable.comp measurable_fst).prodMk measurable_snd.snd)
  exact hA.mul hZ

/-- The source omission has a Gaussian annealed mean bound after including
the independent stationary initial weight. -/
theorem eventually_stationaryRoundedIntegrand_mean (α : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ x y : ℝ≥0,
      let μ := (stationaryDiffusiveInitialLaw α N).prod (environmentLaw (latticeTheta N))
      let F := stationaryRoundedIntegrand N α t x y
      Integrable F μ ∧ (∫ z, ‖F z‖ ∂μ) ≤ D * exp (d(α)*(x : ℝ)-c*((x : ℝ)-y)^2) := by
  obtain ⟨D,c,hD,hc,hG⟩ := integral_roundedLogGammaPartition_le_gaussian α ht
  have hM := eventually_robinPartition_afterStart_mean_le α
    (show 0 < (t-0)/2 by linarith) (show 0 < t-0+1 by linarith)
  refine ⟨D,c,hD,hc,?_⟩
  filter_upwards [hG,hM,eventually_rounded_duration_window ht,
    eventually_stationaryRoundedInitialWeight_second α] with N hGN hMN hwin hA
  intro x y μ F
  let p := approximateEvenSite N (x,0)
  let q := approximateEvenSite N (y,t)
  let Q := stationaryRoundedInitialWeight N x
  let K := stationaryRoundedRobinKernel N α t x y
  have hmQ : Measurable Q := by
    change Measurable (Function.uncurry (stationaryRoundedInitialWeight N) ∘
      (Prod.mk x : (StationaryGammaEdge → ℝ) → ℝ≥0 × (StationaryGammaEdge → ℝ)))
    exact (measurable_stationaryRoundedInitialWeight N).comp measurable_prodMk_left
  have hq := integrable_norm_of_integral_sq_le (ρ := stationaryDiffusiveInitialLaw α N)
    (exp_nonneg (d(α)*(x : ℝ))) hmQ.aestronglyMeasurable (by
      rw [show exp (d(α)*(x : ℝ))^2 = exp (8*(|α|+1)*(x : ℝ)) by
        rw [pow_two,← exp_add]; congr 1; ring]
      simpa only [Real.norm_eq_abs,sq_abs] using hA x)
  obtain ⟨htime,hlow,hhigh⟩ := hwin (x : ℝ) (y : ℝ)
  obtain ⟨hpos,hKi,hKb⟩ := hMN p q htime hlow hhigh
    (position_approximateEvenSite_nonneg N x.property) (position_approximateEvenSite_nonneg N y.property)
  have hQ : Integrable Q (stationaryDiffusiveInitialLaw α N) :=
    (integrable_norm_iff hmQ.aestronglyMeasurable).mp hq.1
  refine ⟨hQ.mul_prod hKi,?_⟩
  have he : (fun z : StationaryGammaSample ↦ ‖F z‖) = fun z ↦ ‖Q z.1‖ * ‖K z.2‖ := by
    funext z
    exact norm_mul _ _
  rw [he,integral_prod_mul (fun a ↦ ‖Q a‖) (fun ω ↦ ‖K ω‖)]
  have hKnorm : (∫ ω, ‖K ω‖ ∂environmentLaw (latticeTheta N)) ≤ D*exp (-c*((x : ℝ)-y)^2) := by
    have heq : (fun ω ↦ ‖K ω‖) =ᵐ[environmentLaw (latticeTheta N)] K :=
      hpos.mono fun ω hω ↦ Real.norm_of_nonneg hω
    rw [integral_congr_ae heq]
    have hh := hGN WalkKind.reflected (x : ℝ) (y : ℝ) (Or.inr x.property) (Or.inr y.property)
    rw [show ((y : ℝ)-x)^2 = ((x : ℝ)-y)^2 by ring] at hh
    exact hKb.trans hh
  exact (mul_le_mul hq.2 hKnorm (integral_nonneg (fun _ ↦ norm_nonneg _)) (exp_nonneg _)).trans_eq (by
    rw [mul_left_comm,← exp_add,neg_mul,← sub_eq_add_neg])

/-- The continuum integrand has a matching Gaussian envelope in first
absolute moment, with independent Brownian and white-noise samples. -/
theorem stationaryContinuumIntegrand_mean {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∃ D c : ℝ, 0 ≤ D ∧ 0 < c ∧ ∀ x y : ℝ≥0,
      let F := stationaryContinuumIntegrand ht R x y
      Integrable F (brownianPathLaw.prod whiteNoiseLaw) ∧
      (∫ z, ‖F z‖ ∂brownianPathLaw.prod whiteNoiseLaw) ≤ D*exp (d(α)*(x : ℝ)-c*((x : ℝ)-y)^2) := by
  let C := sheKernelEnvelope (robinSHEKernelBound α t).constant t
  have hC : 0 ≤ C := sheKernelEnvelope_nonneg (robinSHEKernelBound α t).constant_nonneg t
  refine ⟨C*(sqrt (2*π*t))⁻¹,1/(2*t),by positivity,by positivity,?_⟩
  intro x y F
  let A := brownianInitialWeight (-α) x
  let Z := stationaryRobinSHEKernel ht R x y
  let f := brownianInitialL2 (-α) x
  let g := robinSHEKernel α 0 t x y ht
  have hA := coeFn_brownianInitialL2 (-α) x
  have hZ : (fun ω ↦ g ω) =ᵐ[whiteNoiseLaw] Z :=
    R.ae_eq ⟨(((x : ℝ),0),((y : ℝ),t)),x.property,y.property,ht⟩
  have normMean {Ω₀ : Type} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
      (q : Lp ℝ 2 μ) : (∫ z, ‖q z‖ ∂μ) ≤ ‖q‖ :=
    (integrable_norm_of_integral_sq_le (ρ := μ) (norm_nonneg q)
      (Lp.stronglyMeasurable q).aestronglyMeasurable ⟨by
        simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp q).integrable_sq,
        by rw [norm_sq_L2_eq_integral_sq]; simp only [Real.norm_eq_abs,sq_abs,le_refl]⟩).2
  have hiA : Integrable A brownianPathLaw := ((Lp.memLp f).integrable (by norm_num)).congr hA
  have hiZ : Integrable Z whiteNoiseLaw := ((Lp.memLp g).integrable (by norm_num)).congr hZ
  refine ⟨hiA.mul_prod hiZ,?_⟩
  have he : (fun z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ) ↦ ‖F z‖) = fun z ↦ ‖A z.1‖ * ‖Z z.2‖ := by
    funext z
    exact norm_mul _ _
  have hA' : (fun a ↦ ‖f a‖) =ᵐ[brownianPathLaw] fun a ↦ ‖A a‖ :=
    hA.mono fun _ h ↦ congrArg norm h
  have hZ' : (fun ω ↦ ‖g ω‖) =ᵐ[whiteNoiseLaw] fun ω ↦ ‖Z ω‖ :=
    hZ.mono fun _ h ↦ congrArg norm h
  rw [he,integral_prod_mul (fun a ↦ ‖A a‖) (fun ω ↦ ‖Z ω‖),
    ← integral_congr_ae hA', ← integral_congr_ae hZ']
  have hh := norm_sheChaosKernel_le (a := ((x : ℝ),0)) (b := ((y : ℝ),t)) (robinSHEKernelBound α (t-0)) ht
  change ‖g‖ ≤ sheKernelEnvelope (robinSHEKernelBound α (t-0)).constant (t-0) *
    heatKernel (t-0).toNNReal ((y : ℝ)-(x : ℝ)) at hh
  rw [sub_zero] at hh
  have hfD : ‖f‖ ≤ exp (d(α)*(x : ℝ)) := by
    rw [norm_brownianInitialL2]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ x.property
    linarith [le_abs_self α,abs_nonneg α]
  have hprod := mul_le_mul ((normMean f).trans hfD) ((normMean g).trans hh)
    (integral_nonneg fun _ ↦ norm_nonneg _) (exp_nonneg _)
  refine hprod.trans_eq ?_
  rw [heatKernel_apply,Real.coe_toNNReal _ ht.le]
  have hExp : -((y : ℝ)-x)^2/(2*t) = -(1/(2*t)*((x : ℝ)-y)^2) := by ring
  rw [hExp, Real.exp_sub, Real.exp_neg]
  simp only [div_eq_mul_inv,C]
  ring

/-- Coordinatewise Gaussian envelopes bound the spatial tail of the joint vector. -/
theorem vector_gaussian_tail {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (y : J → ℝ≥0) {F : ℝ → J → Ω → ℝ}
    (mF : ∀ j, Measurable (Function.uncurry fun x ↦ F x j))
    {D c drift : ℝ} (hc : 0 < c)
    (hF : ∀ x ≥ 0, ∀ j, Integrable (F x j) μ ∧
      (∫ ω, ‖F x j ω‖ ∂μ) ≤ D*exp (drift*x-c*(x-(y j : ℝ))^2)) (L : ℝ) (hL : 0 ≤ L) :
    let V (x : ℝ) (ω : Ω) := WithLp.toLp 2 (fun j ↦ F x j ω)
    let ρ := (volume : Measure ℝ).restrict (Ioi L)
    Integrable (Function.uncurry V) (ρ.prod μ) ∧
    (∫ ω, ‖∫ x, V x ω ∂ρ‖ ∂μ) ≤
      ∑ j, ∫ x in Ioi L, D*exp (drift*x-c*(x-(y j : ℝ))^2) := by
  intro V ρ
  let A (j : J) (x : ℝ) := D*exp (drift*x-c*(x-(y j : ℝ))^2)
  let H (x : ℝ) := ∑ j, A j x
  have hA (j : J) : Integrable (A j) ρ :=
    ((integrable_gaussian_with_drift c (y j) drift hc).const_mul D).integrableOn
  have hH : Integrable H ρ := integrable_finsetSum _ fun j _ ↦ hA j
  have hm : Measurable (Function.uncurry V) := by
    change Measurable ((MeasurableEquiv.toLp 2 (J → ℝ)) ∘
      (fun w : ℝ × Ω ↦ fun j ↦ (Function.uncurry fun x ↦ F x j) w))
    exact (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp (Measurable.of_eval mF)
  have hnorm (x : ℝ) (ω : Ω) : ‖V x ω‖ ≤ ∑ j, ‖F x j ω‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  have hbase (x : ℝ) (hx : 0 ≤ x) : Integrable (V x) μ ∧ (∫ ω, ‖V x ω‖ ∂μ) ≤ H x := by
    have hsum : Integrable (fun ω ↦ ∑ j, ‖F x j ω‖) μ :=
      integrable_finsetSum _ fun j _ ↦ (hF x hx j).1.norm
    have hi : Integrable (V x) μ :=
      hsum.mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall (hnorm x))
    refine ⟨hi,(integral_mono hi.norm hsum (hnorm x)).trans ?_⟩
    rw [integral_finsetSum _ (fun j _ ↦ (hF x hx j).1.norm)]
    exact Finset.sum_le_sum fun j _ ↦ (hF x hx j).2
  have hbase' : ∀ᵐ x ∂ρ, Integrable (V x) μ ∧ (∫ ω, ‖V x ω‖ ∂μ) ≤ H x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    exact hbase x (hL.trans (le_of_lt hx))
  obtain ⟨hi,hb⟩ := spatial_integral_mean_norm_le ρ μ hm (hbase'.mono fun _ h ↦ h.1) hH
    (hbase'.mono fun _ h ↦ h.2)
  exact ⟨hi,hb.trans_eq (integral_finsetSum _ fun j _ ↦ hA j)⟩

private theorem ae_integral_Ioi_sub_Ioc {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → Ω → E} (hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0:ℝ))).prod μ))
    {L : ℝ} (hL : 0 ≤ L) :
    (fun ω ↦ (∫ x in Ioi (0:ℝ), F x ω) - ∫ x in Ioc (0:ℝ) L, F x ω) =ᵐ[μ]
      fun ω ↦ ∫ x in Ioi L, F x ω := by
  filter_upwards [hF.prod_left_ae] with ω hω
  have hi : IntegrableOn (fun x ↦ F x ω) (Ioi (0:ℝ)) := hω
  rw [← Ioc_union_Ioi_eq_Ioi hL, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hL)), add_sub_cancel_left]

/-- Joint convergence of the stationary evolution from the entire initial
half-line. Exponential initial-profile growth is absorbed by the Gaussian
spatial envelopes on both the lattice and continuum sides. -/
theorem tendstoInDistribution_stationary_spatial_superposition {J : Type*} [Fintype J]
    (α : ℝ) {t : ℝ} (ht : 0 < t) (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω)) (y : J → ℝ≥0) :
    TendstoInDistribution (fun N z ↦ ∫ x in Ioi (0:ℝ),
      WithLp.toLp 2 (fun j ↦ stationaryRoundedIntegrand N α t x.toNNReal (y j) z)) atTop
      (fun z ↦ ∫ x in Ioi (0:ℝ), WithLp.toLp 2 (fun j ↦ stationaryContinuumIntegrand ht R x.toNNReal (y j) z))
      (fun N ↦ (stationaryDiffusiveInitialLaw α N).prod (environmentLaw (latticeTheta N)))
      (brownianPathLaw.prod whiteNoiseLaw) := by
  let μ N := (stationaryDiffusiveInitialLaw α N).prod (environmentLaw (latticeTheta N))
  let ν := brownianPathLaw.prod whiteNoiseLaw
  let U (N : ℕ) (x : ℝ) (z : StationaryGammaSample) :=
    WithLp.toLp 2 (fun j ↦ stationaryRoundedIntegrand N α t x.toNNReal (y j) z)
  let V (x : ℝ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    WithLp.toLp 2 (fun j ↦ stationaryContinuumIntegrand ht R x.toNNReal (y j) z)
  have mU (N : ℕ) : Measurable (Function.uncurry (U N)) := by
    change Measurable ((MeasurableEquiv.toLp 2 (J → ℝ)) ∘
      (fun w : ℝ × StationaryGammaSample ↦ fun j ↦ stationaryRoundedIntegrand N α t w.1.toNNReal (y j) w.2))
    exact (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp (Measurable.of_eval fun j ↦
      measurable_stationaryRoundedIntegrand N α t (y j))
  have mV : Measurable (Function.uncurry V) := by
    change Measurable ((MeasurableEquiv.toLp 2 (J → ℝ)) ∘
      (fun w : ℝ × (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) ↦ fun j ↦ stationaryContinuumIntegrand ht R w.1.toNNReal (y j) w.2))
    exact (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp (Measurable.of_eval fun j ↦
      measurable_stationaryContinuumIntegrand ht R mR (y j))
  obtain ⟨D,c,_,hc,hdisc⟩ := eventually_stationaryRoundedIntegrand_mean α ht
  obtain ⟨D',c',_,hc',hcont⟩ := stationaryContinuumIntegrand_mean ht R
  have hU : ∀ᶠ N in atTop, ∀ L ≥ 0,
      Integrable (Function.uncurry (U N)) ((volume.restrict (Ioi L)).prod (μ N)) ∧
      (∫ ω, ‖∫ x in Ioi L, U N x ω‖ ∂μ N) ≤
        ∑ j, ∫ x in Ioi L, D*exp (d(α)*x-c*(x-(y j : ℝ))^2) := by
    filter_upwards [hdisc] with N hN
    intro L hL
    exact vector_gaussian_tail (μ N) y (fun j ↦ measurable_stationaryRoundedIntegrand N α t (y j)) hc
      (fun x hx j ↦ by simpa only [Real.coe_toNNReal _ hx] using hN x.toNNReal (y j)) L hL
  have hV (L : ℝ) (hL : 0 ≤ L) :
      Integrable (Function.uncurry V) ((volume.restrict (Ioi L)).prod ν) ∧
      (∫ ω, ‖∫ x in Ioi L, V x ω‖ ∂ν) ≤
        ∑ j, ∫ x in Ioi L, D'*exp (d(α)*x-c'*(x-(y j : ℝ))^2) :=
    vector_gaussian_tail ν y (fun j ↦ measurable_stationaryContinuumIntegrand ht R mR (y j)) hc'
      (fun x hx j ↦ by simpa only [Real.coe_toNNReal _ hx] using hcont x.toNNReal (y j)) L hL
  have hsize (A r : ℝ) (hr : 0 < r) :
      Tendsto (fun m : ℕ ↦ ∑ j, ∫ x in Ioi (m : ℝ), A*exp (d(α)*x-r*(x-(y j : ℝ))^2))
        atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_gaussian_with_drift_tail A r (y j) d(α) hr
    simpa only [Finset.sum_const_zero] using h
  have hmeasU (N : ℕ) : AEMeasurable (fun ω ↦ ∫ x in Ioi (0:ℝ), U N x ω) (μ N) :=
    (mU N).stronglyMeasurable.integral_prod_left'.aemeasurable
  have hmeasV : AEMeasurable (fun ω ↦ ∫ x in Ioi (0:ℝ), V x ω) ν :=
    mV.stronglyMeasurable.integral_prod_left'.aemeasurable
  refine tendstoInDistribution_of_meanNorm_approximation hmeasU hmeasV fun ε hε ↦ ?_
  obtain ⟨M,hm,hu,hv⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((hsize D c hc).eventually_lt_const hε).and ((hsize D' c' hc').eventually_lt_const hε))).exists
  let L : ℝ := M
  have hL : 0 < L := by dsimp [L]; exact_mod_cast hm
  let X := Ioc (0:ℝ) L
  let ρ : Measure X := Measure.comap Subtype.val volume
  let _ : Nonempty X := ⟨⟨L,hL,le_rfl⟩⟩
  let _ : IsFiniteMeasure ρ := ⟨by
    change Measure.comap (Subtype.val : X → ℝ) volume univ < ⊤
    rw [(MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply]
    rw [Set.image_univ, Subtype.range_coe_subtype]
    change volume (Ioc (0:ℝ) L) < ⊤
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let x (u : X) := (u : ℝ).toNNReal
  have hwin := tendstoInDistribution_stationary_spatial_window ρ α ht R mR cR x
    (continuous_real_toNNReal.comp continuous_subtypeVal)
    (fun u ↦ Real.toNNReal_pos.mpr u.property.1)
    (fun u ↦ (Real.coe_toNNReal _ u.property.1.le).trans_le u.property.2) y
  refine ⟨fun N ω ↦ ∫ x in Ioc (0:ℝ) L, U N x ω, fun ω ↦ ∫ x in Ioc (0:ℝ) L, V x ω, ?_,?_,?_⟩
  · refine hwin.congr (fun N ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · change (∫ u : X, U N u.val z ∂Measure.comap Subtype.val volume) =
        ∫ x in Ioc (0:ℝ) L, U N x z
      exact integral_subtype_comap measurableSet_Ioc (fun x ↦ U N x z)
    · change (∫ u : X, V u.val z ∂Measure.comap Subtype.val volume) = ∫ x in Ioc (0:ℝ) L, V x z
      exact integral_subtype_comap measurableSet_Ioc (fun x ↦ V x z)
  · filter_upwards [hU] with N hN
    have hEq := (ae_integral_Ioi_sub_Ioc (μ N) (hN 0 le_rfl).1 hL.le).mono fun _ h ↦ congrArg norm h
    exact ⟨(hN L hL.le).1.integral_prod_right.norm.congr (Filter.EventuallyEq.symm hEq),
      (integral_congr_ae hEq).trans_le ((hN L hL.le).2.trans hu.le)⟩
  · have hEq := (ae_integral_Ioi_sub_Ioc ν (hV 0 le_rfl).1 hL.le).mono fun ω h ↦ by
      simpa only [norm_sub_rev] using congrArg norm h
    exact ⟨(hV L hL.le).1.integral_prod_right.norm.congr (Filter.EventuallyEq.symm hEq),
      (integral_congr_ae hEq).trans_le ((hV L hL.le).2.trans hv.le)⟩

end HalfSpaceKPZ.Polymer
