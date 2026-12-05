module

public import HalfSpaceKPZ.Polymer.IndependentSpatialWindow
public import HalfSpaceKPZ.Polymer.StationarySourceLimit
public import HalfSpaceKPZ.Polymer.StationaryInitialLimit

/-! # Joint compact-window limits from stationary initial data -/

public section

open Filter MeasureTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The omitted-source kernel on the even lattice for evolution from time zero. -/
@[expose] noncomputable def stationaryRoundedRobinKernel (N : ℕ) (α t : ℝ)
    (x y : ℝ≥0) : Environment → ℝ :=
  normalizedRobinPartitionAfterStart N α (approximateEvenSite N (x,0)) (approximateEvenSite N (y,t))

/-- Evaluation of a continuous Robin kernel on the stationary time slice. -/
@[expose] noncomputable def stationaryRobinSHEKernel {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (x y : ℝ≥0) : (NoiseTests → ℝ) → ℝ :=
  R.kernel ⟨(((x : ℝ),0),((y : ℝ),t)),x.property,y.property,ht⟩

private theorem integrable_piLp_sq_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
    {f : J → Ω → ℝ} {C : ℝ}
    (h : ∀ j, Integrable (fun ω ↦ (f j ω)^2) μ ∧ (∫ ω, (f j ω)^2 ∂μ) ≤ C) :
    Integrable (fun ω ↦ ‖WithLp.toLp 2 (fun j ↦ f j ω)‖^2) μ ∧
    (∫ ω, ‖WithLp.toLp 2 (fun j ↦ f j ω)‖^2 ∂μ) ≤ (Fintype.card J : ℝ)*C := by
  have he (ω : Ω) : ‖WithLp.toLp 2 (fun j ↦ f j ω)‖^2 = ∑ j, (f j ω)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun j _ ↦ (h j).1,?_⟩
  rw [integral_finsetSum _ fun j _ ↦ (h j).1]
  exact (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (h j).2).trans_eq (by simp)

/-- Compact-window joint convergence for evolution from the independent
stationary lattice profile to evolution from Brownian initial data. -/
theorem tendstoInDistribution_stationary_spatial_window {X : Type u}
    [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [Nonempty X]
    (ρ : Measure X) [IsFiniteMeasure ρ] {J : Type*} [Fintype J] (α : ℝ) {t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω))
    (x : X → ℝ≥0) (cx : Continuous x) (hx : ∀ z, 0 < x z) {L : ℝ} (hL : ∀ z, (x z : ℝ) ≤ L)
    (y : J → ℝ≥0) :
    TendstoInDistribution (fun N z ↦ ∫ u, stationaryRoundedInitialWeight N (x u) z.1 •
      WithLp.toLp 2 (fun j ↦ stationaryRoundedRobinKernel N α t (x u) (y j) z.2) ∂ρ) atTop
      (fun z ↦ ∫ u, brownianInitialWeight (-α) (x u) z.1 •
        WithLp.toLp 2 (fun j ↦ stationaryRobinSHEKernel ht R (x u) (y j) z.2) ∂ρ)
      (fun N ↦ (stationaryDiffusiveInitialLaw α N).prod (environmentLaw (latticeTheta N)))
      (brownianPathLaw.prod whiteNoiseLaw) := by
  let K (N : ℕ) (u : X) (ω : Environment) := WithLp.toLp 2 (fun j ↦
    stationaryRoundedRobinKernel N α t (x u) (y j) ω)
  let H (u : X) (ω : NoiseTests → ℝ) := WithLp.toLp 2 (fun j ↦ stationaryRobinSHEKernel ht R (x u) (y j) ω)
  let e (u : X) (j : J) : SHEEndpointDomain (Ici (0 : ℝ)) :=
    ⟨(((x u : ℝ),0),((y j : ℝ),t)),(x u).property,(y j).property,ht⟩
  have ce (j : J) : Continuous (fun u ↦ e u j) :=
    ((((continuous_subtypeVal.comp cx).prodMk continuous_const).prodMk continuous_const).subtype_mk _)
  have hK (N : ℕ) : Measurable (Function.uncurry (K N)) := by
    have hm (j : J) : Measurable (fun z : X × Environment ↦
        stationaryRoundedRobinKernel N α t (x z.1) (y j) z.2) :=
      measurable_rounded_partition_of N 0 t (measurable_normalizedRobinPartitionAfterStart N α)
        (x := fun u ↦ (x u : ℝ)) (y := fun _ ↦ (y j : ℝ))
        (continuous_subtypeVal.comp cx).measurable measurable_const
    change Measurable ((MeasurableEquiv.toLp 2 (J → ℝ)) ∘ fun z : X × Environment ↦
      fun j ↦ stationaryRoundedRobinKernel N α t (x z.1) (y j) z.2)
    exact (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp (Measurable.of_eval hm)
  have hH : Measurable (Function.uncurry H) := by
    have hm (j : J) : Measurable (fun z : X × (NoiseTests → ℝ) ↦ R.kernel (e z.1 j) z.2) :=
      mR.comp (((ce j).measurable.comp measurable_fst).prodMk measurable_snd)
    change Measurable ((MeasurableEquiv.toLp 2 (J → ℝ)) ∘ fun z : X × (NoiseTests → ℝ) ↦
      fun j ↦ R.kernel (e z.1 j) z.2)
    exact (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp (Measurable.of_eval hm)
  have cH : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun u ↦ H u ω) := by
    filter_upwards [cR] with ω hω
    exact (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).comp
      (continuous_pi fun j ↦ hω.comp (ce j))
  have hfd (I : Type u) [Fintype I] (z : I → X) :
      TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun i ↦ K N (z i) ω)) atTop
        (fun ω ↦ WithLp.toLp 2 (fun i ↦ H (z i) ω))
        (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
    let F (v : PiLp 2 (fun _ : I × J ↦ ℝ)) := WithLp.toLp 2 (fun i ↦
      WithLp.toLp 2 (fun j ↦ v (i,j)))
    have cF : Continuous F := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (i,j)))
    have h := (tendstoInDistribution_robinAfterStart_joint α ht (fun i : I × J ↦ x (z i.1))
      (fun i ↦ y i.2) (fun i ↦ hx (z i.1))).continuous_comp cF
    refine h.congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_all.mpr (fun i : I × J ↦ R.ae_eq (e (z i.1) i.2))] with ω hω
    exact congrArg (WithLp.toLp 2) (funext fun i ↦ congrArg (WithLp.toLp 2) (funext fun j ↦ hω (i,j)))
  obtain ⟨A,hA,hArow⟩ := eventually_robinPartition_afterStart_moments α
    (show 0 < (t-0)/2 by linarith) (show 0 < t-0+1 by linarith)
  let B := sheKernelEnvelope (robinSHEKernelBound α t).constant t * heatKernel t.toNNReal 0
  have hEnv := sheKernelEnvelope_nonneg (robinSHEKernelBound α t).constant_nonneg t
  have hsH (u : X) (j : J) :
      Integrable (fun ω ↦ (stationaryRobinSHEKernel ht R (x u) (y j) ω)^2) whiteNoiseLaw ∧
      (∫ ω, (stationaryRobinSHEKernel ht R (x u) (y j) ω)^2 ∂whiteNoiseLaw) ≤ B^2 := by
    let Q := robinSHEKernel α 0 t (x u) (y j) ht
    have hlp : ‖Q‖ ≤ B := by
      have h := norm_sheChaosKernel_le (a := ((x u : ℝ),0)) (b := ((y j : ℝ),t))
        (robinSHEKernelBound α (t-0)) ht
      change ‖Q‖ ≤ sheKernelEnvelope (robinSHEKernelBound α (t-0)).constant (t-0) *
        heatKernel (t-0).toNNReal ((y j : ℝ)-(x u : ℝ)) at h
      rw [sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero _ _) hEnv)
    have he : (fun ω ↦ (Q ω)^2) =ᵐ[whiteNoiseLaw] fun ω ↦
        (stationaryRobinSHEKernel ht R (x u) (y j) ω)^2 :=
      (R.ae_eq (e u j)).mono fun _ h ↦ congrArg (· ^ 2) h
    refine ⟨(Lp.memLp Q).integrable_sq.congr he,?_⟩
    rw [← integral_congr_ae he, ← norm_sq_L2_eq_integral_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hlp 2
  let C := exp (8*(|α|+1)*L)
  let D := max ((Fintype.card J : ℝ)*A) ((Fintype.card J : ℝ)*B^2)
  refine tendstoInDistribution_independent_spatial_integral ρ
    (A := fun N u ↦ stationaryRoundedInitialWeight N (x u))
    (A' := fun u ↦ brownianInitialWeight (-α) (x u)) (B := K) (B' := H) ?_ ?_ hK hH ?_ cH
    (fun _ _ z ↦ tendstoInDistribution_stationaryRoundedInitialWeight α (x ∘ z)) hfd
    (show 0 ≤ C by positivity) (show 0 ≤ D by positivity) ?_ ?_ ?_ ?_
  · intro N
    change Measurable ((Function.uncurry (stationaryRoundedInitialWeight N)) ∘
      (fun z : X × (StationaryGammaEdge → ℝ) ↦ (x z.1,z.2)))
    exact (measurable_stationaryRoundedInitialWeight N).comp
      ((cx.measurable.comp measurable_fst).prodMk measurable_snd)
  · change Measurable ((Function.uncurry (brownianInitialWeight (-α))) ∘
      (fun z : X × C(ℝ≥0,ℝ) ↦ (x z.1,z.2)))
    exact (measurable_brownianInitialWeight (-α)).comp
      ((cx.measurable.comp measurable_fst).prodMk measurable_snd)
  · exact Eventually.of_forall fun p ↦ continuous_exp.comp
      (((ContinuousMap.continuous p).comp cx).sub ((continuous_subtypeVal.comp cx).const_mul _))
  · filter_upwards [eventually_stationaryRoundedInitialWeight_second α] with N hN
    intro u
    simpa only [Real.norm_eq_abs,sq_abs] using (hN (x u)).imp_right (fun h ↦
      h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hL u) (by positivity))))
  · intro u
    have he := (coeFn_brownianInitialL2 (-α) (x u)).mono fun _ h ↦ congrArg (· ^ 2) h
    simp only [Real.norm_eq_abs,sq_abs]
    refine ⟨(memLp_brownianInitialWeight (-α) (x u)).integrable_sq,?_⟩
    rw [← integral_congr_ae he,← norm_sq_L2_eq_integral_sq, norm_brownianInitialL2,
      pow_two,← exp_add]
    apply exp_le_exp.mpr
    have hx₀ : 0 ≤ (x u : ℝ) := (x u).property
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self α) hx₀
    have h₂ := mul_le_mul_of_nonneg_left (hL u) (show 0 ≤ 8*(|α|+1) by positivity)
    nlinarith [mul_nonneg (abs_nonneg α) hx₀]
  · filter_upwards [hArow,eventually_rounded_duration_window ht] with N hAN hTN
    intro u
    apply (integrable_piLp_sq_le (C := A) fun j : J ↦ ?_).imp_right
      (fun h ↦ h.trans (le_max_left _ _))
    let p := approximateEvenSite N (((x u : ℝ)),0)
    let q := approximateEvenSite N (((y j : ℝ)),t)
    obtain ⟨htime,hlow,hhigh⟩ := hTN (x u).val (y j).val
    obtain ⟨hi,hb,_⟩ := hAN p q htime hlow hhigh
      (position_approximateEvenSite_nonneg N (x u).property) (position_approximateEvenSite_nonneg N (y j).property)
    exact ⟨hi,hb⟩
  · intro u
    exact (integrable_piLp_sq_le (hsH u)).imp_right (fun h ↦ h.trans (le_max_right _ _))

end HalfSpaceKPZ.Polymer
