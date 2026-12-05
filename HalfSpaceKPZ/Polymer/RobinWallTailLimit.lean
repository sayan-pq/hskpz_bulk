module

public import HalfSpaceKPZ.Polymer.PolymerWindowTail
public import HalfSpaceKPZ.Polymer.StationaryRatioComparison

/-! # Intermediate disorder for the terminal tail of a Robin wall source -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The Robin lattice kernel from the wall, constant on even spatial cells. -/
@[expose] noncomputable def roundedRobinWallKernel (N : ℕ) (α t y : ℝ) : Environment → ℝ :=
  normalizedLogGammaPartition N .reflected α (approximateEvenSite N (0,0)) (approximateEvenSite N (y,t))

/-- The integrated terminal tail for the rounded lattice kernel. At a
cell boundary it represents an endpoint sum with the even mesh factor. -/
@[expose] noncomputable def roundedRobinWallTail (N : ℕ) (α t x : ℝ) (ω : Environment) : ℝ :=
  ∫ y in Ioi x, roundedRobinWallKernel N α t y ω

private theorem measurable_roundedRobinWallKernel (N : ℕ) (α t : ℝ) :
    Measurable (Function.uncurry (roundedRobinWallKernel N α t)) :=
  measurable_rounded_partition N .reflected α 0 t (x := fun _ : ℝ ↦ (0:ℝ)) (y := id)
    measurable_const measurable_id

private theorem eventually_roundedRobinWallKernel_gaussian {t : ℝ} (ht : 0 < t) (α : ℝ) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (S : Set ℝ),
      MeasurableSet S → S ⊆ Ici 0 →
      let μ := environmentLaw (latticeTheta N)
      let F := roundedRobinWallKernel N α t
      Integrable (Function.uncurry F) ((volume.restrict S).prod μ) ∧
        (∫ ω, ‖∫ y in S, F y ω‖ ∂μ) ≤ ∫ y in S, D*exp (-c*y^2) := by
  obtain ⟨D,c,hD,hc,hG⟩ := integral_roundedLogGammaPartition_le_gaussian α ht
  obtain ⟨K,_,hK⟩ := normalizedLogGammaPartition_moments_uniform α (half_pos ht) (show 0 < t+1 by linarith)
  have hθ : ∀ᶠ N : ℕ in atTop, 0 < latticeTheta N + α := by
    filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (-α)] with N hN
    change -α < sqrt (N : ℝ) at hN
    unfold latticeTheta
    linarith
  refine ⟨D,c,hD,hc,?_⟩
  filter_upwards [hG,hK,hθ,eventually_rounded_duration_window ht] with N hGN hKN hθN htime
  intro S mS hS μ F
  have hpoint (y : ℝ) (hy : 0 ≤ y) :
      Integrable (F y) μ ∧ (∫ ω, ‖F y ω‖ ∂μ) ≤ D*exp (-c*y^2) := by
    let p := approximateEvenSite N (0,0)
    let q := approximateEvenSite N (y,t)
    obtain ⟨hT,hlo,hhi⟩ := htime 0 y
    have hmom := (hKN .reflected p q hT (by simpa only [sub_zero] using hlo)
      (by simpa only [sub_zero] using hhi) (fun _ ↦
        ⟨position_approximateEvenSite_nonneg N le_rfl,position_approximateEvenSite_nonneg N hy⟩)).1
    refine ⟨((memLp_two_iff_integrable_sq_norm
      (measurable_normalizedLogGammaPartition N .reflected α p q).aestronglyMeasurable).mpr hmom).integrable (by norm_num),?_⟩
    have hn : (fun ω ↦ ‖F y ω‖) =ᵐ[μ] F y := by
      filter_upwards [normalizedLogGammaPartition_order hθN le_rfl p q] with ω hw
      exact Real.norm_of_nonneg (hw.1.trans hw.2.2.1)
    rw [integral_congr_ae hn]
    simpa only [sub_zero,F,roundedRobinWallKernel] using hGN .reflected 0 y (Or.inr le_rfl) (Or.inr hy)
  have hp : ∀ᵐ y ∂volume.restrict S, Integrable (F y) μ ∧
      (∫ ω, ‖F y ω‖ ∂μ) ≤ D*exp (-c*y^2) := by
    filter_upwards [ae_restrict_mem mS] with y hy
    exact hpoint y (hS hy)
  exact spatial_integral_mean_norm_le (volume.restrict S) μ (measurable_roundedRobinWallKernel N α t)
    (hp.mono fun _ h ↦ h.1) ((integrable_exp_neg_mul_sq hc).const_mul D).integrableOn
    (hp.mono fun _ h ↦ h.2)

private theorem tendstoInDistribution_robinWallWindow {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) {x L : ℝ} (hx : 0 ≤ x) :
    TendstoInDistribution (fun N ω ↦ ∫ y in Ioc x L, roundedRobinWallKernel N α t y ω) atTop
      (fun ω ↦ ∫ y in Ioc x L, stationaryRobinSHEKernel ht R 0 y.toNNReal ω)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let S : Set ℝ := Ioc x L
  let σ := (volume : Measure ℝ).restrict S
  let ρ := σ.map Real.toNNReal
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; finiteness⟩
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let a : ℝ≥0 → polymerWindowDomain .reflected := fun _ ↦ ⟨0,Or.inr le_rfl⟩
  let b : ℝ≥0 → polymerWindowDomain .reflected := fun y ↦ ⟨y,Or.inr y.property⟩
  have cb : Continuous b := continuous_subtypeVal.subtype_mk _
  obtain ⟨R',_,h⟩ := exists_tendstoInDistribution_logGamma_spatial_integral ρ .reflected α ht a b continuous_const cb
  let e (y : ℝ≥0) : SHEEndpointDomain (Ici (0:ℝ)) :=
    ⟨((0,0),((y : ℝ),t)),le_rfl,y.property,ht⟩
  have ce : Continuous e := (continuous_const.prodMk (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _
  have hEq : ∀ᵐ ω ∂whiteNoiseLaw, ∀ y : ℝ≥0, R'.kernel ⟨((0,0),((y : ℝ),t)),Or.inr le_rfl,Or.inr y.property,ht⟩ ω =
      R.kernel (e y) ω := by
    let e' (y : ℝ≥0) : SHEEndpointDomain (polymerWindowDomain .reflected) :=
      ⟨((0,0),((y : ℝ),t)),Or.inr le_rfl,Or.inr y.property,ht⟩
    have ce' : Continuous e' := (continuous_const.prodMk (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _
    apply ae_forall_eq_of_ae_continuous
    · exact R'.ae_continuous_and_holder.mono fun ω hω ↦ hω.1.comp ce'
    · exact R.ae_continuous_and_holder.mono fun ω hω ↦ hω.1.comp ce
    · intro y
      exact (R'.ae_eq (e' y)).symm.trans (R.ae_eq (e y))
  refine h.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) ?_
  · have hM : Measurable (fun y : ℝ≥0 ↦ roundedRobinWallKernel N α t y ω) := by
      change Measurable (Function.uncurry (roundedRobinWallKernel N α t) ∘ fun y : ℝ≥0 ↦ ((y : ℝ),ω))
      exact (measurable_roundedRobinWallKernel N α t).comp (measurable_subtypeVal.prodMk measurable_const)
    change (∫ y : ℝ≥0, roundedRobinWallKernel N α t y ω ∂ρ) = _
    rw [integral_map measurable_real_toNNReal.aemeasurable hM.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with y hy
    rw [Real.coe_toNNReal _ (hx.trans (le_of_lt hy.1))]
  · filter_upwards [hEq] with ω hω
    have hM : Measurable (fun y ↦ R.kernel (e y) ω) := mR.comp (ce.measurable.prodMk measurable_const)
    calc
      _ = ∫ y : ℝ≥0, R.kernel (e y) ω ∂ρ := integral_congr_ae (Eventually.of_forall hω)
      _ = _ := integral_map measurable_real_toNNReal.aemeasurable hM.aestronglyMeasurable

private theorem setIntegral_Ioi_split {f : ℝ → ℝ} {a L : ℝ} (h : a ≤ L)
    (hf : IntegrableOn f (Ioi a)) :
    (∫ y in Ioi a, f y) = (∫ y in Ioc a L, f y)+(∫ y in Ioi L, f y) := by
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi h)),Ioc_union_Ioi_eq_Ioi h]

/-- The wall-start Robin terminal tail converges with the exact lattice
rounding. The lower cutoffs may approach their target from below. -/
theorem tendstoInDistribution_roundedRobinWallTail_moving {α t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (xN : ℕ → ℝ)
    (hxN : Tendsto xN atTop (𝓝 x)) (hcut : ∀ᶠ N in atTop, 0 ≤ xN N ∧ xN N ≤ x) :
    TendstoInDistribution (fun N ↦ roundedRobinWallTail N α t (xN N)) atTop (robinWallTail ht R x)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  have mL N : Measurable (roundedRobinWallTail N α t (xN N)) :=
    (measurable_roundedRobinWallKernel N α t).stronglyMeasurable.integral_prod_left'.measurable
  refine tendstoInDistribution_of_meanNorm_approximation (fun N ↦ (mL N).aemeasurable)
    (measurable_robinWallTail ht R mR x).aemeasurable ?_
  obtain ⟨D,c,hD,hc,hF⟩ := eventually_roundedRobinWallKernel_gaussian ht α
  let G (y : ℝ) := D*exp (-c*y^2)
  let H (y : ℝ) := (robinSHEKernelBound α t).constant*heatKernel t.toNNReal y
  have hG : Integrable G := (integrable_exp_neg_mul_sq hc).const_mul D
  have hH' : H = fun y ↦ ((robinSHEKernelBound α t).constant*(sqrt (2*π*t))⁻¹)*exp (-(1/(2*t))*y^2) := by
    funext y
    change (robinSHEKernelBound α t).constant*heatKernel t.toNNReal y = _
    rw [heatKernel_apply,Real.coe_toNNReal _ ht.le]
    have hExp : -y^2/(2*t) = -(1/(2*t))*y^2 := by ring
    rw [hExp]
    ring
  have hGT : Tendsto (fun L : ℕ ↦ ∫ y in Ioi (L : ℝ), G y) atTop (𝓝 0) := by
    simpa only [G,zero_mul,zero_sub,sub_zero,neg_mul] using tendsto_gaussian_with_drift_tail D c 0 0 hc
  have hHT : Tendsto (fun L : ℕ ↦ ∫ y in Ioi (L : ℝ), H y) atTop (𝓝 0) := by
    rw [hH']
    simpa only [zero_mul,zero_sub,sub_zero,neg_mul] using tendsto_gaussian_with_drift_tail
      ((robinSHEKernelBound α t).constant*(sqrt (2*π*t))⁻¹) (1/(2*t)) 0 0 (by positivity)
  intro ε hε
  obtain ⟨L,hxL,hGL,hHL⟩ :=
    (show ∀ᶠ L : ℕ in atTop, x ≤ (L : ℝ) ∧ (∫ y in Ioi (L:ℝ), G y) < ε/2 ∧
      (∫ y in Ioi (L:ℝ), H y) < ε from by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x,
          hGT.eventually_lt_const (half_pos hε),hHT.eventually_lt_const hε] with L h₁ h₂ h₃
        exact ⟨h₁,h₂,h₃⟩).exists
  refine ⟨_,_,tendstoInDistribution_robinWallWindow ht R mR (L := L) hx,?_,?_⟩
  · have hsmall : Tendsto (fun N ↦ D*(x-xN N)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := x)).sub hxN
      simpa only [sub_self,mul_zero] using h.const_mul D
    filter_upwards [hF,hcut,hsmall.eventually_lt_const (half_pos hε)] with N hN hcutN hNsmall
    let μ := environmentLaw (latticeTheta N)
    let F := roundedRobinWallKernel N α t
    have hfull := (hN (Ioi (xN N)) measurableSet_Ioi (Ioi_subset_Ici hcutN.1)).1.prod_left_ae
    have hLow := hN (Ioc (xN N) x) measurableSet_Ioc
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ici hcutN.1))
    have hHigh := hN (Ioi (L:ℝ)) measurableSet_Ioi (Ioi_subset_Ici (hx.trans hxL))
    let A (ω : Environment) := ∫ y in Ioc (xN N) x, F y ω
    let B (ω : Environment) := ∫ y in Ioi (L:ℝ), F y ω
    have hsplit : (fun ω ↦ roundedRobinWallTail N α t (xN N) ω-
        ∫ y in Ioc x (L:ℝ), roundedRobinWallKernel N α t y ω) =ᵐ[μ] (A+B) := by
      filter_upwards [hfull] with ω hω
      change IntegrableOn (fun y ↦ F y ω) (Ioi (xN N)) at hω
      change (∫ y in Ioi (xN N), F y ω)-(∫ y in Ioc x (L:ℝ), F y ω) = A ω+B ω
      rw [setIntegral_Ioi_split hcutN.2 hω, setIntegral_Ioi_split hxL (hω.mono_set (Ioi_subset_Ioi hcutN.2))]
      unfold A B
      ring
    have hLow' : (∫ y in Ioc (xN N) x, G y) ≤ D*(x-xN N) := by
      calc
        _ ≤ ∫ _y in Ioc (xN N) x, D := by
          refine setIntegral_mono hG.integrableOn (integrableOn_const (by simp [Real.volume_Ioc])) fun y ↦ ?_
          exact mul_le_of_le_one_right hD.le (exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (sq_nonneg y)]))
        _ = _ := by rw [integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hcutN.2,smul_eq_mul,mul_comm]
    have hiA : Integrable A μ := hLow.1.integral_prod_right
    have hiB : Integrable B μ := hHigh.1.integral_prod_right
    have heNorm : (fun ω ↦ ‖roundedRobinWallTail N α t (xN N) ω-
        ∫ y in Ioc x (L:ℝ), roundedRobinWallKernel N α t y ω‖) =ᵐ[μ] fun ω ↦ ‖A ω+B ω‖ :=
      hsplit.mono fun _ h ↦ congrArg norm h
    refine ⟨(hiA.add hiB).norm.congr heNorm.symm,?_⟩
    rw [integral_congr_ae heNorm]
    calc
      _ ≤ ∫ ω, ‖A ω‖+‖B ω‖ ∂μ := integral_mono (hiA.add hiB).norm (hiA.norm.add hiB.norm) fun ω ↦ norm_add_le _ _
      _ = (∫ ω, ‖A ω‖ ∂μ)+(∫ ω, ‖B ω‖ ∂μ) := integral_add hiA.norm hiB.norm
      _ ≤ _ := by
        have h₁ := hLow.2.trans hLow'
        have h₂ := hHigh.2.trans hGL.le
        change (∫ ω, ‖A ω‖ ∂μ) ≤ _ at h₁
        change (∫ ω, ‖B ω‖ ∂μ) ≤ _ at h₂
        linarith
  · let F (y : ℝ) := stationaryRobinSHEKernel ht R 0 y.toNNReal
    have hfull := (integrable_robinWallTerminal_prod ht R mR measurableSet_Ioi (Ioi_subset_Ici hx)).1.prod_left_ae
    have htail := integrable_robinWallTerminal_prod ht R mR measurableSet_Ioi (Ioi_subset_Ici (hx.trans hxL))
    have he : (fun ω ↦ ‖(∫ y in Ioc x (L:ℝ), F y ω)-robinWallTail ht R x ω‖) =ᵐ[whiteNoiseLaw]
        fun ω ↦ ‖∫ y in Ioi (L:ℝ), F y ω‖ := by
      filter_upwards [hfull] with ω hw
      change IntegrableOn (fun y ↦ F y ω) (Ioi x) at hw
      change ‖(∫ y in Ioc x (L:ℝ), F y ω)-(∫ y in Ioi x, F y ω)‖ = _
      rw [setIntegral_Ioi_split hxL hw,sub_add_cancel_left,norm_neg]
    exact ⟨htail.1.integral_prod_right.norm.congr he.symm,(integral_congr_ae he).trans_le (htail.2.trans hHL.le)⟩

/-- The fixed-cutoff terminal-tail limit is a specialization of the moving
version, with the same white-noise space and continuous kernel. -/
theorem tendstoInDistribution_roundedRobinWallTail {α t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) :
    TendstoInDistribution (fun N ↦ roundedRobinWallTail N α t x) atTop (robinWallTail ht R x)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw :=
  tendstoInDistribution_roundedRobinWallTail_moving ht hx R mR (fun _ ↦ x) tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ ⟨hx,le_rfl⟩)

end HalfSpaceKPZ.Polymer
