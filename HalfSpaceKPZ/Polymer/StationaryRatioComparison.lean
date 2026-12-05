module

public import HalfSpaceKPZ.Polymer.StationaryRatioLimit
public import HalfSpaceKPZ.Polymer.RobinTotalPositivity
import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # Stationary comparison of Robin point and integrated kernels -/

public section

open Filter MeasureTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem measurable_robinWallTerminal {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) :
    Measurable (Function.uncurry (fun y : ℝ ↦ stationaryRobinSHEKernel ht R 0 y.toNNReal)) := by
  let e (y : ℝ) : SHEEndpointDomain (Ici (0 : ℝ)) :=
    ⟨((0,0),((y.toNNReal : ℝ),t)),le_rfl,y.toNNReal.property,ht⟩
  have he : Continuous e :=
    (continuous_const.prodMk ((continuous_subtypeVal.comp continuous_real_toNNReal).prodMk
      continuous_const)).subtype_mk _
  exact mR.comp ((he.measurable.comp measurable_fst).prodMk measurable_snd)

/-- The annealed heat-kernel bound controls the absolute first moment of
the integrated Robin wall kernel over any positive terminal set. -/
theorem integrable_robinWallTerminal_prod {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) {S : Set ℝ}
    (mS : MeasurableSet S) (hS : S ⊆ Ici 0) :
    let K := fun y : ℝ ↦ stationaryRobinSHEKernel ht R 0 y.toNNReal
    Integrable (Function.uncurry K) ((volume.restrict S).prod whiteNoiseLaw) ∧
      (∫ ω, ‖∫ y in S, K y ω‖ ∂whiteNoiseLaw) ≤
        ∫ y in S, (robinSHEKernelBound α t).constant*heatKernel t.toNNReal y := by
  intro K
  let ρ := (volume : Measure ℝ).restrict S
  let C := (robinSHEKernelBound α t).constant
  let G (y : ℝ) := C*heatKernel t.toNNReal y
  have hG : Integrable G ρ := ((integrable_heatKernel t.toNNReal).const_mul C).integrableOn
  have hR := ContinuousSHEVersion.ae_pos_robin α R
  have hK (y : ℝ) (hy : 0 ≤ y) : Integrable (K y) whiteNoiseLaw ∧ (∫ ω, ‖K y ω‖ ∂whiteNoiseLaw) ≤ G y := by
    let q := robinSHEKernel α 0 t 0 y.toNNReal ht
    let e : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨((0,0),((y.toNNReal : ℝ),t)),le_rfl,y.toNNReal.property,ht⟩
    have he : (fun ω ↦ q ω) =ᵐ[whiteNoiseLaw] K y := R.ae_eq e
    have hp : (fun ω ↦ ‖K y ω‖) =ᵐ[whiteNoiseLaw] K y :=
      hR.mono fun ω hw ↦ Real.norm_of_nonneg (hw e).le
    refine ⟨((Lp.memLp q).integrable (by norm_num)).congr he,?_⟩
    have hb := (robinSHEKernelBound α t).le_mul_full t 0 y ht le_rfl
    rw [integral_congr_ae hp,← integral_congr_ae he]
    change (∫ ω, robinSHEKernel α 0 t 0 y.toNNReal ht ω ∂whiteNoiseLaw) ≤ _
    rw [integral_robinSHEKernel,sub_zero]
    have hEq : halfLineChainKernel (robinHeatKernel α) t 0 y = robinHeatKernel α t.toNNReal 0 y.toNNReal := by
      rw [halfLineChainKernel,ite_eq_left ⟨le_rfl,hy⟩,Real.toNNReal_zero]
    rw [hEq,fullChainKernel,sub_zero] at hb
    exact hb
  have hAE : ∀ᵐ y ∂ρ, Integrable (K y) whiteNoiseLaw ∧ (∫ ω, ‖K y ω‖ ∂whiteNoiseLaw) ≤ G y := by
    filter_upwards [ae_restrict_mem mS] with y hy
    exact hK y (hS hy)
  exact spatial_integral_mean_norm_le ρ whiteNoiseLaw (measurable_robinWallTerminal ht R mR)
    (hAE.mono fun _ h ↦ h.1) hG (hAE.mono fun _ h ↦ h.2)

theorem ae_integrableOn_robinWallTerminal {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) :
    ∀ᵐ ω ∂whiteNoiseLaw, IntegrableOn (fun y : ℝ ↦ stationaryRobinSHEKernel ht R 0 y.toNNReal ω)
      (Ioi (0:ℝ)) :=
  (integrable_robinWallTerminal_prod ht R mR measurableSet_Ioi Ioi_subset_Ici_self).1.prod_left_ae

private theorem ae_stationaryRatio_point_comparison {b t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (x y : ℝ≥0) :
    ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw,
      let P := fun u ↦ stationarySHEPartition ht R u z
      let K := fun u ↦ stationaryRobinSHEKernel ht R 0 u z.2
      (x ≤ y → K y ≤ K x*(P y / P x)) ∧ (y ≤ x → K x*(P y / P x) ≤ K y) := by
  filter_upwards [ae_integrableOn_stationaryContinuumIntegrand ht R mR x,
    ae_integrableOn_stationaryContinuumIntegrand ht R mR y,ae_stationarySHEPartition_pos ht R mR x,
    Measure.quasiMeasurePreserving_snd.ae (ae_continuousSHEVersion_robin_totalPositive₂ (-b) R)]
    with z hx hy hPx hTP
  let g := fun u : ℝ≥0 ↦ brownianInitialWeight (-(-b)) u z.1
  let K := fun u v : ℝ≥0 ↦ stationaryRobinSHEKernel ht R u v z.2
  let ρ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let μ := ρ.map Real.toNNReal
  have hu (v : ℝ≥0) : Measurable (fun u ↦ g u*K u v) := by
    let e (u : ℝ≥0) : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(((u : ℝ),0),((v : ℝ),t)),u.property,v.property,ht⟩
    have me : Measurable e := ((measurable_subtypeVal.prodMk measurable_const).prodMk measurable_const).subtype_mk
    have mg : Measurable g := by
      change Measurable (Function.uncurry (brownianInitialWeight (-(-b))) ∘
        fun u : ℝ≥0 ↦ (u,z.1))
      exact (measurable_brownianInitialWeight (-(-b))).comp (measurable_id.prodMk measurable_const)
    exact mg.mul (mR.comp (me.prodMk measurable_const))
  have hm (v : ℝ≥0) : (∫ u, g u*K u v ∂μ) = stationarySHEPartition ht R v z := by
    change (∫ u, g u*K u v ∂ρ.map Real.toNNReal) = ∫ y, g y.toNNReal*K y.toNNReal v ∂ρ
    exact integral_map measurable_real_toNNReal.aemeasurable (hu v).aestronglyMeasurable
  have hi (v : ℝ≥0) (hv : IntegrableOn (fun y : ℝ ↦ stationaryContinuumIntegrand ht R y.toNNReal v z)
      (Ioi (0:ℝ)) (volume : Measure ℝ)) : Integrable (fun u ↦ g u*K u v) μ := by
    change Integrable ((fun u ↦ g u*K u v) ∘ Real.toNNReal) ρ at hv
    exact (integrable_map_measure (hu v).aestronglyMeasurable measurable_real_toNNReal.aemeasurable).mpr hv
  have h := initialIntegral_ratio_of_totalPositive K g μ (fun _ ↦ exp_nonneg _) (hi x hx) (hi y hy)
    (fun u a b hab ↦ by
      have h := hTP 0 t ht 0 u a b (by positivity) hab
      change K 0 b*K u a ≤ K 0 a*K u b at h
      exact (mul_comm _ _).trans_le h) (by rw [hm]; exact hPx)
  dsimp only at h ⊢
  simpa only [hm] using h

/-- The integrated inequalities (3.23) and (3.24) for the stationary
Robin profile and its point-source kernel. -/
theorem ae_stationaryRatio_integral_comparison {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω))
    (x : ℝ≥0) {L : ℝ} (hL : L ≤ x) :
    ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw,
      let P := fun y ↦ stationarySHEPartition ht R y z
      let K := fun y ↦ stationaryRobinSHEKernel ht R 0 y z.2
      (∫ y in Ioi (x : ℝ), K y.toNNReal) ≤ K x * (∫ y in Ioi (x : ℝ), P y.toNNReal/P x) ∧
      K x * (∫ y in Ioc ((x : ℝ)-L) (x : ℝ), P y.toNNReal/P x) ≤ ∫ y in Ioi ((x : ℝ)-L), K y.toNNReal := by
  let Ω := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  let μ := brownianPathLaw.prod whiteNoiseLaw
  let Z (y : ℝ) (z : Ω) := stationaryRobinSHEKernel ht R 0 y.toNNReal z.2
  let A (y : ℝ) (z : Ω) := stationarySHEPartition ht R y.toNNReal z / stationarySHEPartition ht R x z
  let V (y : ℝ) (z : Ω) := stationaryRobinSHEKernel ht R 0 x z.2 * A y z
  have mZ : Measurable (Function.uncurry Z) :=
    (measurable_robinWallTerminal ht R mR).comp (measurable_fst.prodMk measurable_snd.snd)
  have mV : Measurable (Function.uncurry V) := by
    have mP := measurable_stationarySHEPartition ht R mR
    have h₁ : Measurable (fun w : ℝ × Ω ↦ stationaryRobinSHEKernel ht R 0 x w.2.2) := by
      have h₀ : Measurable (fun ω ↦ stationaryRobinSHEKernel ht R 0 x.toReal.toNNReal ω) :=
        (measurable_robinWallTerminal ht R mR).comp (measurable_prodMk_left (x := (x : ℝ)))
      change Measurable ((fun ω ↦ stationaryRobinSHEKernel ht R 0 x ω) ∘ (fun w : ℝ × Ω ↦ w.2.2))
      simp only [Real.toNNReal_coe] at h₀
      exact h₀.comp measurable_snd.snd
    have h₂ : Measurable (Function.uncurry A) :=
      (mP.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)).div
        (mP.comp (measurable_const.prodMk measurable_snd))
    exact h₁.mul h₂
  have hR : ∀ᵐ z ∂μ, ∀ᵐ y ∂volume.restrict (Ioi (x : ℝ)), Z y z ≤ V y z := by
    have hm : MeasurableSet {w : ℝ × Ω | Z w.1 w.2 ≤ V w.1 w.2} := measurableSet_le mZ mV
    apply (Measure.ae_ae_comm hm).mp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy₀ : 0 ≤ y := x.property.trans (le_of_lt hy)
    have hxy : x ≤ y.toNNReal := by
      exact_mod_cast (show (x : ℝ) ≤ (y.toNNReal : ℝ) by rw [Real.coe_toNNReal _ hy₀]; exact le_of_lt hy)
    exact (ae_stationaryRatio_point_comparison ht R mR x y.toNNReal).mono fun _ h ↦ h.1 hxy
  have hL' : ∀ᵐ z ∂μ, ∀ᵐ y ∂volume.restrict (Ioc ((x : ℝ)-L) (x : ℝ)), V y z ≤ Z y z := by
    have hm : MeasurableSet {w : ℝ × Ω | V w.1 w.2 ≤ Z w.1 w.2} := measurableSet_le mV mZ
    apply (Measure.ae_ae_comm hm).mp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hyx := Real.toNNReal_le_iff_le_coe.mpr hy.2
    exact (ae_stationaryRatio_point_comparison ht R mR x y.toNNReal).mono fun _ h ↦ h.2 hyx
  filter_upwards [hR,hL',Measure.quasiMeasurePreserving_snd.ae (ae_integrableOn_robinWallTerminal ht R mR),
    ae_integrableOn_stationaryRatio hb ht R mR cR x,Measure.quasiMeasurePreserving_snd.ae
      (ContinuousSHEVersion.ae_pos_robin (-b) R)] with z hr hl hZ hA hZpos
  have hRight : Ioi (x : ℝ) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi x.property
  have hxL : 0 ≤ (x : ℝ)-L := sub_nonneg.mpr hL
  have hLeft : Ioc ((x : ℝ)-L) (x : ℝ) ⊆ Ioi (0:ℝ) := fun y hy ↦ hxL.trans_lt hy.1
  have hTail : Ioi ((x : ℝ)-L) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hxL
  have hV (A : Set ℝ) (h : A ⊆ Ioi (0:ℝ)) : IntegrableOn (fun y ↦ V y z) A :=
    (hA.mono_set h).const_mul _
  dsimp only
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae (hZ.mono_set hRight) (hV _ hRight) hr
  · rw [← integral_const_mul]
    exact (integral_mono_ae (hV _ hLeft) (hZ.mono_set hLeft) hl).trans
      (setIntegral_mono_set (hZ.mono_set hTail) (Eventually.of_forall fun y ↦ (hZpos
        ⟨((0,0),((y.toNNReal : ℝ),t)),le_rfl,y.toNNReal.property,ht⟩).le) (Eventually.of_forall Ioc_subset_Ioi_self))

/-- The integrated Robin point-source kernel at the wall, restricted to
terminal positions above the specified cutoff. -/
@[expose] noncomputable def robinWallTail {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (x : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  ∫ y in Ioi x, stationaryRobinSHEKernel ht R 0 y.toNNReal ω

theorem measurable_robinWallTail {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (x : ℝ) : Measurable (robinWallTail ht R x) := by
  have hm : StronglyMeasurable (robinWallTail ht R x) :=
    (measurable_robinWallTerminal ht R mR).stronglyMeasurable.integral_prod_left'
  exact hm.measurable

theorem ae_robinWallTail_pos {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < robinWallTail ht R x ω := by
  filter_upwards [ae_integrableOn_robinWallTerminal ht R mR,
    ContinuousSHEVersion.ae_pos_robin α R] with ω hi hp
  let f (y : ℝ) := stationaryRobinSHEKernel ht R 0 y.toNNReal ω
  have hpos (y : ℝ) : 0 < f y :=
    hp ⟨((0,0),((y.toNNReal : ℝ),t)),le_rfl,y.toNNReal.property,ht⟩
  have hsupport : Function.support f = univ := eq_univ_of_forall fun y ↦ (hpos y).ne'
  exact (integral_pos_iff_support_of_nonneg (fun y ↦ (hpos y).le) (hi.mono_set (Ioi_subset_Ioi hx))).mpr (by
    rw [hsupport,Measure.restrict_apply_univ,Real.volume_Ioi]
    exact zero_lt_one.trans_le le_top)

private theorem ae_brownianRightRatio_pos {b : ℝ} (hb : 0 < b) :
    ∀ᵐ p ∂brownianPathLaw, 0 < brownianRightRatio b p := by
  filter_upwards [ae_brownianDriftPath_le_sup (show 0 < b/2 by positivity)] with p hp
  obtain ⟨M,hM⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).image
    (p.continuous.comp continuous_real_toNNReal).abs).bddAbove
  have hm (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |p x.toNNReal| ≤ M := hM (mem_image_of_mem _ hx)
  exact (mul_pos (stationaryRatioWindow_pos hb) (exp_pos _)).trans_le
    (brownian_negative_drift_integral_bounds p hb hm hp).2.1

private theorem brownianLeftRatio_pos {b : ℝ} (hb : 0 < b) (p : C(ℝ≥0,ℝ)) :
    0 < brownianLeftRatio b (stationaryRatioWindow b) p := by
  obtain ⟨M,hM⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).image
    (p.continuous.comp continuous_real_toNNReal).abs).bddAbove
  have hm (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |p x.toNNReal| ≤ M := hM (mem_image_of_mem _ hx)
  exact (mul_pos (stationaryRatioWindow_pos hb) (exp_pos _)).trans_le
    (brownian_positive_drift_window_bounds p hb hm).2.1

/-- The point height lies between the logs of the two integrated wall
kernels after removing the respective log ratios. -/
theorem ae_stationaryRatio_log_comparison {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω))
    (x : ℝ≥0) (hx : stationaryRatioWindow b ≤ x) :
    ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw,
      let L := stationaryRatioWindow b
      let P := fun y ↦ stationarySHEPartition ht R y z
      let K := stationaryRobinSHEKernel ht R 0 x z.2
      log (robinWallTail ht R x z.2) - log (∫ y in Ioi (x : ℝ), P y.toNNReal / P x) ≤ log K ∧
      log K ≤ log (robinWallTail ht R ((x : ℝ)-L) z.2) -
        log (∫ y in Ioc ((x : ℝ)-L) (x : ℝ), P y.toNNReal / P x) := by
  let L := stationaryRatioWindow b
  let A (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := ∫ y in Ioi (x : ℝ),
    stationarySHEPartition ht R y.toNNReal z / stationarySHEPartition ht R x z
  let B (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := ∫ y in Ioc ((x : ℝ)-L) (x : ℝ),
    stationarySHEPartition ht R y.toNNReal z / stationarySHEPartition ht R x z
  obtain ⟨hA,hB⟩ := stationaryRatio_integral_laws b ht R mR cR x (stationaryRatioWindow_pos hb).le hx
  have hApos : ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw, 0 < A z := by
    apply (ae_map_iff hA.aemeasurable measurableSet_Ioi).mp
    rw [hA.map_eq]
    exact (ae_map_iff (measurable_brownianRightRatio b).aemeasurable measurableSet_Ioi).mpr
      (ae_brownianRightRatio_pos hb)
  have hBpos : ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw, 0 < B z := by
    apply (ae_map_iff hB.aemeasurable measurableSet_Ioi).mp
    rw [hB.map_eq]
    exact (ae_map_iff (measurable_brownianLeftRatio b L).aemeasurable measurableSet_Ioi).mpr
      (Eventually.of_forall (brownianLeftRatio_pos hb))
  filter_upwards [ae_stationaryRatio_integral_comparison hb ht R mR cR x hx,
    Measure.quasiMeasurePreserving_snd.ae (ae_robinWallTail_pos ht R mR x.property),
    Measure.quasiMeasurePreserving_snd.ae (ContinuousSHEVersion.ae_pos_robin (-b) R),hApos,hBpos]
    with z hcmp hr hk ha hb'
  let k := stationaryRobinSHEKernel ht R 0 x z.2
  have hk₀ : 0 < k := hk ⟨((0,0),((x : ℝ),t)),le_rfl,x.property,ht⟩
  have he₁ := log_le_log hr hcmp.1
  have he₂ := log_le_log (mul_pos hk₀ hb') hcmp.2
  change log (robinWallTail ht R x z.2) ≤ log (k*A z) at he₁
  change log (k*B z) ≤ log (robinWallTail ht R ((x : ℝ)-L) z.2) at he₂
  rw [log_mul hk₀.ne' ha.ne'] at he₁
  rw [log_mul hk₀.ne' hb'.ne'] at he₂
  exact ⟨by linarith,by linarith⟩

end HalfSpaceKPZ.Polymer
