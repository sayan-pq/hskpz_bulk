module

public import HalfSpaceKPZ.Polymer.StationarySuperposition
public import HalfSpaceKPZ.Polymer.AlmostSureContinuousMapping
import HalfSpaceKPZ.Probability.SHEContinuousPositivity
import HalfSpaceKPZ.Probability.BrownianContinuous
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Brownian stationarity for the Robin stochastic heat equation -/

public section

open Filter MeasureTheory Set Real
open ProbabilityTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The Robin SHE started from an independent exponential Brownian profile
with drift equal to the Robin parameter. -/
@[expose] noncomputable def stationarySHEPartition {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (y : ℝ≥0)
    (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) : ℝ :=
  ∫ x in Ioi (0:ℝ), stationaryContinuumIntegrand ht R x.toNNReal y z

/-- The stationary superposition is jointly measurable in the terminal
position and the independent initial profile and noise. -/
theorem measurable_stationarySHEPartition {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) :
    Measurable (Function.uncurry (stationarySHEPartition ht R)) := by
  let Ω := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  let e (q : ℝ × ℝ≥0) : SHEEndpointDomain (Ici (0 : ℝ)) :=
    ⟨(((q.1.toNNReal : ℝ),0),((q.2 : ℝ),t)),q.1.toNNReal.property,q.2.property,ht⟩
  have ce : Continuous e :=
    ((((continuous_subtypeVal.comp (continuous_real_toNNReal.comp continuous_fst)).prodMk continuous_const).prodMk
      ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_const))).subtype_mk _
  let H (z : ℝ × (ℝ≥0 × Ω)) := stationaryContinuumIntegrand ht R z.1.toNNReal z.2.1 z.2.2
  have hH : Measurable H := by
    have hA : Measurable (Function.uncurry (brownianInitialWeight (-α)) ∘
        (fun z : ℝ × (ℝ≥0 × Ω) ↦ (z.1.toNNReal,z.2.2.1))) :=
      (measurable_brownianInitialWeight (-α)).comp
        (measurable_fst.real_toNNReal.prodMk measurable_snd.snd.fst)
    have hZ : Measurable (Function.uncurry R.kernel ∘
        (fun z : ℝ × (ℝ≥0 × Ω) ↦ (e (z.1,z.2.1),z.2.2.2))) :=
      mR.comp ((ce.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd.snd)
    exact hA.mul hZ
  exact hH.stronglyMeasurable.integral_prod_left'.measurable

theorem ae_integrableOn_stationaryContinuumIntegrand {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (y : ℝ≥0) :
    ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw, IntegrableOn
      (fun x : ℝ ↦ stationaryContinuumIntegrand ht R x.toNNReal y z) (Ioi (0:ℝ)) := by
  let ν := brownianPathLaw.prod whiteNoiseLaw
  let ρ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let F (x : ℝ) := stationaryContinuumIntegrand ht R x.toNNReal y
  obtain ⟨D,c,_,hc,h⟩ := stationaryContinuumIntegrand_mean ht R
  let G (x : ℝ) := D*exp (4*(|α|+1)*x-c*(x-(y : ℝ))^2)
  have hG : Integrable G ρ := ((integrable_gaussian_with_drift c y (4*(|α|+1)) hc).const_mul D).integrableOn
  have hp : ∀ᵐ x ∂ρ, Integrable (F x) ν ∧ (∫ z, ‖F x z‖ ∂ν) ≤ G x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [F,G,Real.coe_toNNReal _ (le_of_lt hx)] using h x.toNNReal y
  have hi := (spatial_integral_mean_norm_le ρ ν (measurable_stationaryContinuumIntegrand ht R mR y)
    (hp.mono fun _ h ↦ h.1) hG (hp.mono fun _ h ↦ h.2)).1
  exact hi.prod_left_ae

theorem ae_stationarySHEPartition_pos {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (y : ℝ≥0) :
    ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw, 0 < stationarySHEPartition ht R y z := by
  let F (x : ℝ) := stationaryContinuumIntegrand ht R x.toNNReal y
  filter_upwards [ae_integrableOn_stationaryContinuumIntegrand ht R mR y,
    Measure.quasiMeasurePreserving_snd.ae
    (ContinuousSHEVersion.ae_pos_robin α R)] with z hz hpos
  have hF (x : ℝ) : 0 < F x z :=
    mul_pos (exp_pos _) (hpos ⟨(((x.toNNReal : ℝ),0),((y : ℝ),t)),x.toNNReal.property,y.property,ht⟩)
  have he : Function.support (fun x ↦ F x z) = univ := eq_univ_of_forall fun x ↦ (hF x).ne'
  exact (integral_pos_iff_support_of_nonneg (fun x ↦ (hF x).le) hz).mpr (by
    rw [he,Measure.restrict_apply_univ,Real.volume_Ioi]
    exact zero_lt_one.trans_le le_top)

/-- At positive times the stationary Robin SHE log profile normalized by its
wall value has the finite-dimensional laws of Brownian motion with drift
`α`, including the regime `α = -b` used for stationarity in the manuscript. -/
theorem map_stationarySHE_logProfile_fdd {J : Type*} [Fintype J]
    (α : ℝ) {t : ℝ} (ht : 0 < t) (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω)) (y : J → ℝ≥0) :
    (brownianPathLaw.prod whiteNoiseLaw).map (fun z ↦ WithLp.toLp 2 (fun j ↦
      log (stationarySHEPartition ht R (y j) z) - log (stationarySHEPartition ht R 0 z))) =
    brownianPathLaw.map (fun p ↦ WithLp.toLp 2 (fun j ↦ p (y j)+α*(y j : ℝ))) := by
  let I := Unit ⊕ J
  let p : I → ℝ≥0 := Sum.elim (fun _ ↦ 0) y
  let E := PiLp 2 (fun _ : I ↦ ℝ)
  let U (N : ℕ) (x : ℝ) (z : StationaryGammaSample) := WithLp.toLp 2 (fun i ↦
    stationaryRoundedIntegrand N α t x.toNNReal (p i) z)
  let V (x : ℝ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := WithLp.toLp 2 (fun i ↦
    stationaryContinuumIntegrand ht R x.toNNReal (p i) z)
  let W (N : ℕ) (z : StationaryGammaSample) : E := ∫ x in Ioi (0:ℝ), U N x z
  let Y (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) : E := ∫ x in Ioi (0:ℝ), V x z
  let μ (N : ℕ) := (stationaryDiffusiveInitialLaw α N).prod (environmentLaw (latticeTheta N))
  let ν := brownianPathLaw.prod whiteNoiseLaw
  let ρ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let G (f : E) := WithLp.toLp 2 (fun j ↦ log (f (.inr j)) - log (f (.inl ())))
  have hG : Measurable G := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j ↦ ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) (.inr j)).measurable.log).sub
      (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) (.inl ())).measurable.log)
  have cG (f : E) (hf : ∀ i, 0 < f i) : ContinuousAt G f := by
    have hlog (i : I) : ContinuousAt (fun z : E ↦ log (z i)) f := by
      have hEval : ContinuousAt (fun z : E ↦ z i) f :=
        (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).continuousAt
      exact ContinuousAt.comp' (Real.continuousAt_log (hf i).ne') hEval
    have hvec : ContinuousAt (fun z : E ↦ fun j : J ↦ log (z (.inr j)) - log (z (.inl ()))) f :=
      continuousAt_pi.mpr fun j ↦ (hlog (.inr j)).sub (hlog (.inl ()))
    exact (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).continuousAt.comp hvec
  have hL : TendstoInDistribution W atTop Y μ ν :=
    tendstoInDistribution_stationary_spatial_superposition α ht R mR cR p
  obtain ⟨D,c,_,hc,hcont⟩ := stationaryContinuumIntegrand_mean ht R
  have hv : Integrable (Function.uncurry V) (ρ.prod ν) :=
    (vector_gaussian_tail ν p (fun i ↦ measurable_stationaryContinuumIntegrand ht R mR (p i)) hc
      (fun x hx i ↦ by simpa only [Real.coe_toNNReal _ hx] using hcont x.toNNReal (p i)) 0 le_rfl).1
  have hY : ∀ᵐ z ∂ν, (∀ i, Y z i = stationarySHEPartition ht R (p i) z) ∧ ∀ i, 0 < Y z i := by
    filter_upwards [hv.prod_left_ae,Measure.quasiMeasurePreserving_snd.ae
      (ContinuousSHEVersion.ae_pos_robin α R)] with z hz hr
    have hz' : Integrable (fun x ↦ V x z) ρ := hz
    have he (i : I) : Y z i = stationarySHEPartition ht R (p i) z :=
      eval_integral_piLp (fun j ↦ hz'.eval_piLp j) i
    refine ⟨he,fun i ↦ ?_⟩
    rw [he i]
    have hp (x : ℝ) : 0 < stationaryContinuumIntegrand ht R x.toNNReal (p i) z :=
      mul_pos (exp_pos _) (hr ⟨(((x.toNNReal : ℝ),0),((p i : ℝ),t)),
        x.toNNReal.property,(p i).property,ht⟩)
    apply (integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le) (hz'.eval_piLp i)).mpr
    have hE : Function.support (fun x : ℝ ↦ stationaryContinuumIntegrand ht R x.toNNReal (p i) z) = univ :=
      eq_univ_of_forall fun x ↦ (hp x).ne'
    rw [hE, Measure.restrict_apply_univ, Real.volume_Ioi]
    exact zero_lt_one.trans_le le_top
  have h' := tendstoInDistribution_comp_of_ae_continuousAt hL hG
    (hY.mono fun z hz ↦ cG (Y z) hz.2)
  let τ N := stationaryDiffusiveTime t N
  let S (N : ℕ) (z : StationaryGammaSample) :=
    WithLp.toLp 2 (fun j ↦ stationaryRoundedLogProfile α N (τ N) (y j) z)
  let μ' (N : ℕ) := stationaryGammaSampleLaw (stationaryDiffusiveTheta α N) α
  let P (z : C(ℝ≥0,ℝ)) := WithLp.toLp 2 (fun j ↦ z (y j)+α*(y j : ℝ))
  have hS : TendstoInDistribution S atTop P μ' brownianPathLaw :=
    tendstoInDistribution_stationaryRoundedLogProfile α τ (not_odd_stationaryDiffusiveTime t) y
  obtain ⟨D₀,c₀,_,hc₀,hdisc⟩ := eventually_stationaryRoundedIntegrand_mean α ht
  have hShape := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (|α|+1)
  have hmap : (fun N ↦ ((μ N).map (G ∘ W N)).toProbabilityMeasure) =ᶠ[atTop]
      fun N ↦ ((μ' N).map (S N)).toProbabilityMeasure := by
    filter_upwards [eventually_stationaryDiffusiveTheta α, hdisc, eventually_gt_atTop (0:ℕ), hShape]
      with N hθ hN hN₀ hs
    have hμ : μ' N = μ N := by
      unfold μ' μ stationaryGammaSampleLaw stationaryDiffusiveInitialLaw
      rw [hθ]
    apply Subtype.ext
    change (μ N).map (G ∘ W N) = (μ' N).map (S N)
    rw [hμ]
    apply Measure.map_congr
    change |α| + 1 ≤ sqrt (N : ℝ) at hs
    have ha : 0 < latticeTheta N - α := by unfold latticeTheta; linarith [le_abs_self α]
    have hb : 0 < latticeTheta N + α := by unfold latticeTheta; linarith [neg_abs_le α]
    have hiv : Integrable (Function.uncurry (U N)) (ρ.prod (μ N)) :=
      (vector_gaussian_tail (μ N) p (fun i ↦ measurable_stationaryRoundedIntegrand N α t (p i)) hc₀
        (fun x hx i ↦ by simpa only [Real.coe_toNNReal _ hx] using hN x.toNNReal (p i)) 0 le_rfl).1
    have hpos := ae_stationaryGammaSampleInput_pos ha hb
    have hweight := ae_stationaryGammaInitialWeight_pos ha hb
    have hμ' : stationaryGammaSampleLaw (latticeTheta N) α = μ N := by
      rw [← hμ]
      exact congrArg (fun θ ↦ stationaryGammaSampleLaw θ α) hθ.symm
    rw [hμ'] at hpos hweight
    filter_upwards [hpos,hweight,hiv.prod_left_ae] with z hz hw hu
    have hei (i : I) : W N z i =
        (N : ℝ) ^ (τ N / 2) *
          stationaryGammaLatticeProfile (latticeTheta N) α z
            (stationaryGammaProfileSite (τ N) ⌊(p i : ℝ)*sqrt (N : ℝ)/2⌋₊) := by
      have hf : Integrable (fun x ↦ U N x z) ρ := hu
      calc
        _ = ∫ x in Ioi (0:ℝ), stationaryRoundedIntegrand N α t x.toNNReal (p i) z :=
          eval_integral_piLp (fun k ↦ hf.eval_piLp k) i
        _ = _ := by
          rw [show (∫ x in Ioi (0:ℝ), stationaryRoundedIntegrand N α t x.toNNReal (p i) z) =
            ∫ x in Ioi (0:ℝ), stationaryRoundedInitialWeight N x.toNNReal z.1 *
              stationaryRoundedRobinKernel N α t x.toNNReal (p i) z.2 from rfl,
            integral_stationaryRounded_weight_kernel_eq_scaledProfile hN₀ α ht.le (p i) z
              (fun k ↦ hz (.inl k)) (fun n ↦ (hw n).ne'),
            approximateEvenSite_eq_stationaryGammaProfileSite N ht.le]
    have hP (n : ℕ) : 0 < stationaryGammaLatticeProfile (latticeTheta N) α z
        (stationaryGammaProfileSite (τ N) n) := by
      rw [stationaryGammaLatticeProfile_apply_profileSite]
      exact stationaryGammaProfile_pos hz _ _
    have hscale : ((N : ℝ) ^ (τ N / 2)) ≠ 0 := by positivity
    apply congrArg (WithLp.toLp 2)
    funext j
    rw [hei,hei]
    unfold stationaryRoundedLogProfile
    rw [hθ]
    simp only [p,Sum.elim_inl,Sum.elim_inr,NNReal.coe_zero,zero_mul,zero_div,Nat.floor_zero]
    rw [log_mul hscale (hP _).ne',log_mul hscale (hP _).ne']
    ring
  have he := tendsto_nhds_unique (h'.tendsto.congr' hmap) hS.tendsto
  have he' : ν.map (G ∘ Y) = brownianPathLaw.map P := congrArg Subtype.val he
  refine (Measure.map_congr ?_).symm.trans he'
  filter_upwards [hY] with z hz
  apply congrArg (WithLp.toLp 2)
  funext j
  rw [hz.1,hz.1]
  rfl

/-- The Brownian increment law admits a continuous modification on the
original Brownian-initial-data and white-noise probability space. -/
theorem exists_stationarySHE_brownianModification (α : ℝ) {t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω)) :
    ∃ B : ℝ≥0 → (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) → ℝ,
      IsBrownianReal B (brownianPathLaw.prod whiteNoiseLaw) ∧ ∀ y : ℝ≥0,
      (fun z ↦ log (stationarySHEPartition ht R y z) - log (stationarySHEPartition ht R 0 z)) =ᵐ[
        brownianPathLaw.prod whiteNoiseLaw] fun z ↦ B y z+α*(y : ℝ) := by
  let Z (y : ℝ≥0) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    log (stationarySHEPartition ht R y z) - log (stationarySHEPartition ht R 0 z)-α*(y : ℝ)
  have mP (y : ℝ≥0) : Measurable (stationarySHEPartition ht R y) :=
    (measurable_stationarySHEPartition ht R mR).comp (measurable_prodMk_left (x := y))
  have mZ (y : ℝ≥0) : Measurable (Z y) := by
    exact ((mP y).log.sub (mP 0).log).sub_const _
  have hZ : IsPreBrownianReal Z (brownianPathLaw.prod whiteNoiseLaw) := by
    constructor
    intro I
    let L (v : PiLp 2 (fun _ : I ↦ ℝ)) (i : I) := v i-α*(i.val : ℝ)
    have hL : Measurable L := Measurable.of_eval fun i ↦
      (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.sub_const _
    let G (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := WithLp.toLp 2 (fun i : I ↦
      log (stationarySHEPartition ht R i.val z) - log (stationarySHEPartition ht R 0 z))
    let F (p : C(ℝ≥0,ℝ)) := WithLp.toLp 2 (fun i : I ↦ p i.val+α*(i.val : ℝ))
    have hmG : Measurable G := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ (mP i.val).log.sub (mP 0).log)
    have hmF : Measurable F := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (Y := ℝ) i.val).add_const _)
    have hlaw : (brownianPathLaw.prod whiteNoiseLaw).map G = brownianPathLaw.map F :=
      map_stationarySHE_logProfile_fdd α ht R mR cR Subtype.val
    have he : L ∘ F = fun B : C(ℝ≥0,ℝ) ↦ I.restrict (fun y ↦ B y) := by
      funext B i
      change B i.val + α*(i.val : ℝ) - α*(i.val : ℝ) = B i.val
      exact add_sub_cancel_right _ _
    have hh := congrArg (Measure.map L) hlaw
    rw [Measure.map_map hL hmG,Measure.map_map hL hmF,he,
      (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw I).map_eq] at hh
    exact ⟨(Measurable.of_eval fun i : I ↦ mZ i.val).aemeasurable,hh⟩
  obtain ⟨B,hB,he⟩ := exists_brownianReal_modification hZ
  refine ⟨B,hB,fun y ↦ ?_⟩
  filter_upwards [he y] with z hz
  exact sub_eq_iff_eq_add.mp hz

end HalfSpaceKPZ.Polymer
