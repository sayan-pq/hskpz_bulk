module

public import HalfSpaceKPZ.Polymer.DirichletBridgeRestriction
public import HalfSpaceKPZ.Polymer.AlmostSureContinuousMapping
public import HalfSpaceKPZ.Polymer.PolymerPhaseProbability
public import HalfSpaceKPZ.Probability.SHEContinuousSymmetry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The avoiding-height limit from path confinement and the full-space law -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The avoiding height equals the full-space height plus the log of the
quenched probability that the bridge stays strictly above the wall. -/
theorem ae_log_dirichlet_eq_full_add_log_avoid
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ)) [IsMarkovKernel P]
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ)) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      log (D.kernel ⟨(a,b),ha.le,hb.le,hab⟩ ω) =
        log (F.kernel ⟨(a,b),mem_univ _,mem_univ _,hab⟩ ω) +
          log ((P ω (bridgeStrictlyPositive a b)).toReal) := by
  filter_upwards [ae_killedSpaceTimeKernel_eq_quenchedBridgeStrictlyPositive D F mD mF a b ha hb hab P hLaw hP,
    D.ae_pos_dirichlet,F.ae_pos_full] with ω he hD hF
  let d := D.kernel ⟨(a,b),ha.le,hb.le,hab⟩ ω
  let f := F.kernel ⟨(a,b),mem_univ _,mem_univ _,hab⟩ ω
  let p := P ω (bridgeStrictlyPositive a b)
  have hd : 0 < d := hD _ ha hb
  have hf : 0 < f := hF _
  have he' : ENNReal.ofReal d = ENNReal.ofReal f*p := by
    have hpos : 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2 := ⟨ha,hb,hab⟩
    simpa only [killedSpaceTimeKernel,quenchedSpaceTimeKernel,dite_eq_left hpos,dite_eq_left hab] using he
  have h := congrArg ENNReal.toReal he'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le,ENNReal.toReal_ofReal hf.le] at h
  have hp : p.toReal ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact hd.ne' h
  change log d = log f+log p.toReal
  rw [h,log_mul hf.ne' hp]

/-- Common spatial translation preserves the law of a diagonal full-space
kernel at any positive time. -/
theorem map_full_diagonal_eq_origin (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {u : ℝ} (hu : 0 < u) (d : ℝ) :
    whiteNoiseLaw.map (F.kernel ⟨((d,0),(d,u)),mem_univ _,mem_univ _,hu⟩) =
      whiteNoiseLaw.map (F.kernel ⟨((0,0),(0,u)),mem_univ _,mem_univ _,hu⟩) := by
  let e₀ : SHEEndpointDomain univ := ⟨((0,0),(0,u)),mem_univ _,mem_univ _,hu⟩
  let e : SHEEndpointDomain univ := ⟨((d,0),(d,u)),mem_univ _,mem_univ _,hu⟩
  let hmp := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) 0 d
  let η := reindexWhiteNoise hmp
  have hp : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise hmp
  have he : spatialAffineSHEEndpoint 1 0 d e₀ = e := by
    apply Subtype.ext
    simp [spatialAffineSHEEndpoint,spatialAffineOnTime,e₀,e]
  have hae : F.kernel e ∘ η =ᵐ[whiteNoiseLaw] F.kernel e₀ := by
    filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) 0 d] with ω hω
    have h := hω e₀
    rw [he] at h
    simpa [η,hmp] using h
  have hm : Measurable (F.kernel e) := mF.comp (measurable_const.prodMk measurable_id)
  change whiteNoiseLaw.map (F.kernel e) = whiteNoiseLaw.map (F.kernel e₀)
  calc
    _ = whiteNoiseLaw.map (F.kernel e ∘ η) := by rw [← Measure.map_map hm hp.measurable,hp.map_eq]
    _ = _ := Measure.map_congr hae

/-- The avoiding limit (5.16) for moving durations follows from the
full-space origin limit and confinement of the actual quenched bridge.
The remaining full-space limit can be instantiated with the scaled GUE law. -/
theorem tendstoInDistribution_avoiding_of_confinement
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] (W : Ω' → ℝ)
    (T t d : ℕ → ℝ) {t₀ : ℝ} (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (ht₀ : ∀ N, 0 < t N) (ht : Tendsto t atTop (𝓝 t₀)) (hd : ∀ N, 0 < d N)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel)) :
    let u (N : ℕ) := T N*t N
    let hu (N : ℕ) : 0 < u N := mul_pos (hT₀ N) (ht₀ N)
    let a (N : ℕ) : SpaceTime := (d N,0)
    let b (N : ℕ) : SpaceTime := (d N,u N)
    ∀ (P : ∀ N, Kernel (NoiseTests → ℝ) C(Icc (a N).2 (b N).2, ℝ)) [∀ N, IsMarkovKernel (P N)],
      (∀ N, (bridgeWeightedNoise F (a N) (b N)).bind (P N) =
        heatBridgeSpaceTimeKernel (a N) (b N) • brownianClosedBridgeLaw (a N) (b N)) →
      (∀ N {n : ℕ} (τ : Fin n → Ioo (a N).2 (b N).2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
        (P N ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
          quenchedBridgeSkeletonLaw F ω (a N) (b N) (Subtype.val ∘ τ)) →
      TendstoInMeasure whiteNoiseLaw (fun N ω ↦ (P N ω (bridgeStrictlyPositive (a N) (b N))).toReal) atTop (fun _ ↦ 1) →
      TendstoInDistribution (fun N ω ↦
        (log (F.kernel ⟨((0,0),(0,u N)),mem_univ _,mem_univ _,hu N⟩ ω)+u N/24)/(u N)^(1/3:ℝ))
        atTop W (fun _ ↦ whiteNoiseLaw) ν →
      TendstoInDistribution (fun N ω ↦
        (log (D.kernel ⟨(a N,b N),(hd N).le,(hd N).le,hu N⟩ ω)+u N/24)/(T N)^(1/3:ℝ))
        atTop (fun z ↦ W z*t₀^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) ν := by
  intro u hu a b P _ hLaw hP hConf hFull
  let e (N : ℕ) : SHEEndpointDomain univ := ⟨(a N,b N),mem_univ _,mem_univ _,hu N⟩
  let e₀ (N : ℕ) : SHEEndpointDomain univ := ⟨((0,0),(0,u N)),mem_univ _,mem_univ _,hu N⟩
  let eD (N : ℕ) : SHEEndpointDomain (Ici 0) := ⟨(a N,b N),(hd N).le,(hd N).le,hu N⟩
  let p (N : ℕ) (ω : NoiseTests → ℝ) := (P N ω (bridgeStrictlyPositive (a N) (b N))).toReal
  let g (N : ℕ) (v : ℝ) := (log v+u N/24)/(u N)^(1/3:ℝ)
  let A (N : ℕ) (ω : NoiseTests → ℝ) := (log (D.kernel (eD N) ω)+u N/24)/(T N)^(1/3:ℝ)
  let Y (N : ℕ) (ω : NoiseTests → ℝ) := (log (F.kernel (e N) ω)+u N/24)/(T N)^(1/3:ℝ)
  have mD' N : Measurable (D.kernel (eD N)) := mD.comp (measurable_const.prodMk measurable_id)
  have mF' (e' : SHEEndpointDomain univ) : Measurable (F.kernel e') := mF.comp (measurable_const.prodMk measurable_id)
  have mA N : Measurable (A N) := ((measurable_log.comp (mD' N)).add_const _).div_const _
  have mg N : Measurable (g N) := by unfold g; fun_prop
  have mp N : Measurable (p N) := ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe (measurableSet_bridgeStrictlyPositive _ _ (hu N))).comp (P N).measurable)
  have hdiag : TendstoInDistribution (fun N ↦ g N ∘ F.kernel (e N)) atTop W (fun _ ↦ whiteNoiseLaw) ν := by
    refine ⟨fun N ↦ ((mg N).comp (mF' (e N))).aemeasurable,hFull.aemeasurable_limit,hFull.tendsto.congr' ?_⟩
    refine Eventually.of_forall fun N ↦ ?_
    apply Subtype.ext
    change whiteNoiseLaw.map (g N ∘ F.kernel (e₀ N)) = whiteNoiseLaw.map (g N ∘ F.kernel (e N))
    rw [← Measure.map_map (mg N) (mF' (e₀ N)),← Measure.map_map (mg N) (mF' (e N)),
      map_full_diagonal_eq_origin F mF (hu N) (d N)]
  have hY : TendstoInDistribution Y atTop (fun z ↦ W z*t₀^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) ν := by
    have htc : Tendsto (fun N ↦ (t N)^(1/3:ℝ)) atTop (𝓝 (t₀^(1/3:ℝ))) :=
      (continuous_rpow_const (by norm_num : 0 ≤ (1/3:ℝ))).continuousAt.tendsto.comp ht
    have h := tendstoInDistribution_affine_deterministic hdiag htc (tendsto_const_nhds (x := (0:ℝ)))
    refine h.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ add_zero _)
    have hr : 0 < (t N)^(1/3:ℝ) := rpow_pos_of_pos (ht₀ N) _
    simp only [Function.comp_apply,add_zero,g,Y,u,mul_rpow (hT₀ N).le (ht₀ N).le,← div_div,div_mul_cancel₀ _ hr.ne']
  have hpLaw := hConf.tendstoInDistribution_of_aemeasurable (fun N ↦ (mp N).aemeasurable) aemeasurable_const
  have hlog := tendstoInDistribution_comp_of_ae_continuousAt hpLaw measurable_log
    (Eventually.of_forall fun _ ↦ continuousAt_log (by norm_num : (1:ℝ) ≠ 0))
  have hroot : Tendsto (fun N ↦ (T N)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT
  have hsmall : TendstoInMeasure whiteNoiseLaw (fun N ω ↦ log (p N ω)/(T N)^(1/3:ℝ)) atTop 0 := by
    change TendstoInMeasure whiteNoiseLaw _ atTop (fun _ ↦ (0:ℝ))
    apply tendstoInMeasure_of_tendstoInDistribution_real_const (ν := whiteNoiseLaw)
    simpa only [Function.comp_apply,div_eq_mul_inv,one_mul,mul_zero,add_zero] using
      tendstoInDistribution_affine_deterministic hlog (hroot.const_div_atTop 1)
        (tendsto_const_nhds (x := (0:ℝ)))
  refine tendstoInDistribution_of_tendstoInMeasure_sub A _ hY ?_ (fun N ↦ (mA N).aemeasurable)
  apply TendstoInMeasure.congr_left ?_ hsmall
  intro N
  filter_upwards [ae_log_dirichlet_eq_full_add_log_avoid D F mD mF (a N) (b N) (hd N) (hd N)
    (hu N) (P N) (hLaw N) (hP N)] with ω hω
  change log (p N ω)/(T N)^(1/3:ℝ) = A N ω-Y N ω
  unfold A Y
  rw [← sub_div]
  congr 1
  change log (D.kernel (eD N) ω) = log (F.kernel (e N) ω)+log (p N ω) at hω
  linarith

end HalfSpaceKPZ.Polymer
