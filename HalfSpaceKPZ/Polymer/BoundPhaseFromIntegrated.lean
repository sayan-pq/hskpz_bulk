module

public import HalfSpaceKPZ.Polymer.StationaryRatioComparison
public import HalfSpaceKPZ.Polymer.StationaryRatioLimit
public import HalfSpaceKPZ.Polymer.DistributionSandwich
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Transfer from the integrated bound-phase limit to the point height -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The bound-phase centering and variance scale in Proposition 3.5. -/
@[expose] noncomputable def boundPhaseNormalize (b t x h : ℝ) : ℝ :=
  (h+t/24-b^2*t/2+b*x)/sqrt (b*t-x)

private theorem tendstoInDistribution_prod_snd_iff {Ω Ω' Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω₀]
    {μ : Measure Ω} {ν : Measure Ω'} {ρ : Measure Ω₀}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {X : ℕ → Ω' → ℝ} {Z : Ω₀ → ℝ} (mX : ∀ N, Measurable (X N)) :
    TendstoInDistribution (fun N ↦ X N ∘ Prod.snd) atTop Z (fun _ ↦ μ.prod ν) ρ ↔
      TendstoInDistribution X atTop Z (fun _ ↦ ν) ρ := by
  have hp : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have hMap N : (μ.prod ν).map (X N ∘ Prod.snd) = ν.map (X N) := by
    rw [← Measure.map_map (mX N) measurable_snd,hp.map_eq]
  constructor
  · intro h
    refine ⟨fun N ↦ (mX N).aemeasurable,h.aemeasurable_limit,h.tendsto.congr' ?_⟩
    exact Eventually.of_forall fun N ↦ Subtype.ext (hMap N)
  · intro h
    refine ⟨fun N ↦ ((mX N).comp measurable_snd).aemeasurable,h.aemeasurable_limit,h.tendsto.congr' ?_⟩
    exact Eventually.of_forall fun N ↦ Subtype.ext (hMap N).symm

private theorem tendstoInDistribution_sub_small {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X E : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ ↦ μ) ν)
    (hE : TendstoInMeasure μ E atTop 0) (mE : ∀ N, Measurable (E N)) :
    TendstoInDistribution (fun N ω ↦ X N ω-E N ω) atTop Z (fun _ ↦ μ) ν := by
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ h ?_
    (fun N ↦ (h.forall_aemeasurable N).sub (mE N).aemeasurable)
  rw [tendstoInMeasure_iff_norm] at hE ⊢
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_cancel_left, norm_neg] using hE

/-- The point-height conclusion of Proposition 3.5 follows from (3.20)
for the original and left-shifted cutoffs. All comparison variables live
on the same independent Brownian-initial-data and white-noise space. -/
theorem tendstoInDistribution_boundPhase_of_integrated (b t : ℕ → ℝ) (x : ℕ → ℝ≥0)
    (ht₀ : ∀ N, 0 < t N) (ht : Tendsto t atTop atTop) (hx : Tendsto x atTop atTop)
    (hb : ∀ᶠ N in atTop, 0 < b N) (hbt : Tendsto (fun N ↦ b N*(t N)^(1/3:ℝ)) atTop atTop)
    {η : ℝ} (hη : 0 < η) (hbound : ∀ᶠ N in atTop, η*(b N*t N) ≤ b N*t N-(x N : ℝ))
    (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (-b N)) (Ici 0))
    (mR : ∀ N, Measurable (Function.uncurry (R N).kernel))
    (cR : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ (R N).kernel e ω))
    (hTail : TendstoInDistribution
      (fun N ω ↦ boundPhaseNormalize (b N) (t N) (x N) (log (robinWallTail (ht₀ N) (R N) (x N) ω)))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1))
    (hLeftTail : TendstoInDistribution
      (fun N ω ↦ let y := (x N : ℝ)-stationaryRatioWindow (b N)
        boundPhaseNormalize (b N) (t N) y (log (robinWallTail (ht₀ N) (R N) y ω)))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1)) :
    TendstoInDistribution
      (fun N ω ↦ boundPhaseNormalize (b N) (t N) (x N)
        (log (stationaryRobinSHEKernel (ht₀ N) (R N) 0 (x N) ω)))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) := by
  let Ω := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  let μ : Measure Ω := brownianPathLaw.prod whiteNoiseLaw
  let L (N : ℕ) := stationaryRatioWindow (b N)
  let a (N : ℕ) := b N*t N-(x N : ℝ)
  let d (N : ℕ) := sqrt (a N)
  let y (N : ℕ) := (x N : ℝ)-L N
  let A (N : ℕ) := t N/24-b N^2*t N/2+b N*(x N : ℝ)
  let tail (N : ℕ) (z : Ω) := (log (robinWallTail (ht₀ N) (R N) (x N) z.2)+A N)/d N
  let left (N : ℕ) (z : Ω) := (log (robinWallTail (ht₀ N) (R N) (y N) z.2)+A N)/d N
  let P (N : ℕ) := stationarySHEPartition (ht₀ N) (R N)
  let error (N : ℕ) (S : Set ℝ) (z : Ω) :=
    log (∫ u in S, P N u.toNNReal z / P N (x N) z)/d N
  have mError N S : Measurable (error N S) := by
    let f (q : ℝ × Ω) := P N q.1.toNNReal q.2 / P N (x N) q.2
    have hP := measurable_stationarySHEPartition (ht₀ N) (R N) (mR N)
    have hf : Measurable f :=
      (hP.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)).div
        (hP.comp (measurable_const.prodMk measurable_snd))
    have hi : StronglyMeasurable (fun z ↦ ∫ u in S, f (u,z)) :=
      hf.stronglyMeasurable.integral_prod_left'
    exact (measurable_log.comp hi.measurable).div_const _
  have mNorm N u : Measurable (fun ω ↦ boundPhaseNormalize (b N) (t N) u
      (log (robinWallTail (ht₀ N) (R N) u ω))) := by
    have hm := measurable_robinWallTail (ht₀ N) (R N) (mR N) u
    unfold boundPhaseNormalize
    fun_prop
  have hd : Tendsto d atTop atTop :=
    (movingBoundPhaseRatioScales b t (fun N ↦ (x N : ℝ)) hη ht hb hbt hbound).1
  have hapos : ∀ᶠ N in atTop, 0 < a N := by
    filter_upwards [hd.eventually_gt_atTop 0] with N hN
    exact sqrt_pos.mp hN
  have hLsmall : Tendsto (fun N ↦ L N/d N^2) atTop (𝓝 0) := by
    have hd2 : Tendsto (fun N ↦ d N^2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hd
    refine squeeze_zero' ?_ ?_ (hd2.const_div_atTop 1)
    · filter_upwards [hb] with N hN
      exact div_nonneg (stationaryRatioWindow_pos hN).le (sq_nonneg _)
    · filter_upwards [hb] with N hN
      exact div_le_div_of_nonneg_right (stationaryRatioWindow_le_one hN) (sq_nonneg _)
  have hscale : Tendsto (fun N ↦ sqrt (b N*t N-y N)/d N) atTop (𝓝 1) := by
    have hh : Tendsto (fun N ↦ 1+L N/d N^2) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hLsmall
    have h := (continuous_sqrt.tendsto (1:ℝ)).comp hh
    rw [sqrt_one] at h
    refine h.congr' ?_
    filter_upwards [hapos] with N hN
    change sqrt (1+L N/d N^2) = sqrt (b N*t N-y N)/d N
    rw [show d N = sqrt (a N) from rfl,sq_sqrt hN.le,
      ← div_self hN.ne',← add_div,sqrt_div' _ hN.le]
    congr 2
    dsimp [a,y]
    ring
  have hshift : Tendsto (fun N ↦ b N*L N/d N) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hd.const_div_atTop 1)
    · filter_upwards [hb] with N hN
      exact div_nonneg (mul_nonneg hN.le (stationaryRatioWindow_pos hN).le) (sqrt_nonneg _)
    · filter_upwards [hb] with N hN
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      unfold L stationaryRatioWindow
      rw [mul_one_div,div_le_one (by positivity)]
      linarith
  have h₁ : TendstoInDistribution tail atTop id (fun _ ↦ μ) (gaussianReal 0 1) := by
    have h := (tendstoInDistribution_prod_snd_iff (μ := brownianPathLaw)
      (fun N ↦ mNorm N (x N))).mpr hTail
    exact h.congr (fun N ↦ Eventually.of_forall fun z ↦ by
      simp only [Function.comp_apply,tail,boundPhaseNormalize,A,d,a]
      ring) EventuallyEq.rfl
  have h₂ : TendstoInDistribution left atTop id (fun _ ↦ μ) (gaussianReal 0 1) := by
    have h := (tendstoInDistribution_prod_snd_iff (μ := brownianPathLaw)
      (fun N ↦ mNorm N (y N))).mpr hLeftTail
    have hScaleProb : TendstoInMeasure μ (fun N _ ↦ sqrt (b N*t N-y N)/d N) atTop (fun _ ↦ 1) :=
      tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (Eventually.of_forall fun _ ↦ hscale)
    have hMul := h.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun q : ℝ × ℝ ↦ q.1*q.2) (by fun_prop) hScaleProb (fun _ ↦ aemeasurable_const)
    have hAdd := tendstoInDistribution_add_deterministic hMul hshift
    refine tendstoInDistribution_of_eventuallyEq
      (hAdd.congr (fun _ ↦ EventuallyEq.rfl) (Eventually.of_forall fun _ ↦ by simp)) ?_ ?_
    · intro N
      exact (((measurable_log.comp (measurable_robinWallTail (ht₀ N) (R N) (mR N) (y N))).comp
        measurable_snd).add_const _ |>.div_const _).aemeasurable
    · filter_upwards [hapos,hb] with N hN hbn
      have hDy : 0 < sqrt (b N*t N-y N) := sqrt_pos.mpr (by
        change 0 < b N*t N-((x N : ℝ)-L N)
        linarith [stationaryRatioWindow_pos hbn])
      funext z
      simp only [Function.comp_apply,boundPhaseNormalize,left,A]
      rw [← mul_div_assoc,div_mul_cancel₀ _ hDy.ne',← add_div]
      congr 1
      unfold y
      ring
  obtain ⟨hRight,hLeft⟩ := tendstoInMeasure_stationaryRatio_logs b t x ht₀ ht hx hb hbt hη hbound R mR cR
  have hl := tendstoInDistribution_sub_small h₁ hRight (fun N ↦ mError N (Ioi (x N : ℝ)))
  have hu := tendstoInDistribution_sub_small h₂ hLeft (fun N ↦ mError N (Ioc (y N) (x N : ℝ)))
  let X (N : ℕ) (ω : NoiseTests → ℝ) := boundPhaseNormalize (b N) (t N) (x N)
    (log (stationaryRobinSHEKernel (ht₀ N) (R N) 0 (x N) ω))
  have mX N : Measurable (X N) := by
    have hm : Measurable (stationaryRobinSHEKernel (ht₀ N) (R N) 0 (x N)) :=
      (mR N).comp (measurable_const.prodMk measurable_id)
    unfold X boundPhaseNormalize
    fun_prop
  apply (tendstoInDistribution_prod_snd_iff (μ := brownianPathLaw) mX).mp
  refine tendstoInDistribution_of_ae_real_sandwich hl hu
    (fun N ↦ ((mX N).comp measurable_snd).aemeasurable) ?_
  filter_upwards [hapos,hb,hx.eventually_ge_atTop 1] with N hN hbn hxn
  have hxN : L N ≤ x N := (stationaryRatioWindow_le_one hbn).trans hxn
  filter_upwards [ae_stationaryRatio_log_comparison hbn (ht₀ N) (R N) (mR N) (cR N) (x N) hxN]
    with z hz
  have hdN : 0 < d N := sqrt_pos.mpr hN
  change _ ≤ _ ∧ _ ≤ _ at hz
  dsimp only [X,Function.comp_apply,boundPhaseNormalize,tail,left,error,A,y,L,d,a]
  constructor
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hdN.le
    linarith [hz.1]
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hdN.le
    linarith [hz.2]

end HalfSpaceKPZ.Polymer
