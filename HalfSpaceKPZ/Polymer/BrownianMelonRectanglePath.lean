module

public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Joint endpoint law of a full-depth Brownian rectangle -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The full-depth rectangle as a continuous function of its terminal
point. Below the fixed source, the function stays at its source value. -/
def brownianMelonFullDepthClippedPath (d : ℕ) (s h : ℝ) (f : ℕ → C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun y ↦ lineEnsembleLastPassage f 0 d s (max s y)-h,
    ((continuous_lineEnsembleLastPassage 0 d).comp
      (continuous_const.prodMk (continuous_const.prodMk (continuous_const.max continuous_id)))).sub
      continuous_const⟩

theorem continuous_brownianMelonFullDepthClippedPath (d : ℕ) (s h : ℝ) :
    Continuous (brownianMelonFullDepthClippedPath d s h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((continuous_lineEnsembleLastPassage 0 d).comp
    (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.max continuous_snd)))).sub
    continuous_const

/-- Read the top curve at translated times, with the same endpoint clip. -/
def brownianMelonShiftedTopClippedPath (s x' : ℝ) (f : ℕ → C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  (f 0).comp ⟨fun y ↦ max s y-x', (continuous_const.max continuous_id).sub continuous_const⟩

theorem continuous_brownianMelonShiftedTopClippedPath (s x' : ℝ) :
    Continuous (brownianMelonShiftedTopClippedPath s x') :=
  (ContinuousMap.continuous_precomp _).comp (continuous_apply 0)

private def rawBrownianRectangleClippedPath (d : ℕ) (q u τ scale b c x' s : ℝ)
    (p : ℕ → C(ℝ≥0,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun y ↦ scale*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q (u+τ*max s y) +
    b*(max s y-x')+c, by
    have ht : Continuous (fun y : ℝ ↦ u+τ*max s y) :=
      continuous_const.add ((continuous_const.max continuous_id).const_mul τ)
    exact (((continuous_lineEnsembleLastPassage 0 d).comp
      (continuous_const.prodMk (continuous_const.prodMk ht))).const_mul scale).add
      (((continuous_const.max continuous_id).sub continuous_const).const_mul b) |>.add_const c⟩

private theorem measurable_rawBrownianRectangleClippedPath (d : ℕ) (q u τ scale b c x' s : ℝ) :
    Measurable (rawBrownianRectangleClippedPath d q u τ scale b c x' s) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  have m : Measurable (fun p : ℕ → C(ℝ≥0,ℝ) ↦ (brownianMelonDriverLines p,(q,u+τ*max s y))) :=
    measurable_brownianMelonDriverLines.prodMk measurable_const
  exact (((continuous_lineEnsembleLastPassage 0 d).measurable.comp m).const_mul scale).add_const _ |>.add_const _

/-- Exact equality of the full rectangle endpoint process in law with the
shifted top curve. A single Brownian driver shift works for every
endpoint, so all path functionals share this identity. -/
theorem map_brownianMelonFullDepthClippedPath_eq (d : ℕ) (u b c : ℝ)
    {τ scale x' : ℝ} (hτ : 0 < τ) (hscale : 0 ≤ scale) (hx' : 0 ≤ x') :
    let s := x'-u/τ
    let ν := brownianMelonRescaledLaw d u τ scale b c
    ν.map (brownianMelonFullDepthClippedPath d s (b*(x'-s)-c)) =
      ν.map (brownianMelonShiftedTopClippedPath s x') := by
  intro s ν
  apply ProbabilityMeasure.toMeasure_injective
  let A := brownianMelonFullDepthClippedPath d s (b*(x'-s)-c)
  let B := brownianMelonShiftedTopClippedPath s x'
  let G := brownianMelonRescaledPaths d u τ scale b c
  let μ := brownianMelonDriverLaw
  let q : ℝ≥0 := (τ*x').toNNReal
  let P := rawBrownianRectangleClippedPath d q u τ scale b c x' s
  let Q := rawBrownianRectangleClippedPath d 0 (u-q) τ scale b c x' s
  let S (p : ℕ → C(ℝ≥0,ℝ)) := fun i ↦ shiftedBrownianPath q (p i)
  have mA : Measurable A := (continuous_brownianMelonFullDepthClippedPath ..).measurable
  have mB : Measurable B := (continuous_brownianMelonShiftedTopClippedPath ..).measurable
  have mG : Measurable G := measurable_brownianMelonRescaledPaths ..
  have mQ : Measurable Q := measurable_rawBrownianRectangleClippedPath ..
  have mS : Measurable S := Measurable.of_eval fun i ↦
    (measurable_shiftedBrownianPath q).comp (measurable_pi_apply i)
  have hQ : (q:ℝ) = τ*x' := Real.coe_toNNReal _ (mul_nonneg hτ.le hx')
  have hS : ((q:ℝ)-u)/τ = s := by unfold s; rw [hQ,sub_div,mul_div_cancel_left₀ _ hτ.ne']
  have hsy : u+τ*s = q := by rw [← hS,mul_div_cancel₀ _ hτ.ne',add_sub_cancel]
  have hT (y : ℝ) : (q:ℝ) ≤ u+τ*max s y := by
    rw [← hsy]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le) _
  have hLeft : A ∘ G = P := by
    funext p
    ext y
    have hh := brownianMelonRescaledPaths_fullDepth p d u τ scale b c q (max s y) hτ hscale
      q.coe_nonneg (hT y)
    dsimp only at hh
    rw [hS] at hh
    change lineEnsembleLastPassage (G p) 0 d s (max s y)-(b*(x'-s)-c) =
      scale*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q (u+τ*max s y) +
        b*(max s y-x')+c
    rw [hh]
    ring
  have hShift : P = Q ∘ S := by
    funext p
    ext y
    change scale*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q (u+τ*max s y) +
      b*(max s y-x')+c = scale*lineEnsembleLastPassage (brownianMelonDriverLines (S p)) 0 d 0
      ((u-q)+τ*max s y)+b*(max s y-x')+c
    rw [brownianMelonDriverLastPassage_shift p d q (hT y)]
    rw [show u+τ*max s y-(q:ℝ) = (u-q)+τ*max s y by ring]
  have hMap : μ.map (fun p ↦ p d) = brownianPathLaw :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ brownianPathLaw) d
  have hEvent : ∀ᵐ p ∂brownianPathLaw, p 0 = 0 :=
    isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [← hMap] at hEvent
  have hZero : ∀ᵐ p ∂μ, p d 0 = 0 := ae_of_ae_map (measurable_pi_apply d).aemeasurable hEvent
  have hRight : B ∘ G =ᵐ[μ] Q := by
    filter_upwards [hZero] with p hp
    ext y
    have hY : u+τ*(max s y-x') = (u-q)+τ*max s y := by rw [hQ]; ring
    have hy : 0 ≤ u+τ*(max s y-x') := by rw [hY]; linarith only [hT y]
    change G p 0 (max s y-x') = _
    unfold G brownianMelonRescaledPaths lineEnsembleAffineRescale
    simp only [ContinuousMap.coe_mk, lineEnsembleTropicalMelon_top _ 0 d hy,Nat.zero_add,
      brownianMelonDriverLines,Real.toNNReal_zero,hp,add_zero]
    rw [hY]
    rfl
  change (μ.map G).map A = (μ.map G).map B
  rw [Measure.map_map mA mG, Measure.map_map mB mG,hLeft,hShift,
    ← Measure.map_map mQ mS,map_brownianMelonDriverLaw_shift q,Measure.map_congr hRight]



/-- The Airy edge source cutoff eventually lies below each compact
endpoint interval. -/
theorem tendsto_standardAiryEdgeBrownianSource (x' : ℝ) :
    Tendsto (standardAiryEdgeBrownianSource x') atTop atBot := by
  let N (k : ℕ) : ℝ := k+1
  have hN (k : ℕ) : 0 < N k := by unfold N; positivity
  have hR (k : ℕ) : N k/(2*(N k)^(2/3:ℝ)) = (N k)^(1/3:ℝ)/2 := by
    have hP : (N k)^(1/3:ℝ)*(N k)^(2/3:ℝ) = N k := by
      rw [← Real.rpow_add (hN k),show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]
    calc
      _ = ((N k)^(1/3:ℝ)*(N k)^(2/3:ℝ))/(2*(N k)^(2/3:ℝ)) := by rw [hP]
      _ = _ := by field_simp [ne_of_gt (Real.rpow_pos_of_pos (hN k) (2/3:ℝ))]
  have hNT : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hP := ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp hNT).atTop_div_const
    (by norm_num : (0:ℝ) < 2)
  apply tendsto_atTop_atBot.mpr
  intro a
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hP.eventually_ge_atTop (x'-a))
  refine ⟨K,fun k hk ↦ ?_⟩
  have h := hK k hk
  change x' - a ≤ (N k)^(1/3:ℝ)/2 at h
  change x'-(N k)/(2*(N k)^(2/3:ℝ)) ≤ a
  rw [hR]
  linarith only [h]

/-- The actual normalized Brownian rectangle endpoint path, with the
deterministic affine offset from the translated top path removed. -/
def standardBrownianRectangleEndpointPath (x' : ℝ) (n : ℕ) (f : ℕ → C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  let N : ℝ := n+1
  let s := standardAiryEdgeBrownianSource x' n
  let b := -2*N^(1/3:ℝ)
  let c := -2*N^(2/3:ℝ)
  brownianMelonFullDepthClippedPath n s (b*(x'-s)-c) f

/-- Beyond its source, the clipped rectangle path equals the normalized
full-depth last-passage value. -/
theorem standardBrownianRectangleEndpointPath_apply_of_source_le (x : ℝ) (n : ℕ)
    (f : ℕ → C(ℝ,ℝ)) {y : ℝ} (hy : standardAiryEdgeBrownianSource x n ≤ y) :
    let N : ℝ := n+1
    let s := standardAiryEdgeBrownianSource x n
    let b := -2*N^(1/3:ℝ)
    let c := -2*N^(2/3:ℝ)
    standardBrownianRectangleEndpointPath x n f y = lineEnsembleLastPassage f 0 n s y-(b*(x-s)-c) := by
  dsimp [standardBrownianRectangleEndpointPath,brownianMelonFullDepthClippedPath]
  rw [max_eq_right hy]

/-- Shift time in the top path by the rectangle source parameter. -/
@[expose] def shiftedTopPath (x' : ℝ) (f : ℕ → C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  (f 0).comp ⟨fun y ↦ y-x',continuous_id.sub continuous_const⟩

theorem continuous_shiftedTopPath (x' : ℝ) : Continuous (shiftedTopPath x') :=
  (ContinuousMap.continuous_precomp _).comp (continuous_apply 0)

theorem continuous_standardBrownianRectangleEndpointPath (x' : ℝ) (n : ℕ) :
    Continuous (standardBrownianRectangleEndpointPath x' n) :=
  continuous_brownianMelonFullDepthClippedPath ..

theorem map_standardBrownianRectangleEndpointPath_eq (x' : ℝ) (hx' : 0 ≤ x') (n : ℕ) :
    (standardAiryEdgeBrownianMelonLaw n).map (standardBrownianRectangleEndpointPath x' n) =
      (standardAiryEdgeBrownianMelonLaw n).map
        (brownianMelonShiftedTopClippedPath (standardAiryEdgeBrownianSource x' n) x') := by
  let N : ℝ := n+1
  have hN : 0 < N := by dsimp [N]; positivity
  exact map_brownianMelonFullDepthClippedPath_eq n N (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ))
    (τ := 2*N^(2/3:ℝ)) (scale := N^(-(1/3):ℝ)) (by positivity) (Real.rpow_nonneg hN.le _) hx'

/-- At a fixed nonnegative source parameter, the entire full-depth
rectangle endpoint path converges in the compact-open topology to the
time-shifted parabolic Airy top path. -/
theorem tendsto_standardBrownianRectangleEndpointPathLaw (x' : ℝ) (hx' : 0 ≤ x') :
    Tendsto (fun n ↦ (standardAiryEdgeBrownianMelonLaw n).map (standardBrownianRectangleEndpointPath x' n))
      atTop (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (shiftedTopPath x'))) := by
  simp_rw [map_standardBrownianRectangleEndpointPath_eq x' hx']
  refine HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous
    tendsto_standardAiryEdgeBrownianMelonLaw _ _ (fun _ ↦ (continuous_brownianMelonShiftedTopClippedPath ..).measurable)
    (continuous_shiftedTopPath x').measurable (ae_of_all _ fun f ↦ ?_)
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  have hFixed : Tendsto (fun p : ℕ × (ℕ → C(ℝ,ℝ)) ↦ shiftedTopPath x' p.2)
      (atTop ×ˢ 𝓝 f) (𝓝 (shiftedTopPath x' f)) :=
    (continuous_shiftedTopPath x').continuousAt.tendsto.comp tendsto_snd
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hFixed K hK
  apply hU.congr
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℝ)
  have ha : ∀ᶠ p : ℕ × (ℕ → C(ℝ,ℝ)) in atTop ×ˢ 𝓝 f,
      standardAiryEdgeBrownianSource x' p.1 ≤ -R :=
    (tendsto_standardAiryEdgeBrownianSource x').comp tendsto_fst |>.eventually_le_atBot (-R)
  filter_upwards [ha] with p hp y hy
  have hy' := Metric.mem_closedBall.mp (hR hy)
  rw [Real.dist_eq,sub_zero] at hy'
  have hle := hp.trans (abs_le.mp hy').1
  change p.2 0 (y-x') = p.2 0 (max (standardAiryEdgeBrownianSource x' p.1) y-x')
  rw [max_eq_right hle]

/-- Restore the endpoint parabola and subtract the value at zero. -/
def restoredRectangleEndpointCenter (f : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  f - ContinuousMap.const ℝ (f 0) + ⟨fun y ↦ y^2,continuous_id.pow 2⟩

theorem restoredRectangleEndpointCenter_apply (f : C(ℝ,ℝ)) (y : ℝ) :
    restoredRectangleEndpointCenter f y = f y-f 0+y^2 := by
  unfold restoredRectangleEndpointCenter
  rfl

theorem continuous_restoredRectangleEndpointCenter : Continuous restoredRectangleEndpointCenter :=
  (continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const _))).add continuous_const

/-- Joint compact-open convergence of restored full-depth rectangle
increments relative to terminal zero. The limiting slope is `2*x'`
after the same parabola is restored at its shifted top times. -/
theorem tendsto_restoredBrownianRectangleEndpointPathLaw (x' : ℝ) (hx' : 0 ≤ x') :
    Tendsto (fun n ↦ ((standardAiryEdgeBrownianMelonLaw n).map (standardBrownianRectangleEndpointPath x' n)).map
      restoredRectangleEndpointCenter) atTop (𝓝
        ((parabolicAiryRankedPathLaw.toProbabilityMeasure.map (shiftedTopPath x')).map
          restoredRectangleEndpointCenter)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_standardBrownianRectangleEndpointPathLaw x' hx') continuous_restoredRectangleEndpointCenter

theorem restoredRectangleEndpointCenter_shiftedTopPath_apply (x' : ℝ)
    (f : ℕ → C(ℝ,ℝ)) (y : ℝ) :
    restoredRectangleEndpointCenter (shiftedTopPath x' f) y =
      (f 0 (y-x')+(y-x')^2) - (f 0 (-x')+(-x')^2) + 2*x'*y := by
  change f 0 (y-x') - f 0 (0-x') + y^2 = _
  rw [zero_sub]
  ring

end HalfSpaceKPZ.Polymer
