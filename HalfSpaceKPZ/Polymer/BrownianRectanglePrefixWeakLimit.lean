module

public import HalfSpaceKPZ.Polymer.BrownianRectangleCharacteristicClock
public import HalfSpaceKPZ.Polymer.LineEnsembleReverseMelonIdentity
public import HalfSpaceKPZ.Polymer.AiryRestoredLastPassageOrigin
public import HalfSpaceKPZ.Polymer.AiryRankedTimeReflection

/-! # From the finite reverse-melon identity to the fixed-cut prefix limit -/

noncomputable section
public section

open Filter MeasureTheory
open ProbabilityTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem lineEnsembleBackwardFirstPassage_affineRescale (f : ℕ → C(ℝ,ℝ)) (u : ℝ)
    {τ scale : ℝ} (hτ : 0 < τ) (hscale : 0 ≤ scale) (b : ℝ) (c : ℕ → ℝ)
    (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleBackwardFirstPassage (lineEnsembleAffineRescale f u τ scale b c) k s t =
      scale*lineEnsembleBackwardFirstPassage f k (u+τ*s) (u+τ*t)+b*(t-s) := by
  have hReflect : lineEnsembleReflectTime (lineEnsembleAffineRescale f u τ scale b c) =
      lineEnsembleAffineRescale (lineEnsembleReflectTime f) (-u) τ scale (-b) c := by
    funext i
    ext v
    simp only [lineEnsembleReflectTime,lineEnsembleAffineRescale,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
    rw [show -(-u+τ*v) = u+τ*(-v) by ring]
    ring
  rw [lineEnsembleBackwardFirstPassage,hReflect,
    lineEnsembleLastPassage_affineRescale _ _ hτ hscale _ _ _ _ (neg_le_neg hst),
    show -u+τ*(-t) = -(u+τ*t) by ring,show -u+τ*(-s) = -(u+τ*s) by ring,
    lineEnsembleBackwardFirstPassage]
  ring

/-- The Brownian specialization of the finite reverse-melon identity
in DOV Lemma 5.3 at rank `k`. The drivers are reversed at the raw cut time. -/
@[expose] def BrownianMelonReversePrefixIdentityAt (k : ℕ) : Prop :=
  ∀ (n : ℕ), k ≤ n → ∀ (q u : ℝ≥0), q ≤ u → ∀ᵐ p ∂brownianMelonDriverLaw,
    let W := lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 n 0
    let Wrev := lineEnsembleTropicalMelon (brownianMelonDriverLines (reversedBrownianRectangleDrivers n u p)) 0 n 0
    lineEnsembleLastPassage W k (n-k) q u - W k u =
      -lineEnsembleBackwardFirstPassage Wrev k ((u:ℝ)-q) u

/-- The finite reverse-melon identity at every cut rank. -/
@[expose] def BrownianMelonReversePrefixIdentity : Prop :=
  ∀ k : ℕ, BrownianMelonReversePrefixIdentityAt k

/-- The Brownian specialization of DOV Lemma 5.3 at every finite rank. -/
theorem brownianMelonReversePrefixIdentity : BrownianMelonReversePrefixIdentity := by
  intro k n hk q u hqu
  let rev := reversedBrownianRectangleDrivers n u
  have hStarts : ∀ᵐ p ∂brownianMelonDriverLaw, ∀ i, (brownianMelonDriverLines p i) 0 = 0 := by
    apply ae_all_iff.mpr
    intro i
    have h := (show MeasurePreserving (fun p : ℕ → C(ℝ≥0,ℝ) ↦ p i) brownianMelonDriverLaw
        brownianPathLaw from measurePreserving_eval_infinitePi _ i).quasiMeasurePreserving.ae
      isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
    simpa only [brownianMelonDriverLines,ContinuousMap.coe_mk,Real.toNNReal_zero] using h
  have hPres : MeasurePreserving rev brownianMelonDriverLaw brownianMelonDriverLaw :=
    ⟨measurable_reversedBrownianRectangleDrivers n u,map_reversedBrownianRectangleDrivers_eq n u⟩
  filter_upwards [hStarts,hPres.quasiMeasurePreserving.ae hStarts] with p hp hpRev
  simp only [lineEnsembleBackwardFirstPassage,neg_neg]
  exact lineEnsembleTropicalMelon_reversePrefix_of_agree (brownianMelonDriverLines p)
    (brownianMelonDriverLines (rev p)) hk q.coe_nonneg (by exact_mod_cast hqu) hp hpRev
    (fun _ hi _ hv ↦ (brownianMelonDriverLines_reverseRectangle_apply p n u hi hv.1 hv.2).symm)

/-- The rank-zero specialization of the finite reverse-melon identity. -/
theorem brownianMelonReversePrefixIdentityAt_zero : BrownianMelonReversePrefixIdentityAt 0 :=
  brownianMelonReversePrefixIdentity 0

private theorem tendsto_brownianRectangleCenteredPrefix_of_reversePrefixIdentity
    {k : ℕ} (hIdentity : BrownianMelonReversePrefixIdentityAt k) {x : ℝ} (hx : 0 < x) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (standardAiryEdgeBrownianMelonLaw n).map
      (fun f ↦ brownianRectangleCenteredPrefix x z n k f-2*x*z)) atTop
      (nhds (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (fun f ↦ lineEnsembleLastPassage f 0 k 0 x))) := by
  let V (f : ℕ → C(ℝ,ℝ)) := -lineEnsembleBackwardFirstPassage f k (z-x) z - 2*x*z
  have cV : Continuous V := by
    simp only [V,lineEnsembleBackwardFirstPassage,neg_neg]
    exact ((continuous_lineEnsembleLastPassage 0 k).comp
      (continuous_lineEnsembleReflectTime.prodMk (continuous_const (y := (-z,-(z-x)))))).sub continuous_const
  have hVLaw : parabolicAiryRankedPathLaw.toProbabilityMeasure.map V =
      parabolicAiryRankedPathLaw.toProbabilityMeasure.map (fun f ↦ lineEnsembleLastPassage f 0 k 0 x) := by
    let U (f : ℕ → C(ℝ,ℝ)) := lineEnsembleLastPassage f 0 k 0 x
    have mU : Measurable U := ((continuous_lineEnsembleLastPassage 0 k).comp
      (continuous_id.prodMk (continuous_const (y := (0,x))))).measurable
    have hComp : V = (U ∘ parabolicAiryRankedPathTranslate (-z)) ∘ lineEnsembleReflectTime := by
      funext f
      simp only [V,U,Function.comp_apply,lineEnsembleBackwardFirstPassage,neg_neg]
      rw [lineEnsembleLastPassage_parabolic_translate _ _ _ _ hx.le,add_zero,
        show -(z-x) = -z+x by ring,sub_zero]
      ring
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
    rw [hComp,← Measure.map_map (mU.comp (continuous_parabolicAiryRankedPathTranslate _).measurable)
      continuous_lineEnsembleReflectTime.measurable,map_parabolicAiryRankedPathLaw_reflectTime,
      ← Measure.map_map mU (continuous_parabolicAiryRankedPathTranslate _).measurable,
      map_parabolicAiryRankedPathLaw_translate]
  have hConv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    tendsto_standardAiryEdgeBrownianMelonLaw cV
  rw [hVLaw] at hConv
  apply hConv.congr'
  filter_upwards [eventually_ge_atTop k,(tendsto_standardAiryEdgeBrownianSource x).eventually_le_atBot z]
    with n hk hsz
  let N : ℝ := n+1
  let τ := 2*N^(2/3:ℝ)
  let σ := N^(-(1/3):ℝ)
  let A := brownianMelonRescaledPaths n N τ σ (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ))
  let q : ℝ≥0 := (τ*x).toNNReal
  let u : ℝ≥0 := (N+τ*z).toNNReal
  have hN : 0 < N := by unfold N; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hq : (q:ℝ) = τ*x := Real.coe_toNNReal _ (mul_nonneg hτ.le hx.le)
  have hqu' : τ*x ≤ N+τ*z := by
    have h := mul_le_mul_of_nonneg_left hsz hτ.le
    change τ*(x-N/τ) ≤ τ*z at h
    rw [mul_sub,mul_div_cancel₀ _ hτ.ne'] at h
    linarith only [h]
  have hu : (u:ℝ) = N+τ*z := Real.coe_toNNReal _ ((mul_nonneg hτ.le hx.le).trans hqu')
  have hqu : q ≤ u := by exact_mod_cast (show (q:ℝ) ≤ (u:ℝ) by rwa [hq,hu])
  have mA : Measurable A := measurable_brownianMelonRescaledPaths ..
  let P (f : ℕ → C(ℝ,ℝ)) := brownianRectangleCenteredPrefix x z n k f-2*x*z
  have mP : Measurable P := ((continuous_brownianRectangleCenteredPrefix x z n k).sub continuous_const).measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (brownianMelonDriverLaw.map A).map V = (brownianMelonDriverLaw.map A).map P
  rw [Measure.map_map cV.measurable mA,Measure.map_map mP mA,← map_reversedBrownianRectangleDrivers_eq n u,
    Measure.map_map (cV.measurable.comp mA) (measurable_reversedBrownianRectangleDrivers n u)]
  conv_rhs => rw [map_reversedBrownianRectangleDrivers_eq]
  apply Measure.map_congr
  filter_upwards [hIdentity n hk q u hqu] with p hp
  let Wrev := lineEnsembleTropicalMelon (brownianMelonDriverLines (reversedBrownianRectangleDrivers n u p)) 0 n 0
  have hNorm := brownianRectangleCenteredPrefix_rescale p n k x z hsz
  dsimp only at hNorm
  change brownianRectangleCenteredPrefix x z n k (A p) = _ at hNorm
  change V (A (reversedBrownianRectangleDrivers n u p)) = P (A p)
  unfold V P
  rw [hNorm]
  rw [← hq,← hu,hp]
  have hBack := lineEnsembleBackwardFirstPassage_affineRescale Wrev N (scale := σ) hτ
    (Real.rpow_nonneg hN.le _) (-2*N^(1/3:ℝ)) (fun _ ↦ -2*N^(2/3:ℝ)) k
    (sub_le_self z hx.le)
  change lineEnsembleBackwardFirstPassage (A (reversedBrownianRectangleDrivers n u p)) k (z-x) z = _ at hBack
  rw [show N+τ*(z-x) = (u:ℝ)-q by rw [hu,hq]; ring,← hu] at hBack
  rw [hBack]
  dsimp only [σ,N,Wrev]
  ring

/-- DOV Lemma 6.2 follows from the finite reverse-melon identity by
Brownian reversal, the edge limit, and reflection and parabolic
translation of the canonical Airy paths. -/
theorem brownianRectanglePrefixWeakLimits_of_reversePrefixIdentity
    (hIdentity : BrownianMelonReversePrefixIdentity) : BrownianRectanglePrefixWeakLimits :=
  fun _ hx z k ↦ tendsto_brownianRectangleCenteredPrefix_of_reversePrefixIdentity (hIdentity k) hx z

/-- The fixed-cut prefix weak limits of DOV Lemma 6.2 at all ranks. -/
theorem brownianRectanglePrefixWeakLimits : BrownianRectanglePrefixWeakLimits :=
  brownianRectanglePrefixWeakLimits_of_reversePrefixIdentity brownianMelonReversePrefixIdentity

/-- The fixed-cut prefix limit of DOV Lemma 6.2 at the top rank. -/
theorem tendsto_brownianRectangleCenteredPrefix_zero {x : ℝ} (hx : 0 < x) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (standardAiryEdgeBrownianMelonLaw n).map
      (fun f ↦ brownianRectangleCenteredPrefix x z n 0 f-2*x*z)) atTop
      (nhds (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (fun f ↦ lineEnsembleLastPassage f 0 0 0 x))) :=
  tendsto_brownianRectangleCenteredPrefix_of_reversePrefixIdentity brownianMelonReversePrefixIdentityAt_zero hx z

end HalfSpaceKPZ.Polymer
