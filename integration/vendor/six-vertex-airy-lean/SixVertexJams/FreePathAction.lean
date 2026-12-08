import SixVertexJams.TangentAnalytic

/-!
# Free path action

The supporting affine family in (4.12) has a unique maximizer at each
positive speed. The walk variance gives the curvature of its Legendre
transform.
-/

namespace SixVertexJams

open Set Filter Spectral
open scoped Topology

noncomputable section

/-- The affine action at a fixed positive tilt. -/
def freePathSupport (W : Weights) (u w : ℝ) : ℝ :=
  -u * w - rowFreeEnergy W u

/-- The free path action of (4.12), on nonnegative speeds. -/
def freePathAction (W : Weights) (w : ℝ) : ℝ :=
  sSup ((fun u => freePathSupport W u w) '' Ioi 0)

private theorem bddAbove_freePathSupport (W : Weights) {w : ℝ} (hw : 0 ≤ w) :
    BddAbove ((fun u => freePathSupport W u w) '' Ioi 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hw).trans
    (rowFreeEnergy_pos W hu).le)

theorem freePathSupport_le_action (W : Weights) {u w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) :
    freePathSupport W u w ≤ freePathAction W w :=
  le_csSup (bddAbove_freePathSupport W hw) (mem_image_of_mem _ hu)

theorem freePathAction_nonpos (W : Weights) {w : ℝ} (hw : 0 ≤ w) :
    freePathAction W w ≤ 0 := by
  apply csSup_le (show ((fun u => freePathSupport W u w) '' Ioi (0 : ℝ)).Nonempty from
    ⟨_, mem_image_of_mem _ (by norm_num : 0 < (1 : ℝ))⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hw).trans
    (rowFreeEnergy_pos W hu).le)

theorem stepMean_strictAntiOn (W : Weights) : StrictAntiOn (stepMean W) (Ioi 0) := by
  simp only [stepMean_eq_rowSlope]
  exact rowSlope_strictAntiOn (pow_pos (div_pos W.c_pos W.b_pos) _)

theorem existsUnique_stepMean_eq (W : Weights) {w : ℝ} (hw : 0 < w) :
    ∃! u : ℝ, 0 < u ∧ stepMean W u = w := by
  have hFilt : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioi 0 := self_mem_nhdsWithin
  have hgt : ∀ᶠ u in 𝓝[>] (0 : ℝ), w < stepMean W u :=
    (tendsto_atTop.mp (tendsto_stepMean_zeroRight W) (w + 1)).mono fun u hu => by linarith
  obtain ⟨u, hu, hmu⟩ := (hFilt.and hgt).exists
  obtain ⟨v, huv, hmv⟩ := ((eventually_gt_atTop u).and
    ((tendsto_stepMean_atTop W).eventually_lt_const hw)).exists
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc' huv.le
    (fun t ht => (analyticAt_stepMean W (hu.trans_le ht.1)).continuousAt.continuousWithinAt)
    (show w ∈ Icc (stepMean W v) (stepMean W u) from ⟨hmv.le, hmu.le⟩)
  · exact ⟨l, ⟨hu.trans_le hl.1, he⟩, fun s hs =>
      (stepMean_strictAntiOn W).injOn hs.1 (hu.trans_le hl.1) (hs.2.trans he.symm)⟩

private theorem hasDerivAt_freePathSupport (W : Weights) (w : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => freePathSupport W u w) (stepMean W u - w) u := by
  have h := (((hasDerivAt_id' u).neg.mul_const w).sub (hasDerivAt_rowFreeEnergy W hu))
  exact h.congr_deriv (by ring)

/-- The supporting affine function in (4.12) has a strict maximum in the
tilt at the parameter with the specified positive mean. -/
theorem freePathSupport_lt_at_mean (W : Weights) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hne : v ≠ u) :
    freePathSupport W v (stepMean W u) < freePathSupport W u (stepMean W u) := by
  let f := fun l => freePathSupport W l (stepMean W u)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm : StrictMonoOn f (Ioc 0 u) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
        (fun _ hl => (hasDerivAt_freePathSupport W _ hl.1).continuousAt.continuousWithinAt)
      intro l hl
      rw [interior_Ioc] at hl
      rw [(hasDerivAt_freePathSupport W _ hl.1).deriv]
      exact sub_pos.mpr ((stepMean_strictAntiOn W) hl.1 hu hl.2)
    exact hm ⟨hv, hlt.le⟩ ⟨hu, le_rfl⟩ hlt
  · have hm : StrictAntiOn f (Ici u) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun _ hl => (hasDerivAt_freePathSupport W _ (hu.trans_le hl)).continuousAt.continuousWithinAt)
      intro l hl
      rw [interior_Ici] at hl
      rw [(hasDerivAt_freePathSupport W _ (hu.trans hl)).deriv]
      exact sub_neg.mpr ((stepMean_strictAntiOn W) hu (hu.trans hl) hl)
    exact hm (mem_Ici.mpr (le_refl u)) (mem_Ici.mpr hlt.le) hlt

theorem freePathAction_at_mean (W : Weights) {u : ℝ} (hu : 0 < u) :
    freePathAction W (stepMean W u) = freePathSupport W u (stepMean W u) := by
  have hp : 0 < stepMean W u := by
    rw [stepMean_eq_rowSlope]
    exact rowSlope_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hu
  refine le_antisymm (csSup_le ⟨_, mem_image_of_mem _ hu⟩ ?_) (freePathSupport_le_action W hu hp.le)
  rintro _ ⟨v, hv, rfl⟩
  by_cases he : v = u
  · rw [he]
  · exact (freePathSupport_lt_at_mean W hu hv he).le

theorem tendsto_rowFreeEnergy_atTop (W : Weights) :
    Tendsto (rowFreeEnergy W) atTop (𝓝 0) := by
  let q := (W.c / W.b) ^ (2 : ℕ)
  have hE : Tendsto (fun u : ℝ => Real.exp u - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-1 : ℝ) Real.tendsto_exp_atTop
  have h := ((tendsto_inv_atTop_zero.comp hE).const_mul q).const_add 1
  have ht : Tendsto (fun u : ℝ => stepNormalizer W u) atTop (𝓝 1) := by
    simpa only [stepNormalizer, div_eq_mul_inv, Function.comp_apply, mul_zero, add_zero, q] using h
  simpa only [rowFreeEnergy, Real.log_one] using
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ht

theorem freePathAction_zero (W : Weights) : freePathAction W 0 = 0 := by
  apply le_antisymm (freePathAction_nonpos W le_rfl)
  have h : Tendsto (fun l => -(rowFreeEnergy W l)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_rowFreeEnergy_atTop W).neg
  apply le_of_tendsto h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  simpa only [freePathSupport, mul_zero, zero_sub] using freePathSupport_le_action W hl (w := 0) le_rfl


/-- The affine support at a given tilt touches the free action only at that
tilt's mean speed. This includes zero in the comparison domain. -/
theorem freePathAction_strict_support (W : Weights) {u w : ℝ} (hu : 0 < u) (hw : 0 ≤ w)
    (hne : w ≠ stepMean W u) :
    freePathSupport W u w < freePathAction W w := by
  rcases eq_or_lt_of_le hw with rfl | hw
  · rw [freePathAction_zero]
    simpa only [freePathSupport, mul_zero, zero_sub, neg_lt_zero] using rowFreeEnergy_pos W hu
  · obtain ⟨v, ⟨hv, hve⟩, _⟩ := existsUnique_stepMean_eq W hw
    have hne' : u ≠ v := by
      intro he
      subst v
      exact hne hve.symm
    rw [← hve, freePathAction_at_mean W hv]
    exact freePathSupport_lt_at_mean W hv hu hne'


private theorem stepMean_pos (W : Weights) {u : ℝ} (hu : 0 < u) :
    0 < stepMean W u := by
  rw [stepMean_eq_rowSlope]
  exact rowSlope_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hu

private def speedOrderIso (W : Weights) : Ioi (0 : ℝ) ≃o (Ioi (0 : ℝ))ᵒᵈ := by
  let f : Ioi (0 : ℝ) → (Ioi (0 : ℝ))ᵒᵈ := fun u =>
    OrderDual.toDual ⟨stepMean W u, stepMean_pos W u.property⟩
  have hm : StrictMono f := fun u v huv => (stepMean_strictAntiOn W) u.property v.property huv
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨u, ⟨hu, he⟩, _⟩ := existsUnique_stepMean_eq W (OrderDual.ofDual v).property
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  exact StrictMono.orderIsoOfSurjective f hm hs

/-- The unique maximizing positive tilt at a positive speed. -/
def freePathTilt (W : Weights) (w : ℝ) : ℝ :=
  if hw : w ∈ Ioi 0 then
    ((speedOrderIso W).symm (OrderDual.toDual ⟨w, hw⟩) : ℝ)
  else 0

theorem freePathTilt_pos (W : Weights) {w : ℝ} (hw : 0 < w) :
    0 < freePathTilt W w := by
  have hw' : w ∈ Ioi (0 : ℝ) := hw
  rw [freePathTilt, dif_pos hw']
  exact ((speedOrderIso W).symm (OrderDual.toDual ⟨w, hw⟩)).property

theorem stepMean_freePathTilt (W : Weights) {w : ℝ} (hw : 0 < w) :
    stepMean W (freePathTilt W w) = w := by
  have hw' : w ∈ Ioi (0 : ℝ) := hw
  rw [freePathTilt, dif_pos hw']
  exact congrArg (fun v : (Ioi (0 : ℝ))ᵒᵈ => ((OrderDual.ofDual v : Ioi (0 : ℝ)) : ℝ))
    ((speedOrderIso W).apply_symm_apply (OrderDual.toDual ⟨w, hw⟩))

theorem freePathTilt_stepMean (W : Weights) {u : ℝ} (hu : 0 < u) :
    freePathTilt W (stepMean W u) = u :=
  (stepMean_strictAntiOn W).injOn (freePathTilt_pos W (stepMean_pos W hu)) hu
    (stepMean_freePathTilt W (stepMean_pos W hu))

theorem continuousOn_freePathTilt (W : Weights) : ContinuousOn (freePathTilt W) (Ioi 0) := by
  letI : OrderTopology (Ioi (0 : ℝ)) := by infer_instance
  apply continuousOn_iff_continuous_restrict.mpr
  have hC : Continuous (fun w : Ioi (0 : ℝ) =>
      ((speedOrderIso W).symm (OrderDual.toDual w) : ℝ)) :=
    continuous_subtype_val.comp ((speedOrderIso W).symm.continuous.comp continuous_id)
  convert hC using 1
  funext w
  rw [restrict_apply, freePathTilt, dif_pos w.property]

theorem hasDerivAt_freePathTilt (W : Weights) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (freePathTilt W)
      ((-rowVariance ((W.c / W.b) ^ 2) (freePathTilt W w))⁻¹) w := by
  have hOpen : Ioi (0 : ℝ) ∈ 𝓝 w := Ioi_mem_nhds hw
  have hC := (continuousOn_freePathTilt W).continuousAt hOpen
  have hu := freePathTilt_pos W hw
  have hq : 0 < (W.c / W.b) ^ (2 : ℕ) := pow_pos (div_pos W.c_pos W.b_pos) _
  apply HasDerivAt.of_local_left_inverse hC (hasDerivAt_stepMean W hu)
    (neg_ne_zero.mpr (rowVariance_pos hq hu).ne')
  filter_upwards [hOpen] with z hz
  exact stepMean_freePathTilt W hz

theorem freePathAction_eq_optimum (W : Weights) {w : ℝ} (hw : 0 < w) :
    freePathAction W w = freePathSupport W (freePathTilt W w) w := by
  conv_lhs => rw [← stepMean_freePathTilt W hw]
  rw [freePathAction_at_mean W (freePathTilt_pos W hw), stepMean_freePathTilt W hw]

/-- The first derivative in (4.13) is the negative maximizing tilt. -/
theorem hasDerivAt_freePathAction (W : Weights) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (freePathAction W) (-freePathTilt W w) w := by
  have hT := hasDerivAt_freePathTilt W hw
  have hE := (hasDerivAt_rowFreeEnergy W (freePathTilt_pos W hw)).comp w hT
  have h := (hT.neg.fun_mul (hasDerivAt_id' w)).sub hE
  rw [stepMean_freePathTilt W hw] at h
  apply (h.congr_deriv (by simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hw] with v hv
  exact freePathAction_eq_optimum W hv

/-- The second derivative in (4.13) is the reciprocal variance. -/
theorem hasDerivAt_deriv_freePathAction (W : Weights) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (deriv (freePathAction W))
      (rowVariance ((W.c / W.b) ^ 2) (freePathTilt W w))⁻¹ w := by
  have h := (hasDerivAt_freePathTilt W hw).neg
  rw [inv_neg, neg_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hw] with v hv
  exact (hasDerivAt_freePathAction W hv).deriv

theorem continuousAt_freePathAction_zero_right (W : Weights) :
    Tendsto (freePathAction W) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_rowFreeEnergy_atTop W).eventually_lt_const (neg_pos.mpr ha))).exists
    have hp : a < freePathSupport W u 0 := by
      simp only [freePathSupport, mul_zero, zero_sub]
      linarith
    have hC : Continuous (freePathSupport W u) := by
      unfold freePathSupport
      fun_prop
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hp |> hC.continuousAt), self_mem_nhdsWithin] with w hw h0
    exact hw.trans_le (freePathSupport_le_action W hu h0)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (freePathAction_nonpos W hw).trans_lt ha

end

end SixVertexJams
