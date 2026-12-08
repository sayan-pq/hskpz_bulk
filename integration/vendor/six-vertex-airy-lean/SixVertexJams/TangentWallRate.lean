import SixVertexJams.TangentRateEndpoints

/-!
# The analytic wall value of the large-deviation rate
-/

namespace SixVertexJams.Probe

open Set Filter Spectral BoundaryTransform
open scoped Topology

noncomputable section

private def boundaryEnergyReflectionConstant (P : Parameters) : ℝ :=
  2 * Real.log ((if P.regime = .antiferroelectric then afHReal P P.gammaPlus
    else continuousHReal P P.gammaPlus) / P.a)

private theorem boundaryFreeEnergyForRegime_reflection (P : Parameters) {l : ℝ} (hl : 0 < l) :
    boundaryFreeEnergyForRegime P l + boundaryFreeEnergyForRegime P (rowFreeEnergy P.weights l) =
      l + rowFreeEnergy P.weights l + boundaryEnergyReflectionConstant P := by
  by_cases hr : P.regime = .antiferroelectric
  · rw [boundaryFreeEnergyForRegime, if_pos hr, boundaryEnergyReflectionConstant, if_pos hr]
    exact boundaryFreeEnergyCandidate_reflection P (afHReal P) (fun _ hx => afHReal_pos P hx)
      (afHReal_reflect P) hl
  · rw [boundaryFreeEnergyForRegime, if_neg hr, boundaryEnergyReflectionConstant, if_neg hr]
    apply boundaryFreeEnergyCandidate_reflection P (continuousHReal P) (fun _ hx => continuousHReal_pos P hx) _ hl
    intro x
    unfold continuousHReal
    rw [mul_sub, Reference.kappa_mul_gamma_sum, Real.sin_pi_sub]

private theorem tendsto_rowFreeEnergy_atTop_zeroRight (W : Weights) :
    Tendsto (rowFreeEnergy W) atTop (𝓝[>] (0 : ℝ)) := by
  let q := (W.c / W.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos W.c_pos W.b_pos) _
  have hE : Tendsto (fun l : ℝ => Real.exp l - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ) Real.tendsto_exp_atTop
  have hInv := (tendsto_inv_atTop_zero.comp hE).const_mul q
  have hArg : Tendsto (fun l => 1 + q / (Real.exp l - 1)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, add_zero, mul_zero, Function.comp_apply] using hInv.const_add (1 : ℝ)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, (eventually_gt_atTop (0 : ℝ)).mono fun _ hl => rowEnergy_pos hq hl⟩
  simpa only [rowFreeEnergy_eq_rowEnergy, rowEnergy, Function.comp_apply, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hArg

private theorem tendsto_boundaryFreeEnergyForRegime_zeroRight (P : Parameters) :
    Tendsto (boundaryFreeEnergyForRegime P) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  suffices h : ∃ F : ℝ → ℝ, F 0 = 0 ∧ EqOn F (boundaryFreeEnergyForRegime P) (Ioi 0) ∧
      AnalyticOnNhd ℝ F (Ici 0) by
    obtain ⟨F, h0, hEq, hA⟩ := h
    have hT : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
      (hA 0 (mem_Ici.mpr le_rfl)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [h0] at hT
    have hNear : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact hT.congr' (hNear.mono fun _ hl => hEq hl)
  by_cases hr : P.regime = .antiferroelectric
  · simpa only [boundaryFreeEnergyForRegime, if_pos hr] using af_boundaryFreeEnergy_analytic_extension P
  · simpa only [boundaryFreeEnergyForRegime, if_neg hr] using continuous_boundaryFreeEnergy_analytic_extension P

private theorem tendsto_boundaryEnergy_sub_id_atTop (P : Parameters) :
    Tendsto (fun l => boundaryFreeEnergyForRegime P l - l) atTop (𝓝 (boundaryEnergyReflectionConstant P)) := by
  let hΛ := tendsto_rowFreeEnergy_atTop_zeroRight P.weights
  have h := ((hΛ.mono_right nhdsWithin_le_nhds).add_const (boundaryEnergyReflectionConstant P)).sub
    ((tendsto_boundaryFreeEnergyForRegime_zeroRight P).comp hΛ)
  rw [zero_add, sub_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun l hl => ?_)
  have hRef := boundaryFreeEnergyForRegime_reflection P hl
  dsimp only [Function.comp_apply]
  linarith only [hRef]

private theorem secantMeanAtTilt_at_rowFreeEnergy (P : Parameters) {l : ℝ} (hl : 0 < l) :
    stepMean P.weights l * secantMeanAtTilt P (rowFreeEnergy P.weights l) =
      secantMeanAtTilt P l + stepMean P.weights l - 1 := by
  let F := boundaryFreeEnergyForRegime P
  let Λ := rowFreeEnergy P.weights
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hΛ := hasDerivAt_rowFreeEnergy P.weights hl
  have hΛpos : 0 < Λ l := rowEnergy_pos hq hl
  have hL := (hasDerivAt_boundaryFreeEnergyForRegime P hl).add
    ((hasDerivAt_boundaryFreeEnergyForRegime P hΛpos).comp l hΛ)
  have hR := ((hasDerivAt_id' l).add hΛ).add_const (boundaryEnergyReflectionConstant P)
  have hNear : ∀ᶠ t in 𝓝 l, 0 < t := Ioi_mem_nhds hl
  have he : (fun t => F t + F (Λ t)) =ᶠ[𝓝 l] (fun t => t + Λ t + boundaryEnergyReflectionConstant P) :=
    hNear.mono fun _ ht => boundaryFreeEnergyForRegime_reflection P ht
  have h := hL.unique (hR.congr_of_eventuallyEq he)
  change secantMeanAtTilt P l + secantMeanAtTilt P (rowFreeEnergy P.weights l) * -stepMean P.weights l =
    1 + -stepMean P.weights l at h
  linear_combination -h

private theorem one_sub_tangentAtTilt (P : Parameters) (y : ℝ) {l : ℝ} (hl : 0 < l) :
    1 - tangentAtTilt P y l =
      stepMean P.weights l * (1 - y - secantMeanAtTilt P (rowFreeEnergy P.weights l)) := by
  rw [tangentAtTilt_eq_secant_add]
  linear_combination secantMeanAtTilt_at_rowFreeEnergy P hl

private theorem tendsto_mul_stepMean_atTop (W : Weights) :
    Tendsto (fun l => l * stepMean W l) atTop (𝓝 0) := by
  let q := (W.c / W.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos W.c_pos W.b_pos) _
  have he : Tendsto (fun l : ℝ => Real.exp (-l)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hn : Tendsto (fun l : ℝ => l * Real.exp (-l)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hD := (he.const_sub 1).mul ((he.const_sub 1).add (he.const_mul q))
  rw [sub_zero, mul_zero, add_zero, mul_one] at hD
  have h := (hn.const_mul q).div hD one_ne_zero
  rw [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  have hE := Real.exp_pos l
  have hM : 0 < Real.exp l - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)
  have ha : 1 - Real.exp (-l) = (Real.exp l - 1) / Real.exp l := by
    rw [Real.exp_neg]
    field_simp
  have hb : 1 - Real.exp (-l) + q * Real.exp (-l) = (Real.exp l - 1 + q) / Real.exp l := by
    rw [ha, Real.exp_neg]
    ring
  change q * (l * Real.exp (-l)) / ((1 - Real.exp (-l)) * (1 - Real.exp (-l) + q * Real.exp (-l))) =
    l * rowSlope q l
  rw [hb, ha, Real.exp_neg, rowSlope]
  field_simp [hE.ne', hM.ne', (add_pos hM hq).ne']

private theorem tendsto_mul_one_sub_tangentAtTilt_atTop (P : Parameters) {y : ℝ}
    (hy : y ∈ arcticHeightRange P) : Tendsto (fun l => l * (1 - tangentAtTilt P y l)) atTop (𝓝 0) := by
  have hU := (tendsto_mul_stepMean_atTop P.weights).mul_const (1 + |y|)
  rw [zero_mul] at hU
  have hc := curveTiltAtHeight_pos P hy
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_ge_atTop (curveTiltAtHeight P y)] with l hl
    exact mul_nonneg (hc.le.trans hl) (sub_nonneg.mpr (tangentAtTilt_lt_one P hy hl).le)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    have hv : 0 < stepMean P.weights l := rowSlope_pos hq hl
    have hS : 0 < secantMeanAtTilt P (rowFreeEnergy P.weights l) :=
      (secantMeanAtTilt_pos_lt_one P (rowEnergy_pos hq hl)).1
    rw [one_sub_tangentAtTilt P y hl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hS, neg_le_abs y]) (mul_nonneg hl.le hv.le)

/-- The reflected positive tilt which optimizes the wall Legendre transform. -/
def wallRateTilt (P : Parameters) (y : ℝ) : ℝ := rowFreeEnergy P.weights (wallTangentTilt P y)

def wallRate (P : Parameters) (y : ℝ) : ℝ :=
  (1 - y) * wallRateTilt P y - boundaryFreeEnergyForRegime P (wallRateTilt P y)

theorem wallRateTilt_spec (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    0 < wallRateTilt P y ∧ secantMeanAtTilt P (wallRateTilt P y) = 1 - y := by
  obtain ⟨⟨ha, _⟩, he⟩ := wallTangentTilt_spec P hy
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hv : 0 < stepMean P.weights (wallTangentTilt P y) := rowSlope_pos hq ha
  refine ⟨rowEnergy_pos hq ha, ?_⟩
  have h := one_sub_tangentAtTilt P y ha
  rw [he, sub_self] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hv.ne')).symm

theorem tendsto_arcticRate_wall (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Tendsto (fun x => arcticRate P (x, y)) (𝓝[<] (1 : ℝ)) (𝓝 (wallRate P y)) := by
  let a := wallTangentTilt P y
  let F := boundaryFreeEnergyForRegime P
  let Λ := rowFreeEnergy P.weights
  let C := boundaryEnergyReflectionConstant P
  let A (x : ℝ) := leftTangentTilt P (x, y)
  let B (x : ℝ) := rightTangentTilt P (x, y)
  have ha := (wallTangentTilt_spec P hy).1.1
  have hRef : F a + F (Λ a) = a + Λ a + C := boundaryFreeEnergyForRegime_reflection P ha
  have hLim : F a - a - y * Λ a - C = wallRate P y := by
    change F a - a - y * Λ a - C = (1 - y) * Λ a - F (Λ a)
    linear_combination hRef
  have hA := tendsto_leftTangentTilt_wall P hy
  have hB := tendsto_rightTangentTilt_wall P hy
  have hΛa := (hasDerivAt_rowFreeEnergy P.weights ha).continuousAt.tendsto.comp hA
  have hFa := (hasDerivAt_boundaryFreeEnergyForRegime P ha).continuousAt.tendsto.comp hA
  have hx : Tendsto (id : ℝ → ℝ) (𝓝[<] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have hΛb := ((tendsto_rowFreeEnergy_atTop_zeroRight P.weights).mono_right nhdsWithin_le_nhds).comp hB
  have hFb := (tendsto_boundaryEnergy_sub_id_atTop P).comp hB
  have h0 : Tendsto (fun x => B x * (1 - x)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine ((tendsto_mul_one_sub_tangentAtTilt_atTop P hy).comp hB).congr' ?_
    filter_upwards [eventually_mem_largeDeviationDomain_wall P hy] with x hx
    have h := (rightTangentTilt_spec P hx).2
    change tangentAtTilt P y (B x) = x at h
    change B x * (1 - tangentAtTilt P y (B x)) = B x * (1 - x)
    rw [h]
  have h := ((((hFa.sub (hA.mul hx)).add ((hΛb.sub hΛa).const_mul y)).sub hFb).sub h0)
  rw [mul_one, zero_sub, mul_neg, ← sub_eq_add_neg, sub_zero, hLim] at h
  refine h.congr fun x => ?_
  change F (A x) - A x * x + y * (Λ (B x) - Λ (A x)) - (F (B x) - B x) - B x * (1 - x) = _
  change F (A x) - A x * x + y * (Λ (B x) - Λ (A x)) - (F (B x) - B x) - B x * (1 - x) =
    (B x - A x) * x + y * (Λ (B x) - Λ (A x)) - F (B x) + F (A x)
  ring

/-- The wall value is the supremum in (4.7), attained at the reflected tangent. -/
theorem isGreatest_wallLegendre (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    IsGreatest ((fun t => (1 - y) * t - boundaryFreeEnergyForRegime P t) '' Ioi 0) (wallRate P y) := by
  let f (t : ℝ) := (1 - y) * t - boundaryFreeEnergyForRegime P t
  let a := wallRateTilt P y
  obtain ⟨ha, hEq⟩ := wallRateTilt_spec P hy
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hm : StrictMonoOn (secantMeanAtTilt P) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun _ hl => (hasDerivAt_secantMeanAtTilt P hl).continuousAt.continuousWithinAt
    rw [isOpen_Ioi.interior_eq]
    intro l hl
    rw [(hasDerivAt_secantMeanAtTilt P hl).deriv]
    have h := arcticHeight_mul_variance (F₂ := secantMeanDerivativeAtTilt P) hq hl
    rw [← curveHeightAtTilt_eq_arcticHeight P hl] at h
    rw [← h]
    exact mul_pos (curveAtTilt_ranges P hl).1 (rowVariance_pos hq hl)
  have hD {t : ℝ} (ht : 0 < t) : HasDerivAt f (1 - y - secantMeanAtTilt P t) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (1 - y)).sub (hasDerivAt_boundaryFreeEnergyForRegime P ht))
  have hC : ContinuousOn f (Ioi 0) := fun _ ht => (hD ht).continuousAt.continuousWithinAt
  have hL : StrictMonoOn f (Ioc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (hC.mono (fun _ ht => ht.1))
    rw [interior_Ioc]
    intro l hl
    rw [(hD hl.1).deriv, ← hEq]
    exact sub_pos.mpr (hm hl.1 ha hl.2)
  have hR : StrictAntiOn f (Ici a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hC.mono (fun _ ht => ha.trans_le ht))
    rw [interior_Ici]
    intro l hl
    have hl0 := ha.trans hl
    rw [(hD hl0).deriv, ← hEq]
    exact sub_neg.mpr (hm ha hl0 hl)
  refine ⟨⟨a, ha, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change f t ≤ f a
  rcases le_total t a with h | h
  · exact hL.monotoneOn ⟨ht, h⟩ ⟨ha, le_rfl⟩ h
  · exact hR.antitoneOn (mem_Ici.mpr (le_refl a)) h h

theorem wallRate_eq_sSup (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    wallRate P y = sSup ((fun t => (1 - y) * t - boundaryFreeEnergyForRegime P t) '' Ioi 0) :=
  (isGreatest_wallLegendre P hy).csSup_eq.symm

/-- The rate extended by its two limiting values at the edge and right wall. -/
def closedArcticRate (P : Parameters) (y x : ℝ) : ℝ :=
  if x ≤ arcticGraph P y then 0 else
    if 1 ≤ x then wallRate P y else arcticRate P (x, y)

theorem closedArcticRate_of_le_edge (P : Parameters) {y x : ℝ} (hx : x ≤ arcticGraph P y) :
    closedArcticRate P y x = 0 := if_pos hx

theorem closedArcticRate_of_ge_wall (P : Parameters) {y x : ℝ}
    (hy : y ∈ arcticHeightRange P) (hx : 1 ≤ x) : closedArcticRate P y x = wallRate P y := by
  rw [closedArcticRate, if_neg ((arcticGraph_lt_one P hy).trans_le hx).not_ge, if_pos hx]

theorem closedArcticRate_of_mem (P : Parameters) {y x : ℝ} (hx : x ∈ Ioo (arcticGraph P y) 1) :
    closedArcticRate P y x = arcticRate P (x, y) := by
  rw [closedArcticRate, if_neg hx.1.not_ge, if_neg hx.2.not_ge]

theorem continuous_closedArcticRate (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Continuous (closedArcticRate P y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let g := arcticGraph P y
  rcases lt_trichotomy x g with hx | hEq | hx
  · have hNear : ∀ᶠ w in 𝓝 x, w < g := Iio_mem_nhds hx
    have h : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] closedArcticRate P y :=
      hNear.mono fun _ hw => (closedArcticRate_of_le_edge P hw.le).symm
    exact continuousAt_const.congr h
  · subst x
    apply continuousAt_iff_continuous_left'_right'.mpr
    rw [ContinuousWithinAt, ContinuousWithinAt, closedArcticRate_of_le_edge P le_rfl]
    have hNear : ∀ᶠ x in 𝓝[<] g, x < g := self_mem_nhdsWithin
    refine ⟨tendsto_const_nhds.congr' (hNear.mono fun _ hx => (closedArcticRate_of_le_edge P hx.le).symm), ?_⟩
    refine (tendsto_arcticRate_edge P hy).congr' ((eventually_mem_largeDeviationDomain_edge P hy).mono ?_)
    intro w hw
    exact (closedArcticRate_of_mem P ⟨hw.2.1, hw.2.2⟩).symm
  · rcases lt_trichotomy x 1 with hx1 | hEq | hx1
    · have hZ : (x, y) ∈ largeDeviationDomain P := ⟨hy, hx, hx1⟩
      have hA : AnalyticAt ℝ (fun w => arcticRate P (w, y)) x :=
        (analyticAt_arcticRate P hZ).comp (f := fun w : ℝ => (w, y)) (analyticAt_id.prod analyticAt_const)
      have hNear : ∀ᶠ w in 𝓝 x, w ∈ Ioo g 1 := isOpen_Ioo.eventually_mem (show x ∈ Ioo g 1 from ⟨hx, hx1⟩)
      exact hA.continuousAt.congr (hNear.mono fun _ hw => (closedArcticRate_of_mem P hw).symm)
    · subst x
      apply continuousAt_iff_continuous_left'_right'.mpr
      rw [ContinuousWithinAt, ContinuousWithinAt, closedArcticRate_of_ge_wall P hy le_rfl]
      refine ⟨(tendsto_arcticRate_wall P hy).congr' ((eventually_mem_largeDeviationDomain_wall P hy).mono ?_), ?_⟩
      · intro w hw
        exact (closedArcticRate_of_mem P ⟨hw.2.1, hw.2.2⟩).symm
      · have hNear : ∀ᶠ w in 𝓝[>] (1 : ℝ), 1 < w := self_mem_nhdsWithin
        exact tendsto_const_nhds.congr' (hNear.mono fun _ hw => (closedArcticRate_of_ge_wall P hy hw.le).symm)
    · have hNear : ∀ᶠ w in 𝓝 x, (1 : ℝ) < w := Ioi_mem_nhds hx1
      exact continuousAt_const.congr (hNear.mono fun _ hw => (closedArcticRate_of_ge_wall P hy hw.le).symm)

end

end SixVertexJams.Probe
