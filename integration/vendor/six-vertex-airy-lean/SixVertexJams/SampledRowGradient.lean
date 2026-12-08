import SixVertexJams.SampledRowLimit
import SixVertexJams.CurveEndpoints

/-!
# Derivatives of the sampled-row log-moment limit
-/

namespace SixVertexJams.Probe

open Set Filter Spectral
open scoped Topology

noncomputable section

/-- The derivative with respect to (h), as in (4.4). -/
def jointRowGradientHeight (P : Parameters) (k h : ℝ) : ℝ :=
  let lam := sampledRowTilt ((P.weights.c / P.weights.b) ^ 2) k h
  (secantMeanAtTilt P (lam + k) - secantMeanAtTilt P lam) /
    (stepMean P.weights lam - stepMean P.weights (lam + k))

/-- The derivative with respect to (k), using the upper tangent. -/
def jointRowGradientAbscissa (P : Parameters) (k h : ℝ) : ℝ :=
  let lam := sampledRowTilt ((P.weights.c / P.weights.b) ^ 2) k h
  secantMeanAtTilt P (lam + k) + stepMean P.weights (lam + k) * jointRowGradientHeight P k h

theorem jointRowGradientAbscissa_eq_lower (P : Parameters) {k h : ℝ}
    (hk : 0 < k) (hh : h < 0) :
    let lam := sampledRowTilt ((P.weights.c / P.weights.b) ^ 2) k h
    jointRowGradientAbscissa P k h =
      secantMeanAtTilt P lam + stepMean P.weights lam * jointRowGradientHeight P k h := by
  let q := ((P.weights.c / P.weights.b) ^ (2 : ℕ))
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let lam := sampledRowTilt q k h
  have hlam : 0 < lam := sampledRowTilt_pos hq hk hh
  have hDen : 0 < stepMean P.weights lam - stepMean P.weights (lam + k) :=
    sub_pos.mpr (rowSlope_strictAntiOn hq hlam (add_pos hlam hk) (lt_add_of_pos_right _ hk))
  have hEq : jointRowGradientHeight P k h *
      (stepMean P.weights lam - stepMean P.weights (lam + k)) =
      secantMeanAtTilt P (lam + k) - secantMeanAtTilt P lam := by
    exact div_mul_cancel₀ _ hDen.ne'
  change secantMeanAtTilt P (lam + k) + stepMean P.weights (lam + k) * jointRowGradientHeight P k h =
    secantMeanAtTilt P lam + stepMean P.weights lam * jointRowGradientHeight P k h
  linear_combination -hEq

/-- The derivative (4.4), written as the linear map on the two parameter increments. -/
def jointRowGradient (P : Parameters) (k h : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  jointRowGradientAbscissa P k h • ContinuousLinearMap.fst ℝ ℝ ℝ +
    jointRowGradientHeight P k h • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem hasFDerivAt_jointRowEnergyDifference (P : Parameters) {F : ℝ → ℝ}
    (hF : ∀ u > 0, HasDerivAt F (secantMeanAtTilt P u) u)
    {k h : ℝ} (hk : 0 < k) (hh : h < 0) :
    HasFDerivAt (fun z : ℝ × ℝ =>
      let lam := sampledRowTilt ((P.weights.c / P.weights.b) ^ 2) z.1 z.2
      F (lam + z.1) - F lam) (jointRowGradient P k h) (k, h) := by
  let q := ((P.weights.c / P.weights.b) ^ (2 : ℕ))
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let θ := (k, h)
  let f (z : ℝ × ℝ) := sampledRowTilt q z.1 z.2
  let lam := f θ
  let p := lam + k
  have hl : 0 < lam := sampledRowTilt_pos hq hk hh
  have hp : 0 < p := add_pos hl hk
  let D := fderiv ℝ f θ
  have hD : HasFDerivAt f D θ :=
    (analyticAt_sampledRowTilt hq hk hh).differentiableAt.hasFDerivAt
  have hPlus : HasFDerivAt (fun z : ℝ × ℝ => f z + z.1)
      (D + ContinuousLinearMap.fst ℝ ℝ ℝ) θ :=
    hD.add hasFDerivAt_fst
  have hEnergy := ((hasDerivAt_rowEnergy hq hp).hasFDerivAt.comp θ hPlus).sub
    ((hasDerivAt_rowEnergy hq hl).hasFDerivAt.comp θ hD)
  have hEq : (fun z : ℝ × ℝ => rowEnergy q (f z + z.1) - rowEnergy q (f z)) =ᶠ[𝓝 θ]
      Prod.snd := by
    have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ)) := isOpen_Ioi.prod isOpen_Iio
    filter_upwards [hOpen.eventually_mem (show θ ∈ Ioi (0 : ℝ) ×ˢ Iio 0 from ⟨hk, hh⟩)] with z hz
    exact sampledRowTilt_solves hq hz.1 hz.2
  have hFC := (hasFDerivAt_snd (𝕜 := ℝ) (p := θ)).congr_of_eventuallyEq hEq
  have he := hEnergy.unique hFC
  let vm := stepMean P.weights lam
  let vp := stepMean P.weights p
  have hDiff : 0 < vm - vp :=
    sub_pos.mpr (rowSlope_strictAntiOn hq hl hp (lt_add_of_pos_right _ hk))
  have he' (z : ℝ × ℝ) : (vm - vp) * D z = z.2 + vp * z.1 := by
    have hez := congrArg (fun g : (ℝ × ℝ) →L[ℝ] ℝ => g z) he
    change (D z + z.1) * (-vp) - D z * (-vm) = z.2 at hez
    linear_combination hez
  have hF' := (((hF p hp).hasFDerivAt.comp θ hPlus).sub
    ((hF lam hl).hasFDerivAt.comp θ hD))
  convert hF' using 1
  apply ContinuousLinearMap.ext
  intro z
  let y := jointRowGradientHeight P k h
  have hY : y * (vm - vp) = secantMeanAtTilt P p - secantMeanAtTilt P lam :=
    div_mul_cancel₀ _ hDiff.ne'
  change (secantMeanAtTilt P p + vp * y) * z.1 + y * z.2 =
    (D z + z.1) * secantMeanAtTilt P p - D z * secantMeanAtTilt P lam
  calc
    _ = z.1 * secantMeanAtTilt P p + y * (z.2 + vp * z.1) := by ring
    _ = z.1 * secantMeanAtTilt P p + y * ((vm - vp) * D z) := by rw [he']
    _ = _ := by
      rw [← mul_assoc, hY]
      ring

/-- The derivative of the continuous joint log-moment limit. -/
theorem hasFDerivAt_continuousJointRowRate (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) {k h : ℝ} (hk : 0 < k) (hh : h < 0) :
    HasFDerivAt (fun z : ℝ × ℝ => continuousJointRowRate P z.1 z.2)
      (jointRowGradient P k h) (k, h) :=
  hasFDerivAt_jointRowEnergyDifference P
    (fun _ hu => hasDerivAt_continuous_boundaryFreeEnergy P hr hu) hk hh

end

end SixVertexJams.Probe
