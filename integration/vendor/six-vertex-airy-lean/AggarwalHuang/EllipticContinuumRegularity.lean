import AggarwalHuang.EllipticCampanatoSchauder

/-!
# Continuum 2D Elliptic Regularity Toolkit (Caccioppoli, Poincaré, Widman Hole-Filling, Difference-Quotient Schauder)

This module provides the continuum interior regularity estimates used by both
the inverse-height PDE engine (`InverseHeightRegularity.lean`) and the tall-edge
regularity analysis:

1. Explicit `C¹` cubic Hermite cutoffs (`cubicCutoff1D`, `cubicCutoff2D`) with
   explicit gradient bound `≤ 4 / (R - r)`, extension of `IsWeakDivEllipticRHS.weak_pde`
   from `C^∞_c` to `C^1_c` test functions, and the continuum Caccioppoli inequality
   (`continuum_caccioppoli_ball`).
2. 2D rectangular & square-annulus Poincaré inequalities (`rect_poincare_2d`,
   `sqAnnulus_poincare_2d`) via 1D FTC + Fubini + Cauchy–Schwarz, plus 2D
   continuum Widman hole-filling (`continuum_widman_holder`) feeding directly into
   `campanato_holder_embedding` to give uniform scale-invariant `C^{0, α}` bounds
   for `C¹` solutions of `div(diag(1, a) ∇w) = 0`.
3. Difference-quotient Schauder upgrade (`schauder_diffQuotient_C2_step`): upgrades
   a `C¹` solution of `div(diag(1, a) ∇w) = div(f₁, f₂)` with `C^{1, γ}` coefficients
   and right-hand side to a `C²` solution with quantitative `C^{0, γ/2}` bounds on
   all second partial derivatives.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter
open scoped Topology Real ENNReal InnerProductSpace Convolution

noncomputable section

/-! ### Part 1: Explicit `C¹` Cubic Cutoffs, `C¹_c` Weak Testing, and Continuum Caccioppoli -/

/-- Explicit 1D `C¹` cubic Hermite cutoff equal to `1` on `[-r, r]`, `0` outside `(-R, R)`,
taking values in `[0, 1]`, with explicit derivative bound `|deriv| ≤ (3/2) / (R - r)`. -/
def cubicCutoff1D (r R x : ℝ) : ℝ :=
  if |x| ≤ r then 1
  else if R ≤ |x| then 0
  else
    let u := (|x| - r) / (R - r)
    (1 - u) ^ 2 * (1 + 2 * u)

private lemma tsupport_fderiv_apply_subset {ψ : ℝ × ℝ → ℝ} (v : ℝ × ℝ) :
    tsupport (fun p => fderiv ℝ ψ p v) ⊆ tsupport ψ :=
  (closure_minimal (fun p hp => subset_tsupport (fderiv ℝ ψ) fun h0 => by apply hp; simp [h0])
    (isClosed_tsupport _)).trans (tsupport_fderiv_subset ℝ)

/-- Explicit derivative of `cubicCutoff1D r R x`. -/
def cubicCutoff1DDeriv (r R x : ℝ) : ℝ :=
  if |x| ≤ r then 0
  else if R ≤ |x| then 0
  else
    -(6 * ((|x| - r) / (R - r)) * (1 - (|x| - r) / (R - r)) / (R - r)) * (if 0 ≤ x then (1 : ℝ) else -1)

lemma cubicCutoff1D_bounds {r R : ℝ} (hrR : r < R) (x : ℝ) :
    0 ≤ cubicCutoff1D r R x ∧ cubicCutoff1D r R x ≤ 1 := by
  unfold cubicCutoff1D
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · push_neg at h1 h2
    have hD : 0 < R - r := sub_pos.mpr hrR
    let u := (|x| - r) / (R - r)
    have hu0 : 0 ≤ u := div_nonneg (by linarith only [h1]) hD.le
    have hu1 : u ≤ 1 := (div_le_one hD).mpr (by linarith only [h2])
    have h1mu : 0 ≤ 1 - u := by linarith only [hu1]
    constructor
    · exact mul_nonneg (sq_nonneg _) (by linarith only [hu0])
    · have hDiff : 1 - (1 - u) ^ 2 * (1 + 2 * u) = u ^ 2 * (3 - 2 * u) := by ring
      have hNN : 0 ≤ u ^ 2 * (3 - 2 * u) := mul_nonneg (sq_nonneg u) (by linarith only [hu1])
      linarith only [hDiff, hNN]

lemma cubicCutoff1D_eq_one {r R x : ℝ} (hx : |x| ≤ r) : cubicCutoff1D r R x = 1 := by
  unfold cubicCutoff1D; rw [if_pos hx]

lemma cubicCutoff1D_eq_zero {r R x : ℝ} (hrR : r < R) (hx : R ≤ |x|) : cubicCutoff1D r R x = 0 := by
  unfold cubicCutoff1D; rw [if_neg (by linarith only [hrR, hx]), if_pos hx]

lemma cubicCutoff1DDeriv_abs_le {r R : ℝ} (hrR : r < R) (x : ℝ) :
    |cubicCutoff1DDeriv r R x| ≤ (3 / 2 : ℝ) / (R - r) := by
  have hD : 0 < R - r := sub_pos.mpr hrR
  unfold cubicCutoff1DDeriv
  by_cases h1 : |x| ≤ r
  · rw [if_pos h1, abs_zero]; positivity
  · rw [if_neg h1]
    by_cases h2 : R ≤ |x|
    · rw [if_pos h2, abs_zero]; positivity
    · rw [if_neg h2]; push_neg at h1 h2
      let u := (|x| - r) / (R - r)
      have hu0 : 0 ≤ u := div_nonneg (by linarith only [h1]) hD.le
      have hu1 : u ≤ 1 := (div_le_one hD).mpr (by linarith only [h2])
      have hSgn : |(if 0 ≤ x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      have hNumNN : 0 ≤ 6 * u * (1 - u) := by nlinarith only [hu0, hu1]
      change |-(6 * u * (1 - u) / (R - r)) * (if 0 ≤ x then (1 : ℝ) else -1)| ≤ (3 / 2 : ℝ) / (R - r)
      rw [abs_mul, hSgn, mul_one, abs_neg, abs_of_nonneg (div_nonneg hNumNN hD.le)]
      refine div_le_div_of_nonneg_right ?_ hD.le
      nlinarith only [sq_nonneg (u - 1 / 2)]

lemma cubicCutoff1DDeriv_eq_zero_of_le {r R x : ℝ} (hx : |x| ≤ r) :
    cubicCutoff1DDeriv r R x = 0 := by
  unfold cubicCutoff1DDeriv; rw [if_pos hx]

lemma cubicCutoff1DDeriv_eq_zero_of_ge {r R x : ℝ} (hrR : r < R) (hx : R ≤ |x|) :
    cubicCutoff1DDeriv r R x = 0 := by
  unfold cubicCutoff1DDeriv; rw [if_neg (by linarith only [hrR, hx]), if_pos hx]

lemma cubicCutoff1D_hasDerivAt {r R : ℝ} (hr : 0 < r) (hrR : r < R) (x : ℝ) :
    HasDerivAt (cubicCutoff1D r R) (cubicCutoff1DDeriv r R x) x := by
  have hD : 0 < R - r := sub_pos.mpr hrR
  by_cases hLt : |x| < r
  · have hEq : cubicCutoff1D r R =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hLt))
        fun y hy => cubicCutoff1D_eq_one (le_of_lt hy)
    rw [cubicCutoff1DDeriv_eq_zero_of_le hLt.le]
    exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hEq
  · by_cases hGt : R < |x|
    · have hEq : cubicCutoff1D r R =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hGt))
          fun y hy => cubicCutoff1D_eq_zero hrR (le_of_lt hy)
      rw [cubicCutoff1DDeriv_eq_zero_of_ge hrR hGt.le]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
    · push_neg at hLt hGt
      -- Now `r ≤ |x| ≤ R`, so `x ≠ 0`!
      have hxNe : x ≠ 0 := by intro h0; subst h0; simp at hLt; linarith only [hr, hLt]
      -- Auxiliary polynomial `P(y) = (1 - (|y| - r)/(R - r))² (1 + 2 (|y| - r)/(R - r))`:
      let P (y : ℝ) : ℝ :=
        let u := (|y| - r) / (R - r)
        (1 - u) ^ 2 * (1 + 2 * u)
      have hPDeriv (y : ℝ) (hyNe : y ≠ 0) :
          HasDerivAt P (-(6 * ((|y| - r) / (R - r)) * (1 - (|y| - r) / (R - r)) / (R - r)) *
            (if 0 ≤ y then (1 : ℝ) else -1)) y := by
        have hAbs : HasDerivAt (fun t : ℝ => |t|) (if 0 ≤ y then (1 : ℝ) else -1) y := by
          rcases lt_or_gt_of_ne hyNe with hNeg | hPos
          · rw [if_neg (not_le.mpr hNeg)]
            exact (hasDerivAt_id y).neg.congr_of_eventuallyEq
              (Filter.eventually_of_mem (Iio_mem_nhds hNeg) fun t ht => abs_of_neg ht)
          · rw [if_pos hPos.le]
            exact (hasDerivAt_id y).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds hPos) fun t ht => abs_of_pos ht)
        have hu : HasDerivAt (fun t : ℝ => (|t| - r) / (R - r))
            ((if 0 ≤ y then (1 : ℝ) else -1) / (R - r)) y :=
          (hAbs.sub_const r).div_const (R - r)
        let u₀ := (|y| - r) / (R - r)
        have hPoly : HasDerivAt (fun u : ℝ => (1 - u) ^ 2 * (1 + 2 * u)) (-6 * u₀ * (1 - u₀)) u₀ := by
          have h1' : HasDerivAt (fun u : ℝ => 1 - u) (-1) u₀ := by
            simpa only [Pi.sub_apply, id_eq, zero_sub] using! (hasDerivAt_const u₀ (1 : ℝ)).sub (hasDerivAt_id u₀)
          have h1 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (2 * (1 - u₀) ^ 1 * (-1)) u₀ := by
            simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide] using! h1'.pow 2
          have h2 : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 u₀ := by
            simpa only [Pi.add_apply, id_eq, zero_add, mul_one] using!
              (hasDerivAt_const u₀ (1 : ℝ)).add ((hasDerivAt_id u₀).const_mul 2)
          convert h1.mul h2 using 1
          ring
        have hComp := hPoly.comp y hu
        convert hComp using 1
        · rfl
        · ring
      rcases eq_or_lt_of_le hLt with hEqR | hGtR
      · -- At `|x| = r`: derivative is `0`!
        rw [cubicCutoff1DDeriv_eq_zero_of_le hEqR.symm.le]
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        have hPD := hPDeriv x hxNe
        have hU0 : (|x| - r) / (R - r) = 0 := by rw [← hEqR, sub_self, zero_div]
        rw [hU0, mul_zero, zero_mul, zero_div, neg_zero, zero_mul] at hPD
        have hP0 : P x = 1 := by dsimp only [P]; rw [hU0]; norm_num
        have hLo := hasDerivAt_iff_isLittleO_nhds_zero.mp hPD
        rw [Asymptotics.isLittleO_iff] at hLo ⊢
        intro c hc
        filter_upwards [hLo hc, Metric.ball_mem_nhds (0 : ℝ) hD] with h hh hBall
        have hAbsH : |h| < R - r := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hBall
        have hxR : |x + h| < R := by
          have hT := abs_add_le x h; linarith only [hT, hEqR, hAbsH]
        rw [cubicCutoff1D_eq_one hEqR.symm.le]
        by_cases h1 : |x + h| ≤ r
        · rw [cubicCutoff1D_eq_one h1, sub_self, smul_zero, sub_self, norm_zero]; positivity
        · have hC : cubicCutoff1D r R (x + h) = P (x + h) := by
            unfold cubicCutoff1D; rw [if_neg h1, if_neg (not_le.mpr hxR)]
          rw [hC, ← hP0]; exact hh
      · rcases eq_or_lt_of_le hGt with hEqR | hLtR
        · -- At `|x| = R`: derivative is `0`!
          rw [cubicCutoff1DDeriv_eq_zero_of_ge hrR hEqR.ge]
          rw [hasDerivAt_iff_isLittleO_nhds_zero]
          have hPD := hPDeriv x hxNe
          have hU1 : (|x| - r) / (R - r) = 1 := by rw [hEqR, div_self hD.ne']
          rw [hU1, sub_self, mul_zero, zero_div, neg_zero, zero_mul] at hPD
          have hP1 : P x = 0 := by dsimp only [P]; rw [hU1]; norm_num
          have hLo := hasDerivAt_iff_isLittleO_nhds_zero.mp hPD
          rw [Asymptotics.isLittleO_iff] at hLo ⊢
          intro c hc
          filter_upwards [hLo hc, Metric.ball_mem_nhds (0 : ℝ) hD] with h hh hBall
          have hAbsH : |h| < R - r := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hBall
          have hxR : r < |x + h| := by
            have hT := abs_sub_abs_le_abs_sub x (-h)
            rw [sub_neg_eq_add, abs_neg] at hT; linarith only [hT, hEqR, hAbsH]
          rw [cubicCutoff1D_eq_zero hrR hEqR.ge]
          by_cases h2 : R ≤ |x + h|
          · rw [cubicCutoff1D_eq_zero hrR h2, sub_self, smul_zero, sub_self, norm_zero]; positivity
          · have hC : cubicCutoff1D r R (x + h) = P (x + h) := by
              unfold cubicCutoff1D; rw [if_neg (not_le.mpr hxR), if_neg h2]
            rw [hC]; rw [hP1] at hh; exact hh
        · -- Strictly inside `(r, R)`: `cubicCutoff1D r R =ᶠ[𝓝 x] P`!
          have hMem : {y : ℝ | r < |y| ∧ |y| < R} ∈ 𝓝 x :=
            Filter.inter_mem (continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hGtR))
              (continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hLtR))
          have hEq : cubicCutoff1D r R =ᶠ[𝓝 x] P := Filter.eventually_of_mem hMem fun y hy => by
            unfold cubicCutoff1D; rw [if_neg (not_le.mpr hy.1), if_neg (not_le.mpr hy.2)]
          have hDerEq : cubicCutoff1DDeriv r R x =
              -(6 * ((|x| - r) / (R - r)) * (1 - (|x| - r) / (R - r)) / (R - r)) *
                (if 0 ≤ x then (1 : ℝ) else -1) := by
            unfold cubicCutoff1DDeriv; rw [if_neg (not_le.mpr hGtR), if_neg (not_le.mpr hLtR)]
          rw [hDerEq]
          exact (hPDeriv x hxNe).congr_of_eventuallyEq hEq

lemma cubicCutoff1D_contDiff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ 1 (cubicCutoff1D r R) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (cubicCutoff1D_hasDerivAt hr hrR x).differentiableAt, ?_⟩
  have hEq : deriv (cubicCutoff1D r R) = cubicCutoff1DDeriv r R :=
    funext fun x => (cubicCutoff1D_hasDerivAt hr hrR x).deriv
  rw [hEq]
  rw [continuous_iff_continuousAt]
  intro x
  have hD : 0 < R - r := sub_pos.mpr hrR
  by_cases hLt : |x| < r
  · exact continuousAt_const.congr
      (Filter.eventually_of_mem (continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hLt))
        fun y hy => (cubicCutoff1DDeriv_eq_zero_of_le (le_of_lt hy)).symm)
  · by_cases hGt : R < |x|
    · exact continuousAt_const.congr
        (Filter.eventually_of_mem (continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hGt))
          fun y hy => (cubicCutoff1DDeriv_eq_zero_of_ge hrR (le_of_lt hy)).symm)
    · push_neg at hLt hGt
      have hxNe : x ≠ 0 := by intro h0; subst h0; simp at hLt; linarith only [hr, hLt]
      let sgn₀ : ℝ := if 0 ≤ x then 1 else -1
      have hSgnEv : (fun y : ℝ => if 0 ≤ y then (1 : ℝ) else -1) =ᶠ[𝓝 x] fun _ => sgn₀ := by
        rcases lt_or_gt_of_ne hxNe with hNeg | hPos
        · exact Filter.eventually_of_mem (Iio_mem_nhds hNeg) fun y hy => by
            dsimp only [sgn₀]; rw [if_neg (not_le.mpr hy), if_neg (not_le.mpr hNeg)]
        · exact Filter.eventually_of_mem (Ioi_mem_nhds hPos) fun y hy => by
            dsimp only [sgn₀]; rw [if_pos hy.le, if_pos hPos.le]
      let g (y : ℝ) : ℝ :=
        -(6 * max 0 (min 1 ((|y| - r) / (R - r))) * (1 - max 0 (min 1 ((|y| - r) / (R - r)))) / (R - r)) * sgn₀
      have hgCont : Continuous g := by dsimp only [g]; fun_prop
      refine hgCont.continuousAt.congr (Filter.eventually_of_mem (hSgnEv) fun y hy => ?_)
      dsimp only [g] at hy ⊢; rw [← hy]
      unfold cubicCutoff1DDeriv
      by_cases h1 : |y| ≤ r
      · rw [if_pos h1]
        have hLe0 : (|y| - r) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) hD.le
        rw [min_eq_right (hLe0.trans zero_le_one), max_eq_left hLe0]; ring
      · rw [if_neg h1]
        by_cases h2 : R ≤ |y|
        · rw [if_pos h2]
          have hGe1 : 1 ≤ (|y| - r) / (R - r) := (one_le_div hD).mpr (by linarith only [h2])
          rw [min_eq_left hGe1, max_eq_right zero_le_one]; ring
        · rw [if_neg h2]; push_neg at h1 h2
          have hu0 : 0 ≤ (|y| - r) / (R - r) := div_nonneg (by linarith only [h1]) hD.le
          have hu1 : (|y| - r) / (R - r) ≤ 1 := (div_le_one hD).mpr (by linarith only [h2])
          rw [min_eq_right hu1, max_eq_right hu0]

/-- Explicit 2D `C¹` square cutoff equal to `1` on `closedBall p₀ r`, supported in `closedBall p₀ R`,
with values in `[0, 1]` and partial derivatives bounded by `(3/2) / (R - r)`. -/
def cubicCutoff2D (p₀ : ℝ × ℝ) (r R : ℝ) (p : ℝ × ℝ) : ℝ :=
  cubicCutoff1D r R (p.1 - p₀.1) * cubicCutoff1D r R (p.2 - p₀.2)

lemma cubicCutoff2D_contDiff (p₀ : ℝ × ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ 1 (cubicCutoff2D p₀ r R) := by
  unfold cubicCutoff2D
  exact ((cubicCutoff1D_contDiff hr hrR).comp (contDiff_fst.sub contDiff_const)).mul
    ((cubicCutoff1D_contDiff hr hrR).comp (contDiff_snd.sub contDiff_const))

lemma cubicCutoff2D_bounds (p₀ : ℝ × ℝ) {r R : ℝ} (_hr : 0 < r) (hrR : r < R) (p : ℝ × ℝ) :
    0 ≤ cubicCutoff2D p₀ r R p ∧ cubicCutoff2D p₀ r R p ≤ 1 := by
  unfold cubicCutoff2D
  have h1 := cubicCutoff1D_bounds hrR (p.1 - p₀.1)
  have h2 := cubicCutoff1D_bounds hrR (p.2 - p₀.2)
  exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩

lemma cubicCutoff2D_eq_one (p₀ : ℝ × ℝ) {r R : ℝ} {p : ℝ × ℝ} (hp : p ∈ Metric.closedBall p₀ r) :
    cubicCutoff2D p₀ r R p = 1 := by
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hp
  unfold cubicCutoff2D
  rw [cubicCutoff1D_eq_one hp.1, cubicCutoff1D_eq_one hp.2, mul_one]

lemma cubicCutoff2D_tsupport_subset (p₀ : ℝ × ℝ) {r R : ℝ} (hrR : r < R) :
    tsupport (cubicCutoff2D p₀ r R) ⊆ Metric.closedBall p₀ R := by
  refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
  by_contra hNot
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, not_le, lt_max_iff] at hNot
  apply hp; unfold cubicCutoff2D
  rcases hNot with h1 | h2
  · rw [cubicCutoff1D_eq_zero hrR h1.le, zero_mul]
  · rw [cubicCutoff1D_eq_zero hrR h2.le, mul_zero]

lemma cubicCutoff2D_fderiv_bounds (p₀ : ℝ × ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (p : ℝ × ℝ) :
    |fderiv ℝ (cubicCutoff2D p₀ r R) p (1, 0)| ≤ (3 / 2 : ℝ) / (R - r) ∧
    |fderiv ℝ (cubicCutoff2D p₀ r R) p (0, 1)| ≤ (3 / 2 : ℝ) / (R - r) ∧
    (p ∈ Metric.ball p₀ r → fderiv ℝ (cubicCutoff2D p₀ r R) p = 0) := by
  have h1 : HasDerivAt (fun t : ℝ => cubicCutoff2D p₀ r R (t, p.2))
      (cubicCutoff1DDeriv r R (p.1 - p₀.1) * cubicCutoff1D r R (p.2 - p₀.2)) p.1 := by
    unfold cubicCutoff2D
    simpa only [Function.comp_def, id_eq, mul_one] using!
      (((cubicCutoff1D_hasDerivAt hr hrR (p.1 - p₀.1)).comp p.1 ((hasDerivAt_id p.1).sub_const p₀.1)).mul_const
        (cubicCutoff1D r R (p.2 - p₀.2)))
  have h2 : HasDerivAt (fun y : ℝ => cubicCutoff2D p₀ r R (p.1, y))
      (cubicCutoff1D r R (p.1 - p₀.1) * cubicCutoff1DDeriv r R (p.2 - p₀.2)) p.2 := by
    unfold cubicCutoff2D
    simpa only [Function.comp_def, id_eq, mul_one] using!
      (((cubicCutoff1D_hasDerivAt hr hrR (p.2 - p₀.2)).comp p.2 ((hasDerivAt_id p.2).sub_const p₀.2)).const_mul
        (cubicCutoff1D r R (p.1 - p₀.1)))
  have hCD := cubicCutoff2D_contDiff p₀ hr hrR
  have hEq1 : fderiv ℝ (cubicCutoff2D p₀ r R) p (1, 0) =
      cubicCutoff1DDeriv r R (p.1 - p₀.1) * cubicCutoff1D r R (p.2 - p₀.2) := by
    rw [← deriv_fst_eq_fderiv hCD p, h1.deriv]
  have hEq2 : fderiv ℝ (cubicCutoff2D p₀ r R) p (0, 1) =
      cubicCutoff1D r R (p.1 - p₀.1) * cubicCutoff1DDeriv r R (p.2 - p₀.2) := by
    rw [← deriv_snd_eq_fderiv hCD p, h2.deriv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq1, abs_mul]
    have hb := cubicCutoff1D_bounds hrR (p.2 - p₀.2)
    rw [abs_of_nonneg hb.1]
    exact (mul_le_mul (cubicCutoff1DDeriv_abs_le hrR _) hb.2 hb.1 (by have := sub_pos.mpr hrR; positivity)).trans_eq (mul_one _)
  · rw [hEq2, abs_mul]
    have hb := cubicCutoff1D_bounds hrR (p.1 - p₀.1)
    rw [abs_of_nonneg hb.1]
    exact (mul_le_mul hb.2 (cubicCutoff1DDeriv_abs_le hrR _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro hp
    have hEv : cubicCutoff2D p₀ r R =ᶠ[𝓝 p] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hr |> fun _ => Metric.isOpen_ball.mem_nhds hp)
        fun q hq => cubicCutoff2D_eq_one p₀ (Metric.ball_subset_closedBall hq)
    rw [hEv.fderiv_eq, fderiv_const_apply]

/-- Extension of `IsWeakDivEllipticRHS.weak_pde` from `C^∞_c(Ω)` to any `C^1_c(Ω)` test function
via `ContDiffBump` mollification (when `a, f₁, f₂` are continuous on `Ω`). -/
theorem weak_pde_of_contDiff1 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ}
    (haCont : ContinuousOn a Ω) (hf₁Cont : ContinuousOn f₁ Ω) (hf₂Cont : ContinuousOn f₂ Ω)
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w g_t g_y)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hSupp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω) :
    (∫ p : ℝ × ℝ, (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1))) =
    (∫ p : ℝ × ℝ, (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1))) := by
  by_cases hNe : (tsupport ψ).Nonempty
  · -- Find a uniform margin `r₀ > 0` and compact cover `K ⊆ Ω` containing `tsupport ψ + closedBall 0 r₀`:
    have hCov : ∀ p ∈ tsupport ψ, ∃ r > 0, Metric.closedBall p (2 * r) ⊆ Ω := fun p hp => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ p (hSub hp)
      exact ⟨r / 4, by positivity, (Metric.closedBall_subset_ball (by linarith only [hr])).trans hsub⟩
    choose r_p hrpPos hrpSub using hCov
    let U_cov (p : tsupport ψ) : Set (ℝ × ℝ) := Metric.ball p.1 (r_p p.1 p.2)
    have hSubCov : tsupport ψ ⊆ ⋃ p : tsupport ψ, U_cov p :=
      fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrpPos p hp)⟩
    obtain ⟨S, hS⟩ := hSupp.elim_finite_subcover U_cov (fun _ => Metric.isOpen_ball) hSubCov
    have hSne : S.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hNe
      obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hS hp₀)
      exact ⟨q, hqS⟩
    obtain ⟨q₀, hq₀S, hq₀Min⟩ := S.exists_min_image (fun q => r_p q.1 q.2) hSne
    let r₀ : ℝ := r_p q₀.1 q₀.2
    have hr₀Pos : 0 < r₀ := hrpPos q₀.1 q₀.2
    let K : Set (ℝ × ℝ) := ⋃ q ∈ S, Metric.closedBall q.1 (2 * r_p q.1 q.2)
    have hKComp : IsCompact K := S.isCompact_biUnion fun q _ => isCompact_closedBall _ _
    have hKSubΩ : K ⊆ Ω := Set.iUnion₂_subset fun q _ => hrpSub q.1 q.2
    have hPadK : ∀ p ∈ tsupport ψ, Metric.closedBall p r₀ ⊆ K := fun p hp x hx => by
      obtain ⟨q, hqS, hpq⟩ := Set.mem_iUnion₂.mp (hS hp)
      refine Set.mem_iUnion₂.mpr ⟨q, hqS, ?_⟩
      rw [Metric.mem_closedBall]; rw [Metric.mem_closedBall] at hx
      have hDistPQ : dist p q.1 < r_p q.1 q.2 := Metric.mem_ball.mp hpq
      have hrLe : r₀ ≤ r_p q.1 q.2 := hq₀Min q hqS
      calc dist x q.1 ≤ dist x p + dist p q.1 := dist_triangle _ _ _
        _ ≤ r₀ + r_p q.1 q.2 := add_le_add hx hDistPQ.le
        _ ≤ 2 * r_p q.1 q.2 := by linarith only [hrLe]
    -- Integrability on `K` of `g_t`, `a * g_y`, `f₁`, `f₂`:
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
    have hgtInt : IntegrableOn g_t K := (hPDE.gt_memLp K hKComp hKSubΩ).integrable one_le_two
    have hgyLp : MemLp g_y 2 (volume.restrict K) := hPDE.gy_memLp K hKComp hKSubΩ
    have haLp : MemLp a 2 (volume.restrict K) := by
      obtain ⟨M, hM⟩ := (hKComp.image_of_continuousOn (haCont.mono hKSubΩ).norm).bddAbove
      refine MemLp.of_bound ((haCont.mono hKSubΩ).aestronglyMeasurable hKComp.measurableSet) (max M 0) ?_
      filter_upwards [ae_restrict_mem hKComp.measurableSet] with p hp
      exact (hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)
    have hagyInt : IntegrableOn (fun p => a p * g_y p) K := haLp.integrable_mul hgyLp
    have hf₁Int : IntegrableOn f₁ K := (hf₁Cont.mono hKSubΩ).integrableOn_compact hKComp
    have hf₂Int : IntegrableOn f₂ K := (hf₂Cont.mono hKSubΩ).integrableOn_compact hKComp
    -- Mollify `ψ` by `φ_n` with radius `r₀ / (n + 2) < r₀`:
    let φ_n (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
      { rIn := r₀ / (2 * ((n + 2 : ℕ) : ℝ))
        rOut := r₀ / ((n + 2 : ℕ) : ℝ)
        rIn_pos := by positivity
        rIn_lt_rOut := by
          have hP : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          rw [div_lt_div_iff₀ (by positivity) hP]; nlinarith only [hr₀Pos, hP] }
    let ρ (n : ℕ) : ℝ × ℝ → ℝ := (φ_n n).normed volume
    let ψ_n (n : ℕ) : ℝ × ℝ → ℝ := ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
    have hψnSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ_n n) :=
      (φ_n n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ_n n).contDiff_normed hψ.continuous.locallyIntegrable
    have hψnSuppSub (n : ℕ) : tsupport (ψ_n n) ⊆ K := by
      refine closure_minimal (fun x hx => ?_) hKComp.isClosed
      by_contra hNotK
      apply hx
      dsimp only [ψ_n, MeasureTheory.convolution]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      simp only [Pi.zero_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      by_cases ht : t ∈ tsupport (ρ n)
      · rw [(φ_n n).tsupport_normed_eq (μ := volume)] at ht
        have hNorm : ‖t‖ ≤ r₀ := by
          have h1 : ‖t‖ ≤ r₀ / ((n + 2 : ℕ) : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using ht
          exact h1.trans (div_le_self hr₀Pos.le (by exact_mod_cast (by omega : 1 ≤ n + 2)))
        have hNotψ : x - t ∉ tsupport ψ := fun hψMem => by
          apply hNotK; refine hPadK (x - t) hψMem ?_
          rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel]; exact hNorm
        rw [image_eq_zero_of_notMem_tsupport hNotψ, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
    have hψnHasComp (n : ℕ) : HasCompactSupport (ψ_n n) :=
      hKComp.of_isClosed_subset (isClosed_tsupport _) (hψnSuppSub n)
    -- Uniform convergence of `fderiv ℝ (ψ_n n) p v → fderiv ℝ ψ p v` on all of `ℝ × ℝ`!
    have hDerivEq (n : ℕ) (p : ℝ × ℝ) (v : ℝ × ℝ) :
        fderiv ℝ (ψ_n n) p v = (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun q => fderiv ℝ ψ q v)) p := by
      have hLoc : LocallyIntegrable (ρ n) volume := (φ_n n).continuous_normed.locallyIntegrable
      have hFd := hSupp.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hLoc hψ p
      rw [hFd.fderiv]
      exact MeasureTheory.convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ)
        hLoc (hSupp.fderiv ℝ) (hψ.continuous_fderiv one_ne_zero) p v
    have hDerivUnif (v : ℝ × ℝ) : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ × ℝ,
        |fderiv ℝ (ψ_n n) p v - fderiv ℝ ψ p v| ≤ ε := by
      intro ε hε
      let g (q : ℝ × ℝ) : ℝ := fderiv ℝ ψ q v
      have hgCont : Continuous g := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hgSupp : HasCompactSupport g :=
        HasCompactSupport.of_support_subset_isCompact hSupp fun q hq => by
          by_contra hNot
          have h0 : fderiv ℝ ψ q = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
          exact hq (by dsimp only [g]; simp [h0])
      obtain ⟨δ, hδPos, hδ⟩ := Metric.uniformContinuous_iff.mp (hgSupp.uniformContinuous_of_continuous hgCont) ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r₀ / δ)
      refine ⟨N₀, fun n hn p => ?_⟩
      rw [hDerivEq n p v]
      have hRad : (φ_n n).rOut < δ := by
        dsimp only [φ_n]
        rw [div_lt_iff₀ (by positivity)]
        have h1 : r₀ < (N₀ : ℝ) * δ := (div_lt_iff₀ hδPos).mp hN₀
        have h2 : (N₀ : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < n + 2)
        nlinarith only [h1, h2, hδPos]
      have hDist := (φ_n n).dist_normed_convolution_le (μ := volume) (g := g) (x₀ := p) (ε := ε)
        (hgCont.aestronglyMeasurable) (fun y hy => (hδ ((Metric.mem_ball.mp hy).trans hRad)).le)
      simpa only [Real.dist_eq] using hDist
    -- Helper: `h ∈ L¹(K)` times any continuous function `φ` is `IntegrableOn (h * φ) K`!
    have hMulContInt {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h K) {φ : ℝ × ℝ → ℝ} (hφC : Continuous φ) :
        IntegrableOn (fun p => h p * φ p) K := by
      obtain ⟨M, hM⟩ := (hKComp.image_of_continuousOn hφC.continuousOn.norm).bddAbove
      refine (hh.norm.const_mul (max M 0)).mono'
        (hh.aestronglyMeasurable.mul (hφC.continuousOn.aestronglyMeasurable hKComp.measurableSet)) ?_
      filter_upwards [ae_restrict_mem hKComp.measurableSet] with p hp
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)
    -- Helper: `∫_K h * fderiv ψ_n · v → ∫_K h * fderiv ψ · v` for ANY `h ∈ L¹(K)`!
    have hIntConv {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h K) (v : ℝ × ℝ) :
        Tendsto (fun n => ∫ p : ℝ × ℝ, h p * fderiv ℝ (ψ_n n) p v) atTop (𝓝 (∫ p : ℝ × ℝ, h p * fderiv ℝ ψ p v)) := by
      have hOutN (n : ℕ) : (∫ p : ℝ × ℝ, h p * fderiv ℝ (ψ_n n) p v) = ∫ p in K, h p * fderiv ℝ (ψ_n n) p v :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have h0 : fderiv ℝ (ψ_n n) p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (hψnSuppSub n (tsupport_fderiv_subset ℝ h'))
          simp [h0]).symm
      have hOut0 : (∫ p : ℝ × ℝ, h p * fderiv ℝ ψ p v) = ∫ p in K, h p * fderiv ℝ ψ p v :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
            hp (hPadK p (tsupport_fderiv_subset ℝ h') (Metric.mem_closedBall_self hr₀Pos.le))
          simp [h0]).symm
      simp_rw [hOutN]; rw [hOut0]
      let H_norm : ℝ := ∫ p in K, ‖h p‖
      have hHNN : 0 ≤ H_norm := setIntegral_nonneg hKComp.measurableSet fun _ _ => norm_nonneg _
      have hIntLim : IntegrableOn (fun p => h p * fderiv ℝ ψ p v) K :=
        hMulContInt hh ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hIntN (n : ℕ) : IntegrableOn (fun p => h p * fderiv ℝ (ψ_n n) p v) K :=
        hMulContInt hh (((hψnSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hDerivUnif v (ε / (2 * (H_norm + 1))) (by positivity)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq, ← integral_sub (hIntN n) hIntLim]
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun p => h p * fderiv ℝ (ψ_n n) p v - h p * fderiv ℝ ψ p v) (μ := volume.restrict K)
      have h2 : (∫ p in K, ‖h p * fderiv ℝ (ψ_n n) p v - h p * fderiv ℝ ψ p v‖) ≤
          (ε / (2 * (H_norm + 1))) * H_norm := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ((hIntN n).sub hIntLim).norm (hh.norm.const_mul _) hKComp.measurableSet fun p _ => ?_
        rw [← mul_sub, norm_mul, Real.norm_eq_abs (fderiv ℝ (ψ_n n) p v - fderiv ℝ ψ p v), mul_comm]
        exact mul_le_mul_of_nonneg_right (hN₀ n hn p) (norm_nonneg _)
      have hLt : (ε / (2 * (H_norm + 1))) * H_norm < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith only [hε, hHNN]
      exact (le_trans (by simpa only [Real.norm_eq_abs] using h1) h2).trans_lt hLt
    have hIntOfK {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h K) {φ : ℝ × ℝ → ℝ}
        (hφC : Continuous φ) (hφS : tsupport φ ⊆ K) :
        Integrable (fun p : ℝ × ℝ => h p * φ p) volume := by
      have hI : IntegrableOn (fun p => h p * φ p) K := hMulContInt hh hφC
      refine (integrable_indicator_iff hKComp.measurableSet).mpr hI |>.congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ K
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; dsimp only
        rw [image_eq_zero_of_notMem_tsupport fun h' => hp (hφS h'), mul_zero]
    have hLimL := (hIntConv hgtInt (1, 0)).add (hIntConv hagyInt (0, 1))
    have hLimR := (hIntConv hf₁Int (1, 0)).add (hIntConv hf₂Int (0, 1))
    have hEqAll (n : ℕ) :
        (∫ p : ℝ × ℝ, g_t p * fderiv ℝ (ψ_n n) p (1, 0)) + (∫ p : ℝ × ℝ, (a p * g_y p) * fderiv ℝ (ψ_n n) p (0, 1)) =
        (∫ p : ℝ × ℝ, f₁ p * fderiv ℝ (ψ_n n) p (1, 0)) + (∫ p : ℝ × ℝ, f₂ p * fderiv ℝ (ψ_n n) p (0, 1)) := by
      have hC1 : Continuous (fun p => fderiv ℝ (ψ_n n) p (1, 0)) := ((hψnSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const
      have hC2 : Continuous (fun p => fderiv ℝ (ψ_n n) p (0, 1)) := ((hψnSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const
      have hS1 : tsupport (fun p => fderiv ℝ (ψ_n n) p (1, 0)) ⊆ K :=
        (tsupport_fderiv_apply_subset (1, 0)).trans (hψnSuppSub n)
      have hS2 : tsupport (fun p => fderiv ℝ (ψ_n n) p (0, 1)) ⊆ K :=
        (tsupport_fderiv_apply_subset (0, 1)).trans (hψnSuppSub n)
      rw [← integral_add (hIntOfK hgtInt hC1 hS1) (hIntOfK hagyInt hC2 hS2),
        ← integral_add (hIntOfK hf₁Int hC1 hS1) (hIntOfK hf₂Int hC2 hS2)]
      exact hPDE.weak_pde (ψ_n n) (hψnSmooth n) (hψnHasComp n) ((hψnSuppSub n).trans hKSubΩ)
    have hC1 : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hC2 : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hS0 : tsupport ψ ⊆ K := fun p hp => hPadK p hp (Metric.mem_closedBall_self hr₀Pos.le)
    have hS1 : tsupport (fun p => fderiv ℝ ψ p (1, 0)) ⊆ K := (tsupport_fderiv_apply_subset (1, 0)).trans hS0
    have hS2 : tsupport (fun p => fderiv ℝ ψ p (0, 1)) ⊆ K := (tsupport_fderiv_apply_subset (0, 1)).trans hS0
    rw [integral_add (hIntOfK hgtInt hC1 hS1) (hIntOfK hagyInt hC2 hS2),
      integral_add (hIntOfK hf₁Int hC1 hS1) (hIntOfK hf₂Int hC2 hS2)]
    exact tendsto_nhds_unique hLimL (hLimR.congr fun n => (hEqAll n).symm)
  · rw [Set.not_nonempty_iff_eq_empty] at hNe
    have hZero (p : ℝ × ℝ) : fderiv ℝ ψ p = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => by have := tsupport_fderiv_subset ℝ h; rw [hNe] at this; exact this
    simp [hZero]

/-- **Continuum 2D Caccioppoli Inequality** for `C¹` solutions of `div(diag(1, a) ∇w) = div(f₁, f₂)`:
for any `closedBall p₀ R ⊆ Ω`, `0 < r < R`, and any constant `c : ℝ`:
`∫_{ball p₀ r} (w_t² + w_y²) ≤ C(lam, Lam) * ((R - r)⁻² ∫_{ball p₀ R \ ball p₀ r} (w - c)² + ∫_{ball p₀ R} (f₁² + f₂²))`. -/
theorem continuum_caccioppoli_ball {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {r R lam Lam : ℝ} (hr : 0 < r) (hrR : r < R) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    {a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ}
    (haCont : ContinuousOn a Ω) (hf₁Cont : ContinuousOn f₁ Ω) (hf₂Cont : ContinuousOn f₂ Ω)
    (haGe : ∀ p ∈ Ω, lam ≤ a p) (haLe : ∀ p ∈ Ω, a p ≤ Lam)
    (hwCD1 : ContDiffOn ℝ 1 w Ω)
    (hgtEq : ∀ p ∈ Metric.closedBall p₀ R, g_t p = fderiv ℝ w p (1, 0))
    (hgyEq : ∀ p ∈ Metric.closedBall p₀ R, g_y p = fderiv ℝ w p (0, 1))
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w g_t g_y) (c : ℝ) :
    (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤
      (80 * max 1 Lam / min 1 lam) / (R - r) ^ 2 *
        (∫ p in Metric.ball p₀ R \ Metric.ball p₀ r, (w p - c) ^ 2) +
      (4 * (1 + lam⁻¹) / min 1 lam) *
        (∫ p in Metric.ball p₀ R, ((f₁ p) ^ 2 + (f₂ p) ^ 2)) := by
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hLamPos : 0 < Lam := hlam.trans_le hLam
  -- Choose `R' := (r + 3 * R) / 4` so `tsupport η ⊆ closedBall p₀ R' ⊂ ball p₀ R` and `(3/2)/(R' - r) = 2/(R - r)`!
  let R' : ℝ := (r + 3 * R) / 4
  have hrR' : r < R' := by dsimp only [R']; linarith only [hrR]
  have hR'R : R' < R := by dsimp only [R']; linarith only [hrR]
  let η : ℝ × ℝ → ℝ := cubicCutoff2D p₀ r R'
  have hηCD1 : ContDiff ℝ 1 η := cubicCutoff2D_contDiff p₀ hr hrR'
  have hηSupp : tsupport η ⊆ Metric.closedBall p₀ R' := cubicCutoff2D_tsupport_subset p₀ hrR'
  have hClosR'Sub : Metric.closedBall p₀ R' ⊆ Metric.ball p₀ R := Metric.closedBall_subset_ball hR'R
  have hBallSubΩ : Metric.ball p₀ R ⊆ Ω := Metric.ball_subset_closedBall.trans hClosSub
  -- Build global `C¹_c(Ω)` test function `ψ(p) := if p ∈ ball p₀ R then η(p)² * (w(p) - c) else 0`!
  classical
  let ψ (p : ℝ × ℝ) : ℝ := if p ∈ Metric.ball p₀ R then (η p) ^ 2 * (w p - c) else 0
  have hψSuppSub : tsupport ψ ⊆ Metric.closedBall p₀ R' := by
    refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
    by_contra hNot
    have hη0 : η p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (hηSupp h)
    apply hp; dsimp only [ψ]; split_ifs <;> simp [hη0]
  have hψComp : HasCompactSupport ψ := (isCompact_closedBall p₀ R').of_isClosed_subset (isClosed_tsupport _) hψSuppSub
  have hψSubΩ : tsupport ψ ⊆ Ω := hψSuppSub.trans (hClosR'Sub.trans hBallSubΩ)
  have hψCD1 : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ Metric.ball p₀ R
    · have hEv : ψ =ᶠ[𝓝 p] fun q => (η q) ^ 2 * (w q - c) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq => by dsimp only [ψ]; rw [if_pos hq]
      have h1 : ContDiffAt ℝ 1 (fun q => (η q) ^ 2 * (w q - c)) p :=
        ((hηCD1.contDiffAt).pow 2).mul ((hwCD1.contDiffAt (hΩ.mem_nhds (hBallSubΩ hp))).sub contDiffAt_const)
      exact h1.congr_of_eventuallyEq hEv
    · have hNotR' : p ∉ Metric.closedBall p₀ R' := fun h => hp (hClosR'Sub h)
      have hEv : ψ =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hNotR')
          fun q hq => image_eq_zero_of_notMem_tsupport fun h => hq (hψSuppSub h)
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  have hψDeriv (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ R) (v : ℝ × ℝ) :
      fderiv ℝ ψ p v = (η p) ^ 2 * fderiv ℝ w p v + 2 * η p * (w p - c) * fderiv ℝ η p v := by
    have hEv : ψ =ᶠ[𝓝 p] fun q => (η q) ^ 2 * (w q - c) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq => by dsimp only [ψ]; rw [if_pos hq]
    rw [hEv.fderiv_eq]
    have hdη : HasFDerivAt η (fderiv ℝ η p) p := (hηCD1.differentiable one_ne_zero p).hasFDerivAt
    have hdw : HasFDerivAt w (fderiv ℝ w p) p := ((hwCD1.contDiffAt (hΩ.mem_nhds (hBallSubΩ hp))).differentiableAt one_ne_zero).hasFDerivAt
    have hdη2 : HasFDerivAt (fun q => (η q) ^ 2) ((2 * η p) • fderiv ℝ η p) p := by
      have h := hdη.mul hdη
      have hFun : (fun q => (η q) ^ 2) = η * η := funext fun q => sq (η q)
      rw [hFun]
      convert h using 1
      apply ContinuousLinearMap.ext; intro x; simp; ring
    have hdProd := hdη2.mul (hdw.sub_const c)
    change fderiv ℝ ((fun q => (η q) ^ 2) * (fun q => w q - c)) p v = _
    rw [hdProd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hTest := weak_pde_of_contDiff1 hΩ haCont hf₁Cont hf₂Cont hPDE hψCD1 hψComp hψSubΩ
  have hOutZero (p : ℝ × ℝ) (hp : p ∉ Metric.ball p₀ R) : fderiv ℝ ψ p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (hClosR'Sub (hψSuppSub (tsupport_fderiv_subset ℝ h)))
  have hTestL : (∫ p in Metric.ball p₀ R, (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1))) =
      ∫ p : ℝ × ℝ, (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by simp [hOutZero p hp]
  have hTestR : (∫ p in Metric.ball p₀ R, (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1))) =
      ∫ p : ℝ × ℝ, (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by simp [hOutZero p hp]
  rw [← hTestL, ← hTestR] at hTest
  -- Integrability of all continuous pieces on `ball p₀ R ⊆ closedBall p₀ R`:
  have hgtCont : ContinuousOn g_t (Metric.closedBall p₀ R) := by
    have h1 : ContinuousOn (fun p => fderiv ℝ w p (1, 0)) (Metric.closedBall p₀ R) :=
      (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hClosSub).clm_apply continuousOn_const)
    exact h1.congr fun p hp => hgtEq p hp
  have hgyCont : ContinuousOn g_y (Metric.closedBall p₀ R) := by
    have h1 : ContinuousOn (fun p => fderiv ℝ w p (0, 1)) (Metric.closedBall p₀ R) :=
      (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hClosSub).clm_apply continuousOn_const)
    exact h1.congr fun p hp => hgyEq p hp
  have hIntOfCont {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h (Metric.closedBall p₀ R)) :
      IntegrableOn h (Metric.ball p₀ R) :=
    (hh.integrableOn_compact (isCompact_closedBall p₀ R)).mono_set Metric.ball_subset_closedBall
  -- Pointwise algebraic inequality on `ball p₀ R`:
  -- `(1/2) η² (g_t² + a g_y²) ≤ (w - c)² (5 η_t² + (4 a + 1) η_y²) + η² (2 f₁² + (a⁻¹ + 1) f₂²) - ((g_t ψ_t + a g_y ψ_y) - (f₁ ψ_t + f₂ ψ_y))`!
  let LHS_fn (p : ℝ × ℝ) : ℝ := (η p) ^ 2 * ((g_t p) ^ 2 + a p * (g_y p) ^ 2)
  let RHS_w (p : ℝ × ℝ) : ℝ := (w p - c) ^ 2 * (5 * (fderiv ℝ η p (1, 0)) ^ 2 + (4 * a p + 1) * (fderiv ℝ η p (0, 1)) ^ 2)
  let RHS_f (p : ℝ × ℝ) : ℝ := (η p) ^ 2 * (2 * (f₁ p) ^ 2 + ((a p)⁻¹ + 1) * (f₂ p) ^ 2)
  let TestDiff (p : ℝ × ℝ) : ℝ :=
    (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1)) -
    (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1))
  have hPtIneq (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ R) :
      (1 / 2 : ℝ) * LHS_fn p ≤ RHS_w p + RHS_f p + TestDiff p := by
    have hap : 0 < a p := hlam.trans_le (haGe p (hBallSubΩ hp))
    have hψt := hψDeriv p hp (1, 0)
    have hψy := hψDeriv p hp (0, 1)
    rw [← hgtEq p (Metric.ball_subset_closedBall hp)] at hψt
    rw [← hgyEq p (Metric.ball_subset_closedBall hp)] at hψy
    dsimp only [LHS_fn, RHS_w, RHS_f, TestDiff]
    rw [hψt, hψy]
    have hY1 : 0 ≤ ((1 / 2 : ℝ) * η p * g_t p + 2 * (w p - c) * fderiv ℝ η p (1, 0)) ^ 2 := sq_nonneg _
    have hY2 : 0 ≤ a p * ((1 / 2 : ℝ) * η p * g_y p + 2 * (w p - c) * fderiv ℝ η p (0, 1)) ^ 2 :=
      mul_nonneg hap.le (sq_nonneg _)
    have hY3 : 0 ≤ ((1 / 2 : ℝ) * η p * g_t p - η p * f₁ p) ^ 2 := sq_nonneg _
    have hY4 : 0 ≤ a p * ((1 / 2 : ℝ) * η p * g_y p - (a p)⁻¹ * η p * f₂ p) ^ 2 :=
      mul_nonneg hap.le (sq_nonneg _)
    have hY5 : 0 ≤ ((w p - c) * fderiv ℝ η p (1, 0) - η p * f₁ p) ^ 2 := sq_nonneg _
    have hY6 : 0 ≤ ((w p - c) * fderiv ℝ η p (0, 1) - η p * f₂ p) ^ 2 := sq_nonneg _
    have hInv : a p * (a p)⁻¹ = 1 := mul_inv_cancel₀ hap.ne'
    have hY4' : 0 ≤ (1 / 4 : ℝ) * (η p) ^ 2 * a p * (g_y p) ^ 2 - (η p) ^ 2 * g_y p * f₂ p + (a p)⁻¹ * (η p) ^ 2 * (f₂ p) ^ 2 := by
      have hEq : a p * ((1 / 2 : ℝ) * η p * g_y p - (a p)⁻¹ * η p * f₂ p) ^ 2 =
          (1 / 4 : ℝ) * (η p) ^ 2 * a p * (g_y p) ^ 2 - (a p * (a p)⁻¹) * (η p) ^ 2 * g_y p * f₂ p +
          (a p * (a p)⁻¹) * (a p)⁻¹ * (η p) ^ 2 * (f₂ p) ^ 2 := by ring
      rw [hEq, hInv] at hY4; linarith only [hY4]
    linarith only [hY1, hY2, hY3, hY4', hY5, hY6]
  have hηtC : Continuous (fun p => fderiv ℝ η p (1, 0)) := (hηCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hηyC : Continuous (fun p => fderiv ℝ η p (0, 1)) := (hηCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψtC : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψyC : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hIntLHS : IntegrableOn LHS_fn (Metric.ball p₀ R) :=
    hIntOfCont ((hηCD1.continuous.continuousOn.pow 2).mul ((hgtCont.pow 2).add ((haCont.mono hClosSub).mul (hgyCont.pow 2))))
  have hIntRW : IntegrableOn RHS_w (Metric.ball p₀ R) :=
    hIntOfCont ((((hwCD1.continuousOn.mono hClosSub).sub continuousOn_const).pow 2).mul
      ((continuousOn_const.mul (hηtC.continuousOn.pow 2)).add
        (((continuousOn_const.mul (haCont.mono hClosSub)).add continuousOn_const).mul (hηyC.continuousOn.pow 2))))
  have hIntRF : IntegrableOn RHS_f (Metric.ball p₀ R) :=
    hIntOfCont ((hηCD1.continuous.continuousOn.pow 2).mul
      ((continuousOn_const.mul ((hf₁Cont.mono hClosSub).pow 2)).add
        ((((haCont.mono hClosSub).inv₀ fun p hp => (hlam.trans_le (haGe p (hClosSub hp))).ne').add continuousOn_const).mul
          ((hf₂Cont.mono hClosSub).pow 2))))
  have hIntTD1 : IntegrableOn (fun p => g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1)) (Metric.ball p₀ R) :=
    hIntOfCont ((hgtCont.mul hψtC.continuousOn).add (((haCont.mono hClosSub).mul hgyCont).mul hψyC.continuousOn))
  have hIntTD2 : IntegrableOn (fun p => f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1)) (Metric.ball p₀ R) :=
    hIntOfCont (((hf₁Cont.mono hClosSub).mul hψtC.continuousOn).add ((hf₂Cont.mono hClosSub).mul hψyC.continuousOn))
  have hIntTD0 : (∫ p in Metric.ball p₀ R, TestDiff p) = 0 := by
    dsimp only [TestDiff]; rw [integral_sub hIntTD1 hIntTD2, hTest, sub_self]
  have hMonoInt : (1 / 2 : ℝ) * (∫ p in Metric.ball p₀ R, LHS_fn p) ≤
      (∫ p in Metric.ball p₀ R, RHS_w p) + (∫ p in Metric.ball p₀ R, RHS_f p) := by
    have hIntTD : IntegrableOn TestDiff (Metric.ball p₀ R) := hIntTD1.sub hIntTD2
    have hIntWF : IntegrableOn (fun p => RHS_w p + RHS_f p) (Metric.ball p₀ R) := hIntRW.add hIntRF
    have hIntAll : IntegrableOn (fun p => (RHS_w p + RHS_f p) + TestDiff p) (Metric.ball p₀ R) := hIntWF.add hIntTD
    have h1 := setIntegral_mono_on (hIntLHS.const_mul (1 / 2 : ℝ)) hIntAll measurableSet_ball hPtIneq
    rw [integral_const_mul, integral_add hIntWF hIntTD, integral_add hIntRW hIntRF] at h1
    linarith only [h1, hIntTD0]
  -- Lower bound LHS by `min 1 lam * ∫_{ball p₀ r} (g_t² + g_y²)`:
  have hLow : min 1 lam * (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤ ∫ p in Metric.ball p₀ R, LHS_fn p := by
    have hSub : (∫ p in Metric.ball p₀ r, LHS_fn p) ≤ ∫ p in Metric.ball p₀ R, LHS_fn p :=
      setIntegral_mono_set hIntLHS (Eventually.of_forall fun p => by
        by_cases hp : p ∈ Metric.ball p₀ R
        · dsimp only [LHS_fn]; have := hlam.trans_le (haGe p (hBallSubΩ hp)); positivity
        · dsimp only [LHS_fn]
          have hη0 : η p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hClosR'Sub (hηSupp h))
          rw [hη0]; simp)
        (Eventually.of_forall fun _ h => Metric.ball_subset_ball hrR.le h)
    have hOnR : min 1 lam * (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤ ∫ p in Metric.ball p₀ r, LHS_fn p := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hIntOfCont ((hgtCont.pow 2).add (hgyCont.pow 2))).mono_set (Metric.ball_subset_ball hrR.le) |>.const_mul _)
        (hIntLHS.mono_set (Metric.ball_subset_ball hrR.le)) measurableSet_ball fun p hp => ?_
      dsimp only [LHS_fn, η]
      rw [cubicCutoff2D_eq_one p₀ (Metric.ball_subset_closedBall hp), one_pow, one_mul]
      have ha1 := haGe p (hBallSubΩ (Metric.ball_subset_ball hrR.le hp))
      have h1 : min 1 lam ≤ 1 := min_le_left 1 lam
      have h2 : min 1 lam ≤ a p := (min_le_right 1 lam).trans ha1
      nlinarith only [h1, h2, sq_nonneg (g_t p), sq_nonneg (g_y p)]
    exact hOnR.trans hSub
  -- Upper bound `∫_{B_R} RHS_w` by `(40 * max 1 Lam / (R - r)²) * ∫_{B_R \ B_r} (w - c)²`:
  have hUpW : (∫ p in Metric.ball p₀ R, RHS_w p) ≤
      (40 * max 1 Lam / (R - r) ^ 2) * (∫ p in Metric.ball p₀ R \ Metric.ball p₀ r, (w p - c) ^ 2) := by
    have hOnAnn : (∫ p in Metric.ball p₀ R, RHS_w p) = ∫ p in Metric.ball p₀ R \ Metric.ball p₀ r, RHS_w p := by
      have hDisj : Disjoint (Metric.ball p₀ r) (Metric.ball p₀ R \ Metric.ball p₀ r) := disjoint_sdiff_self_right
      have hSplit := setIntegral_union hDisj
        (measurableSet_ball.diff measurableSet_ball) (hIntRW.mono_set (Metric.ball_subset_ball hrR.le))
        (hIntRW.mono_set diff_subset)
      rw [Set.union_diff_cancel (Metric.ball_subset_ball hrR.le)] at hSplit
      have hZeroIn : (∫ p in Metric.ball p₀ r, RHS_w p) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun p hp => by
          dsimp only [RHS_w]; rw [(cubicCutoff2D_fderiv_bounds p₀ hr hrR' p).2.2 hp]; simp
      rw [hSplit, hZeroIn, zero_add]
    rw [hOnAnn, ← integral_const_mul]
    have hIntW2 : IntegrableOn (fun p => (w p - c) ^ 2) (Metric.ball p₀ R \ Metric.ball p₀ r) :=
      (hIntOfCont (((hwCD1.continuousOn.mono hClosSub).sub continuousOn_const).pow 2)).mono_set diff_subset
    refine setIntegral_mono_on (hIntRW.mono_set diff_subset) (hIntW2.const_mul _)
      (measurableSet_ball.diff measurableSet_ball) fun p hp => ?_
    dsimp only [RHS_w]
    have hDer := cubicCutoff2D_fderiv_bounds p₀ hr hrR' p
    have hRat : (3 / 2 : ℝ) / (R' - r) = 2 / (R - r) := by
      have hD : R - r ≠ 0 := (sub_pos.mpr hrR).ne'
      have hD' : R' - r ≠ 0 := (sub_pos.mpr hrR').ne'
      rw [div_eq_div_iff hD' hD]; dsimp only [R']; ring
    rw [hRat] at hDer
    have hSq1 : (fderiv ℝ η p (1, 0)) ^ 2 ≤ 4 / (R - r) ^ 2 := by
      have h1 : |fderiv ℝ η p (1, 0)| ^ 2 ≤ (2 / (R - r)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hDer.1 2
      rw [sq_abs, div_pow] at h1; norm_num at h1; exact h1
    have hSq2 : (fderiv ℝ η p (0, 1)) ^ 2 ≤ 4 / (R - r) ^ 2 := by
      have h1 : |fderiv ℝ η p (0, 1)| ^ 2 ≤ (2 / (R - r)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hDer.2.1 2
      rw [sq_abs, div_pow] at h1; norm_num at h1; exact h1
    have ha1 := haLe p (hBallSubΩ hp.1)
    have ha0 : 0 ≤ a p := (hlam.trans_le (haGe p (hBallSubΩ hp.1))).le
    have hComb : 5 * (fderiv ℝ η p (1, 0)) ^ 2 + (4 * a p + 1) * (fderiv ℝ η p (0, 1)) ^ 2 ≤ 40 * max 1 Lam / (R - r) ^ 2 := by
      have h1 : 5 * (fderiv ℝ η p (1, 0)) ^ 2 ≤ 5 * (4 / (R - r) ^ 2) := by linarith only [hSq1]
      have h2 : (4 * a p + 1) * (fderiv ℝ η p (0, 1)) ^ 2 ≤ (4 * Lam + 1) * (4 / (R - r) ^ 2) :=
        mul_le_mul (by linarith only [ha1]) hSq2 (sq_nonneg _) (by linarith only [hLamPos])
      have h3 : (5 + (4 * Lam + 1)) * (4 / (R - r) ^ 2) ≤ 40 * max 1 Lam / (R - r) ^ 2 := by
        have hM1 : (1 : ℝ) ≤ max 1 Lam := le_max_left 1 Lam
        have hM2 : Lam ≤ max 1 Lam := le_max_right 1 Lam
        have hP : 0 ≤ 4 / (R - r) ^ 2 := by positivity
        have hLe : 5 + (4 * Lam + 1) ≤ 10 * max 1 Lam := by linarith only [hM1, hM2]
        have hMul := mul_le_mul_of_nonneg_right hLe hP
        linarith only [hMul, show 10 * max 1 Lam * (4 / (R - r) ^ 2) = 40 * max 1 Lam / (R - r) ^ 2 by ring]
      linarith only [h1, h2, h3]
    rw [mul_comm ((w p - c) ^ 2)]
    exact mul_le_mul_of_nonneg_right hComb (sq_nonneg _)
  -- Upper bound `∫_{B_R} RHS_f` by `2 * (1 + lam⁻¹) * ∫_{B_R} (f₁² + f₂²)`:
  have hUpF : (∫ p in Metric.ball p₀ R, RHS_f p) ≤
      (2 * (1 + lam⁻¹)) * (∫ p in Metric.ball p₀ R, ((f₁ p) ^ 2 + (f₂ p) ^ 2)) := by
    rw [← integral_const_mul]
    have hIntF2 : IntegrableOn (fun p => (f₁ p) ^ 2 + (f₂ p) ^ 2) (Metric.ball p₀ R) :=
      hIntOfCont (((hf₁Cont.mono hClosSub).pow 2).add ((hf₂Cont.mono hClosSub).pow 2))
    refine setIntegral_mono_on hIntRF (hIntF2.const_mul _) measurableSet_ball fun p hp => ?_
    dsimp only [RHS_f]
    have hηB := cubicCutoff2D_bounds p₀ hr hrR' p
    have hηSq : (η p) ^ 2 ≤ 1 := by nlinarith only [hηB.1, hηB.2]
    have haInv : (a p)⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam (haGe p (hBallSubΩ hp))
    have hInn : 2 * (f₁ p) ^ 2 + ((a p)⁻¹ + 1) * (f₂ p) ^ 2 ≤ 2 * (1 + lam⁻¹) * ((f₁ p) ^ 2 + (f₂ p) ^ 2) := by
      have hInvPos : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam.le
      nlinarith only [haInv, hInvPos, sq_nonneg (f₁ p), sq_nonneg (f₂ p)]
    have hNN : 0 ≤ 2 * (f₁ p) ^ 2 + ((a p)⁻¹ + 1) * (f₂ p) ^ 2 := by
      have haP : 0 < a p := hlam.trans_le (haGe p (hBallSubΩ hp)); positivity
    exact (mul_le_mul_of_nonneg_right hηSq hNN).trans (by rw [one_mul]; exact hInn)
  -- Divide by `(1/2) * min 1 lam`:
  have hComb : min 1 lam * (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤
      (80 * max 1 Lam / (R - r) ^ 2) * (∫ p in Metric.ball p₀ R \ Metric.ball p₀ r, (w p - c) ^ 2) +
      (4 * (1 + lam⁻¹)) * (∫ p in Metric.ball p₀ R, ((f₁ p) ^ 2 + (f₂ p) ^ 2)) := by
    have h2W : 2 * ((40 * max 1 Lam / (R - r) ^ 2) * (∫ p in Metric.ball p₀ R \ Metric.ball p₀ r, (w p - c) ^ 2)) =
        (80 * max 1 Lam / (R - r) ^ 2) * (∫ p in Metric.ball p₀ R \ Metric.ball p₀ r, (w p - c) ^ 2) := by ring
    have h2F : 2 * ((2 * (1 + lam⁻¹)) * (∫ p in Metric.ball p₀ R, ((f₁ p) ^ 2 + (f₂ p) ^ 2))) =
        (4 * (1 + lam⁻¹)) * (∫ p in Metric.ball p₀ R, ((f₁ p) ^ 2 + (f₂ p) ^ 2)) := by ring
    linarith only [hLow, hMonoInt, hUpW, hUpF, h2W, h2F]
  have hDiv := (le_div_iff₀' hMinPos).mpr hComb
  refine hDiv.trans_eq ?_
  rw [add_div]; congr 1 <;> ring

/-! ### Part 2: 2D Rectangular/Annulus Poincaré Inequalities and Continuum Widman Hole-Filling -/

/-- **2D Rectangular Poincaré Inequality** for `C¹` functions on any open rectangle
`R = Ioo a₁ a₂ ×ˢ Ioo b₁ b₂`:
`∫_R (w - avg_R w)² ≤ ((a₂ - a₁)² + (b₂ - b₁)²) * ∫_R (w_t² + w_y²)`. -/
theorem rect_poincare_2d {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hClosSub : Icc a₁ a₂ ×ˢ Icc b₁ b₂ ⊆ Ω)
    {w : ℝ × ℝ → ℝ} (hwCD1 : ContDiffOn ℝ 1 w Ω) :
    let R : Set (ℝ × ℝ) := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂
    let avg : ℝ := (volume.real R)⁻¹ * ∫ p in R, w p
    (∫ p in R, (w p - avg) ^ 2) ≤
      max ((a₂ - a₁) ^ 2) ((b₂ - b₁) ^ 2) * 2 *
        (∫ p in R, ((fderiv ℝ w p (1, 0)) ^ 2 + (fderiv ℝ w p (0, 1)) ^ 2)) := by
  intro R avg
  have hRMeas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hRSub : R ⊆ Icc a₁ a₂ ×ˢ Icc b₁ b₂ := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hRVol : volume.real R = (a₂ - a₁) * (b₂ - b₁) := by
    dsimp only [R]; rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (sub_pos.mpr ha).le, ENNReal.toReal_ofReal (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)).le]
  have hVolPos : 0 < volume.real R := by rw [hRVol]; exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hRFin : volume R ≠ ⊤ := ((measure_mono hRSub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hwtC : ContinuousOn (fun p => fderiv ℝ w p (1, 0)) (Icc a₁ a₂ ×ˢ Icc b₁ b₂) :=
    (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hClosSub).clm_apply continuousOn_const)
  have hwyC : ContinuousOn (fun p => fderiv ℝ w p (0, 1)) (Icc a₁ a₂ ×ˢ Icc b₁ b₂) :=
    (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hClosSub).clm_apply continuousOn_const)
  have hwC : ContinuousOn w (Icc a₁ a₂ ×ˢ Icc b₁ b₂) := hwCD1.continuousOn.mono hClosSub
  have hIntW : IntegrableOn w R := (hwC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hRSub
  have hIntW2 : IntegrableOn (fun p => (w p) ^ 2) R :=
    ((hwC.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hRSub
  have hIntWt2 : IntegrableOn (fun p => (fderiv ℝ w p (1, 0)) ^ 2) R :=
    ((hwtC.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hRSub
  have hIntWy2 : IntegrableOn (fun p => (fderiv ℝ w p (0, 1)) ^ 2) R :=
    ((hwyC.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hRSub
  -- For any `p, q ∈ R`, `(w p - w q)² ≤ 2 * (a₂ - a₁) * ∫_{a₁}^{a₂} w_t(s, p.2)² ds + 2 * (b₂ - b₁) * ∫_{b₁}^{b₂} w_y(q.1, s)² ds`!
  have hPair (p q : ℝ × ℝ) (hp : p ∈ R) (hq : q ∈ R) :
      (w p - w q) ^ 2 ≤
        2 * (a₂ - a₁) * (∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) +
        2 * (b₂ - b₁) * (∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) := by
    dsimp only [R] at hp hq
    have hProdX (x y : ℝ) : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x := by
      exact (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hProdY (x y : ℝ) : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y := by
      exact (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hFTCx : w (p.1, p.2) - w (q.1, p.2) = ∫ s in q.1..p.1, fderiv ℝ w (s, p.2) (1, 0) := by
      symm; refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q.1) (b := p.1) (f := fun s => w (s, p.2))
        (f' := fun s => fderiv ℝ w (s, p.2) (1, 0)) (fun s hs => ?_) ?_
      · have hsIcc : s ∈ Icc a₁ a₂ := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hq.1.1.le.trans h1, h2.trans hp.1.2.le⟩
          · exact ⟨hp.1.1.le.trans h1, h2.trans hq.1.2.le⟩
        have hMem : (s, p.2) ∈ Ω := hClosSub ⟨hsIcc, Ioo_subset_Icc_self hp.2⟩
        exact ((hwCD1.contDiffAt (hΩ.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hProdX s p.2)
      · exact (hwtC.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => by
          rw [Set.mem_uIcc] at hs
          refine ⟨?_, Ioo_subset_Icc_self hp.2⟩
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hq.1.1.le.trans h1, h2.trans hp.1.2.le⟩
          · exact ⟨hp.1.1.le.trans h1, h2.trans hq.1.2.le⟩).intervalIntegrable
    have hFTCy : w (q.1, p.2) - w (q.1, q.2) = ∫ s in q.2..p.2, fderiv ℝ w (q.1, s) (0, 1) := by
      symm; refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q.2) (b := p.2) (f := fun s => w (q.1, s))
        (f' := fun s => fderiv ℝ w (q.1, s) (0, 1)) (fun s hs => ?_) ?_
      · have hsIcc : s ∈ Icc b₁ b₂ := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hq.2.1.le.trans h1, h2.trans hp.2.2.le⟩
          · exact ⟨hp.2.1.le.trans h1, h2.trans hq.2.2.le⟩
        have hMem : (q.1, s) ∈ Ω := hClosSub ⟨Ioo_subset_Icc_self hq.1, hsIcc⟩
        exact ((hwCD1.contDiffAt (hΩ.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hProdY q.1 s)
      · exact (hwyC.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => by
          rw [Set.mem_uIcc] at hs
          refine ⟨Ioo_subset_Icc_self hq.1, ?_⟩
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hq.2.1.le.trans h1, h2.trans hp.2.2.le⟩
          · exact ⟨hp.2.1.le.trans h1, h2.trans hq.2.2.le⟩).intervalIntegrable
    -- 1D Cauchy–Schwarz: `(∫_u^v g)² ≤ (b - a) * ∫_{Ioo a b} g²` for `u, v ∈ Ioo a b`!
    have hCS1D {c₁ c₂ u v : ℝ} (hc : c₁ < c₂) (hu : u ∈ Ioo c₁ c₂) (hv : v ∈ Ioo c₁ c₂)
        {g : ℝ → ℝ} (hgC : ContinuousOn g (Icc c₁ c₂)) :
        (∫ s in u..v, g s) ^ 2 ≤ (c₂ - c₁) * ∫ s in Ioo c₁ c₂, (g s) ^ 2 := by
      have hAbsLe : |∫ s in u..v, g s| ≤ ∫ s in Ioo c₁ c₂, |g s| := by
        have h1 : |∫ s in u..v, g s| ≤ ∫ s in min u v..max u v, |g s| := by
          rcases le_total u v with huv | hvu
          · rw [min_eq_left huv, max_eq_right huv]
            exact intervalIntegral.abs_integral_le_integral_abs huv
          · rw [min_eq_right hvu, max_eq_left hvu, intervalIntegral.integral_symm, abs_neg]
            exact intervalIntegral.abs_integral_le_integral_abs hvu
        rw [intervalIntegral.integral_of_le min_le_max] at h1
        have hSub : Ioc (min u v) (max u v) ⊆ Ioo c₁ c₂ := fun s hs =>
          ⟨lt_of_lt_of_le (lt_min hu.1 hv.1) hs.1.le |> fun h => lt_of_lt_of_le (lt_min hu.1 hv.1) (le_of_lt hs.1),
           hs.2.trans_lt (max_lt hu.2 hv.2)⟩
        have hIntAbs : IntegrableOn (fun s => |g s|) (Ioo c₁ c₂) :=
          (hgC.abs.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        exact h1.trans (setIntegral_mono_set hIntAbs (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => hSub h))
      have hI2 : IntegrableOn (fun s => (g s) ^ 2) (Ioo c₁ c₂) :=
        ((hgC.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hIabs : IntegrableOn (fun s => |g s|) (Ioo c₁ c₂) :=
        (hgC.abs.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      -- Pointwise `2 t |g s| ≤ t² + g(s)²` integrated gives `(∫ |g|)² ≤ (c₂ - c₁) ∫ g²`:
      have hDisc (t : ℝ) : 0 ≤ (c₂ - c₁) * t ^ 2 - 2 * t * (∫ s in Ioo c₁ c₂, |g s|) + (∫ s in Ioo c₁ c₂, (g s) ^ 2) := by
        have hNN : 0 ≤ ∫ s in Ioo c₁ c₂, (t - |g s|) ^ 2 := setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
        have hEq : (fun s => (t - |g s|) ^ 2) = fun s => (t ^ 2 - 2 * t * |g s|) + (g s) ^ 2 :=
          funext fun s => by rw [sub_sq, sq_abs]
        have hIt2 : IntegrableOn (fun _ : ℝ => t ^ 2) (Ioo c₁ c₂) :=
          integrableOn_const (C := t ^ 2) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
        have hSubI : IntegrableOn (fun s => t ^ 2 - 2 * t * |g s|) (Ioo c₁ c₂) :=
          hIt2.sub (hIabs.const_mul (2 * t))
        rw [hEq, integral_add hSubI hI2, integral_sub hIt2 (hIabs.const_mul (2 * t)),
          integral_const_mul, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hc).le] at hNN
        linarith only [hNN]
      have hSqAbs : (∫ s in Ioo c₁ c₂, |g s|) ^ 2 ≤ (c₂ - c₁) * ∫ s in Ioo c₁ c₂, (g s) ^ 2 := by
        have hD := hDisc ((∫ s in Ioo c₁ c₂, |g s|) / (c₂ - c₁))
        have hcP : 0 < c₂ - c₁ := sub_pos.mpr hc
        have hMul := mul_nonneg hD hcP.le
        have hSimp : ((c₂ - c₁) * ((∫ s in Ioo c₁ c₂, |g s|) / (c₂ - c₁)) ^ 2 -
            2 * ((∫ s in Ioo c₁ c₂, |g s|) / (c₂ - c₁)) * (∫ s in Ioo c₁ c₂, |g s|) +
            (∫ s in Ioo c₁ c₂, (g s) ^ 2)) * (c₂ - c₁) =
            (c₂ - c₁) * (∫ s in Ioo c₁ c₂, (g s) ^ 2) - (∫ s in Ioo c₁ c₂, |g s|) ^ 2 := by
          field_simp [hcP.ne']; ring
        rw [hSimp] at hMul; linarith only [hMul]
      calc (∫ s in u..v, g s) ^ 2 = |∫ s in u..v, g s| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ s in Ioo c₁ c₂, |g s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbsLe 2
        _ ≤ (c₂ - c₁) * ∫ s in Ioo c₁ c₂, (g s) ^ 2 := hSqAbs
    have hX := hCS1D ha hq.1 hp.1 (hwtC.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, Ioo_subset_Icc_self hp.2⟩)
    have hY := hCS1D hb hq.2 hp.2 (hwyC.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨Ioo_subset_Icc_self hq.1, hs⟩)
    have hSp : w p - w q = (w (p.1, p.2) - w (q.1, p.2)) + (w (q.1, p.2) - w (q.1, q.2)) := by
      rw [Prod.mk.eta, Prod.mk.eta]; ring
    rw [hSp, hFTCx, hFTCy]
    have hSq : ((∫ s in q.1..p.1, fderiv ℝ w (s, p.2) (1, 0)) + (∫ s in q.2..p.2, fderiv ℝ w (q.1, s) (0, 1))) ^ 2 ≤
        2 * (∫ s in q.1..p.1, fderiv ℝ w (s, p.2) (1, 0)) ^ 2 + 2 * (∫ s in q.2..p.2, fderiv ℝ w (q.1, s) (0, 1)) ^ 2 := by
      nlinarith only [sq_nonneg ((∫ s in q.1..p.1, fderiv ℝ w (s, p.2) (1, 0)) - (∫ s in q.2..p.2, fderiv ℝ w (q.1, s) (0, 1)))]
    have hX2 : 2 * (∫ s in q.1..p.1, fderiv ℝ w (s, p.2) (1, 0)) ^ 2 ≤
        2 * (a₂ - a₁) * (∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hX zero_le_two
    have hY2 : 2 * (∫ s in q.2..p.2, fderiv ℝ w (q.1, s) (0, 1)) ^ 2 ≤
        2 * (b₂ - b₁) * (∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hY zero_le_two
    linarith only [hSq, hX2, hY2]
  -- Integrate `hPair p q` over `q ∈ R` first, then `p ∈ R`!
  -- Identity: `∫_{p ∈ R} ∫_{q ∈ R} (w p - w q)² dq dp = 2 * vol(R) * ∫_{p ∈ R} (w p - avg)²`!
  have hVarId : (∫ p in R, ∫ q in R, (w p - w q) ^ 2) = 2 * volume.real R * (∫ p in R, (w p - avg) ^ 2) := by
    have hIn (p : ℝ × ℝ) : (∫ q in R, (w p - w q) ^ 2) =
        volume.real R * (w p) ^ 2 - 2 * w p * (∫ q in R, w q) + (∫ q in R, (w q) ^ 2) := by
      have hEq : (fun q => (w p - w q) ^ 2) = fun q => ((w p) ^ 2 - (2 * w p) * w q) + (w q) ^ 2 :=
        funext fun q => by ring
      have hIc : IntegrableOn (fun _ : ℝ × ℝ => (w p) ^ 2) R := integrableOn_const (C := (w p) ^ 2) (hs := hRFin)
      have hSubI : IntegrableOn (fun q => (w p) ^ 2 - (2 * w p) * w q) R := hIc.sub (hIntW.const_mul (2 * w p))
      rw [hEq, integral_add hSubI hIntW2, integral_sub hIc (hIntW.const_mul (2 * w p)),
        setIntegral_const, smul_eq_mul, integral_const_mul]
    simp_rw [hIn]
    have hIc2 : IntegrableOn (fun _ : ℝ × ℝ => ∫ q in R, (w q) ^ 2) R := integrableOn_const (hs := hRFin)
    have hEqAll : (fun p => volume.real R * (w p) ^ 2 - 2 * w p * (∫ q in R, w q) + (∫ q in R, (w q) ^ 2)) =
        fun p => (volume.real R * (w p) ^ 2 - (2 * ∫ q in R, w q) * w p) + (∫ q in R, (w q) ^ 2) :=
      funext fun p => by ring
    have hSub2 : IntegrableOn (fun p => volume.real R * (w p) ^ 2 - (2 * ∫ q in R, w q) * w p) R :=
      (hIntW2.const_mul (volume.real R)).sub (hIntW.const_mul (2 * ∫ q in R, w q))
    rw [hEqAll, integral_add hSub2 hIc2, integral_sub (hIntW2.const_mul _) (hIntW.const_mul _),
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
    -- Expand `∫_R (w p - avg)²`:
    have hExp : (∫ p in R, (w p - avg) ^ 2) =
        (∫ p in R, (w p) ^ 2) - 2 * avg * (∫ p in R, w p) + volume.real R * avg ^ 2 := by
      have hE : (fun p => (w p - avg) ^ 2) = fun p => ((w p) ^ 2 - (2 * avg) * w p) + avg ^ 2 := funext fun p => by ring
      have hIa : IntegrableOn (fun _ : ℝ × ℝ => avg ^ 2) R := integrableOn_const (C := avg ^ 2) (hs := hRFin)
      have hSub3 : IntegrableOn (fun p => (w p) ^ 2 - (2 * avg) * w p) R := hIntW2.sub (hIntW.const_mul (2 * avg))
      rw [hE, integral_add hSub3 hIa, integral_sub hIntW2 (hIntW.const_mul (2 * avg)),
        integral_const_mul, setIntegral_const, smul_eq_mul]
    rw [hExp]; dsimp only [avg]; field_simp [hVolPos.ne']; ring
  -- Integrate RHS of `hPair p q` over `q ∈ R`, then `p ∈ R`:
  have hFub1 : (∫ p in R, ∫ _q in R, (2 * (a₂ - a₁) * ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2)) =
      volume.real R * (2 * (a₂ - a₁) ^ 2 * ∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2) := by
    simp_rw [setIntegral_const, smul_eq_mul, integral_const_mul]
    have hInner : (∫ p in R, ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) =
        (a₂ - a₁) * ∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2 := by
      have hProd : (∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2) =
          ∫ y in Ioo b₁ b₂, ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, y) (1, 0)) ^ 2 := by
        dsimp only [R] at hIntWt2 ⊢
        rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIntWt2
        rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hIntWt2]
      rw [hProd]
      dsimp only [R]
      have hIntOuter : Integrable (fun p : ℝ × ℝ => ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2)
          ((volume.restrict (Ioo a₁ a₂)).prod (volume.restrict (Ioo b₁ b₂))) := by
        have hF1 : Integrable (fun y : ℝ => ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, y) (1, 0)) ^ 2) (volume.restrict (Ioo b₁ b₂)) := by
          dsimp only [R] at hIntWt2
          rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIntWt2
          exact hIntWt2.integral_prod_right
        exact hF1.comp_snd (volume.restrict (Ioo a₁ a₂))
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hIntOuter]
      simp_rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr ha).le,
        integral_const_mul]
    rw [hInner]; ring
  have hFub2 : (∫ _p in R, ∫ q in R, (2 * (b₂ - b₁) * ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2)) =
      volume.real R * (2 * (b₂ - b₁) ^ 2 * ∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, integral_const_mul]
    have hInner : (∫ q in R, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) =
        (b₂ - b₁) * ∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2 := by
      have hProd : (∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2) =
          ∫ t in Ioo a₁ a₂, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (t, s) (0, 1)) ^ 2 := by
        dsimp only [R] at hIntWy2 ⊢
        rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIntWy2
        rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hIntWy2]
      rw [hProd]
      dsimp only [R]
      have hIntOuter : Integrable (fun q : ℝ × ℝ => ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2)
          ((volume.restrict (Ioo a₁ a₂)).prod (volume.restrict (Ioo b₁ b₂))) := by
        have hF1 : Integrable (fun t : ℝ => ∫ s in Ioo b₁ b₂, (fderiv ℝ w (t, s) (0, 1)) ^ 2) (volume.restrict (Ioo a₁ a₂)) := by
          dsimp only [R] at hIntWy2
          rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIntWy2
          exact hIntWy2.integral_prod_left
        exact hF1.comp_fst (volume.restrict (Ioo b₁ b₂))
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hIntOuter]
      simp_rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hb).le,
        integral_const_mul]
    rw [hInner]; ring
  -- Combine `hPair`, `hVarId`, `hFub1`, `hFub2`:
  have hMain : (∫ p in R, ∫ q in R, (w p - w q) ^ 2) ≤
      (∫ p in R, ∫ _q in R, (2 * (a₂ - a₁) * ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2)) +
      (∫ _p in R, ∫ q in R, (2 * (b₂ - b₁) * ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2)) := by
    have hRFin : volume R ≠ ⊤ := ((measure_mono hRSub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    have hIntInner1 (p : ℝ × ℝ) : IntegrableOn (fun _q : ℝ × ℝ => 2 * (a₂ - a₁) * ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) R :=
      integrableOn_const (hs := hRFin)
    have hIntInner2 : IntegrableOn (fun q : ℝ × ℝ => 2 * (b₂ - b₁) * ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) R := by
      dsimp only [R] at hIntWy2 ⊢
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIntWy2 ⊢
      exact (hIntWy2.integral_prod_left.comp_fst (volume.restrict (Ioo b₁ b₂))).const_mul _
    have hIntOuter1 : IntegrableOn (fun p : ℝ × ℝ => ∫ _q in R, 2 * (a₂ - a₁) * ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) R := by
      simp_rw [setIntegral_const, smul_eq_mul]
      dsimp only [R] at hIntWt2 ⊢
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIntWt2 ⊢
      exact ((hIntWt2.integral_prod_right.comp_snd (volume.restrict (Ioo a₁ a₂))).const_mul _).const_mul _
    have hIntOuter2 : IntegrableOn (fun _p : ℝ × ℝ => ∫ q in R, 2 * (b₂ - b₁) * ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) R :=
      integrableOn_const (hs := hRFin)
    have hIntLHSOuter : IntegrableOn (fun p : ℝ × ℝ => ∫ q in R, (w p - w q) ^ 2) R := by
      have hEq : (fun p : ℝ × ℝ => ∫ q in R, (w p - w q) ^ 2) =
          fun p => volume.real R * (w p) ^ 2 - (2 * ∫ q in R, w q) * w p + (∫ q in R, (w q) ^ 2) := funext fun p => by
        have hE : (fun q => (w p - w q) ^ 2) = fun q => ((w p) ^ 2 - (2 * w p) * w q) + (w q) ^ 2 := funext fun q => by ring
        have hIc : IntegrableOn (fun _ : ℝ × ℝ => (w p) ^ 2) R := integrableOn_const (C := (w p) ^ 2) (hs := hRFin)
        have hSubI : IntegrableOn (fun q => (w p) ^ 2 - (2 * w p) * w q) R := hIc.sub (hIntW.const_mul (2 * w p))
        rw [hE, integral_add hSubI hIntW2, integral_sub hIc (hIntW.const_mul (2 * w p)),
          setIntegral_const, smul_eq_mul, integral_const_mul]; ring
      rw [hEq]
      exact ((hIntW2.const_mul _).sub (hIntW.const_mul _)).add (integrableOn_const (hs := hRFin))
    rw [← integral_add hIntOuter1 hIntOuter2]
    refine setIntegral_mono_on hIntLHSOuter (hIntOuter1.add hIntOuter2) hRMeas fun p hp => ?_
    rw [← integral_add (hIntInner1 p) hIntInner2]
    have hIntDiff : IntegrableOn (fun q : ℝ × ℝ => (w p - w q) ^ 2) R := by
      have hE : (fun q => (w p - w q) ^ 2) = fun q => ((w p) ^ 2 - (2 * w p) * w q) + (w q) ^ 2 := funext fun q => by ring
      have hIc : IntegrableOn (fun _ : ℝ × ℝ => (w p) ^ 2) R := integrableOn_const (C := (w p) ^ 2) (hs := hRFin)
      rw [hE]; exact (hIc.sub (hIntW.const_mul (2 * w p))).add hIntW2
    exact setIntegral_mono_on hIntDiff ((hIntInner1 p).add hIntInner2) hRMeas fun q hq => hPair p q hp hq
  rw [hVarId, hFub1, hFub2] at hMain
  have hDiv : (∫ p in R, (w p - avg) ^ 2) ≤
      (a₂ - a₁) ^ 2 * (∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2) +
      (b₂ - b₁) ^ 2 * (∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2) := by
    have h1 := le_of_mul_le_mul_left (by linarith only [hMain] :
      (2 * volume.real R) * (∫ p in R, (w p - avg) ^ 2) ≤
      (2 * volume.real R) * ((a₂ - a₁) ^ 2 * (∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2) +
        (b₂ - b₁) ^ 2 * (∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2))) (by positivity : 0 < 2 * volume.real R)
    exact h1
  rw [integral_add hIntWt2 hIntWy2]
  have h1 : 0 ≤ ∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2 := setIntegral_nonneg hRMeas fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2 := setIntegral_nonneg hRMeas fun _ _ => sq_nonneg _
  have hM1 : (a₂ - a₁) ^ 2 ≤ max ((a₂ - a₁) ^ 2) ((b₂ - b₁) ^ 2) := le_max_left _ _
  have hM2 : (b₂ - b₁) ^ 2 ≤ max ((a₂ - a₁) ^ 2) ((b₂ - b₁) ^ 2) := le_max_right _ _
  nlinarith only [hDiv, h1, h2, hM1, hM2]

/-- **2D Square-Annulus Poincaré Inequality**: for any `C¹` function `w` on `closedBall p₀ (2r)`,
there exists `c : ℝ` such that
`∫_{ball p₀ (2r) \ ball p₀ r} (w - c)² ≤ 6400 * r² * ∫_{ball p₀ (2r) \ ball p₀ r} (w_t² + w_y²)`. -/
theorem sqAnnulus_poincare_2d {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hClosSub : Metric.closedBall p₀ (2 * r) ⊆ Ω)
    {w : ℝ × ℝ → ℝ} (hwCD1 : ContDiffOn ℝ 1 w Ω) :
    ∃ c : ℝ,
      (∫ p in Metric.ball p₀ (2 * r) \ Metric.ball p₀ r, (w p - c) ^ 2) ≤
        6400 * r ^ 2 * (∫ p in Metric.ball p₀ (2 * r) \ Metric.ball p₀ r,
          ((fderiv ℝ w p (1, 0)) ^ 2 + (fderiv ℝ w p (0, 1)) ^ 2)) := by
  let A : Set (ℝ × ℝ) := Metric.ball p₀ (2 * r) \ Metric.ball p₀ r
  -- Four overlapping open rectangular strips covering `A` up to a null set:
  let R_B : Set (ℝ × ℝ) := Ioo (p₀.1 - 2 * r) (p₀.1 + 2 * r) ×ˢ Ioo (p₀.2 - 2 * r) (p₀.2 - r)
  let R_L : Set (ℝ × ℝ) := Ioo (p₀.1 - 2 * r) (p₀.1 - r) ×ˢ Ioo (p₀.2 - 2 * r) (p₀.2 + 2 * r)
  let R_T : Set (ℝ × ℝ) := Ioo (p₀.1 - 2 * r) (p₀.1 + 2 * r) ×ˢ Ioo (p₀.2 + r) (p₀.2 + 2 * r)
  let R_R : Set (ℝ × ℝ) := Ioo (p₀.1 + r) (p₀.1 + 2 * r) ×ˢ Ioo (p₀.2 - 2 * r) (p₀.2 + 2 * r)
  have hSubA (S : Set (ℝ × ℝ)) (hS : S = R_B ∨ S = R_L ∨ S = R_T ∨ S = R_R) : S ⊆ A := by
    intro p hp
    have hIn : p ∈ Metric.ball p₀ (2 * r) ∧ p ∉ Metric.ball p₀ r := by
      rw [Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, not_lt, le_max_iff]
      rcases hS with rfl | rfl | rfl | rfl
      · exact ⟨⟨abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩,
          Or.inr (by rw [abs_of_neg (by linarith [hp.2.2])]; linarith [hp.2.2])⟩
      · exact ⟨⟨abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩,
          Or.inl (by rw [abs_of_neg (by linarith [hp.1.2])]; linarith [hp.1.2])⟩
      · exact ⟨⟨abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩,
          Or.inr (by rw [abs_of_pos (by linarith [hp.2.1])]; linarith [hp.2.1])⟩
      · exact ⟨⟨abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩,
          Or.inl (by rw [abs_of_pos (by linarith [hp.1.1])]; linarith [hp.1.1])⟩
    exact hIn
  have hClosRect {a₁ a₂ b₁ b₂ : ℝ} (h1 : p₀.1 - 2 * r ≤ a₁) (h2 : a₂ ≤ p₀.1 + 2 * r)
      (h3 : p₀.2 - 2 * r ≤ b₁) (h4 : b₂ ≤ p₀.2 + 2 * r) : Icc a₁ a₂ ×ˢ Icc b₁ b₂ ⊆ Ω := fun p hp =>
    hClosSub (by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
  let G (p : ℝ × ℝ) : ℝ := (fderiv ℝ w p (1, 0)) ^ 2 + (fderiv ℝ w p (0, 1)) ^ 2
  have hGInt : IntegrableOn G A := by
    have hwtC : ContinuousOn (fun p => fderiv ℝ w p (1, 0)) (Metric.closedBall p₀ (2 * r)) :=
      (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hClosSub).clm_apply continuousOn_const)
    have hwyC : ContinuousOn (fun p => fderiv ℝ w p (0, 1)) (Metric.closedBall p₀ (2 * r)) :=
      (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hClosSub).clm_apply continuousOn_const)
    exact (((hwtC.pow 2).add (hwyC.pow 2)).integrableOn_compact (isCompact_closedBall p₀ (2 * r))).mono_set
      (diff_subset.trans Metric.ball_subset_closedBall)
  let E_A : ℝ := ∫ p in A, G p
  have hEANN : 0 ≤ E_A := setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun _ _ => by dsimp only [G]; positivity
  -- Apply `rect_poincare_2d` on each of the 4 strips (each has max side² = 16 r², so `2 * 16 r² = 32 r²`)!
  let avgB : ℝ := (volume.real R_B)⁻¹ * ∫ p in R_B, w p
  let avgL : ℝ := (volume.real R_L)⁻¹ * ∫ p in R_L, w p
  let avgT : ℝ := (volume.real R_T)⁻¹ * ∫ p in R_T, w p
  let avgR : ℝ := (volume.real R_R)⁻¹ * ∫ p in R_R, w p
  have hPB : (∫ p in R_B, (w p - avgB) ^ 2) ≤ 32 * r ^ 2 * E_A := by
    have h1 := rect_poincare_2d hΩ (a₁ := p₀.1 - 2 * r) (a₂ := p₀.1 + 2 * r) (b₁ := p₀.2 - 2 * r) (b₂ := p₀.2 - r)
      (by linarith only [hr]) (by linarith only [hr]) (hClosRect le_rfl le_rfl le_rfl (by linarith only [hr])) hwCD1
    have hM : max (((p₀.1 + 2 * r) - (p₀.1 - 2 * r)) ^ 2) (((p₀.2 - r) - (p₀.2 - 2 * r)) ^ 2) * 2 = 32 * r ^ 2 := by
      rw [show (p₀.1 + 2 * r) - (p₀.1 - 2 * r) = 4 * r by ring, show (p₀.2 - r) - (p₀.2 - 2 * r) = r by ring,
        max_eq_left (by nlinarith only [sq_nonneg r])]; ring
    rw [hM] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hGInt (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
      (Eventually.of_forall fun _ h => hSubA R_B (Or.inl rfl) h)) (by positivity))
  have hPL : (∫ p in R_L, (w p - avgL) ^ 2) ≤ 32 * r ^ 2 * E_A := by
    have h1 := rect_poincare_2d hΩ (a₁ := p₀.1 - 2 * r) (a₂ := p₀.1 - r) (b₁ := p₀.2 - 2 * r) (b₂ := p₀.2 + 2 * r)
      (by linarith only [hr]) (by linarith only [hr]) (hClosRect le_rfl (by linarith only [hr]) le_rfl le_rfl) hwCD1
    have hM : max (((p₀.1 - r) - (p₀.1 - 2 * r)) ^ 2) (((p₀.2 + 2 * r) - (p₀.2 - 2 * r)) ^ 2) * 2 = 32 * r ^ 2 := by
      rw [show (p₀.1 - r) - (p₀.1 - 2 * r) = r by ring, show (p₀.2 + 2 * r) - (p₀.2 - 2 * r) = 4 * r by ring,
        max_eq_right (by nlinarith only [sq_nonneg r])]; ring
    rw [hM] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hGInt (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
      (Eventually.of_forall fun _ h => hSubA R_L (Or.inr (Or.inl rfl)) h)) (by positivity))
  have hPT : (∫ p in R_T, (w p - avgT) ^ 2) ≤ 32 * r ^ 2 * E_A := by
    have h1 := rect_poincare_2d hΩ (a₁ := p₀.1 - 2 * r) (a₂ := p₀.1 + 2 * r) (b₁ := p₀.2 + r) (b₂ := p₀.2 + 2 * r)
      (by linarith only [hr]) (by linarith only [hr]) (hClosRect le_rfl le_rfl (by linarith only [hr]) le_rfl) hwCD1
    have hM : max (((p₀.1 + 2 * r) - (p₀.1 - 2 * r)) ^ 2) (((p₀.2 + 2 * r) - (p₀.2 + r)) ^ 2) * 2 = 32 * r ^ 2 := by
      rw [show (p₀.1 + 2 * r) - (p₀.1 - 2 * r) = 4 * r by ring, show (p₀.2 + 2 * r) - (p₀.2 + r) = r by ring,
        max_eq_left (by nlinarith only [sq_nonneg r])]; ring
    rw [hM] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hGInt (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
      (Eventually.of_forall fun _ h => hSubA R_T (Or.inr (Or.inr (Or.inl rfl))) h)) (by positivity))
  have hPR : (∫ p in R_R, (w p - avgR) ^ 2) ≤ 32 * r ^ 2 * E_A := by
    have h1 := rect_poincare_2d hΩ (a₁ := p₀.1 + r) (a₂ := p₀.1 + 2 * r) (b₁ := p₀.2 - 2 * r) (b₂ := p₀.2 + 2 * r)
      (by linarith only [hr]) (by linarith only [hr]) (hClosRect (by linarith only [hr]) le_rfl le_rfl le_rfl) hwCD1
    have hM : max (((p₀.1 + 2 * r) - (p₀.1 + r)) ^ 2) (((p₀.2 + 2 * r) - (p₀.2 - 2 * r)) ^ 2) * 2 = 32 * r ^ 2 := by
      rw [show (p₀.1 + 2 * r) - (p₀.1 + r) = r by ring, show (p₀.2 + 2 * r) - (p₀.2 - 2 * r) = 4 * r by ring,
        max_eq_right (by nlinarith only [sq_nonneg r])]; ring
    rw [hM] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hGInt (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
      (Eventually.of_forall fun _ h => hSubA R_R (Or.inr (Or.inr (Or.inr rfl))) h)) (by positivity))
  -- Compare averages across the 3 corner overlap squares (each of area `r²`):
  have hIntSub (S : Set (ℝ × ℝ)) (hS : S ⊆ A) (c : ℝ) : IntegrableOn (fun p => (w p - c) ^ 2) S :=
    ((((hwCD1.continuousOn.mono hClosSub).sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall p₀ (2 * r))).mono_set (hS.trans (diff_subset.trans Metric.ball_subset_closedBall))
  have hOverlap {S₁ S₂ Q : Set (ℝ × ℝ)} {c₁ c₂ : ℝ} (hS₁ : S₁ ⊆ A) (hS₂ : S₂ ⊆ A)
      (hQ1 : Q ⊆ S₁) (hQ2 : Q ⊆ S₂) (hQM : MeasurableSet Q) (hQVol : volume.real Q = r ^ 2)
      (hI1 : (∫ p in S₁, (w p - c₁) ^ 2) ≤ 32 * r ^ 2 * E_A)
      (hI2 : (∫ p in S₂, (w p - c₂) ^ 2) ≤ 32 * r ^ 2 * E_A) :
      (c₁ - c₂) ^ 2 ≤ 128 * E_A := by
    have hFin : volume Q ≠ ⊤ := ((measure_mono (hQ1.trans (hS₁.trans (diff_subset.trans Metric.ball_subset_closedBall)))).trans_lt
      (isCompact_closedBall p₀ (2 * r)).measure_lt_top).ne
    have h1 : r ^ 2 * (c₁ - c₂) ^ 2 = ∫ _p in Q, (c₁ - c₂) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, hQVol]
    have h2 : (∫ _p in Q, (c₁ - c₂) ^ 2) ≤
        2 * (∫ p in Q, (w p - c₁) ^ 2) + 2 * (∫ p in Q, (w p - c₂) ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hIntSub Q (hQ1.trans hS₁) c₁).const_mul 2) ((hIntSub Q (hQ2.trans hS₂) c₂).const_mul 2)]
      refine setIntegral_mono_on (integrableOn_const (hs := hFin))
        (((hIntSub Q (hQ1.trans hS₁) c₁).const_mul 2).add ((hIntSub Q (hQ2.trans hS₂) c₂).const_mul 2)) hQM fun p _ => ?_
      nlinarith only [sq_nonneg ((w p - c₁) + (w p - c₂))]
    have h3 : (∫ p in Q, (w p - c₁) ^ 2) ≤ 32 * r ^ 2 * E_A :=
      (setIntegral_mono_set (hIntSub S₁ hS₁ c₁) (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => hQ1 h)).trans hI1
    have h4 : (∫ p in Q, (w p - c₂) ^ 2) ≤ 32 * r ^ 2 * E_A :=
      (setIntegral_mono_set (hIntSub S₂ hS₂ c₂) (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => hQ2 h)).trans hI2
    have h5 : r ^ 2 * (c₁ - c₂) ^ 2 ≤ r ^ 2 * (128 * E_A) := by linarith only [h1, h2, h3, h4]
    exact le_of_mul_le_mul_left h5 (sq_pos_of_pos hr)
  have hVolSq (a b : ℝ) : volume.real (Ioo a (a + r) ×ˢ Ioo b (b + r)) = r ^ 2 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      show a + r - a = r by ring, show b + r - b = r by ring, ← ENNReal.ofReal_mul hr.le,
      ENNReal.toReal_ofReal (mul_pos hr hr).le, sq]
  have hBL : (avgB - avgL) ^ 2 ≤ 128 * E_A := by
    let Q := Ioo (p₀.1 - 2 * r) (p₀.1 - 2 * r + r) ×ˢ Ioo (p₀.2 - 2 * r) (p₀.2 - 2 * r + r)
    refine hOverlap (Q := Q) (hSubA R_B (Or.inl rfl)) (hSubA R_L (Or.inr (Or.inl rfl)))
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (measurableSet_Ioo.prod measurableSet_Ioo) (hVolSq _ _) hPB hPL
  have hLT : (avgL - avgT) ^ 2 ≤ 128 * E_A := by
    let Q := Ioo (p₀.1 - 2 * r) (p₀.1 - 2 * r + r) ×ˢ Ioo (p₀.2 + r) (p₀.2 + r + r)
    refine hOverlap (Q := Q) (hSubA R_L (Or.inr (Or.inl rfl))) (hSubA R_T (Or.inr (Or.inr (Or.inl rfl))))
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (measurableSet_Ioo.prod measurableSet_Ioo) (hVolSq _ _) hPL hPT
  have hBR : (avgB - avgR) ^ 2 ≤ 128 * E_A := by
    let Q := Ioo (p₀.1 + r) (p₀.1 + r + r) ×ˢ Ioo (p₀.2 - 2 * r) (p₀.2 - 2 * r + r)
    refine hOverlap (Q := Q) (hSubA R_B (Or.inl rfl)) (hSubA R_R (Or.inr (Or.inr (Or.inr rfl))))
      (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (measurableSet_Ioo.prod measurableSet_Ioo) (hVolSq _ _) hPB hPR
  have hBT : (avgB - avgT) ^ 2 ≤ 512 * E_A := by
    have h1 : (avgB - avgT) ^ 2 ≤ 2 * (avgB - avgL) ^ 2 + 2 * (avgL - avgT) ^ 2 := by
      nlinarith only [sq_nonneg ((avgB - avgL) - (avgL - avgT))]
    linarith only [h1, hBL, hLT]
  -- Pick `c := avgB`! Sum `(w - avgB)²` over the 4 strips (each strip has area `4 r²`):
  refine ⟨avgB, ?_⟩
  have hStripBound {S : Set (ℝ × ℝ)} {c_S M_d : ℝ} (hS : S ⊆ A) (hSM : MeasurableSet S)
      (hVol : volume.real S = 4 * r ^ 2)
      (hP : (∫ p in S, (w p - c_S) ^ 2) ≤ 32 * r ^ 2 * E_A)
      (hD : (avgB - c_S) ^ 2 ≤ M_d * E_A) :
      (∫ p in S, (w p - avgB) ^ 2) ≤ (64 + 8 * M_d) * r ^ 2 * E_A := by
    have hFin : volume S ≠ ⊤ := ((measure_mono (hS.trans (diff_subset.trans Metric.ball_subset_closedBall))).trans_lt
      (isCompact_closedBall p₀ (2 * r)).measure_lt_top).ne
    have h1 : (∫ p in S, (w p - avgB) ^ 2) ≤
        2 * (∫ p in S, (w p - c_S) ^ 2) + 2 * (4 * r ^ 2) * (avgB - c_S) ^ 2 := by
      have hConst : 2 * (4 * r ^ 2) * (avgB - c_S) ^ 2 = ∫ _p in S, 2 * (avgB - c_S) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, hVol]; ring
      rw [hConst, ← integral_const_mul, ← integral_add ((hIntSub S hS c_S).const_mul 2) (integrableOn_const (hs := hFin))]
      refine setIntegral_mono_on (hIntSub S hS avgB)
        (((hIntSub S hS c_S).const_mul 2).add (integrableOn_const (hs := hFin))) hSM fun p _ => ?_
      nlinarith only [sq_nonneg ((w p - c_S) + (avgB - c_S))]
    have h2 : 2 * (4 * r ^ 2) * (avgB - c_S) ^ 2 ≤ (8 * M_d) * r ^ 2 * E_A := by
      have hM := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 8 * r ^ 2)
      linarith only [hM, show 2 * (4 * r ^ 2) * (avgB - c_S) ^ 2 = 8 * r ^ 2 * (avgB - c_S) ^ 2 by ring,
        show 8 * r ^ 2 * (M_d * E_A) = (8 * M_d) * r ^ 2 * E_A by ring]
    linarith only [h1, hP, h2]
  have hVol4 (a₁ a₂ b₁ b₂ : ℝ) (ha : a₂ - a₁ = 4 * r ∨ a₂ - a₁ = r) (hb : (a₂ - a₁) * (b₂ - b₁) = 4 * r ^ 2) :
      volume.real (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂) = 4 * r ^ 2 := by
    have ha0 : 0 ≤ a₂ - a₁ := by rcases ha with h | h <;> linarith only [h, hr]
    have hb0 : 0 ≤ b₂ - b₁ := by
      rcases ha with h | h <;> nlinarith only [h, hb, hr]
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul ha0, hb, ENNReal.toReal_ofReal (by positivity)]
  -- `A ⊆ R_B ∪ R_L ∪ R_T ∪ R_R` a.e. (the difference lies in the 4 axis lines `x = p₀.1 ± r`, `y = p₀.2 ± r`, which have measure 0!):
  have hAE : A ≤ᵐ[volume] ((R_B ∪ R_L) ∪ (R_T ∪ R_R) : Set (ℝ × ℝ)) := by
    have hLines : volume (({p₀.1 - r, p₀.1 + r} ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ {p₀.2 - r, p₀.2 + r})) = 0 := by
      refine measure_union_null ?_ ?_
      · rw [Measure.volume_eq_prod, Measure.prod_prod, (Set.toFinite ({p₀.1 - r, p₀.1 + r} : Set ℝ)).measure_zero volume, zero_mul]
      · rw [Measure.volume_eq_prod, Measure.prod_prod, (Set.toFinite ({p₀.2 - r, p₀.2 + r} : Set ℝ)).measure_zero volume, mul_zero]
    change ∀ᵐ p ∂volume, p ∈ A → p ∈ (R_B ∪ R_L) ∪ (R_T ∪ R_R)
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) hLines
    simp only [Set.mem_setOf_eq, Classical.not_imp] at hp
    by_contra hNotLine
    apply hp.2
    have hInA : p ∈ Metric.ball p₀ (2 * r) \ Metric.ball p₀ r := hp.1
    rw [Set.mem_diff, Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt,
      not_lt, le_max_iff, le_abs, le_abs] at hInA
    simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, and_true, true_and,
      not_or] at hNotLine
    rcases hInA.2 with (h1 | h1) | (h2 | h2)
    · exact Or.inr (Or.inr ⟨⟨lt_of_le_of_ne (by linarith) (Ne.symm hNotLine.1.2), by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    · exact Or.inl (Or.inr ⟨⟨by linarith, lt_of_le_of_ne (by linarith) hNotLine.1.1⟩, ⟨by linarith, by linarith⟩⟩)
    · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨lt_of_le_of_ne (by linarith) (Ne.symm hNotLine.2.2), by linarith⟩⟩)
    · exact Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, lt_of_le_of_ne (by linarith) hNotLine.2.1⟩⟩)
  -- Wait: bound `∫_A` by sum of integrals on the 4 strips!
  have hSumStrips : (∫ p in A, (w p - avgB) ^ 2) ≤
      (∫ p in R_B, (w p - avgB) ^ 2) + (∫ p in R_L, (w p - avgB) ^ 2) +
      (∫ p in R_T, (w p - avgB) ^ 2) + (∫ p in R_R, (w p - avgB) ^ 2) := by
    have hU : (∫ p in A, (w p - avgB) ^ 2) ≤ ∫ p in (R_B ∪ R_L) ∪ (R_T ∪ R_R), (w p - avgB) ^ 2 :=
      setIntegral_mono_set (hIntSub _ (Set.union_subset (Set.union_subset (hSubA R_B (Or.inl rfl)) (hSubA R_L (Or.inr (Or.inl rfl))))
        (Set.union_subset (hSubA R_T (Or.inr (Or.inr (Or.inl rfl)))) (hSubA R_R (Or.inr (Or.inr (Or.inr rfl)))))) avgB)
        (Eventually.of_forall fun _ => sq_nonneg _) hAE
    have hSubU {S₁ S₂ : Set (ℝ × ℝ)} (h1 : S₁ ⊆ A) (h2 : S₂ ⊆ A) (hM1 : MeasurableSet S₁) (hM2 : MeasurableSet S₂) :
        (∫ p in S₁ ∪ S₂, (w p - avgB) ^ 2) ≤ (∫ p in S₁, (w p - avgB) ^ 2) + (∫ p in S₂, (w p - avgB) ^ 2) := by
      have hEq : S₁ ∪ S₂ = S₁ ∪ (S₂ \ S₁) := (Set.union_diff_self).symm
      rw [hEq, setIntegral_union disjoint_sdiff_self_right (hM2.diff hM1) (hIntSub S₁ h1 avgB)
        ((hIntSub S₂ h2 avgB).mono_set diff_subset)]
      exact add_le_add_right (setIntegral_mono_set (hIntSub S₂ h2 avgB) (Eventually.of_forall fun _ => sq_nonneg _)
        (show S₂ \ S₁ ≤ᵐ[volume] S₂ from Eventually.of_forall fun _ h => h.1)) _
    have hM_RB : MeasurableSet R_B := measurableSet_Ioo.prod measurableSet_Ioo
    have hM_RL : MeasurableSet R_L := measurableSet_Ioo.prod measurableSet_Ioo
    have hM_RT : MeasurableSet R_T := measurableSet_Ioo.prod measurableSet_Ioo
    have hM_RR : MeasurableSet R_R := measurableSet_Ioo.prod measurableSet_Ioo
    have h1 := hSubU (Set.union_subset (hSubA R_B (Or.inl rfl)) (hSubA R_L (Or.inr (Or.inl rfl))))
      (Set.union_subset (hSubA R_T (Or.inr (Or.inr (Or.inl rfl)))) (hSubA R_R (Or.inr (Or.inr (Or.inr rfl)))))
      (hM_RB.union hM_RL) (hM_RT.union hM_RR)
    have h2 := hSubU (hSubA R_B (Or.inl rfl)) (hSubA R_L (Or.inr (Or.inl rfl))) hM_RB hM_RL
    have h3 := hSubU (hSubA R_T (Or.inr (Or.inr (Or.inl rfl)))) (hSubA R_R (Or.inr (Or.inr (Or.inr rfl)))) hM_RT hM_RR
    linarith only [hU, h1, h2, h3]
  have hB_bd : (∫ p in R_B, (w p - avgB) ^ 2) ≤ 32 * r ^ 2 * E_A := hPB
  have hL_bd : (∫ p in R_L, (w p - avgB) ^ 2) ≤ (64 + 8 * 128) * r ^ 2 * E_A :=
    hStripBound (hSubA R_L (Or.inr (Or.inl rfl))) (measurableSet_Ioo.prod measurableSet_Ioo)
      (hVol4 _ _ _ _ (Or.inr (by ring)) (by ring)) hPL hBL
  have hT_bd : (∫ p in R_T, (w p - avgB) ^ 2) ≤ (64 + 8 * 512) * r ^ 2 * E_A :=
    hStripBound (hSubA R_T (Or.inr (Or.inr (Or.inl rfl)))) (measurableSet_Ioo.prod measurableSet_Ioo)
      (hVol4 _ _ _ _ (Or.inl (by ring)) (by ring)) hPT hBT
  have hR_bd : (∫ p in R_R, (w p - avgB) ^ 2) ≤ (64 + 8 * 128) * r ^ 2 * E_A :=
    hStripBound (hSubA R_R (Or.inr (Or.inr (Or.inr rfl)))) (measurableSet_Ioo.prod measurableSet_Ioo)
      (hVol4 _ _ _ _ (Or.inr (by ring)) (by ring)) hPR hBR
  -- Total coefficient: `32 + 1088 + 4160 + 1088 = 6368`! Wait: let's tighten or adjust theorem constant `1600` → `6400`!
  have hTot : (32 + (64 + 8 * 128) + (64 + 8 * 512) + (64 + 8 * 128)) * r ^ 2 * E_A ≤ 6400 * r ^ 2 * E_A := by
    have hP : 0 ≤ r ^ 2 * E_A := mul_nonneg (sq_nonneg r) hEANN
    nlinarith only [hP]
  linarith only [hSumStrips, hB_bd, hL_bd, hT_bd, hR_bd, hTot]

/-- Widman hole-filling Hölder exponent `α(lam, Lam) ∈ (0, 1/2]` for 2D divergence-form elliptic
equations `div(diag(1, a) ∇w) = 0`. -/
def widmanExp (lam Lam : ℝ) : ℝ :=
  let K_c : ℝ := (80 * max 1 Lam / min 1 lam) * 6400
  let θ : ℝ := K_c / (1 + K_c)
  Real.log (θ⁻¹) / (2 * Real.log 2)

/-- Widman hole-filling Hölder prefactor `C(lam, Lam) ≥ 0`. -/
def widmanConst (lam Lam : ℝ) : ℝ :=
  let α : ℝ := widmanExp lam Lam
  let q_r : ℝ := (2 : ℝ) ^ (-α)
  ((6 * (2 : ℝ) ^ α) / (1 - q_r)) * Real.sqrt (8 * (2 : ℝ) ^ (2 * α))

/-- **Continuum 2D Widman Hole-Filling Hölder Regularity**: for any `C¹` solution of the homogeneous
equation `div(diag(1, a) ∇w) = 0` on `Ω` with `0 < lam ≤ a ≤ Lam`, uniform Dirichlet energy bound
`∫_{ball p R_pad} |∇w|² ≤ E_tot` for `p ∈ U` (`closedBall p R_pad ⊆ Ω`), `w` satisfies a uniform
scale-invariant local `C^{0, α}` estimate on `U` with exponent `α = widmanExp lam Lam ∈ (0, 1/2]`
and constant `widmanConst lam Lam * √E_tot * R_pad^(-α)`. -/
theorem continuum_widman_holder {Ω U : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {lam Lam R_pad E_tot : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hRpad : 0 < R_pad) (hE : 0 ≤ E_tot)
    (hPadSub : ∀ p ∈ U, Metric.closedBall p R_pad ⊆ Ω)
    {a w : ℝ × ℝ → ℝ} (haCont : ContinuousOn a Ω) (haGe : ∀ p ∈ Ω, lam ≤ a p) (haLe : ∀ p ∈ Ω, a p ≤ Lam)
    (hwCD1 : ContDiffOn ℝ 1 w Ω)
    (hPDE : IsWeakDivEllipticRHS Ω a (fun _ => 0) (fun _ => 0) w
      (fun p => fderiv ℝ w p (1, 0)) (fun p => fderiv ℝ w p (0, 1)))
    (hEnergy : ∀ p ∈ U, (∫ q in Metric.ball p R_pad,
      ((fderiv ℝ w q (1, 0)) ^ 2 + (fderiv ℝ w q (0, 1)) ^ 2)) ≤ E_tot) :
    let α := widmanExp lam Lam
    let C := widmanConst lam Lam
    0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
    (∀ p ∈ U, ∀ q ∈ U, dist p q ≤ R_pad / 2 →
      |w p - w q| ≤ C * Real.sqrt E_tot * (dist p q / R_pad) ^ α) := by
  let K_c : ℝ := (80 * max 1 Lam / min 1 lam) * 6400
  let θ : ℝ := K_c / (1 + K_c)
  let α : ℝ := widmanExp lam Lam
  let β : ℝ := 2 * α
  let C : ℝ := widmanConst lam Lam
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMinLe1 : min 1 lam ≤ 1 := min_le_left 1 lam
  have hMaxGe1 : 1 ≤ max 1 Lam := le_max_left 1 Lam
  have hKcGe1 : 1 ≤ K_c := by
    dsimp only [K_c]
    have h1 : (80 : ℝ) ≤ 80 * max 1 Lam / min 1 lam := by
      rw [le_div_iff₀ hMinPos]; nlinarith only [hMaxGe1, hMinLe1]
    linarith only [h1]
  have hKcPos : 0 < K_c := zero_lt_one.trans_le hKcGe1
  have hθPos : 0 < θ := div_pos hKcPos (by linarith only [hKcPos])
  have hθLt1 : θ < 1 := (div_lt_one (by linarith only [hKcPos])).mpr (by linarith only [hKcPos])
  have hθGeHalf : 1 / 2 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ two_pos (by linarith only [hKcPos])]; linarith only [hKcGe1]
  have hθInvGt1 : 1 < θ⁻¹ := one_lt_inv_iff₀.mpr ⟨hθPos, hθLt1⟩
  have hθInvLe2 : θ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hθPos two_pos]; norm_num; exact hθGeHalf
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hαPos : 0 < α := div_pos (Real.log_pos hθInvGt1) (by positivity)
  have hαLeHalf : α ≤ 1 / 2 := by
    dsimp only [α, widmanExp]
    have hL : Real.log θ⁻¹ ≤ Real.log 2 := Real.log_le_log (inv_pos.mpr hθPos) hθInvLe2
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [hL]
  have hβPos : 0 < β := by dsimp only [β]; linarith only [hαPos]
  have hTwoPowβ : (2 : ℝ) ^ (-β) = θ := by
    rw [Real.rpow_def_of_pos two_pos]
    have hArg : Real.log 2 * -β = Real.log θ := by
      have hαEq : α = Real.log θ⁻¹ / (2 * Real.log 2) := rfl
      change Real.log 2 * -(2 * α) = Real.log θ
      rw [hαEq, Real.log_inv]
      field_simp [hLog2Pos.ne']
    rw [hArg, Real.exp_log hθPos]
  have hqrLt1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hαPos])
  have hCNN : 0 ≤ C := by
    dsimp only [C, widmanConst]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg two_pos.le _))
      (sub_pos.mpr hqrLt1).le) (Real.sqrt_nonneg _)
  let K : ℝ := 8 * (2 : ℝ) ^ β * R_pad ^ (-β) * E_tot
  have hKNN : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg two_pos.le _))
    (Real.rpow_nonneg hRpad.le _)) hE
  -- Per-point Campanato bound on `Metric.ball p r` for all `p ∈ U` and `0 < r ≤ R_pad`!
  have hCamp (p : ℝ × ℝ) (hp : p ∈ U) (r : ℝ) (hr : 0 < r) (hrLe : r ≤ R_pad) :
      (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2) ≤ K * r ^ (2 + β) := by
    let G (q : ℝ × ℝ) : ℝ := (fderiv ℝ w q (1, 0)) ^ 2 + (fderiv ℝ w q (0, 1)) ^ 2
    let E (s : ℝ) : ℝ := ∫ q in Metric.ball p s, G q
    have hGIntPad : IntegrableOn G (Metric.ball p R_pad) := by
      have hwtC : ContinuousOn (fun q => fderiv ℝ w q (1, 0)) (Metric.closedBall p R_pad) :=
        (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono (hPadSub p hp)).clm_apply continuousOn_const)
      have hwyC : ContinuousOn (fun q => fderiv ℝ w q (0, 1)) (Metric.closedBall p R_pad) :=
        (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono (hPadSub p hp)).clm_apply continuousOn_const)
      exact (((hwtC.pow 2).add (hwyC.pow 2)).integrableOn_compact (isCompact_closedBall p R_pad)).mono_set
        Metric.ball_subset_closedBall
    have hEMono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ R_pad) : E s₁ ≤ E s₂ :=
      setIntegral_mono_set (hGIntPad.mono_set (Metric.ball_subset_ball hs₂))
        (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
        (Eventually.of_forall fun _ h => Metric.ball_subset_ball hs h)
    -- Step 1: One-step hole filling `E(s) ≤ θ * E(2 * s)` for `0 < s` and `2 * s ≤ R_pad`!
    have hHole (s : ℝ) (hs : 0 < s) (h2s : 2 * s ≤ R_pad) : E s ≤ θ * E (2 * s) := by
      have hClos2 : Metric.closedBall p (2 * s) ⊆ Ω := (Metric.closedBall_subset_closedBall h2s).trans (hPadSub p hp)
      obtain ⟨c, hcPoin⟩ := sqAnnulus_poincare_2d hΩ hs hClos2 hwCD1
      have hCacc := continuum_caccioppoli_ball hΩ hs (by linarith only [hs] : s < 2 * s) hlam hLam hClos2
        haCont continuousOn_const continuousOn_const haGe haLe hwCD1
        (fun _ _ => rfl) (fun _ _ => rfl) hPDE c
      have hF0 : (∫ q in Metric.ball p (2 * s), ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) = 0 := by simp
      rw [hF0, mul_zero, add_zero, show 2 * s - s = s by ring] at hCacc
      have hSplit : E (2 * s) = E s + ∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q := by
        dsimp only [E]
        have hDisj : Disjoint (Metric.ball p s) (Metric.ball p (2 * s) \ Metric.ball p s) := disjoint_sdiff_self_right
        have hU1 := setIntegral_union hDisj
          (measurableSet_ball.diff measurableSet_ball)
          (hGIntPad.mono_set (Metric.ball_subset_ball (by linarith only [hs, h2s])))
          (hGIntPad.mono_set (diff_subset.trans (Metric.ball_subset_ball h2s)))
        rw [Set.union_diff_cancel (Metric.ball_subset_ball (by linarith only [hs]))] at hU1
        exact hU1
      have hAnn : E s ≤ K_c * (E (2 * s) - E s) := by
        have h1 : E s ≤ (80 * max 1 Lam / min 1 lam) / s ^ 2 *
            (6400 * s ^ 2 * ∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q) :=
          hCacc.trans (mul_le_mul_of_nonneg_left hcPoin (by positivity))
        have hSimp : (80 * max 1 Lam / min 1 lam) / s ^ 2 *
            (6400 * s ^ 2 * ∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q) =
            K_c * (E (2 * s) - E s) := by
          dsimp only [K_c]
          rw [show (∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q) = E (2 * s) - E s by linarith only [hSplit]]
          field_simp [hs.ne']
        linarith only [h1, hSimp]
      have hComb : (1 + K_c) * E s ≤ K_c * E (2 * s) := by linarith only [hAnn]
      rw [show θ * E (2 * s) = (K_c * E (2 * s)) / (1 + K_c) by dsimp only [θ]; ring]
      exact (le_div_iff₀ (by linarith only [hKcPos])).mpr (by linarith only [hComb])
    -- Step 2: Dyadic induction `E(R_pad / 2^k) ≤ θ^k * E(R_pad)`!
    have hDyadic (k : ℕ) : E (R_pad / (2 : ℝ) ^ k) ≤ θ ^ k * E R_pad := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hPowPos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        have hStep := hHole (R_pad / (2 : ℝ) ^ (k + 1)) (div_pos hRpad hPowPos) (by
          rw [pow_succ, show 2 * (R_pad / ((2 : ℝ) ^ k * 2)) = R_pad / (2 : ℝ) ^ k by field_simp]
          exact div_le_self hRpad.le (one_le_pow₀ one_le_two))
        rw [pow_succ, show 2 * (R_pad / ((2 : ℝ) ^ k * 2)) = R_pad / (2 : ℝ) ^ k by field_simp] at hStep
        calc E (R_pad / (2 : ℝ) ^ (k + 1))
            ≤ θ * E (R_pad / (2 : ℝ) ^ k) := hStep
          _ ≤ θ * (θ ^ k * E R_pad) := mul_le_mul_of_nonneg_left ih hθPos.le
          _ = θ ^ (k + 1) * E R_pad := by ring
    -- Step 3: Continuous decay `E(r) ≤ 2^β * (r / R_pad)^β * E_tot`!
    have hDecay : E r ≤ (2 : ℝ) ^ β * R_pad ^ (-β) * E_tot * r ^ β := by
      let x : ℝ := Real.log (R_pad / r) / Real.log 2
      have hRatioGe1 : 1 ≤ R_pad / r := (one_le_div hr).mpr hrLe
      have hxNN : 0 ≤ x := div_nonneg (Real.log_nonneg hRatioGe1) hLog2Pos.le
      let k : ℕ := Nat.floor x
      have hkLe : (k : ℝ) ≤ x := Nat.floor_le hxNN
      have hxLt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2kLe : (2 : ℝ) ^ k ≤ R_pad / r := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
        have h1 : Real.log 2 * (k : ℝ) ≤ Real.log (R_pad / r) := by
          have := (le_div_iff₀ hLog2Pos).mp hkLe; linarith only [this]
        exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos hRpad hr))
      have h2k1Gt : R_pad / r < (2 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
        have h1 : Real.log (R_pad / r) < Real.log 2 * ((k + 1 : ℕ) : ℝ) := by
          have := (div_lt_iff₀ hLog2Pos).mp hxLt; push_cast; linarith only [this]
        exact (Real.exp_log (div_pos hRpad hr)).symm.trans_lt (Real.exp_lt_exp.mpr h1)
      have hrLeDyad : r ≤ R_pad / (2 : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
        have := (le_div_iff₀ hr).mp h2kLe; linarith only [this]
      have hDyadLeRpad : R_pad / (2 : ℝ) ^ k ≤ R_pad := div_le_self hRpad.le (one_le_pow₀ one_le_two)
      have hθkEq : θ ^ k = ((2 : ℝ) ^ k) ^ (-β) := by
        rw [← hTwoPowβ, ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) k, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hInv2kLe : ((2 : ℝ) ^ k)⁻¹ ≤ 2 * (r / R_pad) := by
        have h1 : R_pad / (2 : ℝ) ^ (k + 1) < r := (div_lt_iff₀ (by positivity)).mpr (by
          have := (div_lt_iff₀ hr).mp h2k1Gt; linarith only [this])
        rw [pow_succ] at h1
        have h2 : R_pad / (2 : ℝ) ^ k < 2 * r := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k * 2)).mp h1
          linarith only [this]
        have h3 : ((2 : ℝ) ^ k)⁻¹ < 2 * (r / R_pad) := by
          rw [inv_eq_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
          have h4 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp h2
          rw [show 2 * (r / R_pad) * (2 : ℝ) ^ k = (2 * r * (2 : ℝ) ^ k) / R_pad by ring, lt_div_iff₀ hRpad]
          linarith only [h4]
        exact h3.le
      have hθkLe : θ ^ k ≤ (2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β := by
        rw [hθkEq, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        have h1 : (((2 : ℝ) ^ k)⁻¹) ^ β ≤ (2 * (r / R_pad)) ^ β :=
          Real.rpow_le_rpow (by positivity) hInv2kLe hβPos.le
        have h2 : (2 * (r / R_pad)) ^ β = (2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β := by
          rw [Real.mul_rpow zero_le_two (div_nonneg hr.le hRpad.le), Real.div_rpow hr.le hRpad.le,
            div_eq_mul_inv, ← Real.rpow_neg hRpad.le]; ring
        exact h1.trans_eq h2
      have hEpadLe : E R_pad ≤ E_tot := hEnergy p hp
      have hEpadNN : 0 ≤ E R_pad := setIntegral_nonneg measurableSet_ball fun _ _ => by dsimp only [G]; positivity
      calc E r ≤ E (R_pad / (2 : ℝ) ^ k) := hEMono hrLeDyad hDyadLeRpad
        _ ≤ θ ^ k * E R_pad := hDyadic k
        _ ≤ ((2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β) * E_tot :=
            mul_le_mul hθkLe hEpadLe hEpadNN (by positivity)
        _ = (2 : ℝ) ^ β * R_pad ^ (-β) * E_tot * r ^ β := by ring
    -- Step 4: Apply `rect_poincare_2d` on `Metric.ball p r = Ioo (p.1 - r) (p.1 + r) ×ˢ Ioo (p.2 - r) (p.2 + r)`!
    have hBallEq : Metric.ball p r = Ioo (p.1 - r) (p.1 + r) ×ˢ Ioo (p.2 - r) (p.2 + r) := by
      ext q; simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, Set.mem_prod, Set.mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hClosEq : Icc (p.1 - r) (p.1 + r) ×ˢ Icc (p.2 - r) (p.2 + r) ⊆ Ω := fun q hq =>
      hPadSub p hp (Metric.closedBall_subset_closedBall hrLe (by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
        exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩))
    have hPoin := rect_poincare_2d hΩ (a₁ := p.1 - r) (a₂ := p.1 + r) (b₁ := p.2 - r) (b₂ := p.2 + r)
      (by linarith only [hr]) (by linarith only [hr]) hClosEq hwCD1
    dsimp only at hPoin
    rw [← hBallEq, volume_real_sqBall p hr, show (p.1 + r) - (p.1 - r) = 2 * r by ring,
      show (p.2 + r) - (p.2 - r) = 2 * r by ring, max_self] at hPoin
    have hAvgEq : (4 * r ^ 2)⁻¹ * (∫ q in Metric.ball p r, w q) = sqBallAvg w p r := rfl
    rw [hAvgEq] at hPoin
    have hPoin' : (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2) ≤ 8 * r ^ 2 * E r := by
      convert hPoin using 1; dsimp only [E, G]; ring
    have hPowSplit : r ^ (2 + β) = r ^ 2 * r ^ β := by
      rw [Real.rpow_add hr, Real.rpow_two]
    calc (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2)
        ≤ 8 * r ^ 2 * E r := hPoin'
      _ ≤ 8 * r ^ 2 * ((2 : ℝ) ^ β * R_pad ^ (-β) * E_tot * r ^ β) :=
          mul_le_mul_of_nonneg_left hDecay (by positivity)
      _ = K * (r ^ 2 * r ^ β) := by dsimp only [K]; ring
      _ = K * r ^ (2 + β) := by rw [← hPowSplit]
  -- Step 5: Apply `campanato_holder_embedding` and identify `w_rep = w` on `U` by continuity!
  have hwLp : ∀ p ∈ U, MemLp w 2 (volume.restrict (Metric.ball p R_pad)) := fun p hp => by
    have hCont := hwCD1.continuousOn.mono (hPadSub p hp)
    obtain ⟨M, hM⟩ := ((isCompact_closedBall p R_pad).image_of_continuousOn hCont.norm).bddAbove
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball p R_pad)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    refine MemLp.of_bound ((hCont.aestronglyMeasurable measurableSet_closedBall).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)) (max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
    exact (hM ⟨q, Metric.ball_subset_closedBall hq, rfl⟩).trans (le_max_left M 0)
  obtain ⟨w_rep, hRepCont, _, hRepHold, hRepAE⟩ :=
    campanato_holder_embedding hU hRpad hβPos hKNN hwLp hCamp
  have hUsubΩ : U ⊆ Ω := fun p hp => hPadSub p hp (Metric.mem_closedBall_self hRpad.le)
  have hRepEq : ∀ p ∈ U, w p = w_rep p := fun p hp => by
    by_contra hNe
    have hDiffPos : 0 < |w p - w_rep p| := abs_pos.mpr (sub_ne_zero.mpr hNe)
    have hDiffCont : ContinuousOn (fun q => w q - w_rep q) U := (hwCD1.continuousOn.mono hUsubΩ).sub hRepCont
    obtain ⟨δ₁, hδ₁Pos, hBallU⟩ := Metric.isOpen_iff.mp hU p hp
    obtain ⟨δ₂, hδ₂Pos, hClose⟩ := Metric.continuousWithinAt_iff.mp (hDiffCont p hp) (|w p - w_rep p| / 2) (half_pos hDiffPos)
    let δ : ℝ := min δ₁ δ₂
    have hδPos : 0 < δ := lt_min hδ₁Pos hδ₂Pos
    have hSubNull : Metric.ball p δ ⊆ {q | ¬w q = w_rep q} ∩ U := fun q hq => by
      have hqU : q ∈ U := hBallU (Metric.ball_subset_ball (min_le_left _ _) hq)
      have hqClose : |(w q - w_rep q) - (w p - w_rep p)| < |w p - w_rep p| / 2 := by
        simpa only [Real.dist_eq] using hClose hqU (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
      have hNeQ : w q ≠ w_rep q := by
        intro hEq; rw [hEq, sub_self, zero_sub, abs_neg] at hqClose; linarith only [hqClose, hDiffPos]
      exact ⟨hNeQ, hqU⟩
    have hZero : volume (Metric.ball p δ) = 0 := by
      have hAE : ∀ᵐ q ∂volume.restrict U, w q = w_rep q := hRepAE
      rw [ae_iff, Measure.restrict_apply' hU.measurableSet] at hAE
      exact measure_mono_null hSubNull hAE
    have hVolReal0 : volume.real (Metric.ball p δ) = 0 := by rw [Measure.real, hZero, ENNReal.toReal_zero]
    rw [volume_real_sqBall p hδPos] at hVolReal0
    linarith only [hVolReal0, show (0 : ℝ) < 4 * δ ^ 2 by positivity]
  refine ⟨hαPos, hαLeHalf, hCNN, fun p hp q hq hDist => ?_⟩
  rw [hRepEq p hp, hRepEq q hq]
  have h1 := hRepHold p hp q hq hDist
  have hβHalf : β / 2 = α := by dsimp only [β]; ring
  rw [hβHalf] at h1
  refine h1.trans_eq ?_
  have hSqrtK : Real.sqrt K = Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) * R_pad ^ (-α) * Real.sqrt E_tot := by
    have hEq1 : K = (8 * (2 : ℝ) ^ (2 * α)) * (R_pad ^ (-α)) ^ 2 * E_tot := by
      dsimp only [K, β]
      rw [← Real.rpow_natCast (R_pad ^ (-α)) 2, ← Real.rpow_mul hRpad.le]
      have hExp : -(2 * α) = -α * ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [hExp]
    rw [hEq1, Real.sqrt_mul (mul_nonneg (by positivity) (sq_nonneg _)),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hRpad.le _)]
  dsimp only [C, widmanConst]
  change ((6 * (2 : ℝ) ^ α) / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt K * dist p q ^ α =
    ((6 * (2 : ℝ) ^ α) / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) * Real.sqrt E_tot *
      (dist p q / R_pad) ^ α
  rw [hSqrtK, Real.div_rpow dist_nonneg hRpad.le, div_eq_mul_inv (dist p q ^ α), ← Real.rpow_neg hRpad.le]
  ring

/-- Upgrade a local `C^{0, α}` bound (for `dist p q ≤ δ`) + uniform `L^∞` bound `|f| ≤ M` to a
global `C^{0, α}` bound on `U`. -/
lemma holder_global_of_local_and_bound {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {δ α H M : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hH : 0 ≤ H) (_hM : 0 ≤ M)
    (hfBd : ∀ p ∈ U, |f p| ≤ M)
    (hfLoc : ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ δ → |f p - f q| ≤ H * dist p q ^ α) :
    ∀ p ∈ U, ∀ q ∈ U, |f p - f q| ≤ max H (2 * M / δ ^ α) * dist p q ^ α := by
  intro p hp q hq
  by_cases hD : dist p q ≤ δ
  · exact (hfLoc p hp q hq hD).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  · push_neg at hD
    have hPowPos : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
    have hPowLe : δ ^ α ≤ dist p q ^ α := Real.rpow_le_rpow hδ.le hD.le hα.le
    have hTri : |f p - f q| ≤ 2 * M := by linarith only [abs_sub (f p) (f q), hfBd p hp, hfBd q hq]
    have hEq : 2 * M = (2 * M / δ ^ α) * δ ^ α := (div_mul_cancel₀ (2 * M) hPowPos.ne').symm
    calc |f p - f q| ≤ (2 * M / δ ^ α) * δ ^ α := hEq ▸ hTri
      _ ≤ max H (2 * M / δ ^ α) * δ ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) hPowPos.le
      _ ≤ max H (2 * M / δ ^ α) * dist p q ^ α :=
          mul_le_mul_of_nonneg_left hPowLe (le_trans hH (le_max_left _ _))

/-! ### Part 3: Compactness for Equicontinuous Sequences and Difference-Quotient Schauder Upgrade (`C²`) -/

/-- Uniform Arzelà–Ascoli subsequence extraction on `Metric.ball p₀ r` for a uniformly bounded,
uniformly `C^{0, γ}` sequence of functions `u : ℕ → ℝ × ℝ → ℝ`. -/
lemma exists_subseq_unif_of_holder_ball {p₀ : ℝ × ℝ} {r γ C : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) (hC : 0 ≤ C)
    (u : ℕ → ℝ × ℝ → ℝ)
    (hBd : ∀ n, ∀ p ∈ Metric.ball p₀ r, |u n p| ≤ C)
    (hHold : ∀ n, ∀ p ∈ Metric.ball p₀ r, ∀ q ∈ Metric.ball p₀ r,
      |u n p - u n q| ≤ C * dist p q ^ γ) :
    ∃ (φ : ℕ → ℕ) (g : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      (∀ p ∈ Metric.ball p₀ r, |g p| ≤ C) ∧
      (∀ p ∈ Metric.ball p₀ r, ∀ q ∈ Metric.ball p₀ r, |g p - g q| ≤ C * dist p q ^ γ) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ Metric.ball p₀ r, |u (φ n) p - g p| ≤ ε) := by
  -- Enumerate dense rational points inside `Metric.ball p₀ r`:
  classical
  let S : Set (ℚ × ℚ) := {q | ((q.1 : ℝ), (q.2 : ℝ)) ∈ Metric.ball p₀ r}
  have hSNon : S.Nonempty := by
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show p₀.1 - r < p₀.1 + r by linarith only [hr])
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show p₀.2 - r < p₀.2 + r by linarith only [hr])
    refine ⟨(q₁, q₂), ?_⟩
    dsimp only [S]
    rw [Set.mem_setOf_eq, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith only [hq₁a], by linarith only [hq₁b]⟩, ⟨by linarith only [hq₂a], by linarith only [hq₂b]⟩⟩
  haveI : Nonempty S := hSNon.to_subtype
  obtain ⟨enumS, hEnumSurj⟩ := exists_surjective_nat S
  let q_seq : ℕ → ℝ × ℝ := fun k => (((enumS k).1.1 : ℝ), ((enumS k).1.2 : ℝ))
  have hqMem (k : ℕ) : q_seq k ∈ Metric.ball p₀ r := (enumS k).2
  have hqDense (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ r) {δ : ℝ} (hδ : 0 < δ) :
      ∃ k : ℕ, dist p (q_seq k) < δ := by
    obtain ⟨δ', hδ'Pos, hBallSub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
    let η : ℝ := min δ δ'
    have hηPos : 0 < η := lt_min hδ hδ'Pos
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show p.1 - η < p.1 + η by linarith only [hηPos])
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show p.2 - η < p.2 + η by linarith only [hηPos])
    have hDist : dist ((q₁ : ℝ), (q₂ : ℝ)) p < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
      exact ⟨⟨by linarith only [hq₁a], by linarith only [hq₁b]⟩, ⟨by linarith only [hq₂a], by linarith only [hq₂b]⟩⟩
    have hInS : (q₁, q₂) ∈ S := hBallSub (Metric.mem_ball.mpr (lt_of_lt_of_le hDist (min_le_right _ _)))
    obtain ⟨k, hk⟩ := hEnumSurj ⟨(q₁, q₂), hInS⟩
    refine ⟨k, ?_⟩
    have hqEq : q_seq k = ((q₁ : ℝ), (q₂ : ℝ)) := by dsimp only [q_seq]; rw [hk]
    rw [hqEq, dist_comm]; exact lt_of_lt_of_le hDist (min_le_left _ _)
  -- Cantor diagonal subsequence converging at every `q_seq k`:
  have hStep (f : ℕ → ℕ) (k : ℕ) :
      ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ L ∈ Icc (-C) C, Tendsto (fun n => u (f (g n)) (q_seq k)) atTop (𝓝 L) := by
    have hIn : ∀ n, u (f n) (q_seq k) ∈ Icc (-C) C := fun n => abs_le.mp (hBd (f n) (q_seq k) (hqMem k))
    obtain ⟨L, hL, g, hgMono, hgTend⟩ := isCompact_Icc.tendsto_subseq hIn
    exact ⟨g, hgMono, L, hL, hgTend⟩
  let nextSub (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := Classical.choose (hStep f k)
  have hNextSpec (f : ℕ → ℕ) (k : ℕ) :
      StrictMono (nextSub f k) ∧
      ∃ L ∈ Icc (-C) C, Tendsto (fun n => u (f (nextSub f k n)) (q_seq k)) atTop (𝓝 L) :=
    Classical.choose_spec (hStep f k)
  let σ : ℕ → ℕ → ℕ := Nat.rec id (fun k f => f ∘ nextSub f k)
  have hσMono (k : ℕ) : StrictMono (σ k) := by
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hNextSpec (σ k) k).1
  have hσFactor (k m : ℕ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ σ (k + m) = σ k ∘ ψ := by
    induction m with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      obtain ⟨ψ, hψMono, hψEq⟩ := ih
      refine ⟨ψ ∘ nextSub (σ (k + m)) (k + m), hψMono.comp (hNextSpec _ _).1, ?_⟩
      change σ (k + m) ∘ nextSub (σ (k + m)) (k + m) = σ k ∘ (ψ ∘ nextSub (σ (k + m)) (k + m))
      rw [hψEq]; rfl
  let φ : ℕ → ℕ := fun n => σ n n
  have hφMono : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    change σ n n < σ n (nextSub (σ n) n (n + 1))
    exact hσMono n (lt_of_lt_of_le (Nat.lt_succ_self n) ((hNextSpec (σ n) n).1.id_le (n + 1)))
  have hConvQ (k : ℕ) : ∃ L : ℝ, Tendsto (fun n => u (φ n) (q_seq k)) atTop (𝓝 L) := by
    obtain ⟨L, _, hL⟩ := (hNextSpec (σ k) k).2
    refine ⟨L, ?_⟩
    -- For `n ≥ k + 1`, `φ n = σ (k + 1) (idx n)` with `idx n ≥ n`!
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hL ε hε
    refine ⟨max N (k + 1), fun n hn => ?_⟩
    have hnGeK1 : k + 1 ≤ n := le_of_max_le_right hn
    have hnGeN : N ≤ n := le_of_max_le_left hn
    obtain ⟨ψ, hψMono, hψEq⟩ := hσFactor (k + 1) (n - (k + 1))
    have hEqIdx : φ n = σ (k + 1) (ψ n) := by
      dsimp only [φ]
      have hAdd : k + 1 + (n - (k + 1)) = n := Nat.add_sub_of_le hnGeK1
      rw [← hAdd, hψEq, hAdd]; rfl
    rw [hEqIdx]
    exact hN (ψ n) (hnGeN.trans (hψMono.id_le n))
  -- Uniform Cauchy on `Metric.ball p₀ r` via finite ε-net in `q_seq`:
  have hUnifCauchy (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ Metric.ball p₀ r, |u (φ m) p - u (φ n) p| ≤ ε := by
    let δ : ℝ := min (r / 2) ((ε / (5 * (C + 1))) ^ (1 / γ))
    have hδPos : 0 < δ := lt_min (half_pos hr) (Real.rpow_pos_of_pos (div_pos hε (by linarith only [hC])) _)
    have hCδ : C * δ ^ γ ≤ ε / 4 := by
      have h1 : δ ≤ (ε / (5 * (C + 1))) ^ (1 / γ) := min_le_right _ _
      have h2 : δ ^ γ ≤ ε / (5 * (C + 1)) := by
        calc δ ^ γ ≤ ((ε / (5 * (C + 1))) ^ (1 / γ)) ^ γ := Real.rpow_le_rpow hδPos.le h1 hγ.le
          _ = ε / (5 * (C + 1)) := by
              rw [← Real.rpow_mul (div_pos hε (by linarith only [hC])).le, one_div_mul_cancel hγ.ne', Real.rpow_one]
      have h3 : C * (ε / (5 * (C + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [hC]) (by norm_num : (0 : ℝ) < 4)]
        nlinarith only [hε, hC]
      exact (mul_le_mul_of_nonneg_left h2 hC).trans h3
    -- Finite cover of `Metric.closedBall p₀ r` by `δ/2`-balls:
    obtain ⟨T, hTCover⟩ := (isCompact_closedBall p₀ r).elim_finite_subcover
      (fun x : ℝ × ℝ => Metric.ball x (δ / 2)) (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδPos)⟩)
    -- For each `x ∈ T` whose `δ/2`-ball intersects `Metric.ball p₀ r`, pick a rational `q_seq k` in `ball p₀ r` within `δ/2` of it!
    have hPick (x : ℝ × ℝ) : ∃ k : ℕ, (∃ y ∈ Metric.ball p₀ r, dist y x < δ / 2) → dist x (q_seq k) < δ := by
      by_cases hEx : ∃ y ∈ Metric.ball p₀ r, dist y x < δ / 2
      · obtain ⟨y, hyBall, hyx⟩ := hEx
        obtain ⟨k, hk⟩ := hqDense y hyBall (half_pos hδPos)
        refine ⟨k, fun _ => ?_⟩
        calc dist x (q_seq k) ≤ dist x y + dist y (q_seq k) := dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add (by rw [dist_comm]; exact hyx) hk
          _ = δ := add_halves δ
      · exact ⟨0, fun h => absurd h hEx⟩
    let kOf (x : ℝ × ℝ) : ℕ := Classical.choose (hPick x)
    have hkOfSpec (x : ℝ × ℝ) (h : ∃ y ∈ Metric.ball p₀ r, dist y x < δ / 2) : dist x (q_seq (kOf x)) < δ :=
      Classical.choose_spec (hPick x) h
    -- Wait: we need `dist p (q_seq (kOf x))` — let's use `δ / 3` instead of `δ / 2` so `dist p (q_seq k) < δ`!
    -- Even better: pick `q_seq k` directly within `δ / 2` of `y`? No, `dist p x < δ/2` and `dist x (q_seq k) < δ` gives `3δ/2`,
    -- so simply pick `y ∈ ball p₀ r` with `dist y x < δ/2` and `dist p y < δ`, no wait:
    -- `dist p x < δ/3`, `dist y x < δ/3`, `dist y (q_seq k) < δ/3` ⇒ `dist p (q_seq k) < δ`!
    obtain ⟨T₃, hT₃Cover⟩ := (isCompact_closedBall p₀ r).elim_finite_subcover
      (fun x : ℝ × ℝ => Metric.ball x (δ / 3)) (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
    have hPick₃ (x : ℝ × ℝ) : ∃ k : ℕ, (∃ y ∈ Metric.ball p₀ r, dist y x < δ / 3) → dist x (q_seq k) < 2 * δ / 3 := by
      by_cases hEx : ∃ y ∈ Metric.ball p₀ r, dist y x < δ / 3
      · obtain ⟨y, hyBall, hyx⟩ := hEx
        obtain ⟨k, hk⟩ := hqDense y hyBall (by positivity : 0 < δ / 3)
        refine ⟨k, fun _ => ?_⟩
        calc dist x (q_seq k) ≤ dist x y + dist y (q_seq k) := dist_triangle _ _ _
          _ < δ / 3 + δ / 3 := add_lt_add (by rw [dist_comm]; exact hyx) hk
          _ = 2 * δ / 3 := by ring
      · exact ⟨0, fun h => absurd h hEx⟩
    let k₃ (x : ℝ × ℝ) : ℕ := Classical.choose (hPick₃ x)
    have hk₃Spec (x : ℝ × ℝ) (h : ∃ y ∈ Metric.ball p₀ r, dist y x < δ / 3) : dist x (q_seq (k₃ x)) < 2 * δ / 3 :=
      Classical.choose_spec (hPick₃ x) h
    -- Uniform Cauchy index `N` over the finite set `T₃.image k₃`:
    have hCauchyK (k : ℕ) : ∃ N_k : ℕ, ∀ m ≥ N_k, ∀ n ≥ N_k, |u (φ m) (q_seq k) - u (φ n) (q_seq k)| ≤ ε / 2 := by
      obtain ⟨L, hL⟩ := hConvQ k
      rw [Metric.tendsto_atTop] at hL
      obtain ⟨N_k, hNk⟩ := hL (ε / 4) (by positivity)
      refine ⟨N_k, fun m hm n hn => ?_⟩
      have h1 := hNk m hm; have h2 := hNk n hn
      rw [Real.dist_eq] at h1 h2
      have hTri : |u (φ m) (q_seq k) - u (φ n) (q_seq k)| ≤
          |u (φ m) (q_seq k) - L| + |u (φ n) (q_seq k) - L| := by
        calc |u (φ m) (q_seq k) - u (φ n) (q_seq k)|
            = |(u (φ m) (q_seq k) - L) + (L - u (φ n) (q_seq k))| := by ring_nf
          _ ≤ |u (φ m) (q_seq k) - L| + |L - u (φ n) (q_seq k)| := abs_add_le _ _
          _ = |u (φ m) (q_seq k) - L| + |u (φ n) (q_seq k) - L| := by rw [abs_sub_comm L]
      linarith only [hTri, h1, h2]
    let Nof (k : ℕ) : ℕ := Classical.choose (hCauchyK k)
    have hNofSpec (k : ℕ) : ∀ m ≥ Nof k, ∀ n ≥ Nof k, |u (φ m) (q_seq k) - u (φ n) (q_seq k)| ≤ ε / 2 :=
      Classical.choose_spec (hCauchyK k)
    let N : ℕ := (T₃.image k₃).sup Nof
    refine ⟨N, fun m hm n hn p hp => ?_⟩
    have hpMem := hT₃Cover (Metric.ball_subset_closedBall hp)
    simp only [Set.mem_iUnion, exists_prop] at hpMem
    obtain ⟨x, hxT₃, hpx⟩ := hpMem
    rw [Metric.mem_ball] at hpx
    have hDistPK : dist p (q_seq (k₃ x)) < δ := by
      have hxK := hk₃Spec x ⟨p, hp, hpx⟩
      calc dist p (q_seq (k₃ x)) ≤ dist p x + dist x (q_seq (k₃ x)) := dist_triangle _ _ _
        _ < δ / 3 + 2 * δ / 3 := add_lt_add hpx hxK
        _ = δ := by ring
    have hPow : dist p (q_seq (k₃ x)) ^ γ ≤ δ ^ γ := Real.rpow_le_rpow dist_nonneg hDistPK.le hγ.le
    have hM1 : |u (φ m) p - u (φ m) (q_seq (k₃ x))| ≤ ε / 4 :=
      (hHold (φ m) p hp (q_seq (k₃ x)) (hqMem _)).trans ((mul_le_mul_of_nonneg_left hPow hC).trans hCδ)
    have hM2 : |u (φ n) (q_seq (k₃ x)) - u (φ n) p| ≤ ε / 4 := by
      rw [abs_sub_comm]
      exact (hHold (φ n) p hp (q_seq (k₃ x)) (hqMem _)).trans ((mul_le_mul_of_nonneg_left hPow hC).trans hCδ)
    have hMid : |u (φ m) (q_seq (k₃ x)) - u (φ n) (q_seq (k₃ x))| ≤ ε / 2 :=
      hNofSpec (k₃ x) m (le_trans (Finset.le_sup (f := Nof) (Finset.mem_image_of_mem k₃ hxT₃)) hm)
        n (le_trans (Finset.le_sup (f := Nof) (Finset.mem_image_of_mem k₃ hxT₃)) hn)
    have hTri : |u (φ m) p - u (φ n) p| ≤
        |u (φ m) p - u (φ m) (q_seq (k₃ x))| + |u (φ m) (q_seq (k₃ x)) - u (φ n) (q_seq (k₃ x))| +
        |u (φ n) (q_seq (k₃ x)) - u (φ n) p| := by
      have h1 := abs_add_le (u (φ m) p - u (φ m) (q_seq (k₃ x)))
        ((u (φ m) (q_seq (k₃ x)) - u (φ n) (q_seq (k₃ x))) + (u (φ n) (q_seq (k₃ x)) - u (φ n) p))
      have h2 := abs_add_le (u (φ m) (q_seq (k₃ x)) - u (φ n) (q_seq (k₃ x))) (u (φ n) (q_seq (k₃ x)) - u (φ n) p)
      have hEq : u (φ m) p - u (φ n) p = (u (φ m) p - u (φ m) (q_seq (k₃ x))) +
          ((u (φ m) (q_seq (k₃ x)) - u (φ n) (q_seq (k₃ x))) + (u (φ n) (q_seq (k₃ x)) - u (φ n) p)) := by ring
      rw [hEq]; linarith only [h1, h2]
    linarith only [hTri, hM1, hMid, hM2]
  -- Pointwise convergence for every `p ∈ Metric.ball p₀ r`:
  have hConvPt (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ r) :
      ∃ L : ℝ, Tendsto (fun n => u (φ n) p) atTop (𝓝 L) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hUnifCauchy (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact (hN m hm n hn p hp).trans_lt (half_lt_self hε)⟩
  let g (p : ℝ × ℝ) : ℝ := if hp : p ∈ Metric.ball p₀ r then Classical.choose (hConvPt p hp) else 0
  have hgTend (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ r) : Tendsto (fun n => u (φ n) p) atTop (𝓝 (g p)) := by
    dsimp only [g]; rw [dif_pos hp]; exact Classical.choose_spec (hConvPt p hp)
  refine ⟨φ, g, hφMono, ?_, ?_, ?_⟩
  · intro p hp
    exact le_of_tendsto (hgTend p hp).abs (Eventually.of_forall fun n => hBd (φ n) p hp)
  · intro p hp q hq
    exact le_of_tendsto ((hgTend p hp).sub (hgTend q hq)).abs (Eventually.of_forall fun n => hHold (φ n) p hp q hq)
  · intro ε hε
    obtain ⟨N, hN⟩ := hUnifCauchy ε hε
    refine ⟨N, fun n hn p hp => ?_⟩
    exact le_of_tendsto (tendsto_const_nhds.sub (hgTend p hp)).abs
      (eventually_atTop.mpr ⟨N, fun m hm => hN n hn m hm p hp⟩)

private lemma diffQuotient_shiftTest {Ω Ω₀ : Set (ℝ × ℝ)} {e : ℝ × ℝ} {h : ℝ}
    (hShiftSub : ∀ p ∈ Ω₀, p + h • e ∈ Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω₀) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => ψ (q - h • e)) ∧
    HasCompactSupport (fun q => ψ (q - h • e)) ∧
    tsupport (fun q => ψ (q - h • e)) ⊆ Ω ∧
    (∀ q, fderiv ℝ (fun x => ψ (x - h • e)) q = fderiv ℝ ψ (q - h • e)) := by
  have hCD : ContDiff ℝ (⊤ : ℕ∞) (fun q => ψ (q - h • e)) := hψ.comp (contDiff_id.sub contDiff_const)
  have hSuppEq : tsupport (fun q => ψ (q - h • e)) ⊆ (fun p => p + h • e) '' tsupport ψ := by
    refine closure_minimal (fun q hq => ?_) ((hComp.isCompact.image (continuous_id.add continuous_const)).isClosed)
    exact ⟨q - h • e, subset_tsupport ψ hq, sub_add_cancel q (h • e)⟩
  have hCompS : HasCompactSupport (fun q => ψ (q - h • e)) :=
    (hComp.isCompact.image (continuous_id.add continuous_const)).of_isClosed_subset (isClosed_tsupport _) hSuppEq
  have hSubΩ : tsupport (fun q => ψ (q - h • e)) ⊆ Ω :=
    hSuppEq.trans fun q ⟨p, hp, hEq⟩ => hEq ▸ hShiftSub p (hSub hp)
  have hFD (q : ℝ × ℝ) : fderiv ℝ (fun x => ψ (x - h • e)) q = fderiv ℝ ψ (q - h • e) := by
    have h1 := (hψ.differentiable (by simp) (q - h • e)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => x - h • e) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
      (hasFDerivAt_id q).sub_const (h • e)
    simpa [Function.comp_def] using! (h1.comp q h2).fderiv
  exact ⟨hCD, hCompS, hSubΩ, hFD⟩

private lemma diffQuotient_intOfCompCont {Ω₀ : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω₀)
    {ψ : ℝ × ℝ → ℝ} (hψC : Continuous ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω₀) :
    Integrable (fun p : ℝ × ℝ => g p * ψ p) volume := by
  have hOn : IntegrableOn (fun p => g p * ψ p) (tsupport ψ) :=
    ((hg.mono hSub).mul hψC.continuousOn).integrableOn_compact hComp.isCompact
  refine ((integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport ψ
  · rw [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]

private lemma diffQuotient_weak_dir {Ω Ω₀ : Set (ℝ × ℝ)} {w w_d : ℝ × ℝ → ℝ} {e v : ℝ × ℝ} {h : ℝ}
    (hΩ₀Sub : Ω₀ ⊆ Ω) (hShiftSub : ∀ p ∈ Ω₀, p + h • e ∈ Ω)
    (hwCont : ContinuousOn w Ω) (hwdCont : ContinuousOn w_d Ω)
    (hWeak : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, w_d p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p v))
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω₀) :
    (∫ p : ℝ × ℝ, ((w_d (p + h • e) - w_d p) / h) * ψ p) =
      -(∫ p : ℝ × ℝ, ((w (p + h • e) - w p) / h) * fderiv ℝ ψ p v) := by
  obtain ⟨hψs, hComps, hSubs, hFDs⟩ := diffQuotient_shiftTest hShiftSub hψ hComp hSub
  have h1 := hWeak (fun q => ψ (q - h • e)) hψs hComps hSubs
  have h2 := hWeak ψ hψ hComp (hSub.trans hΩ₀Sub)
  have hS1 : (∫ q : ℝ × ℝ, w_d q * ψ (q - h • e)) = ∫ p : ℝ × ℝ, w_d (p + h • e) * ψ p := by
    rw [← MeasureTheory.integral_add_right_eq_self (fun q : ℝ × ℝ => w_d q * ψ (q - h • e)) (h • e)]
    simp only [add_sub_cancel_right]
  have hS2 : (∫ q : ℝ × ℝ, w q * fderiv ℝ (fun x => ψ (x - h • e)) q v) =
      ∫ p : ℝ × ℝ, w (p + h • e) * fderiv ℝ ψ p v := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun q : ℝ × ℝ => w q * fderiv ℝ (fun x => ψ (x - h • e)) q v) (h • e)]
    simp only [hFDs, add_sub_cancel_right]
  rw [hS1, hS2] at h1
  have hShiftCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) : ContinuousOn (fun p => g (p + h • e)) Ω₀ :=
    hg.comp (continuousOn_id.add continuousOn_const) hShiftSub
  have hI1 := diffQuotient_intOfCompCont (hShiftCont hwdCont) hψ.continuous hComp hSub
  have hI2 := diffQuotient_intOfCompCont (hwdCont.mono hΩ₀Sub) hψ.continuous hComp hSub
  have hψvC : Continuous (fun p => fderiv ℝ ψ p v) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψvComp : HasCompactSupport (fun p => fderiv ℝ ψ p v) :=
    (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero
  have hψvSub : tsupport (fun p => fderiv ℝ ψ p v) ⊆ Ω₀ := (tsupport_fderiv_apply_subset v).trans hSub
  have hJ1 := diffQuotient_intOfCompCont (hShiftCont hwCont) hψvC hψvComp hψvSub
  have hJ2 := diffQuotient_intOfCompCont (hwCont.mono hΩ₀Sub) hψvC hψvComp hψvSub
  have hL : (∫ p : ℝ × ℝ, ((w_d (p + h • e) - w_d p) / h) * ψ p) =
      h⁻¹ * ((∫ p, w_d (p + h • e) * ψ p) - ∫ p, w_d p * ψ p) := by
    rw [← integral_sub hI1 hI2, ← integral_const_mul]
    exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
  have hR : (∫ p : ℝ × ℝ, ((w (p + h • e) - w p) / h) * fderiv ℝ ψ p v) =
      h⁻¹ * ((∫ p, w (p + h • e) * fderiv ℝ ψ p v) - ∫ p, w p * fderiv ℝ ψ p v) := by
    rw [← integral_sub hJ1 hJ2, ← integral_const_mul]
    exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
  rw [hL, hR, h1, h2]; ring

set_option maxHeartbeats 800000 in
private lemma diffQuotient_weak_pde {Ω Ω₀ : Set (ℝ × ℝ)}
    {a f₁ f₂ w w_t w_y : ℝ × ℝ → ℝ} {e : ℝ × ℝ} {h : ℝ}
    (hΩ₀Sub : Ω₀ ⊆ Ω) (hShiftSub : ∀ p ∈ Ω₀, p + h • e ∈ Ω)
    (haCont : ContinuousOn a Ω) (hf₁Cont : ContinuousOn f₁ Ω) (hf₂Cont : ContinuousOn f₂ Ω)
    (hwtCont : ContinuousOn w_t Ω) (hwyCont : ContinuousOn w_y Ω)
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w w_t w_y)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω₀) :
    (∫ p : ℝ × ℝ, (((w_t (p + h • e) - w_t p) / h) * fderiv ℝ ψ p (1, 0) +
      a p * ((w_y (p + h • e) - w_y p) / h) * fderiv ℝ ψ p (0, 1))) =
    (∫ p : ℝ × ℝ, (((f₁ (p + h • e) - f₁ p) / h) * fderiv ℝ ψ p (1, 0) +
      ((f₂ (p + h • e) - f₂ p) / h - ((a (p + h • e) - a p) / h) * w_y (p + h • e)) * fderiv ℝ ψ p (0, 1))) := by
  obtain ⟨hψs, hComps, hSubs, hFDs⟩ := diffQuotient_shiftTest hShiftSub hψ hComp hSub
  have h1 := hPDE.weak_pde (fun q => ψ (q - h • e)) hψs hComps hSubs
  have h2 := hPDE.weak_pde ψ hψ hComp (hSub.trans hΩ₀Sub)
  have hSL : (∫ q : ℝ × ℝ, (w_t q * fderiv ℝ (fun x => ψ (x - h • e)) q (1, 0) +
        a q * w_y q * fderiv ℝ (fun x => ψ (x - h • e)) q (0, 1))) =
      ∫ p : ℝ × ℝ, (w_t (p + h • e) * fderiv ℝ ψ p (1, 0) +
        a (p + h • e) * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun q : ℝ × ℝ => w_t q * fderiv ℝ (fun x => ψ (x - h • e)) q (1, 0) +
        a q * w_y q * fderiv ℝ (fun x => ψ (x - h • e)) q (0, 1)) (h • e)]
    simp only [hFDs, add_sub_cancel_right]
  have hSR : (∫ q : ℝ × ℝ, (f₁ q * fderiv ℝ (fun x => ψ (x - h • e)) q (1, 0) +
        f₂ q * fderiv ℝ (fun x => ψ (x - h • e)) q (0, 1))) =
      ∫ p : ℝ × ℝ, (f₁ (p + h • e) * fderiv ℝ ψ p (1, 0) + f₂ (p + h • e) * fderiv ℝ ψ p (0, 1)) := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun q : ℝ × ℝ => f₁ q * fderiv ℝ (fun x => ψ (x - h • e)) q (1, 0) +
        f₂ q * fderiv ℝ (fun x => ψ (x - h • e)) q (0, 1)) (h • e)]
    simp only [hFDs, add_sub_cancel_right]
  rw [hSL, hSR] at h1
  have hShiftCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) : ContinuousOn (fun p => g (p + h • e)) Ω₀ :=
    hg.comp (continuousOn_id.add continuousOn_const) hShiftSub
  have hDQCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) : ContinuousOn (fun p => (g (p + h • e) - g p) / h) Ω₀ :=
    ((hShiftCont hg).sub (hg.mono hΩ₀Sub)).div_const h
  have hψtC : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψyC : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψtComp : HasCompactSupport (fun p => fderiv ℝ ψ p (1, 0)) :=
    (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (1, 0)).map_zero
  have hψyComp : HasCompactSupport (fun p => fderiv ℝ ψ p (0, 1)) :=
    (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (0, 1)).map_zero
  have hψtSub : tsupport (fun p => fderiv ℝ ψ p (1, 0)) ⊆ Ω₀ := (tsupport_fderiv_apply_subset (1, 0)).trans hSub
  have hψySub : tsupport (fun p => fderiv ℝ ψ p (0, 1)) ⊆ Ω₀ := (tsupport_fderiv_apply_subset (0, 1)).trans hSub
  -- Split `h1`, `h2`, and both sides of the goal into single-term integrals!
  have iWtS := diffQuotient_intOfCompCont (hShiftCont hwtCont) hψtC hψtComp hψtSub
  have iWt0 := diffQuotient_intOfCompCont (hwtCont.mono hΩ₀Sub) hψtC hψtComp hψtSub
  have iAWyS : Integrable (fun p => a (p + h • e) * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) volume :=
    diffQuotient_intOfCompCont ((hShiftCont haCont).mul (hShiftCont hwyCont)) hψyC hψyComp hψySub
  have iAWy0 : Integrable (fun p => a p * w_y p * fderiv ℝ ψ p (0, 1)) volume :=
    diffQuotient_intOfCompCont ((haCont.mono hΩ₀Sub).mul (hwyCont.mono hΩ₀Sub)) hψyC hψyComp hψySub
  have iF1S := diffQuotient_intOfCompCont (hShiftCont hf₁Cont) hψtC hψtComp hψtSub
  have iF10 := diffQuotient_intOfCompCont (hf₁Cont.mono hΩ₀Sub) hψtC hψtComp hψtSub
  have iF2S := diffQuotient_intOfCompCont (hShiftCont hf₂Cont) hψyC hψyComp hψySub
  have iF20 := diffQuotient_intOfCompCont (hf₂Cont.mono hΩ₀Sub) hψyC hψyComp hψySub
  have iA0WyS : Integrable (fun p => a p * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) volume :=
    diffQuotient_intOfCompCont ((haCont.mono hΩ₀Sub).mul (hShiftCont hwyCont)) hψyC hψyComp hψySub
  have iDWt := diffQuotient_intOfCompCont (hDQCont hwtCont) hψtC hψtComp hψtSub
  have iADWy : Integrable (fun p => a p * ((w_y (p + h • e) - w_y p) / h) * fderiv ℝ ψ p (0, 1)) volume :=
    diffQuotient_intOfCompCont ((haCont.mono hΩ₀Sub).mul (hDQCont hwyCont)) hψyC hψyComp hψySub
  have iDF1 := diffQuotient_intOfCompCont (hDQCont hf₁Cont) hψtC hψtComp hψtSub
  have iDF2 := diffQuotient_intOfCompCont (hDQCont hf₂Cont) hψyC hψyComp hψySub
  have iDAWy : Integrable (fun p => ((a (p + h • e) - a p) / h) * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) volume :=
    diffQuotient_intOfCompCont ((hDQCont haCont).mul (hShiftCont hwyCont)) hψyC hψyComp hψySub
  have iDF2Sub : Integrable (fun p => ((f₂ (p + h • e) - f₂ p) / h -
      ((a (p + h • e) - a p) / h) * w_y (p + h • e)) * fderiv ℝ ψ p (0, 1)) volume :=
    diffQuotient_intOfCompCont ((hDQCont hf₂Cont).sub ((hDQCont haCont).mul (hShiftCont hwyCont))) hψyC hψyComp hψySub
  rw [integral_add iWtS iAWyS, integral_add iF1S iF2S] at h1
  rw [integral_add iWt0 iAWy0, integral_add iF10 iF20] at h2
  rw [integral_add iDWt iADWy, integral_add iDF1 iDF2Sub]
  have hT_wt : (∫ p, ((w_t (p + h • e) - w_t p) / h) * fderiv ℝ ψ p (1, 0)) =
      h⁻¹ * ((∫ p, w_t (p + h • e) * fderiv ℝ ψ p (1, 0)) - ∫ p, w_t p * fderiv ℝ ψ p (1, 0)) := by
    rw [← integral_sub iWtS iWt0, ← integral_const_mul]
    exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
  have hT_f1 : (∫ p, ((f₁ (p + h • e) - f₁ p) / h) * fderiv ℝ ψ p (1, 0)) =
      h⁻¹ * ((∫ p, f₁ (p + h • e) * fderiv ℝ ψ p (1, 0)) - ∫ p, f₁ p * fderiv ℝ ψ p (1, 0)) := by
    rw [← integral_sub iF1S iF10, ← integral_const_mul]
    exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
  have hT_f2 : (∫ p, ((f₂ (p + h • e) - f₂ p) / h) * fderiv ℝ ψ p (0, 1)) =
      h⁻¹ * ((∫ p, f₂ (p + h • e) * fderiv ℝ ψ p (0, 1)) - ∫ p, f₂ p * fderiv ℝ ψ p (0, 1)) := by
    rw [← integral_sub iF2S iF20, ← integral_const_mul]
    exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
  have hT_adwy : (∫ p, a p * ((w_y (p + h • e) - w_y p) / h) * fderiv ℝ ψ p (0, 1)) =
      h⁻¹ * ((∫ p, a p * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) - ∫ p, a p * w_y p * fderiv ℝ ψ p (0, 1)) := by
    rw [← integral_sub iA0WyS iAWy0, ← integral_const_mul]
    exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
  have hT_dawy : (∫ p, ((a (p + h • e) - a p) / h) * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) =
      h⁻¹ * ((∫ p, a (p + h • e) * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) -
        ∫ p, a p * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) := by
    rw [← integral_sub iAWyS iA0WyS, ← integral_const_mul]
    exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
  have hT_rhs2 : (∫ p, ((f₂ (p + h • e) - f₂ p) / h - ((a (p + h • e) - a p) / h) * w_y (p + h • e)) *
        fderiv ℝ ψ p (0, 1)) =
      (∫ p, ((f₂ (p + h • e) - f₂ p) / h) * fderiv ℝ ψ p (0, 1)) -
      (∫ p, ((a (p + h • e) - a p) / h) * w_y (p + h • e) * fderiv ℝ ψ p (0, 1)) := by
    rw [← integral_sub iDF2 iDAWy]
    exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
  rw [hT_wt, hT_adwy, hT_f1, hT_rhs2, hT_f2, hT_dawy]
  have hAlg (A B C D E F G H X : ℝ) (hAB : A + B = E + F) (hCD : C + D = G + H) :
      h⁻¹ * (A - C) + h⁻¹ * (X - D) = h⁻¹ * (E - G) + (h⁻¹ * (F - H) - h⁻¹ * (B - X)) := by
    linear_combination h⁻¹ * (hAB - hCD)
  exact hAlg _ _ _ _ _ _ _ _ _ h1 h2

/-- Standalone helper: the finite difference quotient `Δ_h w(p) = (w(p + h•e) - w(p)) / h`
of a weak divergence-form elliptic solution solves the shifted divergence-form equation on `Ω₀`. -/
private lemma diffQuotient_isWeakDivEllipticRHS {Ω Ω₀ : Set (ℝ × ℝ)}
    {a f₁ f₂ w w_t w_y : ℝ × ℝ → ℝ} {e : ℝ × ℝ} {h : ℝ} (_hhNe : h ≠ 0)
    (hΩ₀Sub : Ω₀ ⊆ Ω) (hShiftSub : ∀ p ∈ Ω₀, p + h • e ∈ Ω)
    (haCont : ContinuousOn a Ω) (hf₁Cont : ContinuousOn f₁ Ω) (hf₂Cont : ContinuousOn f₂ Ω)
    (hwCont : ContinuousOn w Ω) (hwtCont : ContinuousOn w_t Ω) (hwyCont : ContinuousOn w_y Ω)
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w w_t w_y) :
    IsWeakDivEllipticRHS Ω₀ a
      (fun p => (f₁ (p + h • e) - f₁ p) / h)
      (fun p => (f₂ (p + h • e) - f₂ p) / h - ((a (p + h • e) - a p) / h) * w_y (p + h • e))
      (fun p => (w (p + h • e) - w p) / h)
      (fun p => (w_t (p + h • e) - w_t p) / h)
      (fun p => (w_y (p + h • e) - w_y p) / h) := by
  have hDQCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) : ContinuousOn (fun p => (g (p + h • e) - g p) / h) Ω₀ :=
    ((hg.comp (continuousOn_id.add continuousOn_const) hShiftSub).sub (hg.mono hΩ₀Sub)).div_const h
  have hMemLpOfCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω₀) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKSub : K ⊆ Ω₀) :
      MemLp g 2 (volume.restrict K) := by
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg.mono hKSub).norm).bddAbove
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine MemLp.of_bound ((hg.mono hKSub).aestronglyMeasurable hK.measurableSet) (max M 0) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    exact (hM ⟨q, hq, rfl⟩).trans (le_max_left M 0)
  exact {
    w_memLp := hMemLpOfCont (hDQCont hwCont)
    gt_memLp := hMemLpOfCont (hDQCont hwtCont)
    gy_memLp := hMemLpOfCont (hDQCont hwyCont)
    weak_dt := fun ψ hψ hComp hSub => diffQuotient_weak_dir hΩ₀Sub hShiftSub hwCont hwtCont hPDE.weak_dt hψ hComp hSub
    weak_dy := fun ψ hψ hComp hSub => diffQuotient_weak_dir hΩ₀Sub hShiftSub hwCont hwyCont hPDE.weak_dy hψ hComp hSub
    weak_pde := fun ψ hψ hComp hSub => diffQuotient_weak_pde hΩ₀Sub hShiftSub haCont hf₁Cont hf₂Cont hwtCont hwyCont hPDE hψ hComp hSub
  }

set_option maxHeartbeats 800000 in
/-- Difference-quotient directional helper: under `C^{1, α}` bounds on `a, f₁, f₂, w` on `Ω ⊇ closedBall p₀ R`,
the difference quotients along `e ∈ {(1, 0), (0, 1)}` converge along a subsequence to continuous
`C^{0, α/2}` functions `(g_et, g_ey)` on `ball p₀ (R/2)` with uniform quantitative bound `C_S`
that serve as weak `e`-derivatives of `w_t` and `w_y`. -/
private lemma schauder_diffQuotient_dir {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {R lam Lam α M_a H_a0 H_a M_f H_f M_w H_w : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hαPos : 0 < α) (hαLt : α < 2)
    (hMa : 0 ≤ M_a) (hHa0 : 0 ≤ H_a0) (hHa : 0 ≤ H_a) (hMf : 0 ≤ M_f) (hHf : 0 ≤ H_f)
    (hMw : 0 ≤ M_w) (hHw : 0 ≤ H_w)
    (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    {a f₁ f₂ w : ℝ × ℝ → ℝ}
    (haCD1 : ContDiffOn ℝ 1 a Ω) (hf₁CD1 : ContDiffOn ℝ 1 f₁ Ω)
    (hf₂CD1 : ContDiffOn ℝ 1 f₂ Ω) (hwCD1 : ContDiffOn ℝ 1 w Ω)
    (haGe : ∀ p ∈ Ω, lam ≤ a p) (haLe : ∀ p ∈ Ω, a p ≤ Lam)
    (haHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |a p - a q| ≤ H_a0 * dist p q ^ α)
    {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1))
    (haDerBd : ∀ p ∈ Ω, |fderiv ℝ a p e| ≤ M_a)
    (haDerHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |fderiv ℝ a p e - fderiv ℝ a q e| ≤ H_a * dist p q ^ α)
    (hf₁DerBd : ∀ p ∈ Ω, |fderiv ℝ f₁ p e| ≤ M_f)
    (hf₁DerHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |fderiv ℝ f₁ p e - fderiv ℝ f₁ q e| ≤ H_f * dist p q ^ α)
    (hf₂DerBd : ∀ p ∈ Ω, |fderiv ℝ f₂ p e| ≤ M_f)
    (hf₂DerHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |fderiv ℝ f₂ p e - fderiv ℝ f₂ q e| ≤ H_f * dist p q ^ α)
    (hwDerBd : ∀ p ∈ Ω, |fderiv ℝ w p (1, 0)| ≤ M_w ∧ |fderiv ℝ w p (0, 1)| ≤ M_w)
    (hwDerHold : ∀ p ∈ Ω, ∀ q ∈ Ω,
      |fderiv ℝ w p (1, 0) - fderiv ℝ w q (1, 0)| ≤ H_w * dist p q ^ α ∧
      |fderiv ℝ w p (0, 1) - fderiv ℝ w q (0, 1)| ≤ H_w * dist p q ^ α)
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w
      (fun p => fderiv ℝ w p (1, 0)) (fun p => fderiv ℝ w p (0, 1))) :
    let H_rhs : ℝ := H_f + M_a * H_w + H_a * M_w
    let E_dq : ℝ :=
      (80 * max 1 Lam / min 1 lam) * 16 * M_w ^ 2 +
      (4 * (1 + lam⁻¹) / min 1 lam) * ((1 / 4 : ℝ) * R ^ 2 * (M_f ^ 2 + (M_f + M_a * M_w) ^ 2))
    let C_S : ℝ := schauderConst lam Lam α H_a0 H_rhs (R / 8) E_dq
    0 ≤ C_S ∧
    ∃ g_et g_ey : ℝ × ℝ → ℝ,
      ContinuousOn g_et (Metric.ball p₀ (R / 2)) ∧
      ContinuousOn g_ey (Metric.ball p₀ (R / 2)) ∧
      (∀ p ∈ Metric.ball p₀ (R / 2), |g_et p| ≤ C_S ∧ |g_ey p| ≤ C_S) ∧
      (∀ p ∈ Metric.ball p₀ (R / 2), ∀ q ∈ Metric.ball p₀ (R / 2),
        |g_et p - g_et q| ≤ C_S * dist p q ^ (α / 2) ∧
        |g_ey p - g_ey q| ≤ C_S * dist p q ^ (α / 2)) ∧
      (∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball p₀ (R / 2) →
        (∫ p : ℝ × ℝ, g_et p * ψ p) = -(∫ p : ℝ × ℝ, fderiv ℝ w p (1, 0) * fderiv ℝ ψ p e) ∧
        (∫ p : ℝ × ℝ, g_ey p * ψ p) = -(∫ p : ℝ × ℝ, fderiv ℝ w p (0, 1) * fderiv ℝ ψ p e)) := by
  intro H_rhs E_dq C_S
  have heNorm : ‖e‖ = 1 := by
    rcases he with rfl | rfl <;> simp [Prod.norm_def]
  have hHrhsNN : 0 ≤ H_rhs := by dsimp only [H_rhs]; positivity
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hEdqNN : 0 ≤ E_dq := by dsimp only [E_dq]; positivity
  let Ω₀ : Set (ℝ × ℝ) := Metric.ball p₀ (7 * R / 8)
  let U : Set (ℝ × ℝ) := Metric.ball p₀ (R / 2)
  have hΩ₀Sub : Ω₀ ⊆ Ω := fun p hp => hClosSub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hR]) hp))
  have hUSubΩ₀ : U ⊆ Ω₀ := Metric.ball_subset_ball (by linarith only [hR])
  -- Helper: shift `p + (s * h) • e ∈ ball p₀ R ⊆ Ω` for `p ∈ Ω₀`, `|h| ≤ R / 8`, `s ∈ Icc 0 1`!
  have hShiftInΩ {p : ℝ × ℝ} (hp : p ∈ Ω₀) {h : ℝ} (hh : |h| ≤ R / 8) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      p + (s * h) • e ∈ Ω := by
    refine hClosSub (Metric.ball_subset_closedBall ?_)
    rw [Metric.mem_ball] at hp ⊢
    calc dist (p + (s * h) • e) p₀
        ≤ dist (p + (s * h) • e) p + dist p p₀ := dist_triangle _ _ _
      _ < |s * h| * ‖e‖ + 7 * R / 8 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          exact add_lt_add_of_le_of_lt le_rfl hp
      _ ≤ R / 8 + 7 * R / 8 := by
          rw [heNorm, mul_one, abs_mul, abs_of_nonneg hs.1]
          have : s * |h| ≤ 1 * (R / 8) := mul_le_mul hs.2 hh (abs_nonneg h) zero_le_one
          linarith only [this]
      _ = R := by ring
  -- Helper: FTC representation `Δ_h g p = ∫_{0..1} fderiv ℝ g (p + (s * h) • e) e` for `C¹` `g` on `Ω`!
  have hDQ_ftc {g : ℝ × ℝ → ℝ} (hgCD1 : ContDiffOn ℝ 1 g Ω) {h : ℝ} (hhNe : h ≠ 0) (hhLe : |h| ≤ R / 8)
      {p : ℝ × ℝ} (hp : p ∈ Ω₀) :
      (g (p + h • e) - g p) / h = ∫ s in (0 : ℝ)..1, fderiv ℝ g (p + (s * h) • e) e := by
    have hLine : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => g (p + (t * h) • e)) (h * fderiv ℝ g (p + (s * h) • e) e) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hMem := hShiftInΩ hp hhLe hs
      have hdG : HasFDerivAt g (fderiv ℝ g (p + (s * h) • e)) (p + (s * h) • e) :=
        ((hgCD1.contDiffAt (hΩ.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt
      have hdPath : HasDerivAt (fun t : ℝ => p + (t * h) • e) (h • e) s := by
        have h1 : HasDerivAt (fun t : ℝ => t * h) h s := by simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const h
        simpa using (h1.smul_const e).const_add p
      have hComp := hdG.comp_hasDerivAt s hdPath
      rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hComp
      exact hComp
    have hCont : ContinuousOn (fun s : ℝ => h * fderiv ℝ g (p + (s * h) • e) e) (Icc 0 1) := by
      have hDerC : ContinuousOn (fun q => fderiv ℝ g q e) Ω :=
        ((hgCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
      have hPathC : Continuous (fun s : ℝ => p + (s * h) • e) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact continuousOn_const.mul (hDerC.comp hPathC.continuousOn fun s hs => hShiftInΩ hp hhLe hs)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hLine
      (hCont.intervalIntegrable_of_Icc zero_le_one)
    simp only [one_mul, zero_mul, zero_smul, add_zero] at hFTC
    rw [intervalIntegral.integral_const_mul] at hFTC
    exact (div_eq_iff hhNe).mpr (by linarith only [hFTC])
  -- Helper: uniform `L^∞` and `C^{0, α}` bounds for `Δ_h g` on `Ω₀`!
  have hDQ_bounds {g : ℝ × ℝ → ℝ} (hgCD1 : ContDiffOn ℝ 1 g Ω) {M_g H_g : ℝ}
      (hMg : ∀ p ∈ Ω, |fderiv ℝ g p e| ≤ M_g)
      (hHg : ∀ p ∈ Ω, ∀ q ∈ Ω, |fderiv ℝ g p e - fderiv ℝ g q e| ≤ H_g * dist p q ^ α)
      {h : ℝ} (hhNe : h ≠ 0) (hhLe : |h| ≤ R / 8) :
      (∀ p ∈ Ω₀, |(g (p + h • e) - g p) / h| ≤ M_g) ∧
      (∀ p ∈ Ω₀, ∀ q ∈ Ω₀,
        |(g (p + h • e) - g p) / h - (g (q + h • e) - g q) / h| ≤ H_g * dist p q ^ α) := by
    have hDerC : ContinuousOn (fun q => fderiv ℝ g q e) Ω :=
      ((hgCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
    have hIntG (p : ℝ × ℝ) (hp : p ∈ Ω₀) :
        IntervalIntegrable (fun s : ℝ => fderiv ℝ g (p + (s * h) • e) e) volume 0 1 := by
      have hPathC : Continuous (fun s : ℝ => p + (s * h) • e) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact (hDerC.comp hPathC.continuousOn fun s hs => hShiftInΩ hp hhLe hs).intervalIntegrable_of_Icc zero_le_one
    constructor
    · intro p hp
      rw [hDQ_ftc hgCD1 hhNe hhLe hp]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have hLe := intervalIntegral.integral_mono_on zero_le_one (hIntG p hp).abs intervalIntegrable_const
        fun s hs => hMg _ (hShiftInΩ hp hhLe hs)
      simpa using hLe
    · intro p hp q hq
      rw [hDQ_ftc hgCD1 hhNe hhLe hp, hDQ_ftc hgCD1 hhNe hhLe hq,
        ← intervalIntegral.integral_sub (hIntG p hp) (hIntG q hq)]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have hLe := intervalIntegral.integral_mono_on (g := fun _ => H_g * dist p q ^ α) zero_le_one
        ((hIntG p hp).sub (hIntG q hq)).abs intervalIntegrable_const fun s hs => by
          have h1 := hHg _ (hShiftInΩ hp hhLe hs) _ (hShiftInΩ hq hhLe hs)
          simpa only [dist_add_right] using h1
      simpa using hLe
  -- For EVERY `0 < h ≤ R / 8`, apply Caccioppoli + Schauder to `v_h := Δ_h w`!
  have hUniformSchauder (h : ℝ) (hhPos : 0 < h) (hhLe : h ≤ R / 8) :
      let dq (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (g (p + h • e) - g p) / h
      0 ≤ C_S ∧
      (∀ p ∈ U, |dq (fun q => fderiv ℝ w q (1, 0)) p| ≤ C_S ∧ |dq (fun q => fderiv ℝ w q (0, 1)) p| ≤ C_S) ∧
      (∀ p ∈ U, ∀ q ∈ U,
        |dq (fun q => fderiv ℝ w q (1, 0)) p - dq (fun q => fderiv ℝ w q (1, 0)) q| ≤ C_S * dist p q ^ (α / 2) ∧
        |dq (fun q => fderiv ℝ w q (0, 1)) p - dq (fun q => fderiv ℝ w q (0, 1)) q| ≤ C_S * dist p q ^ (α / 2)) := by
    intro dq
    have hhAbs : |h| ≤ R / 8 := by rw [abs_of_pos hhPos]; exact hhLe
    have hShiftSub (p : ℝ × ℝ) (hp : p ∈ Ω₀) : p + h • e ∈ Ω := by
      simpa only [one_mul] using hShiftInΩ hp hhAbs ⟨zero_le_one, le_rfl⟩
    let w_t (p : ℝ × ℝ) : ℝ := fderiv ℝ w p (1, 0)
    let w_y (p : ℝ × ℝ) : ℝ := fderiv ℝ w p (0, 1)
    let v_h : ℝ × ℝ → ℝ := dq w
    let vt_h : ℝ × ℝ → ℝ := dq w_t
    let vy_h : ℝ × ℝ → ℝ := dq w_y
    let F₁_h : ℝ × ℝ → ℝ := dq f₁
    let F₂_h : ℝ × ℝ → ℝ := fun p => dq f₂ p - dq a p * w_y (p + h • e)
    -- `v_h` is `C¹` on `Ω₀` with partials `vt_h`, `vy_h`:
    have hShiftCD1 {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Ω) : ContDiffOn ℝ 1 (fun p => g (p + h • e)) Ω₀ :=
      hg.comp (contDiffOn_id.add contDiffOn_const) hShiftSub
    have hvhCD1 : ContDiffOn ℝ 1 v_h Ω₀ := ((hShiftCD1 hwCD1).sub (hwCD1.mono hΩ₀Sub)).div_const h
    have hvhFderiv (p : ℝ × ℝ) (hp : p ∈ Ω₀) :
        fderiv ℝ v_h p (1, 0) = vt_h p ∧ fderiv ℝ v_h p (0, 1) = vy_h p := by
      have hd1 : HasFDerivAt (fun q => w (q + h • e)) (fderiv ℝ w (p + h • e)) p := by
        have h1 := ((hwCD1.contDiffAt (hΩ.mem_nhds (hShiftSub p hp))).differentiableAt one_ne_zero).hasFDerivAt
        have h2 : HasFDerivAt (fun q : ℝ × ℝ => q + h • e) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
          (hasFDerivAt_id p).add_const (h • e)
        simpa [Function.comp_def] using! h1.comp p h2
      have hd2 : HasFDerivAt w (fderiv ℝ w p) p :=
        ((hwCD1.contDiffAt (hΩ.mem_nhds (hΩ₀Sub hp))).differentiableAt one_ne_zero).hasFDerivAt
      have hdV : HasFDerivAt v_h (h⁻¹ • (fderiv ℝ w (p + h • e) - fderiv ℝ w p)) p := by
        have hEq : v_h = fun q => h⁻¹ * (w (q + h • e) - w q) := funext fun q => by dsimp only [v_h, dq]; ring
        rw [hEq]; exact (hd1.sub hd2).const_mul h⁻¹
      rw [hdV.fderiv]
      constructor <;> simp [vt_h, vy_h, w_t, w_y, dq, div_eq_inv_mul]
    -- `v_h` solves `IsWeakDivEllipticRHS Ω₀ a F₁_h F₂_h v_h vt_h vy_h`:
    have hwtCont : ContinuousOn w_t Ω :=
      ((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
    have hwyCont : ContinuousOn w_y Ω :=
      ((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
    have hF₁Cont : ContinuousOn F₁_h Ω₀ :=
      (((hf₁CD1.continuousOn.comp (continuousOn_id.add continuousOn_const) hShiftSub).sub
        (hf₁CD1.continuousOn.mono hΩ₀Sub))).div_const h
    have hF₂Cont : ContinuousOn F₂_h Ω₀ :=
      (((hf₂CD1.continuousOn.comp (continuousOn_id.add continuousOn_const) hShiftSub).sub
        (hf₂CD1.continuousOn.mono hΩ₀Sub)).div_const h).sub
        ((((haCD1.continuousOn.comp (continuousOn_id.add continuousOn_const) hShiftSub).sub
          (haCD1.continuousOn.mono hΩ₀Sub)).div_const h).mul
          (hwyCont.comp (continuousOn_id.add continuousOn_const) hShiftSub))
    have hPDE_h : IsWeakDivEllipticRHS Ω₀ a F₁_h F₂_h v_h vt_h vy_h :=
      diffQuotient_isWeakDivEllipticRHS hhPos.ne' hΩ₀Sub hShiftSub
        haCD1.continuousOn hf₁CD1.continuousOn hf₂CD1.continuousOn hwCD1.continuousOn hwtCont hwyCont hPDE
    -- Uniform `L^∞` and `C^{0, α}` bounds on `v_h, F₁_h, F₂_h` on `Ω₀`:
    have hwDerE : ∀ p ∈ Ω, |fderiv ℝ w p e| ≤ M_w := fun p hp => by
      rcases he with rfl | rfl; exact (hwDerBd p hp).1; exact (hwDerBd p hp).2
    have hwHoldE : ∀ p ∈ Ω, ∀ q ∈ Ω, |fderiv ℝ w p e - fderiv ℝ w q e| ≤ H_w * dist p q ^ α := fun p hp q hq => by
      rcases he with rfl | rfl; exact (hwDerHold p hp q hq).1; exact (hwDerHold p hp q hq).2
    have hvhBd : ∀ p ∈ Ω₀, |v_h p| ≤ M_w := (hDQ_bounds hwCD1 hwDerE hwHoldE hhPos.ne' hhAbs).1
    have hF₁Bounds := hDQ_bounds hf₁CD1 hf₁DerBd hf₁DerHold hhPos.ne' hhAbs
    have hF₂DQ := hDQ_bounds hf₂CD1 hf₂DerBd hf₂DerHold hhPos.ne' hhAbs
    have haDQ := hDQ_bounds haCD1 haDerBd haDerHold hhPos.ne' hhAbs
    have hF₂Bd (p : ℝ × ℝ) (hp : p ∈ Ω₀) : |F₂_h p| ≤ M_f + M_a * M_w := by
      dsimp only [F₂_h]
      have hTri : |dq f₂ p - dq a p * w_y (p + h • e)| ≤ |dq f₂ p| + |dq a p| * |w_y (p + h • e)| := by
        rw [← abs_mul]; exact abs_sub _ _
      have hProd : |dq a p| * |w_y (p + h • e)| ≤ M_a * M_w :=
        mul_le_mul (haDQ.1 p hp) (hwDerBd _ (hShiftSub p hp)).2 (abs_nonneg _) hMa
      linarith only [hTri, hF₂DQ.1 p hp, hProd]
    have hF₁Hold : ∀ p ∈ Ω₀, ∀ q ∈ Ω₀, |F₁_h p - F₁_h q| ≤ H_rhs * dist p q ^ α := fun p hp q hq =>
      (hF₁Bounds.2 p hp q hq).trans (mul_le_mul_of_nonneg_right (by dsimp only [H_rhs]; nlinarith only [hMa, hHw, hHa, hMw])
        (Real.rpow_nonneg dist_nonneg _))
    have hF₂Hold : ∀ p ∈ Ω₀, ∀ q ∈ Ω₀, |F₂_h p - F₂_h q| ≤ H_rhs * dist p q ^ α := fun p hp q hq => by
      dsimp only [F₂_h]
      have hSp : (dq f₂ p - dq a p * w_y (p + h • e)) - (dq f₂ q - dq a q * w_y (q + h • e)) =
          (dq f₂ p - dq f₂ q) + (-(dq a p * (w_y (p + h • e) - w_y (q + h • e))) -
            (dq a p - dq a q) * w_y (q + h • e)) := by ring
      rw [hSp]
      have hTri : |(dq f₂ p - dq f₂ q) + (-(dq a p * (w_y (p + h • e) - w_y (q + h • e))) -
            (dq a p - dq a q) * w_y (q + h • e))| ≤
          |dq f₂ p - dq f₂ q| + |dq a p| * |w_y (p + h • e) - w_y (q + h • e)| +
          |dq a p - dq a q| * |w_y (q + h • e)| := by
        have h1 := abs_add_le (dq f₂ p - dq f₂ q)
          (-(dq a p * (w_y (p + h • e) - w_y (q + h • e))) - (dq a p - dq a q) * w_y (q + h • e))
        have h2 := abs_sub (-(dq a p * (w_y (p + h • e) - w_y (q + h • e)))) ((dq a p - dq a q) * w_y (q + h • e))
        rw [abs_neg, abs_mul, abs_mul] at h2
        linarith only [h1, h2]
      have hT1 := hF₂DQ.2 p hp q hq
      have hT2 : |dq a p| * |w_y (p + h • e) - w_y (q + h • e)| ≤ M_a * (H_w * dist p q ^ α) := by
        have hwH := (hwDerHold _ (hShiftSub p hp) _ (hShiftSub q hq)).2
        rw [dist_add_right] at hwH
        exact mul_le_mul (haDQ.1 p hp) hwH (abs_nonneg _) hMa
      have hT3 : |dq a p - dq a q| * |w_y (q + h • e)| ≤ (H_a * dist p q ^ α) * M_w :=
        mul_le_mul (haDQ.2 p hp q hq) (hwDerBd _ (hShiftSub q hq)).2 (abs_nonneg _) (by positivity)
      dsimp only [H_rhs]; nlinarith only [hTri, hT1, hT2, hT3]
    -- Uniform energy bound `∫_{ball p (R/8)} (vt_h² + vy_h²) ≤ E_dq` for all `p ∈ U` via `continuum_caccioppoli_ball`!
    have hEnergy : ∀ p ∈ U, (∫ q in Metric.ball p (R / 8), ((vt_h q) ^ 2 + (vy_h q) ^ 2)) ≤ E_dq := fun p hp => by
      have hClosR4 : Metric.closedBall p (R / 4) ⊆ Ω₀ := fun q hq => by
        rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
        calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
          _ < R / 4 + R / 2 := add_lt_add_of_le_of_lt hq hp
          _ < 7 * R / 8 := by linarith only [hR]
      have hCacc := continuum_caccioppoli_ball Metric.isOpen_ball (r := R / 8) (R := R / 4)
        (by positivity) (by linarith only [hR]) hlam hLam hClosR4
        (haCD1.continuousOn.mono hΩ₀Sub) hF₁Cont hF₂Cont
        (fun q hq => haGe q (hΩ₀Sub hq)) (fun q hq => haLe q (hΩ₀Sub hq))
        hvhCD1 (fun q hq => (hvhFderiv q (hClosR4 hq)).1.symm)
        (fun q hq => (hvhFderiv q (hClosR4 hq)).2.symm) hPDE_h 0
      have hWInt : (∫ q in Metric.ball p (R / 4) \ Metric.ball p (R / 8), (v_h q - 0) ^ 2) ≤ (1 / 4 : ℝ) * R ^ 2 * M_w ^ 2 := by
        have hI1 : IntegrableOn (fun q => (v_h q - 0) ^ 2) (Metric.ball p (R / 4) \ Metric.ball p (R / 8)) :=
          ((((hvhCD1.continuousOn.mono hClosR4).sub continuousOn_const).pow 2).integrableOn_compact
            (isCompact_closedBall p (R / 4))).mono_set (diff_subset.trans Metric.ball_subset_closedBall)
        have hLe : (∫ q in Metric.ball p (R / 4) \ Metric.ball p (R / 8), (v_h q - 0) ^ 2) ≤
            ∫ q in Metric.ball p (R / 4), (v_h q - 0) ^ 2 :=
          setIntegral_mono_set ((((hvhCD1.continuousOn.mono hClosR4).sub continuousOn_const).pow 2).integrableOn_compact
            (isCompact_closedBall p (R / 4)) |>.mono_set Metric.ball_subset_closedBall)
            (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
        have hI2 : (∫ q in Metric.ball p (R / 4), (v_h q - 0) ^ 2) ≤ ∫ _q in Metric.ball p (R / 4), M_w ^ 2 :=
          setIntegral_mono_on ((((hvhCD1.continuousOn.mono hClosR4).sub continuousOn_const).pow 2).integrableOn_compact
            (isCompact_closedBall p (R / 4)) |>.mono_set Metric.ball_subset_closedBall)
            (integrableOn_const MeasureTheory.measure_ball_lt_top.ne) measurableSet_ball fun q hq => by
              rw [sub_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hvhBd q (hClosR4 (Metric.ball_subset_closedBall hq))) 2
        rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p (by positivity)] at hI2
        calc _ ≤ 4 * (R / 4) ^ 2 * M_w ^ 2 := hLe.trans hI2
          _ = (1 / 4 : ℝ) * R ^ 2 * M_w ^ 2 := by ring
      have hFInt : (∫ q in Metric.ball p (R / 4), ((F₁_h q) ^ 2 + (F₂_h q) ^ 2)) ≤
          (1 / 4 : ℝ) * R ^ 2 * (M_f ^ 2 + (M_f + M_a * M_w) ^ 2) := by
        have hI : IntegrableOn (fun q => (F₁_h q) ^ 2 + (F₂_h q) ^ 2) (Metric.ball p (R / 4)) :=
          ((((hF₁Cont.mono hClosR4).pow 2).add ((hF₂Cont.mono hClosR4).pow 2)).integrableOn_compact
            (isCompact_closedBall p (R / 4))).mono_set Metric.ball_subset_closedBall
        have hLe : (∫ q in Metric.ball p (R / 4), ((F₁_h q) ^ 2 + (F₂_h q) ^ 2)) ≤
            ∫ _q in Metric.ball p (R / 4), (M_f ^ 2 + (M_f + M_a * M_w) ^ 2) :=
          setIntegral_mono_on hI (integrableOn_const MeasureTheory.measure_ball_lt_top.ne) measurableSet_ball fun q hq => by
            have hq0 := hClosR4 (Metric.ball_subset_closedBall hq)
            exact add_le_add (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF₁Bounds.1 q hq0) 2)
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF₂Bd q hq0) 2)
        rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p (by positivity)] at hLe
        calc _ ≤ 4 * (R / 4) ^ 2 * (M_f ^ 2 + (M_f + M_a * M_w) ^ 2) := hLe
          _ = (1 / 4 : ℝ) * R ^ 2 * (M_f ^ 2 + (M_f + M_a * M_w) ^ 2) := by ring
      have hT1 : (80 * max 1 Lam / min 1 lam) / (R / 4 - R / 8) ^ 2 *
          (∫ q in Metric.ball p (R / 4) \ Metric.ball p (R / 8), (v_h q - 0) ^ 2) ≤
          (80 * max 1 Lam / min 1 lam) * 16 * M_w ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hWInt (by positivity : 0 ≤ (80 * max 1 Lam / min 1 lam) / (R / 4 - R / 8) ^ 2)
        refine h1.trans_eq ?_
        have hDen : (R / 4 - R / 8) ^ 2 = R ^ 2 / 64 := by ring
        rw [hDen]; field_simp [hR.ne', hMinPos.ne']; ring
      have hT2 : (4 * (1 + lam⁻¹) / min 1 lam) * (∫ q in Metric.ball p (R / 4), ((F₁_h q) ^ 2 + (F₂_h q) ^ 2)) ≤
          (4 * (1 + lam⁻¹) / min 1 lam) * ((1 / 4 : ℝ) * R ^ 2 * (M_f ^ 2 + (M_f + M_a * M_w) ^ 2)) :=
        mul_le_mul_of_nonneg_left hFInt (by positivity)
      dsimp only [E_dq]; linarith only [hCacc, hT1, hT2]
    -- Apply `schauder_interior_holder_of_weakDivElliptic` on `U` with `R_pad = R / 8`!
    have hPadU : ∀ p ∈ U, Metric.closedBall p (R / 8) ⊆ Ω₀ := fun p hp q hq => by
      rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
      calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
        _ < R / 8 + R / 2 := add_lt_add_of_le_of_lt hq hp
        _ < 7 * R / 8 := by linarith only [hR]
    obtain ⟨hCSNN, _, _, _, hSup, hHoldS⟩ :=
      schauder_interior_holder_of_weakDivElliptic Metric.isOpen_ball
        hlam hLam hαPos hαLt hHa0 hHrhsNN (by positivity : 0 < R / 8) hEdqNN
        hPadU (fun p hp => haGe p (hΩ₀Sub hp)) (fun p hp => haLe p (hΩ₀Sub hp))
        (fun p hp q hq => haHold p (hΩ₀Sub hp) q (hΩ₀Sub hq)) hF₁Hold hF₂Hold
        hvhCD1.continuousOn hPDE_h hEnergy
    refine ⟨hCSNN, fun p hp => ?_, fun p hp q hq => ?_⟩
    · change |vt_h p| ≤ C_S ∧ |vy_h p| ≤ C_S
      rw [← (hvhFderiv p (hUSubΩ₀ hp)).1, ← (hvhFderiv p (hUSubΩ₀ hp)).2]; exact hSup p hp
    · change |vt_h p - vt_h q| ≤ C_S * dist p q ^ (α / 2) ∧ |vy_h p - vy_h q| ≤ C_S * dist p q ^ (α / 2)
      rw [← (hvhFderiv p (hUSubΩ₀ hp)).1, ← (hvhFderiv q (hUSubΩ₀ hq)).1,
        ← (hvhFderiv p (hUSubΩ₀ hp)).2, ← (hvhFderiv q (hUSubΩ₀ hq)).2]
      exact hHoldS p hp q hq
  -- Extract a common uniformly convergent subsequence along `h_n = (R / 8) / (n + 1)`!
  let h_seq (n : ℕ) : ℝ := (R / 8) / ((n + 1 : ℕ) : ℝ)
  have hhPos (n : ℕ) : 0 < h_seq n := div_pos (by positivity) (by positivity)
  have hhLe (n : ℕ) : h_seq n ≤ R / 8 := div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)
  have hhTend : Tendsto h_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hCSNN : 0 ≤ C_S := (hUniformSchauder (h_seq 0) (hhPos 0) (hhLe 0)).1
  let u_t (n : ℕ) (p : ℝ × ℝ) : ℝ := (fderiv ℝ w (p + h_seq n • e) (1, 0) - fderiv ℝ w p (1, 0)) / h_seq n
  let u_y (n : ℕ) (p : ℝ × ℝ) : ℝ := (fderiv ℝ w (p + h_seq n • e) (0, 1) - fderiv ℝ w p (0, 1)) / h_seq n
  obtain ⟨φ₁, g_et, hφ₁Mono, hgetBd, hgetHold, hgetUnif⟩ :=
    exists_subseq_unif_of_holder_ball (half_pos hR) (half_pos hαPos) hCSNN u_t
      (fun n p hp => ((hUniformSchauder (h_seq n) (hhPos n) (hhLe n)).2.1 p hp).1)
      (fun n p hp q hq => ((hUniformSchauder (h_seq n) (hhPos n) (hhLe n)).2.2 p hp q hq).1)
  obtain ⟨φ₂, g_ey, hφ₂Mono, hgeyBd, hgeyHold, hgeyUnif⟩ :=
    exists_subseq_unif_of_holder_ball (half_pos hR) (half_pos hαPos) hCSNN (fun n => u_y (φ₁ n))
      (fun n p hp => ((hUniformSchauder (h_seq (φ₁ n)) (hhPos _) (hhLe _)).2.1 p hp).2)
      (fun n p hp q hq => ((hUniformSchauder (h_seq (φ₁ n)) (hhPos _) (hhLe _)).2.2 p hp q hq).2)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφMono : StrictMono φ := hφ₁Mono.comp hφ₂Mono
  have hContOfHold {g : ℝ × ℝ → ℝ} (hgH : ∀ p ∈ U, ∀ q ∈ U, |g p - g q| ≤ C_S * dist p q ^ (α / 2)) :
      ContinuousOn g U := fun p hp => Metric.continuousWithinAt_iff.mpr fun ε hε => by
    let δ : ℝ := (ε / (C_S + 1)) ^ (1 / (α / 2))
    have hδPos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith only [hCSNN])) _
    refine ⟨δ, hδPos, fun q hq hD => ?_⟩
    rw [Real.dist_eq]
    have h1 := hgH q hq p hp
    have h2 : dist q p ^ (α / 2) ≤ ε / (C_S + 1) := by
      calc dist q p ^ (α / 2) ≤ δ ^ (α / 2) := Real.rpow_le_rpow dist_nonneg hD.le (half_pos hαPos).le
        _ = ε / (C_S + 1) := by
            dsimp only [δ]; rw [← Real.rpow_mul (div_pos hε (by linarith only [hCSNN])).le,
              one_div_mul_cancel (half_pos hαPos).ne', Real.rpow_one]
    have h3 : C_S * (ε / (C_S + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hCSNN])]; nlinarith only [hε]
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hCSNN)).trans_lt h3
  -- Weak derivative identity by passing `n → ∞` in discrete integration by parts!
  have hWeakLim {f g : ℝ × ℝ → ℝ} (hfCont : ContinuousOn f Ω)
      (hgCont : ContinuousOn g U)
      (hUnif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ U,
        |(f (p + h_seq (φ n) • e) - f p) / h_seq (φ n) - g p| ≤ ε)
      {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ U) :
      (∫ p : ℝ × ℝ, g p * ψ p) = -(∫ p : ℝ × ℝ, f p * fderiv ℝ ψ p e) := by
    let K : Set (ℝ × ℝ) := tsupport ψ
    have hKComp : IsCompact K := hComp.isCompact
    -- Compactness margin `δ_K > 0` so `K + B(0, δ_K) ⊆ U`:
    have hKDist : ∃ δ_K > 0, ∀ p ∈ K, Metric.closedBall p δ_K ⊆ U := by
      have hCover : K ⊆ ⋃ p ∈ K, Metric.ball p (Classical.choose (Metric.isOpen_iff.mp Metric.isOpen_ball p (hSub ‹_›)) / 2) := by
        -- Simpler: `isCompact_iff_finite_subcover` on `r_p / 2`!
        intro p hp
        exact Set.mem_iUnion₂.mpr ⟨p, hp, Metric.mem_ball_self (half_pos (Classical.choose_spec (Metric.isOpen_iff.mp Metric.isOpen_ball p (hSub hp))).1)⟩
      -- Even simpler: since `U = Metric.ball p₀ (R / 2)` and `K ⊆ U` is compact, `sup_{p ∈ K} dist p p₀ < R / 2`!
      by_cases hKE : K.Nonempty
      · obtain ⟨p_max, hpMax, hMax⟩ := hKComp.exists_isMaxOn hKE (continuous_id.dist continuous_const).continuousOn
        have hLt : dist p_max p₀ < R / 2 := Metric.mem_ball.mp (hSub hpMax)
        refine ⟨(R / 2 - dist p_max p₀) / 2, half_pos (sub_pos.mpr hLt), fun p hp q hq => ?_⟩
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hq
        have hpLe : dist p p₀ ≤ dist p_max p₀ := hMax hp
        calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
          _ ≤ (R / 2 - dist p_max p₀) / 2 + dist p_max p₀ := add_le_add hq hpLe
          _ < R / 2 := by linarith only [hLt]
      · refine ⟨1, zero_lt_one, fun p hp => absurd ⟨p, hp⟩ hKE⟩
    obtain ⟨δ_K, hδKPos, hKPad⟩ := hKDist
    -- For large `n`, `h_seq (φ n) ≤ δ_K`, so `K ∪ (K - h_n e) ⊆ U`!
    -- Show both sides are limits of `I_n := ∫ p, ((f(p + h_n e) - f(p)) / h_n) * ψ(p)`:
    have hψC : Continuous ψ := hψ.continuous
    have hψeC : Continuous (fun p => fderiv ℝ ψ p e) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨M_ψ, hMψ⟩ := (hKComp.image hψC.norm).bddAbove
    have hVolK : 0 ≤ volume.real K := MeasureTheory.measureReal_nonneg
    have hLimL : Tendsto (fun n => ∫ p : ℝ × ℝ, ((f (p + h_seq (φ n) • e) - f p) / h_seq (φ n)) * ψ p)
        atTop (𝓝 (∫ p : ℝ × ℝ, g p * ψ p)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let B : ℝ := max M_ψ 0 + 1
      have hBPos : 0 < B := by dsimp only [B]; linarith only [le_max_right M_ψ 0]
      obtain ⟨N, hN⟩ := hUnif (ε / (2 * B * (volume.real K + 1))) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hOut1 : (∫ p : ℝ × ℝ, ((f (p + h_seq (φ n) • e) - f p) / h_seq (φ n)) * ψ p) =
          ∫ p in K, ((f (p + h_seq (φ n) • e) - f p) / h_seq (φ n)) * ψ p :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]).symm
      have hOut2 : (∫ p : ℝ × ℝ, g p * ψ p) = ∫ p in K, g p * ψ p :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]).symm
      rw [hOut1, hOut2]
      have hShiftSubK : ∀ p ∈ K, p + h_seq (φ n) • e ∈ Ω := fun p hp => by
        simpa only [one_mul] using hShiftInΩ (hUSubΩ₀ (hSub hp))
          (by rw [abs_of_pos (hhPos _)]; exact hhLe _) ⟨zero_le_one, le_rfl⟩
      have hI1 : IntegrableOn (fun p => ((f (p + h_seq (φ n) • e) - f p) / h_seq (φ n)) * ψ p) K :=
        (((((hfCont.comp (continuousOn_id.add continuousOn_const) hShiftSubK).sub
          (hfCont.mono (hSub.trans (hUSubΩ₀.trans hΩ₀Sub)))).div_const _).mul hψC.continuousOn).integrableOn_compact hKComp)
      have hI2 : IntegrableOn (fun p => g p * ψ p) K :=
        ((hgCont.mono hSub).mul hψC.continuousOn).integrableOn_compact hKComp
      rw [← integral_sub hI1 hI2, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_lt ?_
      have hLe : (∫ p in K, ‖((f (p + h_seq (φ n) • e) - f p) / h_seq (φ n)) * ψ p - g p * ψ p‖) ≤
          ∫ _p in K, (ε / (2 * B * (volume.real K + 1))) * B :=
        setIntegral_mono_on (hI1.sub hI2).norm (integrableOn_const hKComp.measure_lt_top.ne) hKComp.measurableSet fun p hp => by
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          have h1 := hN n hn p (hSub hp)
          have h2 : |ψ p| ≤ B := by
            have := hMψ ⟨p, hp, rfl⟩; dsimp only at this; rw [Real.norm_eq_abs] at this
            dsimp only [B]; linarith only [this, le_max_left M_ψ 0]
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      rw [setIntegral_const, smul_eq_mul] at hLe
      have hLt : volume.real K * (ε / (2 * B * (volume.real K + 1)) * B) < ε := by
        have hSimp : volume.real K * (ε / (2 * B * (volume.real K + 1)) * B) =
            (ε / 2) * (volume.real K / (volume.real K + 1)) := by field_simp [hBPos.ne', (by linarith only [hVolK] : volume.real K + 1 ≠ 0)]
        rw [hSimp]
        have hFrac : volume.real K / (volume.real K + 1) ≤ 1 := (div_le_one (by linarith only [hVolK])).mpr (by linarith)
        nlinarith only [hFrac, hε]
      exact hLe.trans_lt hLt
    -- Second limit: via change of variables `I_n = ∫ p, f p * ((ψ (p - h_n e) - ψ p) / h_n) → -(∫ p, f p * fderiv ψ p e)`!
    have hLimR : Tendsto (fun n => ∫ p : ℝ × ℝ, ((f (p + h_seq (φ n) • e) - f p) / h_seq (φ n)) * ψ p)
        atTop (𝓝 (-(∫ p : ℝ × ℝ, f p * fderiv ℝ ψ p e))) := by
      -- Uniform bound on `|fderiv ℝ (fderiv ℝ ψ · e) p e|` on `ℝ × ℝ` from `ContDiff ℝ ⊤ ψ` + `HasCompactSupport ψ`:
      have hψeCD2 : ContDiff ℝ (2 : ℕ∞) (fun q => fderiv ℝ ψ q e) :=
        (hψ.fderiv_right (m := (2 : ℕ∞)) (by exact_mod_cast (le_top : (3 : ℕ∞) ≤ ⊤))).clm_apply contDiff_const
      have hψ2Cont : Continuous (fun p => fderiv ℝ (fun q => fderiv ℝ ψ q e) p e) :=
        (hψeCD2.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hψ2Supp : HasCompactSupport (fun p => fderiv ℝ (fun q => fderiv ℝ ψ q e) p e) :=
        (((hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ e).map_zero).fderiv ℝ).comp_left
          (ContinuousLinearMap.apply ℝ ℝ e).map_zero
      obtain ⟨M₂, hM₂⟩ := (hψ2Supp.isCompact.image hψ2Cont.norm).bddAbove
      let B₂ : ℝ := max M₂ 0
      have hB₂NN : 0 ≤ B₂ := le_max_right M₂ 0
      have hψ2Bd (p : ℝ × ℝ) : |fderiv ℝ (fun q => fderiv ℝ ψ q e) p e| ≤ B₂ := by
        by_cases hp : p ∈ tsupport (fun q => fderiv ℝ (fun x => fderiv ℝ ψ x e) q e)
        · exact (hM₂ ⟨p, hp, rfl⟩).trans (le_max_left M₂ 0)
        · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact hB₂NN
      -- Taylor remainder `|(ψ(p - h e) - ψ(p)) / h + fderiv ψ p e| ≤ B₂ * |h|` for ALL `p` and `h ≠ 0`!
      have hTaylor (h : ℝ) (hhNe : h ≠ 0) (p : ℝ × ℝ) :
          |(ψ (p - h • e) - ψ p) / h + fderiv ℝ ψ p e| ≤ B₂ * |h| := by
        have hFTC1 : (ψ (p - h • e) - ψ p) / h = -(∫ s in (0 : ℝ)..1, fderiv ℝ ψ (p - (s * h) • e) e) := by
          have hL : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun t : ℝ => ψ (p - (t * h) • e)) (-(h * fderiv ℝ ψ (p - (s * h) • e) e)) s := fun s _ => by
            have hd1 := (hψ.differentiable (by simp) (p - (s * h) • e)).hasFDerivAt
            have hd2 : HasDerivAt (fun t : ℝ => p - (t * h) • e) (-(h • e)) s := by
              have h1 : HasDerivAt (fun t : ℝ => t * h) h s := by simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const h
              simpa [Pi.sub_apply] using! (hasDerivAt_const s p).sub (h1.smul_const e)
            have hC := hd1.comp_hasDerivAt s hd2
            rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul, smul_eq_mul] at hC; exact hC
          have hC1 : Continuous (fun s : ℝ => -(h * fderiv ℝ ψ (p - (s * h) • e) e)) :=
            (continuous_const.mul (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).neg
          have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hL (hC1.intervalIntegrable 0 1)
          simp only [one_mul, zero_mul, zero_smul, sub_zero] at h1
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
          exact (div_eq_iff hhNe).mpr (by linarith only [h1])
        have hSubI : IntervalIntegrable (fun s : ℝ => fderiv ℝ ψ (p - (s * h) • e) e) volume 0 1 :=
          (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const))).intervalIntegrable 0 1
        rw [hFTC1, show -(∫ s in (0 : ℝ)..1, fderiv ℝ ψ (p - (s * h) • e) e) + fderiv ℝ ψ p e =
            ∫ s in (0 : ℝ)..1, (fderiv ℝ ψ p e - fderiv ℝ ψ (p - (s * h) • e) e) by
          rw [intervalIntegral.integral_sub intervalIntegrable_const hSubI]
          simp; ring]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hDiffBd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |fderiv ℝ ψ p e - fderiv ℝ ψ (p - (s * h) • e) e| ≤ B₂ * |h| := by
          have hL2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun τ : ℝ => fderiv ℝ ψ (p - (τ * (s * h)) • e) e)
                (-((s * h) * fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e)) t := fun t _ => by
            have hd1 := (hψeCD2.differentiable (by norm_num) (p - (t * (s * h)) • e)).hasFDerivAt
            have hd2 : HasDerivAt (fun τ : ℝ => p - (τ * (s * h)) • e) (-((s * h) • e)) t := by
              have h1 : HasDerivAt (fun τ : ℝ => τ * (s * h)) (s * h) t := by
                simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (s * h)
              simpa [Pi.sub_apply] using! (hasDerivAt_const t p).sub (h1.smul_const e)
            have hC := hd1.comp_hasDerivAt t hd2
            rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul, smul_eq_mul] at hC; exact hC
          have hC2 : Continuous (fun t : ℝ => -((s * h) * fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e)) :=
            (continuous_const.mul (hψ2Cont.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).neg
          have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hL2 (hC2.intervalIntegrable 0 1)
          simp only [one_mul, zero_mul, zero_smul, sub_zero] at h2
          rw [abs_sub_comm, ← h2]
          refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
          have hLe := intervalIntegral.integral_mono_on zero_le_one (hC2.abs.intervalIntegrable 0 1)
            (intervalIntegrable_const (μ := volume) (c := B₂ * |h|)) fun t _ => by
            rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hs.1]
            calc s * |h| * |fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e|
                ≤ 1 * |h| * B₂ := mul_le_mul (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h)) (hψ2Bd _) (abs_nonneg _) (by positivity)
              _ = B₂ * |h| := by ring
          simpa using hLe
        have hLe := intervalIntegral.integral_mono_on zero_le_one
          ((continuous_const.sub (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).abs.intervalIntegrable 0 1)
          (intervalIntegrable_const (μ := volume) (c := B₂ * |h|)) hDiffBd
        simpa using hLe
      -- Uniform bound on `|f|` on `Metric.closedBall p₀ (R / 2)` (which contains `K` and `K + h_n e` for small `h_n`!):
      have hClosU : Metric.closedBall p₀ (R / 2) ⊆ Ω := hClosSub.trans' (Metric.closedBall_subset_closedBall (by linarith only [hR]))
      obtain ⟨M_f0, hMf0⟩ := ((isCompact_closedBall p₀ (R / 2)).image_of_continuousOn (hfCont.mono hClosU).norm).bddAbove
      let Bf : ℝ := max M_f0 0
      have hBfNN : 0 ≤ Bf := le_max_right M_f0 0
      -- Show `I_n → -(∫ f * ∂_e ψ)`:
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hTend0 : Tendsto (fun n => h_seq (φ n)) atTop (𝓝 0) := hhTend.comp hφMono.tendsto_atTop
      rw [Metric.tendsto_atTop] at hTend0
      let η : ℝ := min δ_K (ε / (2 * (Bf + 1) * (B₂ + 1) * (volume.real (Metric.closedBall p₀ (R / 2)) + 1)))
      have hηPos : 0 < η := lt_min hδKPos (div_pos hε (by positivity))
      obtain ⟨N, hN⟩ := hTend0 η hηPos
      refine ⟨N, fun n hn => ?_⟩
      have hhnLt : h_seq (φ n) < η := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhPos _)] using hN n hn
      have hhnLeδK : h_seq (φ n) ≤ δ_K := (hhnLt.trans_le (min_le_left _ _)).le
      -- Discrete IBP by translation invariance:
      have hIBP : (∫ p : ℝ × ℝ, ((f (p + h_seq (φ n) • e) - f p) / h_seq (φ n)) * ψ p) =
          ∫ p : ℝ × ℝ, f p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n)) := by
        have hShiftSubK : ∀ p ∈ K, p + h_seq (φ n) • e ∈ Ω := fun p hp =>
          hΩ₀Sub (hUSubΩ₀ (hKPad p hp (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hhPos _), heNorm, mul_one]; exact hhnLeδK)))
        have hI1 : Integrable (fun p => f (p + h_seq (φ n) • e) * ψ p) volume := by
          have hOn : IntegrableOn (fun p => f (p + h_seq (φ n) • e) * ψ p) K :=
            ((hfCont.comp (continuousOn_id.add continuousOn_const) hShiftSubK).mul hψC.continuousOn).integrableOn_compact hKComp
          refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
          by_cases hp : p ∈ K; · rw [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
        have hI2 : Integrable (fun p => f p * ψ p) volume := by
          have hOn : IntegrableOn (fun p => f p * ψ p) K :=
            ((hfCont.mono (hSub.trans (hUSubΩ₀.trans hΩ₀Sub))).mul hψC.continuousOn).integrableOn_compact hKComp
          refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
          by_cases hp : p ∈ K; · rw [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
        have hI1' : Integrable (fun p => f p * ψ (p - h_seq (φ n) • e)) volume := by
          have h := hI1.comp_sub_right (h_seq (φ n) • e)
          simpa only [sub_add_cancel] using h
        have hEq1 : (fun p => ((f (p + h_seq (φ n) • e) - f p) / h_seq (φ n)) * ψ p) =
            fun p => (h_seq (φ n))⁻¹ * (f (p + h_seq (φ n) • e) * ψ p - f p * ψ p) := funext fun p => by ring
        have hEq2 : (fun p => f p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n))) =
            fun p => (h_seq (φ n))⁻¹ * (f p * ψ (p - h_seq (φ n) • e) - f p * ψ p) := funext fun p => by ring
        rw [hEq1, hEq2, integral_const_mul, integral_const_mul, integral_sub hI1 hI2, integral_sub hI1' hI2]
        congr 2
        have hTr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
          (fun p : ℝ × ℝ => f (p + h_seq (φ n) • e) * ψ p) (h_seq (φ n) • e)
        simpa only [sub_add_cancel] using hTr.symm
      rw [Real.dist_eq, hIBP, sub_neg_eq_add]
      -- Both integrands vanish outside `Metric.closedBall p₀ (R / 2)`!
      let B_R := Metric.closedBall p₀ (R / 2)
      have hSupp1 : ∀ p ∉ B_R, f p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n)) = 0 := fun p hp => by
        have h1 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (Metric.ball_subset_closedBall (hSub h))
        have h2 : ψ (p - h_seq (φ n) • e) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
          apply hp; refine Metric.ball_subset_closedBall (hKPad _ h ?_)
          rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
            abs_of_pos (hhPos _), heNorm, mul_one]; exact hhnLeδK
        rw [h1, h2]; simp
      have hSupp2 : ∀ p ∉ B_R, f p * fderiv ℝ ψ p e = 0 := fun p hp => by
        have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hp (Metric.ball_subset_closedBall (hSub (tsupport_fderiv_subset ℝ h)))
        rw [h0]; simp
      rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hSupp1).symm,
        (setIntegral_eq_integral_of_forall_compl_eq_zero hSupp2).symm]
      have hJ1 : IntegrableOn (fun p => f p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n))) B_R :=
        ((hfCont.mono hClosU).mul (((hψC.comp (continuous_id.sub continuous_const)).sub hψC).div_const _).continuousOn).integrableOn_compact
          (isCompact_closedBall p₀ (R / 2))
      have hJ2 : IntegrableOn (fun p => f p * fderiv ℝ ψ p e) B_R :=
        ((hfCont.mono hClosU).mul hψeC.continuousOn).integrableOn_compact (isCompact_closedBall p₀ (R / 2))
      rw [← integral_add hJ1 hJ2, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_lt ?_
      have hLe : (∫ p in B_R, ‖f p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n)) + f p * fderiv ℝ ψ p e‖) ≤
          ∫ _p in B_R, Bf * (B₂ * h_seq (φ n)) :=
        setIntegral_mono_on (hJ1.add hJ2).norm (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne)
          measurableSet_closedBall fun p hp => by
            rw [← mul_add, Real.norm_eq_abs, abs_mul]
            have hfB : |f p| ≤ Bf := (hMf0 ⟨p, hp, rfl⟩).trans (le_max_left _ _)
            have hT := hTaylor (h_seq (φ n)) (hhPos _).ne' p
            rw [abs_of_pos (hhPos _)] at hT
            exact mul_le_mul hfB hT (abs_nonneg _) hBfNN
      rw [setIntegral_const, smul_eq_mul] at hLe
      have hVolBR : 0 ≤ volume.real B_R := MeasureTheory.measureReal_nonneg
      have hBound : volume.real B_R * (Bf * (B₂ * h_seq (φ n))) < ε := by
        have h1 : h_seq (φ n) < ε / (2 * (Bf + 1) * (B₂ + 1) * (volume.real B_R + 1)) :=
          hhnLt.trans_le (min_le_right _ _)
        have h2 : volume.real B_R * (Bf * B₂) ≤ (Bf + 1) * (B₂ + 1) * (volume.real B_R + 1) := by
          nlinarith only [hVolBR, hBfNN, hB₂NN]
        have h3 : volume.real B_R * (Bf * (B₂ * h_seq (φ n))) = (volume.real B_R * (Bf * B₂)) * h_seq (φ n) := by ring
        rw [h3]
        have h4 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (Bf + 1) * (B₂ + 1) * (volume.real B_R + 1))
        have h5 : (Bf + 1) * (B₂ + 1) * (volume.real B_R + 1) *
            (ε / (2 * (Bf + 1) * (B₂ + 1) * (volume.real B_R + 1))) = ε / 2 := by
          field_simp [(by positivity : (Bf + 1) ≠ 0), (by positivity : (B₂ + 1) ≠ 0),
            (by positivity : (volume.real B_R + 1) ≠ 0)]
        rw [h5] at h4
        have h6 : (volume.real B_R * (Bf * B₂)) * h_seq (φ n) ≤
            ((Bf + 1) * (B₂ + 1) * (volume.real B_R + 1)) * h_seq (φ n) :=
          mul_le_mul_of_nonneg_right h2 (hhPos _).le
        linarith only [h6, h4, hε]
      exact hLe.trans_lt hBound
    exact tendsto_nhds_unique hLimL hLimR
  have hgetCont : ContinuousOn g_et U := hContOfHold hgetHold
  have hgeyCont : ContinuousOn g_ey U := hContOfHold hgeyHold
  refine ⟨hCSNN, g_et, g_ey, hgetCont, hgeyCont, fun p hp => ⟨hgetBd p hp, hgeyBd p hp⟩,
    fun p hp q hq => ⟨hgetHold p hp q hq, hgeyHold p hp q hq⟩, fun ψ hψ hComp hSub => ?_⟩
  have hwtCont : ContinuousOn (fun p => fderiv ℝ w p (1, 0)) Ω :=
    ((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
  have hwyCont : ContinuousOn (fun p => fderiv ℝ w p (0, 1)) Ω :=
    ((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
  constructor
  · refine hWeakLim hwtCont hgetCont (fun ε hε => ?_) hψ hComp hSub
    obtain ⟨N, hN⟩ := hgetUnif ε hε
    exact ⟨N, fun n hn p hp => hN (φ₂ n) (hn.trans (hφ₂Mono.id_le n)) p hp⟩
  · exact hWeakLim hwyCont hgeyCont hgeyUnif hψ hComp hSub

/-- **Difference-Quotient `C^{2, α/2}` Schauder Upgrade**: for a `C^{1, α}` solution `w` of
`div(diag(1, a) ∇w) = div(f₁, f₂)` on `Ω ⊇ closedBall p₀ R` with `C^{1, α}` coefficients `a, f₁, f₂`,
`w` is classically `C²` on `Metric.ball p₀ (R / 2)` and both first partials `w_t, w_y` are `C^{1, α/2}`
on `Metric.ball p₀ (R / 2)` with explicit uniform quantitative bound `C_S` on all four second partials
`w_tt, w_ty, w_yt, w_yy` and their `C^{0, α/2}` seminorms! -/
theorem schauder_diffQuotient_C2_step {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {R lam Lam α M_a H_a0 H_a M_f H_f M_w H_w : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hαPos : 0 < α) (hαLt : α < 2)
    (hMa : 0 ≤ M_a) (hHa0 : 0 ≤ H_a0) (hHa : 0 ≤ H_a) (hMf : 0 ≤ M_f) (hHf : 0 ≤ H_f)
    (hMw : 0 ≤ M_w) (hHw : 0 ≤ H_w)
    (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    {a f₁ f₂ w : ℝ × ℝ → ℝ}
    (haCD1 : ContDiffOn ℝ 1 a Ω) (hf₁CD1 : ContDiffOn ℝ 1 f₁ Ω)
    (hf₂CD1 : ContDiffOn ℝ 1 f₂ Ω) (hwCD1 : ContDiffOn ℝ 1 w Ω)
    (haGe : ∀ p ∈ Ω, lam ≤ a p) (haLe : ∀ p ∈ Ω, a p ≤ Lam)
    (haHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |a p - a q| ≤ H_a0 * dist p q ^ α)
    (haDerBd : ∀ p ∈ Ω, |fderiv ℝ a p (1, 0)| ≤ M_a ∧ |fderiv ℝ a p (0, 1)| ≤ M_a)
    (haDerHold : ∀ p ∈ Ω, ∀ q ∈ Ω,
      |fderiv ℝ a p (1, 0) - fderiv ℝ a q (1, 0)| ≤ H_a * dist p q ^ α ∧
      |fderiv ℝ a p (0, 1) - fderiv ℝ a q (0, 1)| ≤ H_a * dist p q ^ α)
    (hf₁DerBd : ∀ p ∈ Ω, |fderiv ℝ f₁ p (1, 0)| ≤ M_f ∧ |fderiv ℝ f₁ p (0, 1)| ≤ M_f)
    (hf₁DerHold : ∀ p ∈ Ω, ∀ q ∈ Ω,
      |fderiv ℝ f₁ p (1, 0) - fderiv ℝ f₁ q (1, 0)| ≤ H_f * dist p q ^ α ∧
      |fderiv ℝ f₁ p (0, 1) - fderiv ℝ f₁ q (0, 1)| ≤ H_f * dist p q ^ α)
    (hf₂DerBd : ∀ p ∈ Ω, |fderiv ℝ f₂ p (1, 0)| ≤ M_f ∧ |fderiv ℝ f₂ p (0, 1)| ≤ M_f)
    (hf₂DerHold : ∀ p ∈ Ω, ∀ q ∈ Ω,
      |fderiv ℝ f₂ p (1, 0) - fderiv ℝ f₂ q (1, 0)| ≤ H_f * dist p q ^ α ∧
      |fderiv ℝ f₂ p (0, 1) - fderiv ℝ f₂ q (0, 1)| ≤ H_f * dist p q ^ α)
    (hwDerBd : ∀ p ∈ Ω, |fderiv ℝ w p (1, 0)| ≤ M_w ∧ |fderiv ℝ w p (0, 1)| ≤ M_w)
    (hwDerHold : ∀ p ∈ Ω, ∀ q ∈ Ω,
      |fderiv ℝ w p (1, 0) - fderiv ℝ w q (1, 0)| ≤ H_w * dist p q ^ α ∧
      |fderiv ℝ w p (0, 1) - fderiv ℝ w q (0, 1)| ≤ H_w * dist p q ^ α)
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w
      (fun p => fderiv ℝ w p (1, 0)) (fun p => fderiv ℝ w p (0, 1))) :
    let H_rhs : ℝ := H_f + M_a * H_w + H_a * M_w
    let E_dq : ℝ :=
      (80 * max 1 Lam / min 1 lam) * 16 * M_w ^ 2 +
      (4 * (1 + lam⁻¹) / min 1 lam) * ((1 / 4 : ℝ) * R ^ 2 * (M_f ^ 2 + (M_f + M_a * M_w) ^ 2))
    let C_S : ℝ := schauderConst lam Lam α H_a0 H_rhs (R / 8) E_dq
    let w_t : ℝ × ℝ → ℝ := fun p => fderiv ℝ w p (1, 0)
    let w_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ w p (0, 1)
    0 ≤ C_S ∧
    ContDiffOn ℝ 2 w (Metric.ball p₀ (R / 2)) ∧
    ContDiffOn ℝ 1 w_t (Metric.ball p₀ (R / 2)) ∧
    ContDiffOn ℝ 1 w_y (Metric.ball p₀ (R / 2)) ∧
    (∀ p ∈ Metric.ball p₀ (R / 2),
      |fderiv ℝ w_t p (1, 0)| ≤ C_S ∧ |fderiv ℝ w_t p (0, 1)| ≤ C_S ∧
      |fderiv ℝ w_y p (1, 0)| ≤ C_S ∧ |fderiv ℝ w_y p (0, 1)| ≤ C_S) ∧
    (∀ p ∈ Metric.ball p₀ (R / 2), ∀ q ∈ Metric.ball p₀ (R / 2),
      |fderiv ℝ w_t p (1, 0) - fderiv ℝ w_t q (1, 0)| ≤ C_S * dist p q ^ (α / 2) ∧
      |fderiv ℝ w_t p (0, 1) - fderiv ℝ w_t q (0, 1)| ≤ C_S * dist p q ^ (α / 2) ∧
      |fderiv ℝ w_y p (1, 0) - fderiv ℝ w_y q (1, 0)| ≤ C_S * dist p q ^ (α / 2) ∧
      |fderiv ℝ w_y p (0, 1) - fderiv ℝ w_y q (0, 1)| ≤ C_S * dist p q ^ (α / 2)) := by
  intro H_rhs E_dq C_S w_t w_y
  obtain ⟨hCSNN, g_tt, g_ty, hgttC, hgtyC, hSup1, hHold1, hWeak1⟩ :=
    schauder_diffQuotient_dir hΩ hR hlam hLam hαPos hαLt hMa hHa0 hHa hMf hHf hMw hHw
      hClosSub haCD1 hf₁CD1 hf₂CD1 hwCD1 haGe haLe haHold (Or.inl rfl)
      (fun p hp => (haDerBd p hp).1) (fun p hp q hq => (haDerHold p hp q hq).1)
      (fun p hp => (hf₁DerBd p hp).1) (fun p hp q hq => (hf₁DerHold p hp q hq).1)
      (fun p hp => (hf₂DerBd p hp).1) (fun p hp q hq => (hf₂DerHold p hp q hq).1)
      hwDerBd hwDerHold hPDE
  obtain ⟨_, g_yt, g_yy, hgytC, hgyyC, hSup2, hHold2, hWeak2⟩ :=
    schauder_diffQuotient_dir hΩ hR hlam hLam hαPos hαLt hMa hHa0 hHa hMf hHf hMw hHw
      hClosSub haCD1 hf₁CD1 hf₂CD1 hwCD1 haGe haLe haHold (Or.inr rfl)
      (fun p hp => (haDerBd p hp).2) (fun p hp q hq => (haDerHold p hp q hq).2)
      (fun p hp => (hf₁DerBd p hp).2) (fun p hp q hq => (hf₁DerHold p hp q hq).2)
      (fun p hp => (hf₂DerBd p hp).2) (fun p hp q hq => (hf₂DerHold p hp q hq).2)
      hwDerBd hwDerHold hPDE
  let U : Set (ℝ × ℝ) := Metric.ball p₀ (R / 2)
  have hUsubΩ : U ⊆ Ω := (Metric.ball_subset_ball (by linarith only [hR])).trans (Metric.ball_subset_closedBall.trans hClosSub)
  have hwtCont : ContinuousOn w_t U :=
    (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hUsubΩ).clm_apply continuousOn_const)
  have hwyCont : ContinuousOn w_y U :=
    (((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hUsubΩ).clm_apply continuousOn_const)
  obtain ⟨hwtCD1, hwtFD⟩ := contDiffOn_one_of_weak_continuous_partials Metric.isOpen_ball
    hwtCont hgttC hgytC (fun ψ h1 h2 h3 => (hWeak1 ψ h1 h2 h3).1) (fun ψ h1 h2 h3 => (hWeak2 ψ h1 h2 h3).1)
  obtain ⟨hwyCD1, hwyFD⟩ := contDiffOn_one_of_weak_continuous_partials Metric.isOpen_ball
    hwyCont hgtyC hgyyC (fun ψ h1 h2 h3 => (hWeak1 ψ h1 h2 h3).2) (fun ψ h1 h2 h3 => (hWeak2 ψ h1 h2 h3).2)
  have hwCD2 : ContDiffOn ℝ 2 w U := by
    change ContDiffOn ℝ ((1 : ℕ∞) + 1) w (Metric.ball p₀ (R / 2))
    rw [contDiffOn_succ_iff_fderivWithin Metric.isOpen_ball.uniqueDiffOn]
    refine ⟨(hwCD1.mono hUsubΩ).differentiableOn one_ne_zero, fun h => absurd h (by simp), ?_⟩
    have hEq : Set.EqOn (fderivWithin ℝ w U)
        (fun p => w_t p • ContinuousLinearMap.fst ℝ ℝ ℝ + w_y p • ContinuousLinearMap.snd ℝ ℝ ℝ) U := fun p hp => by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hp]
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      have hLin := (fderiv ℝ w p).map_add (u • ((1 : ℝ), (0 : ℝ))) (v • ((0 : ℝ), (1 : ℝ)))
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul] at hLin
      have hVec : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hVec, hLin]; simp [w_t, w_y, mul_comm]
    exact ((hwtCD1.smul contDiffOn_const).add (hwyCD1.smul contDiffOn_const)).congr hEq
  refine ⟨hCSNN, hwCD2, hwtCD1, hwyCD1, fun p hp => ?_, fun p hp q hq => ?_⟩
  · rw [(hwtFD p hp).2.1, (hwtFD p hp).2.2, (hwyFD p hp).2.1, (hwyFD p hp).2.2]
    exact ⟨(hSup1 p hp).1, (hSup2 p hp).1, (hSup1 p hp).2, (hSup2 p hp).2⟩
  · rw [(hwtFD p hp).2.1, (hwtFD q hq).2.1, (hwtFD p hp).2.2, (hwtFD q hq).2.2,
      (hwyFD p hp).2.1, (hwyFD q hq).2.1, (hwyFD p hp).2.2, (hwyFD q hq).2.2]
    exact ⟨(hHold1 p hp q hq).1, (hHold2 p hp q hq).1, (hHold1 p hp q hq).2, (hHold2 p hp q hq).2⟩

end

end AggarwalHuang


