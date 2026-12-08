import AggarwalHuang.CharacteristicGreenHolomorphic
import AggarwalHuang.ContinuumEdgeTaylor
import AggarwalHuang.TallRectangleEdgeCentering

/-!
# Section 10.4 Assembly: From Rank-Coordinate PDE & Prop 9.7 Bounds to Uniform Centered Airy Expansion

This module wires `exists_characteristic_holomorphic_slope` (`CharacteristicGreenHolomorphic.lean`,
Section 10.3) into the already-built Section 10.4 chain (`ContinuumCauchyTaylor`,
`ContinuumEdgeTaylor`, `ContinuumEdgeCharacteristic`, `ContinuumEdgeDensity`,
`ContinuumEdgeInversion`) to obtain **uniform** `(C, ε)` Airy edge expansion bounds depending
ONLY on the Section 9 quantitative constants (and independent of `L` or strict-slope regularization `δ`):

1. **Real-Symmetric Holomorphic Derivatives (`realPart_holomorphic_derivs`)**:
   If `F` is holomorphic on `ball (ξ_star : ℂ) R` and satisfies `F (star w) = star (F w)`, then
   `F_R(x) := (F (x : ℂ)).re` is `C^∞` on `(ξ_star - R, ξ_star + R)` with
   `iteratedDeriv k F (x : ℂ) = (iteratedDeriv k F_R x : ℂ)` for `k = 0, 1, 2, 3`, and quantitative
   bounds from `characteristicCauchy_iteratedDeriv_bound`.
2. **Smoothness & Quantitative Taylor Bounds for the Edge Curve `γ` (Lemma 10.7 `gamma123`)**:
   From `F_R(ξ_edge t) = γ'(t)` and two-sided concavity `-B₁ (t - s) ≤ γ'(t) - γ'(s) ≤ -B₀ (t - s)`
   (`0 < B₀ ≤ B₁`), we deduce WITHOUT assuming `γ ∈ C²` a priori:
   - `F_R'(ξ_edge t) = -(t - t₀)⁻¹` on a neighborhood of `t = 1/2`,
   - `ξ_edge` is the `C^∞` inverse of `ξ ↦ t₀ - (F_R' ξ)⁻¹`,
   - `γ` is `C³` near `t = 1/2` with `-B₁ ≤ γ''(t) ≤ -B₀`, `|γ'''(t)| ≤ V_unif`, and
     `F''(ξ_edge t) = -((t - t₀)³ γ''(t))⁻¹`.
3. **Uniform Square-Root Density & Cumulative Mass Estimates (Lemma 10.8 `rhoxtgamma` & (10.55))**:
   Applying `characteristicCauchy_quadratic_remainder`, `characteristic_quadratic_of_taylor`,
   `density_estimate_of_characteristic`, and `cumulativeEdgeMass_error_of_density` with uniform
   constants depending ONLY on the Section 9 parameters.
4. **Uniform Inversion (`continuumEdgeExpansion_uniform_of_cumulativeMass` &
   `centeredEdgeExpansion_of_section9_bounds`)**:
   Produces explicit uniform `C > 1` and `ε ∈ Ioo 0 (1/4)` (independent of the specific curve `G`
   within the Section 9 parameter class) and `a, b ∈ [-C, C]`, `c ∈ [C⁻¹, C]` satisfying the
   exact `HasCenteredTallEdge` inequality!
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Complex
open SixVertexJams.Brownian
open scoped Topology ENNReal NNReal Interval

noncomputable section

/-! ### Part 1: Real-Symmetric Holomorphic Functions and Cauchy Derivative Bounds -/

/-- If `F` is holomorphic on `ball (ξ₀ : ℂ) R` and real-symmetric (`F (star w) = star (F w)`),
then `F` is real-valued on the real diameter `(ξ₀ - R, ξ₀ + R)`, its real restriction
`F_R x := (F (x : ℂ)).re` is `C^∞` on `(ξ₀ - R, ξ₀ + R)`, and its real derivatives match
the complex derivatives of `F`. -/
lemma realPart_holomorphic_derivs {F : ℂ → ℂ} {ξ₀ R : ℝ} (hR : 0 < R)
    (hFDiff : DifferentiableOn ℂ F (Metric.ball (ξ₀ : ℂ) R))
    (hFSymm : ∀ w ∈ Metric.ball (ξ₀ : ℂ) R, F (star w) = star (F w)) :
    let F_R : ℝ → ℝ := fun x => (F (x : ℂ)).re
    (∀ x ∈ Ioo (ξ₀ - R) (ξ₀ + R), F (x : ℂ) = (F_R x : ℂ)) ∧
    ContDiffOn ℝ ⊤ F_R (Ioo (ξ₀ - R) (ξ₀ + R)) ∧
    (∀ x ∈ Ioo (ξ₀ - R) (ξ₀ + R), HasDerivAt F_R (deriv F (x : ℂ)).re x ∧ deriv F (x : ℂ) = ((deriv F_R x : ℝ) : ℂ)) ∧
    (∀ x ∈ Ioo (ξ₀ - R) (ξ₀ + R),
      HasDerivAt (deriv F_R) (iteratedDeriv 2 F (x : ℂ)).re x ∧
      iteratedDeriv 2 F (x : ℂ) = ((iteratedDeriv 2 F_R x : ℝ) : ℂ)) ∧
    (∀ x ∈ Ioo (ξ₀ - R) (ξ₀ + R),
      HasDerivAt (iteratedDeriv 2 F_R) (iteratedDeriv 3 F (x : ℂ)).re x ∧
      iteratedDeriv 3 F (x : ℂ) = ((iteratedDeriv 3 F_R x : ℝ) : ℂ)) := by
  intro F_R
  have hMemBall {x : ℝ} (hx : x ∈ Ioo (ξ₀ - R) (ξ₀ + R)) : (x : ℂ) ∈ Metric.ball (ξ₀ : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hRealVal (x : ℝ) (hx : x ∈ Ioo (ξ₀ - R) (ξ₀ + R)) : F (x : ℂ) = (F_R x : ℂ) := by
    have hS := hFSymm (x : ℂ) (hMemBall hx)
    simp only [Complex.star_def, Complex.conj_ofReal] at hS
    have hIm := congrArg Complex.im hS
    simp only [Complex.conj_im] at hIm
    have hIm0 : (F (x : ℂ)).im = 0 := by linarith
    exact Complex.ext rfl (by simp [hIm0])
  -- Helper: if `g` is holomorphic on `ball (ξ₀ : ℂ) R` and real on `Ioo (ξ₀ - R) (ξ₀ + R)`,
  -- then `deriv g` is also holomorphic on `ball (ξ₀ : ℂ) R` and real on `Ioo (ξ₀ - R) (ξ₀ + R)`!
  have hStep {g : ℂ → ℂ} (hgDiff : DifferentiableOn ℂ g (Metric.ball (ξ₀ : ℂ) R))
      (hgReal : ∀ x ∈ Ioo (ξ₀ - R) (ξ₀ + R), g (x : ℂ) = ((g (x : ℂ)).re : ℂ)) :
      DifferentiableOn ℂ (deriv g) (Metric.ball (ξ₀ : ℂ) R) ∧
      (∀ x ∈ Ioo (ξ₀ - R) (ξ₀ + R),
        HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) (deriv g (x : ℂ)).re x ∧
        deriv g (x : ℂ) = ((deriv (fun t : ℝ => (g (t : ℂ)).re) x : ℝ) : ℂ)) := by
    have hgAnal : AnalyticOnNhd ℂ g (Metric.ball (ξ₀ : ℂ) R) :=
      hgDiff.analyticOnNhd Metric.isOpen_ball
    have hDerivDiff : DifferentiableOn ℂ (deriv g) (Metric.ball (ξ₀ : ℂ) R) :=
      (hgAnal.deriv).differentiableOn
    refine ⟨hDerivDiff, fun x hx => ?_⟩
    have hgAt : HasDerivAt g (deriv g (x : ℂ)) (x : ℂ) :=
      (hgDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hMemBall hx))).hasDerivAt
    have hComp : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (x : ℂ)) x := by
      simpa using hgAt.comp_ofReal
    have hReD : HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) (deriv g (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hComp
    have hImD : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) (deriv g (x : ℂ)).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hComp
    have hImZero : (fun t : ℝ => (g (t : ℂ)).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [hgReal t ht, Complex.ofReal_im]
    have hImDeriv0 : (deriv g (x : ℂ)).im = 0 :=
      (hImD.congr_of_eventuallyEq hImZero.symm).unique (hasDerivAt_const x 0)
    exact ⟨hReD, Complex.ext (by simp [hReD.deriv]) (by simp [hImDeriv0])⟩
  have hAnal : AnalyticOnNhd ℂ F (Metric.ball (ξ₀ : ℂ) R) := hFDiff.analyticOnNhd Metric.isOpen_ball
  have hCDTop : ContDiffOn ℝ ⊤ F_R (Ioo (ξ₀ - R) (ξ₀ + R)) := by
    have hC : ContDiffOn ℝ ⊤ F (Metric.ball (ξ₀ : ℂ) R) :=
      (hAnal.contDiffOn Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
    exact Complex.reCLM.contDiff.comp_contDiffOn
      (hC.comp Complex.ofRealCLM.contDiff.contDiffOn fun x hx => hMemBall hx)
  obtain ⟨hD1Diff, hD1⟩ := hStep hFDiff hRealVal
  have hD1Real : ∀ x ∈ Ioo (ξ₀ - R) (ξ₀ + R), deriv F (x : ℂ) = ((deriv F (x : ℂ)).re : ℂ) := fun x hx => by
    rw [(hD1 x hx).2]; simp
  obtain ⟨hD2Diff, hD2⟩ := hStep hD1Diff hD1Real
  have hD2Real : ∀ x ∈ Ioo (ξ₀ - R) (ξ₀ + R), deriv (deriv F) (x : ℂ) = ((deriv (deriv F) (x : ℂ)).re : ℂ) := fun x hx => by
    rw [(hD2 x hx).2]; simp
  obtain ⟨_, hD3⟩ := hStep hD2Diff hD2Real
  have hF1Eq (x : ℝ) (hx : x ∈ Ioo (ξ₀ - R) (ξ₀ + R)) :
      deriv F_R =ᶠ[𝓝 x] fun t : ℝ => (deriv F (t : ℂ)).re := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (hD1 t ht).1.deriv
  have hF2Eq (x : ℝ) (hx : x ∈ Ioo (ξ₀ - R) (ξ₀ + R)) :
      iteratedDeriv 2 F_R =ᶠ[𝓝 x] fun t : ℝ => (deriv (deriv F) (t : ℂ)).re := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hD2 t ht).1.congr_of_eventuallyEq (hF1Eq t ht)).deriv
  refine ⟨hRealVal, hCDTop, hD1, ?_, ?_⟩
  · intro x hx
    have hIter2 : iteratedDeriv 2 F (x : ℂ) = deriv (deriv F) (x : ℂ) := by
      simp [iteratedDeriv_succ]
    rw [hIter2]
    have h1 := (hD2 x hx).1.congr_of_eventuallyEq (hF1Eq x hx)
    refine ⟨h1, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv]
    exact (hD2 x hx).2.trans (by rw [(hD2 x hx).1.deriv])
  · intro x hx
    have hIter3 : iteratedDeriv 3 F (x : ℂ) = deriv (deriv (deriv F)) (x : ℂ) := by
      simp [iteratedDeriv_succ]
    rw [hIter3]
    have h1 := (hD3 x hx).1.congr_of_eventuallyEq (hF2Eq x hx)
    refine ⟨h1, ?_⟩
    rw [iteratedDeriv_succ, h1.deriv]
    exact (hD3 x hx).2.trans (by rw [(hD3 x hx).1.deriv])

/-! ### Part 2: Lemma 10.7 (`gamma123`) — Smoothness & Quantitative `C³` Bounds for the Edge Curve `γ` -/

set_option maxHeartbeats 800000 in
/-- **Lemma 10.7 (`gamma123`)**:
If `γ` is `C¹` on `[t₁, t₂]` with two-sided concavity `-B₁ (t - s) ≤ γ'(t) - γ'(s) ≤ -B₀ (t - s)`
(`0 < B₀ ≤ B₁`), `t₀ < t₁`, `ξ_edge t := γ t - (t - t₀) γ' t`, and a holomorphic real-symmetric
function `F` on `ball (ξ_star : ℂ) R_disk` with `‖F‖ ≤ M_f` satisfies `F (ξ_edge t) = γ'(t)`
whenever `ξ_edge t ∈ (ξ_star - R_disk, ξ_star + R_disk)`, then on the subinterval
`I := {t ∈ Ioo t₁ t₂ | |ξ_edge t - ξ_star| < R_disk / 2}`:
1. `F_R'(ξ_edge t) = -(t - t₀)⁻¹` and `F_R''(ξ_edge t) > 0`,
2. `γ` is `C³` on `I` with `-B₁ ≤ γ''(t) ≤ -B₀` and `|γ'''(t)| ≤ V_unif`,
3. `deriv F (ξ_edge t : ℂ) = (-(t - t₀)⁻¹ : ℝ)` and
   `iteratedDeriv 2 F (ξ_edge t : ℂ) = (-((t - t₀) ^ 3 * γ''(t))⁻¹ : ℝ)`. -/
theorem edgeCurve_smooth_and_taylor_bounds
    {t₀ t₁ t₂ ξ_star R_disk M_f B₀ B₁ : ℝ} {γ γ₁ : ℝ → ℝ} {F : ℂ → ℂ}
    (ht : t₁ < t₂) (ht0 : t₀ < t₁) (hR : 0 < R_disk) (hMf : 0 ≤ M_f)
    (hB0 : 0 < B₀) (hB01 : B₀ ≤ B₁)
    (hγD : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (γ₁ t) t)
    (hConc : ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂, s ≤ t →
      -B₁ * (t - s) ≤ γ₁ t - γ₁ s ∧ γ₁ t - γ₁ s ≤ -B₀ * (t - s))
    (hFDiff : DifferentiableOn ℂ F (Metric.ball (ξ_star : ℂ) R_disk))
    (hFBound : ∀ w ∈ Metric.ball (ξ_star : ℂ) R_disk, ‖F w‖ ≤ M_f)
    (hFSymm : ∀ w ∈ Metric.ball (ξ_star : ℂ) R_disk, F (star w) = star (F w))
    (hEdgeId : ∀ t ∈ Icc t₁ t₂,
      ((γ t - (t - t₀) * γ₁ t : ℝ) : ℂ) ∈ Metric.ball (ξ_star : ℂ) R_disk →
      F ((γ t - (t - t₀) * γ₁ t : ℝ) : ℂ) = (γ₁ t : ℂ)) :
    let ξ_edge : ℝ → ℝ := fun t => γ t - (t - t₀) * γ₁ t
    let F_R : ℝ → ℝ := fun x => (F (x : ℂ)).re
    let V_unif : ℝ := 3 * B₁ / (t₁ - t₀) + 6 * M_f * (t₂ - t₀) ^ 4 * B₁ ^ 3 / (R_disk / 4) ^ 3
    ∀ t ∈ Ioo t₁ t₂, |ξ_edge t - ξ_star| < R_disk / 2 →
      HasDerivAt γ₁ (deriv γ₁ t) t ∧
      HasDerivAt (deriv γ₁) (deriv (deriv γ₁) t) t ∧
      (-B₁ ≤ deriv γ₁ t ∧ deriv γ₁ t ≤ -B₀) ∧
      |deriv (deriv γ₁) t| ≤ V_unif ∧
      deriv F (ξ_edge t : ℂ) = ((-(t - t₀)⁻¹ : ℝ) : ℂ) ∧
      iteratedDeriv 2 F (ξ_edge t : ℂ) = ((-((t - t₀) ^ 3 * deriv γ₁ t)⁻¹ : ℝ) : ℂ) := by
  intro ξ_edge F_R V_unif
  have hB1 : 0 < B₁ := hB0.trans_le hB01
  obtain ⟨hFReal, hFRTop, hFD1, hFD2, hFD3⟩ := realPart_holomorphic_derivs hR hFDiff hFSymm
  -- Step 1: Continuity and bi-Lipschitz bounds for `ξ_edge` on `[t₁, t₂]`
  have hγCont : ContinuousOn γ (Icc t₁ t₂) := fun r hr => (hγD r hr).continuousAt.continuousWithinAt
  have hγ₁Cont : ContinuousOn γ₁ (Icc t₁ t₂) := by
    intro t htM
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / B₁, div_pos hε hB1, fun s hs hDist => ?_⟩
    rw [Real.dist_eq] at hDist ⊢
    rcases le_total s t with hLe | hGe
    · obtain ⟨hLo, hHi⟩ := hConc s hs t htM hLe
      rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hLe)] at hDist
      have hAbs : |γ₁ s - γ₁ t| ≤ B₁ * (t - s) := by
        rw [abs_sub_comm, abs_of_nonpos (by nlinarith [hB0, hLe, hHi])]
        linarith only [hLo]
      exact hAbs.trans_lt ((lt_div_iff₀' hB1).mp hDist)
    · obtain ⟨hLo, hHi⟩ := hConc t htM s hs hGe
      rw [abs_of_nonneg (sub_nonneg.mpr hGe)] at hDist
      have hAbs : |γ₁ s - γ₁ t| ≤ B₁ * (s - t) := by
        rw [abs_of_nonpos (by nlinarith [hB0, hGe, hHi])]
        linarith only [hLo]
      exact hAbs.trans_lt ((lt_div_iff₀' hB1).mp hDist)
  have hξCont : ContinuousOn ξ_edge (Icc t₁ t₂) :=
    hγCont.sub ((continuousOn_id.sub continuousOn_const).mul hγ₁Cont)
  have hγQuad (t s : ℝ) (htM : t ∈ Icc t₁ t₂) (hsM : s ∈ Icc t₁ t₂) :
      |γ s - γ t - (s - t) * γ₁ t| ≤ B₁ * (s - t) ^ 2 := by
    rcases lt_trichotomy t s with hLt | rfl | hGt
    · have hSub : Icc t s ⊆ Icc t₁ t₂ := fun r hr => ⟨htM.1.trans hr.1, hr.2.trans hsM.2⟩
      obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope γ γ₁ hLt
        (hγCont.mono hSub) (fun r hr => hγD r (hSub (Ioo_subset_Icc_self hr)))
      have hEq : γ s - γ t - (s - t) * γ₁ t = (s - t) * (γ₁ c - γ₁ t) := by
        have h1 : γ s - γ t = (s - t) * γ₁ c := by
          have := (eq_div_iff (sub_ne_zero.mpr hLt.ne')).mp hSlope
          linarith only [this]
        linarith only [h1]
      rw [hEq, abs_mul, abs_of_pos (sub_pos.mpr hLt)]
      obtain ⟨hLo, hHi⟩ := hConc t htM c (hSub (Ioo_subset_Icc_self hc)) hc.1.le
      have hAbs : |γ₁ c - γ₁ t| ≤ B₁ * (s - t) := by
        rw [abs_of_nonpos (by nlinarith [hB0, hc.1, hHi])]
        nlinarith [hB0, hB01, hc.2, hLo]
      calc (s - t) * |γ₁ c - γ₁ t| ≤ (s - t) * (B₁ * (s - t)) := mul_le_mul_of_nonneg_left hAbs (sub_nonneg.mpr hLt.le)
        _ = B₁ * (s - t) ^ 2 := by ring
    · simp
    · have hSub : Icc s t ⊆ Icc t₁ t₂ := fun r hr => ⟨hsM.1.trans hr.1, hr.2.trans htM.2⟩
      obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope γ γ₁ hGt
        (hγCont.mono hSub) (fun r hr => hγD r (hSub (Ioo_subset_Icc_self hr)))
      have hEq : γ s - γ t - (s - t) * γ₁ t = (t - s) * (γ₁ t - γ₁ c) := by
        have h1 : γ t - γ s = (t - s) * γ₁ c := by
          have := (eq_div_iff (sub_ne_zero.mpr hGt.ne')).mp hSlope
          linarith only [this]
        linarith only [h1]
      rw [hEq, abs_mul, abs_of_pos (sub_pos.mpr hGt)]
      obtain ⟨hLo, hHi⟩ := hConc c (hSub (Ioo_subset_Icc_self hc)) t htM hc.2.le
      have hAbs : |γ₁ t - γ₁ c| ≤ B₁ * (t - s) := by
        rw [abs_of_nonpos (by nlinarith [hB0, hc.2, hHi])]
        nlinarith [hB0, hB01, hc.1, hLo]
      calc (t - s) * |γ₁ t - γ₁ c| ≤ (t - s) * (B₁ * (t - s)) := mul_le_mul_of_nonneg_left hAbs (sub_nonneg.mpr hGt.le)
        _ = B₁ * (s - t) ^ 2 := by ring
  -- Bi-Lipschitz bounds on `ξ_edge`: `B₀ (t₁ - t₀) (s - t) ≤ ξ_edge s - ξ_edge t ≤ B₁ (t₂ - t₀) (s - t)` for `t ≤ s`
  have hξBiLip (t s : ℝ) (htM : t ∈ Icc t₁ t₂) (hsM : s ∈ Icc t₁ t₂) (hle : t ≤ s) :
      B₀ * (t₁ - t₀) * (s - t) ≤ ξ_edge s - ξ_edge t ∧
      ξ_edge s - ξ_edge t ≤ B₁ * (t₂ - t₀) * (s - t) := by
    rcases hle.eq_or_lt with rfl | hLt
    · simp
    have hSub : Icc t s ⊆ Icc t₁ t₂ := fun r hr => ⟨htM.1.trans hr.1, hr.2.trans hsM.2⟩
    obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope γ γ₁ hLt
      (hγCont.mono hSub) (fun r hr => hγD r (hSub (Ioo_subset_Icc_self hr)))
    have hDiffγ : γ s - γ t = (s - t) * γ₁ c := by
      have := (eq_div_iff (sub_ne_zero.mpr hLt.ne')).mp hSlope; linarith only [this]
    have hγ₁cLo : γ₁ s ≤ γ₁ c := by
      have := (hConc c (hSub (Ioo_subset_Icc_self hc)) s hsM hc.2.le).2; nlinarith [hB0, hc.2]
    have hγ₁cHi : γ₁ c ≤ γ₁ t := by
      have := (hConc t htM c (hSub (Ioo_subset_Icc_self hc)) hc.1.le).2; nlinarith [hB0, hc.1]
    obtain ⟨hLo, hHi⟩ := hConc t htM s hsM hLt.le
    have hDecomp1 : ξ_edge s - ξ_edge t = (γ s - γ t - (s - t) * γ₁ s) + (t - t₀) * (γ₁ t - γ₁ s) := by
      dsimp only [ξ_edge]; ring
    have hDecomp2 : ξ_edge s - ξ_edge t = (γ s - γ t - (s - t) * γ₁ t) + (s - t₀) * (γ₁ t - γ₁ s) := by
      dsimp only [ξ_edge]; ring
    constructor
    · rw [hDecomp1, hDiffγ]
      have h1 : 0 ≤ (s - t) * γ₁ c - (s - t) * γ₁ s := by nlinarith [hLt, hγ₁cLo]
      have h2 : B₀ * (t₁ - t₀) * (s - t) ≤ (t - t₀) * (γ₁ t - γ₁ s) := by
        have ht1 : t₁ - t₀ ≤ t - t₀ := by linarith [htM.1]
        have hg : B₀ * (s - t) ≤ γ₁ t - γ₁ s := by linarith [hHi]
        nlinarith [hB0, ht0, hLt, ht1, hg]
      linarith only [h1, h2]
    · rw [hDecomp2, hDiffγ]
      have h1 : (s - t) * γ₁ c - (s - t) * γ₁ t ≤ 0 := by nlinarith [hLt, hγ₁cHi]
      have h2 : (s - t₀) * (γ₁ t - γ₁ s) ≤ B₁ * (t₂ - t₀) * (s - t) := by
        have hs2 : s - t₀ ≤ t₂ - t₀ := by linarith [hsM.2]
        have hg : γ₁ t - γ₁ s ≤ B₁ * (s - t) := by linarith [hLo]
        have hgt0 : 0 ≤ γ₁ t - γ₁ s := by nlinarith [hB0, hLt, hHi]
        nlinarith [hB0, hB01, ht0, ht, hLt, hs2, hg, hgt0]
      linarith only [h1, h2]
  -- Step 2: Prove `deriv F_R (ξ_edge t) = -(t - t₀)⁻¹` for every `t ∈ (t₁, t₂)` with `ξ_edge t ∈ (ξ_star - R_disk, ξ_star + R_disk)`!
  have hFRDerivEq (t : ℝ) (htIoo : t ∈ Ioo t₁ t₂) (hξMem : ξ_edge t ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk)) :
      deriv F_R (ξ_edge t) = -(t - t₀)⁻¹ := by
    have htIcc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self htIoo
    have hFRAt : HasDerivAt F_R (deriv F_R (ξ_edge t)) (ξ_edge t) := by
      have h1 := (hFD1 (ξ_edge t) hξMem).1
      exact h1.congr_deriv h1.deriv.symm
    have hξAt : ContinuousAt ξ_edge t := hξCont.continuousAt (Icc_mem_nhds htIoo.1 htIoo.2)
    have hMemNbhd : ∀ᶠ s in 𝓝 t, s ∈ Icc t₁ t₂ ∧ ξ_edge s ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk) :=
      Filter.inter_mem (Icc_mem_nhds htIoo.1 htIoo.2) (hξAt.preimage_mem_nhds (Ioo_mem_nhds hξMem.1 hξMem.2))
    -- Compute `deriv F_R (ξ_edge t)` along `s → t` (`s > t`):
    have hTend : Tendsto (fun s : ℝ => (F_R (ξ_edge s) - F_R (ξ_edge t)) / (ξ_edge s - ξ_edge t))
        (𝓝[>] t) (𝓝 (deriv F_R (ξ_edge t))) := by
      have hSlope : Tendsto (fun x : ℝ => (F_R x - F_R (ξ_edge t)) / (x - ξ_edge t))
          (𝓝[≠] (ξ_edge t)) (𝓝 (deriv F_R (ξ_edge t))) :=
        (hasDerivAt_iff_tendsto_slope.mp hFRAt).congr fun x => by simp [slope_def_field]
      refine hSlope.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hξAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds htIoo.1 htIoo.2), self_mem_nhdsWithin] with s hsIcc hsGt
      have hPos : 0 < ξ_edge s - ξ_edge t :=
        lt_of_lt_of_le (by have : 0 < t₁ - t₀ := sub_pos.mpr ht0; have : 0 < s - t := sub_pos.mpr hsGt.out; positivity)
          (hξBiLip t s htIcc hsIcc hsGt.out.le).1
      exact ne_of_gt (sub_pos.mp hPos)
    have hTendRHS : Tendsto (fun s : ℝ => (F_R (ξ_edge s) - F_R (ξ_edge t)) / (ξ_edge s - ξ_edge t))
        (𝓝[>] t) (𝓝 (-(t - t₀)⁻¹)) := by
      have hTarget : Tendsto (fun s : ℝ => (-(s - t₀) + (γ s - γ t - (s - t) * γ₁ t) / (γ₁ s - γ₁ t))⁻¹)
          (𝓝[>] t) (𝓝 (-(t - t₀)⁻¹)) := by
        have hErr0 : Tendsto (fun s : ℝ => (γ s - γ t - (s - t) * γ₁ t) / (γ₁ s - γ₁ t)) (𝓝[>] t) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by
            have h1 : Tendsto (fun s : ℝ => (B₁ / B₀) * (s - t)) (𝓝 t) (𝓝 ((B₁ / B₀) * (t - t))) :=
              (tendsto_const_nhds.mul (tendsto_id.sub tendsto_const_nhds))
            simpa using h1.mono_left nhdsWithin_le_nhds)
          filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds htIoo.1 htIoo.2), self_mem_nhdsWithin] with s hsIcc hsGt
          have hstPos : 0 < s - t := sub_pos.mpr hsGt.out
          rw [Real.norm_eq_abs, abs_div]
          have hDen : B₀ * (s - t) ≤ |γ₁ s - γ₁ t| := by
            have hHi := (hConc t htIcc s hsIcc hsGt.out.le).2
            rw [abs_of_nonpos (by nlinarith [hB0, hstPos, hHi])]; linarith only [hHi]
          have hNum := hγQuad t s htIcc hsIcc
          have hPosD : 0 < B₀ * (s - t) := mul_pos hB0 hstPos
          calc |γ s - γ t - (s - t) * γ₁ t| / |γ₁ s - γ₁ t|
              ≤ (B₁ * (s - t) ^ 2) / (B₀ * (s - t)) := div_le_div₀ (by positivity) hNum hPosD hDen
            _ = (B₁ / B₀) * (s - t) := by field_simp [hstPos.ne', hB0.ne']
        have hDenT : Tendsto (fun s : ℝ => -(s - t₀) + (γ s - γ t - (s - t) * γ₁ t) / (γ₁ s - γ₁ t))
            (𝓝[>] t) (𝓝 (-(t - t₀))) := by
          have h1 : Tendsto (fun s : ℝ => -(s - t₀)) (𝓝[>] t) (𝓝 (-(t - t₀))) :=
            ((tendsto_id.sub tendsto_const_nhds).neg).mono_left nhdsWithin_le_nhds
          simpa using h1.add hErr0
        have hNe0 : -(t - t₀) ≠ 0 := neg_ne_zero.mpr (by linarith [ht0, htIoo.1])
        have hInv := hDenT.inv₀ hNe0
        rwa [inv_neg] at hInv
      refine hTarget.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hMemNbhd, self_mem_nhdsWithin] with s ⟨hsIcc, hsξMem⟩ hsGt
      have hstPos : 0 < s - t := sub_pos.mpr hsGt.out
      have hBallS : (ξ_edge s : ℂ) ∈ Metric.ball (ξ_star : ℂ) R_disk := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hsξMem.1], by linarith [hsξMem.2]⟩
      have hBallT : (ξ_edge t : ℂ) ∈ Metric.ball (ξ_star : ℂ) R_disk := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hξMem.1], by linarith [hξMem.2]⟩
      have hFS : F_R (ξ_edge s) = γ₁ s := by dsimp only [F_R]; rw [hEdgeId s hsIcc hBallS]; simp
      have hFT : F_R (ξ_edge t) = γ₁ t := by dsimp only [F_R]; rw [hEdgeId t htIcc hBallT]; simp
      have hγ₁Ne : γ₁ s - γ₁ t ≠ 0 := by
        have hHi := (hConc t htIcc s hsIcc hsGt.out.le).2; linarith [mul_pos hB0 hstPos]
      have hξNe : ξ_edge s - ξ_edge t ≠ 0 := by
        have hPos := (hξBiLip t s htIcc hsIcc hsGt.out.le).1
        have : 0 < B₀ * (t₁ - t₀) * (s - t) := mul_pos (mul_pos hB0 (sub_pos.mpr ht0)) hstPos
        linarith only [hPos, this]
      have hDecomp : ξ_edge s - ξ_edge t = (γ s - γ t - (s - t) * γ₁ t) - (s - t₀) * (γ₁ s - γ₁ t) := by
        dsimp only [ξ_edge]; ring
      rw [hFS, hFT, hDecomp]
      field_simp [hγ₁Ne, hξNe]
      congr 1; ring
    exact tendsto_nhds_unique hTend hTendRHS
  -- Step 3: Local inverse of `Φ(ξ) := t₀ - (deriv F_R ξ)⁻¹` gives `HasDerivAt γ₁` & exact `γ₁'(s) = -((s - t₀)³ F_R''(ξ_edge s))⁻¹`
  -- at EVERY `s ∈ (t₁, t₂)` with `ξ_edge s ∈ (ξ_star - R_disk, ξ_star + R_disk)`!
  let Φ : ℝ → ℝ := fun x => t₀ - (deriv F_R x)⁻¹
  have hPointwiseC2 (s : ℝ) (hsIoo : s ∈ Ioo t₁ t₂) (hsξ : ξ_edge s ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk)) :
      HasDerivAt γ₁ (-((s - t₀) ^ 3 * iteratedDeriv 2 F_R (ξ_edge s))⁻¹) s ∧
      HasDerivAt ξ_edge (-(s - t₀) * deriv γ₁ s) s ∧
      (-B₁ ≤ deriv γ₁ s ∧ deriv γ₁ s ≤ -B₀) ∧
      iteratedDeriv 2 F_R (ξ_edge s) = -((s - t₀) ^ 3 * deriv γ₁ s)⁻¹ := by
    have hsIcc : s ∈ Icc t₁ t₂ := Ioo_subset_Icc_self hsIoo
    have hFR1Ne : deriv F_R (ξ_edge s) ≠ 0 := by
      rw [hFRDerivEq s hsIoo hsξ]; exact neg_ne_zero.mpr (inv_ne_zero (by linarith [ht0, hsIoo.1]))
    have hΦDeriv : HasDerivAt Φ (iteratedDeriv 2 F_R (ξ_edge s) / (deriv F_R (ξ_edge s)) ^ 2) (ξ_edge s) := by
      have hD2 := (hFD2 (ξ_edge s) hsξ).1
      have hEq2 : iteratedDeriv 2 F_R (ξ_edge s) = (iteratedDeriv 2 F (ξ_edge s : ℂ)).re := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hD2.deriv]
      rw [hEq2]
      have hInv := (hasDerivAt_inv hFR1Ne).comp (ξ_edge s) hD2
      convert (hasDerivAt_const (ξ_edge s) t₀).sub hInv using 1
      · rfl
      · ring
    have hξAt : ContinuousAt ξ_edge s := hξCont.continuousAt (Icc_mem_nhds hsIoo.1 hsIoo.2)
    have hΦLeftInv : ∀ᶠ u in 𝓝 s, Φ (ξ_edge u) = u := by
      filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2, hξAt.preimage_mem_nhds (Ioo_mem_nhds hsξ.1 hsξ.2)]
        with u huIoo huξ
      dsimp only [Φ]
      rw [hFRDerivEq u huIoo huξ, inv_neg, inv_inv]; ring
    have hΦ'Pos : 0 < iteratedDeriv 2 F_R (ξ_edge s) / (deriv F_R (ξ_edge s)) ^ 2 := by
      have hSlope : Tendsto (fun u : ℝ => (u - s) / (ξ_edge u - ξ_edge s))
          (𝓝[>] s) (𝓝 (iteratedDeriv 2 F_R (ξ_edge s) / (deriv F_R (ξ_edge s)) ^ 2)) := by
        have h1 : Tendsto (fun x : ℝ => (Φ x - Φ (ξ_edge s)) / (x - ξ_edge s))
            (𝓝[≠] (ξ_edge s)) (𝓝 (iteratedDeriv 2 F_R (ξ_edge s) / (deriv F_R (ξ_edge s)) ^ 2)) :=
          (hasDerivAt_iff_tendsto_slope.mp hΦDeriv).congr fun x => by simp [slope_def_field]
        have h2 : Tendsto ξ_edge (𝓝[>] s) (𝓝[≠] (ξ_edge s)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hξAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hsIoo.1 hsIoo.2), self_mem_nhdsWithin] with u huIcc huGt
          have hPos : 0 < ξ_edge u - ξ_edge s :=
            lt_of_lt_of_le (mul_pos (mul_pos hB0 (sub_pos.mpr ht0)) (sub_pos.mpr huGt.out))
              (hξBiLip s u hsIcc huIcc huGt.out.le).1
          exact ne_of_gt (sub_pos.mp hPos)
        refine (h1.comp h2).congr' ?_
        filter_upwards [nhdsWithin_le_nhds hΦLeftInv] with u huΦ
        simp [huΦ, hΦLeftInv.self_of_nhds]
      have hLow : (B₁ * (t₂ - t₀))⁻¹ ≤ iteratedDeriv 2 F_R (ξ_edge s) / (deriv F_R (ξ_edge s)) ^ 2 := by
        refine ge_of_tendsto hSlope ?_
        filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hsIoo.1 hsIoo.2), self_mem_nhdsWithin] with u huIcc huGt
        obtain ⟨hLo, hHi⟩ := hξBiLip s u hsIcc huIcc huGt.out.le
        have hsuPos : 0 < u - s := sub_pos.mpr huGt.out
        have hξPos : 0 < ξ_edge u - ξ_edge s := (mul_pos (mul_pos hB0 (sub_pos.mpr ht0)) hsuPos).trans_le hLo
        have hDenPos : 0 < B₁ * (t₂ - t₀) := mul_pos hB1 (by linarith)
        rw [inv_eq_one_div, div_le_div_iff₀ hDenPos hξPos]; linarith only [hHi]
      exact lt_of_lt_of_le (inv_pos.mpr (mul_pos hB1 (by linarith))) hLow
    have hξDeriv : HasDerivAt ξ_edge (iteratedDeriv 2 F_R (ξ_edge s) / (deriv F_R (ξ_edge s)) ^ 2)⁻¹ s :=
      HasDerivAt.of_local_left_inverse hξAt hΦDeriv hΦ'Pos.ne' hΦLeftInv
    have hγ₁Eq : γ₁ =ᶠ[𝓝 s] fun u => F_R (ξ_edge u) := by
      filter_upwards [Icc_mem_nhds hsIoo.1 hsIoo.2, hξAt.preimage_mem_nhds (Ioo_mem_nhds hsξ.1 hsξ.2)]
        with u huIcc huξ
      have hBallU : (ξ_edge u : ℂ) ∈ Metric.ball (ξ_star : ℂ) R_disk := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [huξ.1], by linarith [huξ.2]⟩
      dsimp only [F_R]; rw [hEdgeId u huIcc hBallU]; simp
    have hFRAt : HasDerivAt F_R (deriv F_R (ξ_edge s)) (ξ_edge s) := by
      have h1 := (hFD1 (ξ_edge s) hsξ).1; exact h1.congr_deriv h1.deriv.symm
    have hγ₁Deriv0 : HasDerivAt γ₁ (deriv F_R (ξ_edge s) * (iteratedDeriv 2 F_R (ξ_edge s) / (deriv F_R (ξ_edge s)) ^ 2)⁻¹) s :=
      (hFRAt.comp s hξDeriv).congr_of_eventuallyEq hγ₁Eq
    have hValEq : deriv F_R (ξ_edge s) * (iteratedDeriv 2 F_R (ξ_edge s) / (deriv F_R (ξ_edge s)) ^ 2)⁻¹ =
        -((s - t₀) ^ 3 * iteratedDeriv 2 F_R (ξ_edge s))⁻¹ := by
      have hFR2Ne : iteratedDeriv 2 F_R (ξ_edge s) ≠ 0 := fun h0 => by
        rw [h0, zero_div] at hΦ'Pos; exact lt_irrefl 0 hΦ'Pos
      rw [hFRDerivEq s hsIoo hsξ]
      have hs0 : s - t₀ ≠ 0 := by linarith [ht0, hsIoo.1]
      field_simp [hs0, hFR2Ne]
    have hγ₁D : HasDerivAt γ₁ (-((s - t₀) ^ 3 * iteratedDeriv 2 F_R (ξ_edge s))⁻¹) s :=
      hValEq ▸ hγ₁Deriv0
    have hγ₁D' : HasDerivAt γ₁ (deriv γ₁ s) s := hγ₁D.congr_deriv hγ₁D.deriv.symm
    have hγ₂Bnd : -B₁ ≤ deriv γ₁ s ∧ deriv γ₁ s ≤ -B₀ := by
      have hSl := (hasDerivAt_iff_tendsto_slope.mp hγ₁D').mono_left
        (nhdsWithin_mono s (show Set.Ioi s ⊆ {s}ᶜ from fun u hu => ne_of_gt hu))
      have hEv : ∀ᶠ u in 𝓝[>] s, -B₁ ≤ slope γ₁ s u ∧ slope γ₁ s u ≤ -B₀ := by
        filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hsIoo.1 hsIoo.2), self_mem_nhdsWithin] with u huIcc huGt
        obtain ⟨hLo, hHi⟩ := hConc s hsIcc u huIcc huGt.out.le
        rw [slope_def_field]
        have hPos : 0 < u - s := sub_pos.mpr huGt.out
        exact ⟨(le_div_iff₀ hPos).mpr hLo, (div_le_iff₀ hPos).mpr hHi⟩
      exact ⟨ge_of_tendsto hSl (hEv.mono fun _ h => h.1), le_of_tendsto hSl (hEv.mono fun _ h => h.2)⟩
    have hFR2Val : iteratedDeriv 2 F_R (ξ_edge s) = -((s - t₀) ^ 3 * deriv γ₁ s)⁻¹ := by
      have hEq := hγ₁D.deriv
      have hs0 : s - t₀ ≠ 0 := by linarith [ht0, hsIoo.1]
      have hFR2Ne : iteratedDeriv 2 F_R (ξ_edge s) ≠ 0 := fun h0 => by
        rw [h0, zero_div] at hΦ'Pos; exact lt_irrefl 0 hΦ'Pos
      rw [hEq]; field_simp [hs0, hFR2Ne]
    exact ⟨hγ₁D, characteristicEdge_derivative (hγD s hsIcc) hγ₁D', hγ₂Bnd, hFR2Val⟩
  -- Step 4: Specialize to `t` and differentiate `deriv γ₁ s = -((s - t₀)³ F_R''(ξ_edge s))⁻¹` to get `|γ'''(t)| ≤ V_unif`!
  intro t htIoo hξHalf
  have htIcc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self htIoo
  have hξMem : ξ_edge t ∈ Ioo (ξ_star - R_disk) (ξ_star + R_disk) := by
    rw [abs_lt] at hξHalf; exact ⟨by linarith, by linarith⟩
  have hξAt : ContinuousAt ξ_edge t := hξCont.continuousAt (Icc_mem_nhds htIoo.1 htIoo.2)
  obtain ⟨hγ₁D0, hξD, hγ₂Bnd, hFR2Val⟩ := hPointwiseC2 t htIoo hξMem
  have hγ₁D : HasDerivAt γ₁ (deriv γ₁ t) t := hγ₁D0.congr_deriv hγ₁D0.deriv.symm
  have hγ₂Ne : deriv γ₁ t ≠ 0 := by linarith [hB0, hγ₂Bnd.2]
  have hγ₂Neg : deriv γ₁ t < 0 := by linarith [hB0, hγ₂Bnd.2]
  have hFD1Val : deriv F (ξ_edge t : ℂ) = ((-(t - t₀)⁻¹ : ℝ) : ℂ) := by
    rw [(hFD1 (ξ_edge t) hξMem).2, hFRDerivEq t htIoo hξMem]
  have hFD2Val : iteratedDeriv 2 F (ξ_edge t : ℂ) = ((-((t - t₀) ^ 3 * deriv γ₁ t)⁻¹ : ℝ) : ℂ) := by
    rw [(hFD2 (ξ_edge t) hξMem).2, hFR2Val]
  have hRel2 : (fun s => deriv γ₁ s) =ᶠ[𝓝 t] fun s => -((s - t₀) ^ 3 * iteratedDeriv 2 F_R (ξ_edge s))⁻¹ := by
    filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2, hξAt.preimage_mem_nhds (Ioo_mem_nhds hξMem.1 hξMem.2)]
      with s hsIoo hsξ
    exact (hPointwiseC2 s hsIoo hsξ).1.deriv
  have hD3_FR : HasDerivAt (iteratedDeriv 2 F_R) (iteratedDeriv 3 F_R (ξ_edge t)) (ξ_edge t) := by
    have h1 := (hFD3 (ξ_edge t) hξMem).1
    have hEq3 : (iteratedDeriv 3 F (ξ_edge t : ℂ)).re = iteratedDeriv 3 F_R (ξ_edge t) := by
      rw [show iteratedDeriv 3 F_R = deriv (iteratedDeriv 2 F_R) from iteratedDeriv_succ]
      exact h1.deriv.symm
    exact h1.congr_deriv hEq3
  have hComp3 : HasDerivAt (fun s => iteratedDeriv 2 F_R (ξ_edge s))
      (iteratedDeriv 3 F_R (ξ_edge t) * (-(t - t₀) * deriv γ₁ t)) t := hD3_FR.comp t hξD
  have hPow3 : HasDerivAt (fun s => (s - t₀) ^ 3) (3 * (t - t₀) ^ 2) t := by
    convert (((hasDerivAt_id t).sub_const t₀).pow 3) using 1
    · rfl
    · norm_num
  have hProdD := hPow3.mul hComp3
  have hDenNe : (t - t₀) ^ 3 * iteratedDeriv 2 F_R (ξ_edge t) ≠ 0 := by
    rw [hFR2Val]
    have htPos : 0 < t - t₀ := by linarith [ht0, htIoo.1]
    have hEq : (t - t₀) ^ 3 * -((t - t₀) ^ 3 * deriv γ₁ t)⁻¹ = -(deriv γ₁ t)⁻¹ := by
      field_simp [htPos.ne', hγ₂Ne]
    rw [hEq]; exact neg_ne_zero.mpr (inv_ne_zero hγ₂Ne)
  have hInvD := ((hasDerivAt_inv hDenNe).comp t hProdD).neg
  have hγ₂D0 := hInvD.congr_of_eventuallyEq hRel2
  have hγ₂D : HasDerivAt (deriv γ₁) (deriv (deriv γ₁) t) t := hγ₂D0.congr_deriv hγ₂D0.deriv.symm
  have hγ₃Bnd : |deriv (deriv γ₁) t| ≤ V_unif := by
    have hEqγ₃ : deriv (deriv γ₁) t =
        (3 * (t - t₀) ^ 2 * iteratedDeriv 2 F_R (ξ_edge t) +
          (t - t₀) ^ 3 * (iteratedDeriv 3 F_R (ξ_edge t) * (-(t - t₀) * deriv γ₁ t))) /
        ((t - t₀) ^ 3 * iteratedDeriv 2 F_R (ξ_edge t)) ^ 2 := by
      rw [← (hInvD.congr_of_eventuallyEq hRel2).unique hγ₂D]
      ring
    -- Simplify using `(t - t₀)^3 * iteratedDeriv 2 F_R (ξ_edge t) = -(deriv γ₁ t)⁻¹`!
    have hDenSimp : (t - t₀) ^ 3 * iteratedDeriv 2 F_R (ξ_edge t) = -(deriv γ₁ t)⁻¹ := by
      rw [hFR2Val]; field_simp [(show 0 < t - t₀ by linarith [ht0, htIoo.1]).ne', hγ₂Ne]
    have hγ₃Simp : deriv (deriv γ₁) t =
        -(3 * deriv γ₁ t / (t - t₀)) - (t - t₀) ^ 4 * (deriv γ₁ t) ^ 3 * iteratedDeriv 3 F_R (ξ_edge t) := by
      rw [hEqγ₃, hDenSimp, hFR2Val]
      field_simp [(show 0 < t - t₀ by linarith [ht0, htIoo.1]).ne', hγ₂Ne]
      ring
    -- Cauchy bound on `|iteratedDeriv 3 F_R (ξ_edge t)|` using `closedBall (ξ_edge t : ℂ) (R_disk / 4) ⊆ ball (ξ_star : ℂ) R_disk`!
    let r_c : ℝ≥0 := ⟨R_disk / 4, by positivity⟩
    have hr_cPos : 0 < r_c := by change (0 : ℝ) < R_disk / 4; positivity
    have hCBSub : Metric.closedBall (ξ_edge t : ℂ) r_c ⊆ Metric.ball (ξ_star : ℂ) R_disk := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_eq_norm]
      have hDistξ : ‖(ξ_edge t : ℂ) - (ξ_star : ℂ)‖ < R_disk / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hξHalf
      have hTri : ‖w - (ξ_star : ℂ)‖ ≤ ‖w - (ξ_edge t : ℂ)‖ + ‖(ξ_edge t : ℂ) - (ξ_star : ℂ)‖ := by
        have hEq : w - (ξ_star : ℂ) = (w - (ξ_edge t : ℂ)) + ((ξ_edge t : ℂ) - (ξ_star : ℂ)) := by ring
        rw [hEq]; exact norm_add_le _ _
      have hrVal : (r_c : ℝ) = R_disk / 4 := rfl
      linarith only [hw, hDistξ, hTri, hrVal, hR]
    have hCauchy3 := characteristicCauchy_iteratedDeriv_bound hr_cPos
      (hFDiff.mono hCBSub) (fun w hw => hFBound w (hCBSub hw)) 3
    have hF3Norm : |iteratedDeriv 3 F_R (ξ_edge t)| ≤ 6 * M_f / (R_disk / 4) ^ 3 := by
      have h1 : ‖iteratedDeriv 3 F (ξ_edge t : ℂ)‖ = |iteratedDeriv 3 F_R (ξ_edge t)| := by
        rw [(hFD3 (ξ_edge t) hξMem).2, Complex.norm_real, Real.norm_eq_abs]
      rw [← h1]
      refine hCauchy3.trans_eq ?_
      change ((Nat.factorial 3 : ℝ) * M_f * ((R_disk / 4)⁻¹) ^ 3) = 6 * M_f / (R_disk / 4) ^ 3
      norm_num [Nat.factorial]
      field_simp [hR.ne']
    rw [hγ₃Simp]
    have htPos : 0 < t - t₀ := by linarith [ht0, htIoo.1]
    have hγ₂Abs : |deriv γ₁ t| ≤ B₁ := by rw [abs_of_neg hγ₂Neg]; linarith [hγ₂Bnd.1]
    have hTerm1 : |-(3 * deriv γ₁ t / (t - t₀))| ≤ 3 * B₁ / (t₁ - t₀) := by
      rw [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos htPos]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hγ₂Abs (by norm_num))
        (sub_pos.mpr ht0) (by linarith [htIoo.1])
    have hTerm2 : |(t - t₀) ^ 4 * (deriv γ₁ t) ^ 3 * iteratedDeriv 3 F_R (ξ_edge t)| ≤
        6 * M_f * (t₂ - t₀) ^ 4 * B₁ ^ 3 / (R_disk / 4) ^ 3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos htPos]
      have h1 : (t - t₀) ^ 4 ≤ (t₂ - t₀) ^ 4 := pow_le_pow_left₀ htPos.le (by linarith [htIoo.2]) 4
      have h2 : |deriv γ₁ t| ^ 3 ≤ B₁ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hγ₂Abs 3
      calc (t - t₀) ^ 4 * |deriv γ₁ t| ^ 3 * |iteratedDeriv 3 F_R (ξ_edge t)|
          ≤ (t₂ - t₀) ^ 4 * B₁ ^ 3 * (6 * M_f / (R_disk / 4) ^ 3) :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hF3Norm (abs_nonneg _) (by positivity)
        _ = 6 * M_f * (t₂ - t₀) ^ 4 * B₁ ^ 3 / (R_disk / 4) ^ 3 := by ring
    exact (abs_sub _ _).trans (add_le_add hTerm1 hTerm2)
  exact ⟨hγ₁D, hγ₂D, hγ₂Bnd, hγ₃Bnd, hFD1Val, hFD2Val⟩

/-! ### Part 3: Uniform Inversion of Cumulative Edge Mass -/

/-- **Uniform Inversion of (10.55)**:
Uniform version of `continuumEdgeExpansion_of_cumulativeMass` whose output radius `ε_unif ∈ Ioo 0 (1/4)`
and constant `C_unif > 1` depend ONLY on `(c_min, W₀, ε₀, K, V)` (NOT on the specific `c ≥ c_min`!). -/
theorem continuumEdgeExpansion_uniform_of_cumulativeMass
    {T G : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b c c_min W₀ ε₀ K V : ℝ}
    (hcMin : 0 < c_min) (hc : c_min ≤ c) (hW₀ : 0 < W₀) (hε₀ : 0 < ε₀) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hT : ∀ τ ∈ Icc (-ε₀) ε₀, Continuous (T τ))
    (hZero : ∀ τ ∈ Icc (-ε₀) ε₀, ∀ z > γ τ, T τ z = 0)
    (hG₀ : ∀ τ ∈ Icc (-ε₀) ε₀, G (1 / 2 + τ) 0 = γ τ)
    (hG : ∀ τ ∈ Icc (-ε₀) ε₀, ∀ y > 0, G (1 / 2 + τ) y = upperTailQuantile (T τ) y)
    (hMass : ∀ τ ∈ Icc (-ε₀) ε₀, ∀ w ∈ Icc 0 W₀,
      |T τ (γ τ - w) - continuumEdgeTailCoefficient c * w ^ (3 / 2 : ℝ)| ≤
        K * (|τ| * w ^ (3 / 2 : ℝ) + w ^ 2))
    (hTaylor : ∀ τ ∈ Icc (-ε₀) ε₀, |γ τ - (a + b * τ - c * τ ^ 2)| ≤ V * |τ| ^ 3) :
    let A_min : ℝ := continuumEdgeTailCoefficient c_min
    let d_min : ℝ := A_min / (4 * (K + 1))
    let W_min : ℝ := min W₀ (d_min ^ 2)
    let ε_unif : ℝ := min (1 / 8) (min ε₀ (min d_min (A_min / 2 * W_min ^ (3 / 2 : ℝ))))
    let C_unif : ℝ := V + K / A_min * (2 * localAiryDepth c_min + 4 / A_min) + 2
    ε_unif ∈ Ioo (0 : ℝ) (1 / 4) ∧ 1 < C_unif ∧
    ∀ τ ∈ Icc (-ε_unif) ε_unif, ∀ y ∈ Icc 0 ε_unif,
      |G (1 / 2 + τ) y - normalizedAiryProfile a b c τ y| ≤
        C_unif * (|τ| ^ 3 + |τ| * y ^ (2 / 3 : ℝ) + y) := by
  intro A_min d_min W_min ε_unif C_unif
  have hcPos : 0 < c := hcMin.trans_le hc
  have hAmin : 0 < A_min := continuumEdgeTailCoefficient_pos hcMin
  have hA : 0 < continuumEdgeTailCoefficient c := continuumEdgeTailCoefficient_pos hcPos
  have hAminLeA : A_min ≤ continuumEdgeTailCoefficient c := by
    unfold A_min continuumEdgeTailCoefficient
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num)) (by positivity)
  have hdMinPos : 0 < d_min := div_pos hAmin (mul_pos (by norm_num) (by linarith))
  have hWMinPos : 0 < W_min := lt_min hW₀ (sq_pos_of_pos hdMinPos)
  have hεUnifPos : 0 < ε_unif := lt_min (by norm_num) (lt_min hε₀ (lt_min hdMinPos
    (mul_pos (half_pos hAmin) (Real.rpow_pos_of_pos hWMinPos _))))
  have hεUnifLt : ε_unif < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hDepthMin0 : 0 ≤ localAiryDepth c_min := localAiryDepth_nonneg
  have hCUnifGt1 : 1 < C_unif := by
    dsimp only [C_unif]
    have hNon : 0 ≤ K / A_min * (2 * localAiryDepth c_min + 4 / A_min) := by positivity
    linarith only [hV, hNon]
  refine ⟨⟨hεUnifPos, hεUnifLt⟩, hCUnifGt1, ?_⟩
  let A := continuumEdgeTailCoefficient c
  have hSqrtWMin : Real.sqrt W_min ≤ d_min := by
    have hh := Real.sqrt_le_sqrt (min_le_right W₀ (d_min ^ 2))
    rwa [Real.sqrt_sq hdMinPos.le] at hh
  have hDepthLe : localAiryDepth c ≤ localAiryDepth c_min := by
    rw [localAiryDepth_eq_inverseTailCoefficient, localAiryDepth_eq_inverseTailCoefficient]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hA.le) ((inv_le_inv₀ hA hAmin).mpr hAminLeA) (by norm_num)
  have hInvALe : A⁻¹ ≤ A_min⁻¹ := (inv_le_inv₀ hA hAmin).mpr hAminLeA
  have hKdivALe : K / A ≤ K / A_min := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hInvALe hK
  intro τ hτ y hy
  have hτabs : |τ| ≤ ε_unif := abs_le.mpr hτ
  have hτ₀ : τ ∈ Icc (-ε₀) ε₀ := abs_le.mp (hτabs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτd : |τ| ≤ d_min := hτabs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall (w : ℝ) (hw : w ≤ W_min) : K * (|τ| + Real.sqrt w) ≤ A / 2 := by
    have h1 : K * (|τ| + Real.sqrt w) ≤ K * (d_min + d_min) :=
      mul_le_mul_of_nonneg_left (add_le_add hτd ((Real.sqrt_le_sqrt hw).trans hSqrtWMin)) hK
    have h2 : K * (d_min + d_min) ≤ A_min / 2 := by
      have hKp : 0 < K + 1 := by linarith only [hK]
      have hEq : d_min + d_min = A_min / 2 / (K + 1) := by dsimp only [d_min]; field_simp; ring
      rw [hEq, ← mul_div_assoc]
      exact (div_le_iff₀ hKp).mpr (by nlinarith only [hAmin])
    exact h1.trans (h2.trans (by linarith only [hAminLeA]))
  obtain rfl | hyp := hy.1.eq_or_lt
  · rw [hG₀ τ hτ₀]
    simp only [normalizedAiryProfile, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0),
      mul_zero, sub_zero, add_zero]
    have hVC : V ≤ C_unif := by
      dsimp only [C_unif]
      have : 0 ≤ K / A_min * (2 * localAiryDepth c_min + 4 / A_min) := by positivity
      linarith
    exact (hTaylor τ hτ₀).trans (mul_le_mul_of_nonneg_right hVC (pow_nonneg (abs_nonneg τ) 3))
  have hY : y ≤ A / 2 * W_min ^ (3 / 2 : ℝ) := by
    have h1 : y ≤ A_min / 2 * W_min ^ (3 / 2 : ℝ) :=
      hy.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hAminLeA]) (Real.rpow_nonneg hWMinPos.le _))
  have hTail : y ≤ T τ (γ τ - W_min) := by
    have hM := abs_le.mp (hMass τ hτ₀ W_min ⟨hWMinPos.le, min_le_left _ _⟩)
    have hh := mul_le_mul_of_nonneg_right (hsmall W_min le_rfl) (Real.rpow_nonneg hWMinPos.le (3 / 2 : ℝ))
    have hW2 : W_min ^ (3 / 2 : ℝ) * Real.sqrt W_min = W_min ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hWMinPos, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
    change -_ ≤ T τ (γ τ - W_min) - A * W_min ^ (3 / 2 : ℝ) ∧ _ at hM
    rw [← hW2] at hM
    nlinarith only [hY, hh, hM.1]
  have hNonempty : ({z : ℝ | y ≤ T τ z}).Nonempty := ⟨γ τ - W_min, hTail⟩
  have hUp (z : ℝ) (hz : y ≤ T τ z) : z ≤ γ τ := by
    by_contra! h; rw [hZero τ hτ₀ z h] at hz; exact hyp.not_ge hz
  have hBdd : BddAbove {z : ℝ | y ≤ T τ z} := ⟨γ τ, fun z hz => hUp z hz⟩
  let q := upperTailQuantile (T τ) y
  have hq₁ : γ τ - W_min ≤ q := le_csSup hBdd hTail
  have hq₂ : q ≤ γ τ := csSup_le hNonempty fun z hz => hUp z hz
  let w := γ τ - q
  have hw : 0 ≤ w := sub_nonneg.mpr hq₂
  have hw' : w ≤ W_min := by dsimp only [w]; linarith only [hq₁]
  have hmass := hMass τ hτ₀ w ⟨hw, hw'.trans (min_le_left _ _)⟩
  have hval : T τ (γ τ - w) = y := by
    have hId : γ τ - w = q := by dsimp only [w]; ring
    rw [hId]; exact upperTailQuantile_rightTail (hT τ hτ₀) hNonempty hBdd
  rw [hval] at hmass
  have hE := normalized_inverseEdge_error hcPos hK hyp.le hw (hsmall w hw') hmass
  have hEq : G (1 / 2 + τ) y - normalizedAiryProfile a b c τ y =
      (γ τ - (a + b * τ - c * τ ^ 2)) - (w - localAiryDepth c * y ^ (2 / 3 : ℝ)) := by
    rw [hG τ hτ₀ y hyp]; unfold normalizedAiryProfile w q; ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  have hY0 : 0 ≤ y ^ (2 / 3 : ℝ) := Real.rpow_nonneg hyp.le _
  have hDepth := localAiryDepth_nonneg (c := c)
  have hELe : (K / A) * (2 * |τ| * localAiryDepth c * y ^ (2 / 3 : ℝ) + 4 * (y / A)) ≤
      (K / A_min * (2 * localAiryDepth c_min + 4 / A_min)) * (|τ| * y ^ (2 / 3 : ℝ) + y) := by
    have hIn : 2 * |τ| * localAiryDepth c * y ^ (2 / 3 : ℝ) + 4 * (y / A) ≤
        (2 * localAiryDepth c_min + 4 / A_min) * (|τ| * y ^ (2 / 3 : ℝ) + y) := by
      have h1 : 2 * |τ| * localAiryDepth c * y ^ (2 / 3 : ℝ) ≤
          2 * localAiryDepth c_min * (|τ| * y ^ (2 / 3 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDepthLe hY0) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg τ))
        linarith only [this]
      have h2 : 4 * (y / A) ≤ (4 / A_min) * y := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInvALe hyp.le) (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [this]
      have h3 : 0 ≤ 2 * localAiryDepth c_min * y := by positivity
      have h4 : 0 ≤ (4 / A_min) * (|τ| * y ^ (2 / 3 : ℝ)) := by positivity
      nlinarith only [h1, h2, h3, h4]
    calc (K / A) * (2 * |τ| * localAiryDepth c * y ^ (2 / 3 : ℝ) + 4 * (y / A))
        ≤ (K / A_min) * ((2 * localAiryDepth c_min + 4 / A_min) * (|τ| * y ^ (2 / 3 : ℝ) + y)) :=
          mul_le_mul hKdivALe hIn (by positivity) (by positivity)
      _ = (K / A_min * (2 * localAiryDepth c_min + 4 / A_min)) * (|τ| * y ^ (2 / 3 : ℝ) + y) := by ring
  have h1 := add_le_add (hTaylor τ hτ₀) (hE.trans hELe)
  have hPos1 : 0 ≤ |τ| ^ 3 := pow_nonneg (abs_nonneg τ) 3
  have hPos2 : 0 ≤ |τ| * y ^ (2 / 3 : ℝ) + y := by positivity
  have hKTerm0 : 0 ≤ K / A_min * (2 * localAiryDepth c_min + 4 / A_min) := by positivity
  dsimp only [C_unif]
  nlinarith only [h1, hV, hPos1, hPos2, hKTerm0]

/-! ### Part 4: Master Section 10 Assembly Theorem (`centeredEdgeExpansion_of_section9_bounds`) -/

/-- Elementary 3rd-order Taylor remainder from `C³` derivative bound on `[-ε₀, ε₀]` via repeated MVT. -/
private lemma cubic_taylor_remainder_of_C3 {g g₁ g₂ g₃ : ℝ → ℝ} {ε₀ V : ℝ}
    (hε₀ : 0 < ε₀) (hV : 0 ≤ V)
    (hg1 : ∀ s ∈ Icc (-ε₀) ε₀, HasDerivAt g (g₁ s) s)
    (hg2 : ∀ s ∈ Icc (-ε₀) ε₀, HasDerivAt g₁ (g₂ s) s)
    (hg3 : ∀ s ∈ Icc (-ε₀) ε₀, HasDerivAt g₂ (g₃ s) s)
    (hBnd : ∀ s ∈ Icc (-ε₀) ε₀, |g₃ s| ≤ V) :
    (∀ τ ∈ Icc (-ε₀) ε₀, |g₂ τ - g₂ 0| ≤ V * |τ|) ∧
    (∀ τ ∈ Icc (-ε₀) ε₀, |g τ - (g 0 + g₁ 0 * τ + (g₂ 0 / 2) * τ ^ 2)| ≤ V * |τ| ^ 3) := by
  -- 1D MVT helper: if `|f'| ≤ M` on `[a, b]`, then `|f b - f a| ≤ M * (b - a)`
  have hLip {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
      (hD : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) (hB : ∀ s ∈ Icc a b, |f' s| ≤ M) :
      |f b - f a| ≤ M * (b - a) := by
    rcases hab.eq_or_lt with rfl | hLt
    · simp
    obtain ⟨c, hc, hSl⟩ := exists_hasDerivAt_eq_slope f f' hLt
      (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
      (fun s hs => hD s (Ioo_subset_Icc_self hs))
    have hEq : f b - f a = f' c * (b - a) := by
      have := (eq_div_iff (sub_ne_zero.mpr hLt.ne')).mp hSl; linarith only [this]
    rw [hEq, abs_mul, abs_of_pos (sub_pos.mpr hLt)]
    exact mul_le_mul_of_nonneg_right (hB c (Ioo_subset_Icc_self hc)) (sub_nonneg.mpr hLt.le)
  have h2Lip (τ : ℝ) (hτ : τ ∈ Icc (-ε₀) ε₀) : |g₂ τ - g₂ 0| ≤ V * |τ| := by
    rcases le_total 0 τ with hGe | hLe
    · rw [abs_of_nonneg hGe]
      have hSub : Icc 0 τ ⊆ Icc (-ε₀) ε₀ := fun s hs => ⟨by linarith [hs.1], hs.2.trans hτ.2⟩
      simpa using hLip hGe hV (fun s hs => hg3 s (hSub hs)) (fun s hs => hBnd s (hSub hs))
    · rw [abs_of_nonpos hLe, abs_sub_comm]
      have hSub : Icc τ 0 ⊆ Icc (-ε₀) ε₀ := fun s hs => ⟨hτ.1.trans hs.1, by linarith [hs.2]⟩
      simpa using hLip hLe hV (fun s hs => hg3 s (hSub hs)) (fun s hs => hBnd s (hSub hs))
  refine ⟨h2Lip, fun τ hτ => ?_⟩
  let h : ℝ → ℝ := fun s => g s - (g 0 + g₁ 0 * s + (g₂ 0 / 2) * s ^ 2)
  let h₁ : ℝ → ℝ := fun s => g₁ s - (g₁ 0 + g₂ 0 * s)
  have hhD (s : ℝ) (hs : s ∈ Icc (-ε₀) ε₀) : HasDerivAt h (h₁ s) s := by
    have hP : HasDerivAt (fun r => g 0 + g₁ 0 * r + (g₂ 0 / 2) * r ^ 2) (g₁ 0 + g₂ 0 * s) s := by
      have h1 := ((hasDerivAt_const s (g 0)).add ((hasDerivAt_id s).const_mul (g₁ 0))).add
        (((hasDerivAt_id s).pow 2).const_mul (g₂ 0 / 2))
      convert h1 using 1
      · rfl
      · norm_num [id_eq] <;> ring
    exact (hg1 s hs).sub hP
  have hh₁D (s : ℝ) (hs : s ∈ Icc (-ε₀) ε₀) : HasDerivAt h₁ (g₂ s - g₂ 0) s := by
    have hP : HasDerivAt (fun r => g₁ 0 + g₂ 0 * r) (g₂ 0) s := by
      simpa only [Pi.add_def, id_eq, mul_one, zero_add] using
        (hasDerivAt_const s (g₁ 0)).add ((hasDerivAt_id s).const_mul (g₂ 0))
    exact (hg2 s hs).sub hP
  have hh₁Bnd (s : ℝ) (hs : s ∈ Icc (-ε₀) ε₀) : |h₁ s| ≤ V * |s| ^ 2 := by
    have h0 : h₁ 0 = 0 := by dsimp only [h₁]; ring
    rcases le_total 0 s with hGe | hLe
    · rw [abs_of_nonneg hGe]
      have hSub : Icc 0 s ⊆ Icc (-ε₀) ε₀ := fun r hr => ⟨by linarith [hr.1], hr.2.trans hs.2⟩
      have hL := hLip hGe (mul_nonneg hV hGe) (fun r hr => hh₁D r (hSub hr))
        (fun r hr => (h2Lip r (hSub hr)).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hr.1]; exact hr.2) hV))
      rw [h0, sub_zero] at hL; exact hL.trans_eq (by ring)
    · rw [abs_of_nonpos hLe]
      have hSub : Icc s 0 ⊆ Icc (-ε₀) ε₀ := fun r hr => ⟨hs.1.trans hr.1, by linarith [hr.2]⟩
      have hL := hLip hLe (mul_nonneg hV (neg_nonneg.mpr hLe)) (fun r hr => hh₁D r (hSub hr))
        (fun r hr => (h2Lip r (hSub hr)).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos hr.2]; linarith [hr.1]) hV))
      rw [h0, zero_sub, abs_neg] at hL; exact hL.trans_eq (by ring)
  have hh0 : h 0 = 0 := by dsimp only [h]; ring
  rcases le_total 0 τ with hGe | hLe
  · rw [abs_of_nonneg hGe]
    have hSub : Icc 0 τ ⊆ Icc (-ε₀) ε₀ := fun r hr => ⟨by linarith [hr.1], hr.2.trans hτ.2⟩
    have hL := hLip hGe (mul_nonneg hV (sq_nonneg τ)) (fun r hr => hhD r (hSub hr))
      (fun r hr => (hh₁Bnd r (hSub hr)).trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg hr.1]; exact pow_le_pow_left₀ hr.1 hr.2 2) hV))
    rw [hh0, sub_zero] at hL; exact hL.trans_eq (by ring)
  · rw [abs_of_nonpos hLe]
    have hSub : Icc τ 0 ⊆ Icc (-ε₀) ε₀ := fun r hr => ⟨hτ.1.trans hr.1, by linarith [hr.2]⟩
    have hL := hLip hLe (mul_nonneg hV (sq_nonneg τ)) (fun r hr => hhD r (hSub hr))
      (fun r hr => (hh₁Bnd r (hSub hr)).trans (mul_le_mul_of_nonneg_left
        (by
          have hAbsR : |r| ≤ -τ := by rw [abs_of_nonpos hr.2]; linarith [hr.1]
          exact (pow_le_pow_left₀ (abs_nonneg r) hAbsR 2).trans_eq (by ring)) hV))
    rw [hh0, zero_sub, abs_neg] at hL; exact hL.trans_eq (by ring)

/-- Integrating `G_y = -1/ρ` from `y = 0` to `y ∈ [0, Y₀]` converts two-sided `y^{1/3}` bounds
on `ρ` into exact two-sided `y^{2/3}` bounds on `G(0) - G(y)`. -/
private lemma rank_depth_bounds_of_density_rpow {Y₀ c_lo c_hi : ℝ} {g r : ℝ → ℝ}
    (hY0 : 0 < Y₀) (hcLo : 0 < c_lo) (hcHi : 0 < c_hi)
    (hgCont : ContinuousOn g (Icc 0 Y₀))
    (hgD : ∀ y ∈ Ioc 0 Y₀, HasDerivAt g (-(r y)⁻¹) y)
    (hrCont : ContinuousOn r (Ioc 0 Y₀))
    (hrBnd : ∀ y ∈ Ioc 0 Y₀, c_lo * y ^ (1 / 3 : ℝ) ≤ r y ∧ r y ≤ c_hi * y ^ (1 / 3 : ℝ)) :
    ∀ y ∈ Icc 0 Y₀, (3 / 2) * c_hi⁻¹ * y ^ (2 / 3 : ℝ) ≤ g 0 - g y ∧
      g 0 - g y ≤ (3 / 2) * c_lo⁻¹ * y ^ (2 / 3 : ℝ) := by
  intro y hy
  rcases hy.1.eq_or_lt with rfl | hyPos
  · simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have hStep (a : ℝ) (ha : a ∈ Ioo 0 y) :
      (3 / 2) * c_hi⁻¹ * (y ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) ≤ g a - g y ∧
      g a - g y ≤ (3 / 2) * c_lo⁻¹ * (y ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) := by
    have hSub : Icc a y ⊆ Ioc 0 Y₀ := fun s hs => ⟨ha.1.trans_le hs.1, hs.2.trans hy.2⟩
    have hrPos : ∀ s ∈ Icc a y, 0 < r s := fun s hs =>
      lt_of_lt_of_le (mul_pos hcLo (Real.rpow_pos_of_pos (hSub hs).1 _)) (hrBnd s (hSub hs)).1
    have hIntInv : IntervalIntegrable (fun s => (r s)⁻¹) volume a y := by
      have hC : ContinuousOn (fun s => (r s)⁻¹) (Icc a y) :=
        (hrCont.mono hSub).inv₀ fun s hs => (hrPos s hs).ne'
      rw [← uIcc_of_le ha.2.le] at hC; exact hC.intervalIntegrable
    have hFTC : g a - g y = ∫ s in a..y, (r s)⁻¹ := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := y)
        (f := fun s => -g s) (f' := fun s => (r s)⁻¹)
        (fun s hs => by rw [uIcc_of_le ha.2.le] at hs; simpa only [Pi.neg_def, neg_neg] using (hgD s (hSub hs)).neg) hIntInv
      linarith only [h1]
    have hPowInt : (∫ s in a..y, s ^ (-(1 / 3 : ℝ))) = (3 / 2) * (y ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) := by
      have h := integral_rpow (a := a) (b := y) (r := -(1 / 3 : ℝ)) (Or.inl (by norm_num))
      rw [h]; norm_num; ring
    have hPowII : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 3 : ℝ))) volume a y := by
      have hC : ContinuousOn (fun s : ℝ => s ^ (-(1 / 3 : ℝ))) (Icc a y) :=
        fun s hs => (Real.continuousAt_rpow_const s _ (Or.inl (hSub hs).1.ne')).continuousWithinAt
      rw [← uIcc_of_le ha.2.le] at hC; exact hC.intervalIntegrable
    rw [hFTC]
    constructor
    · calc (3 / 2) * c_hi⁻¹ * (y ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ))
          = ∫ s in a..y, c_hi⁻¹ * s ^ (-(1 / 3 : ℝ)) := by rw [intervalIntegral.integral_const_mul, hPowInt]; ring
        _ ≤ ∫ s in a..y, (r s)⁻¹ := intervalIntegral.integral_mono_on ha.2.le (hPowII.const_mul _) hIntInv fun s hs => by
            have hsPos : 0 < s := (hSub hs).1
            have h1 := (hrBnd s (hSub hs)).2
            have hInv := (inv_le_inv₀ (mul_pos hcHi (Real.rpow_pos_of_pos hsPos _)) (hrPos s hs)).mpr h1
            rwa [mul_inv, ← Real.rpow_neg hsPos.le] at hInv
    · calc (∫ s in a..y, (r s)⁻¹)
          ≤ ∫ s in a..y, c_lo⁻¹ * s ^ (-(1 / 3 : ℝ)) := intervalIntegral.integral_mono_on ha.2.le hIntInv (hPowII.const_mul _) fun s hs => by
            have hsPos : 0 < s := (hSub hs).1
            have h1 := (hrBnd s (hSub hs)).1
            have hInv := (inv_le_inv₀ (hrPos s hs) (mul_pos hcLo (Real.rpow_pos_of_pos hsPos _))).mpr h1
            rwa [mul_inv, ← Real.rpow_neg hsPos.le] at hInv
        _ = (3 / 2) * c_lo⁻¹ * (y ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) := by rw [intervalIntegral.integral_const_mul, hPowInt]; ring
  -- Send `a → 0+` along `a_n = y / (n + 2)`!
  have hTend0 : Tendsto (fun n : ℕ => y / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n => show 0 < y / ((n : ℝ) + 2) from by positivity⟩
  have hInIoo (n : ℕ) : y / ((n : ℝ) + 2) ∈ Ioo 0 y :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have hgAt0 : Tendsto (fun n : ℕ => g (y / ((n : ℝ) + 2)) - g y) atTop (𝓝 (g 0 - g y)) := by
    have h1 := (hgCont 0 ⟨le_rfl, hY0.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hTend0.mono_right nhdsWithin_le_nhds)
        (Eventually.of_forall fun n => ⟨(hInIoo n).1.le, (hInIoo n).2.le.trans hy.2⟩))
    exact h1.sub tendsto_const_nhds
  have hPow0 : Tendsto (fun n : ℕ => (y / ((n : ℝ) + 2)) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    have hC := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at hC
    exact hC.comp (hTend0.mono_right nhdsWithin_le_nhds)
  constructor
  · have hL : Tendsto (fun n : ℕ => (3 / 2) * c_hi⁻¹ * (y ^ (2 / 3 : ℝ) - (y / ((n : ℝ) + 2)) ^ (2 / 3 : ℝ)))
        atTop (𝓝 ((3 / 2) * c_hi⁻¹ * y ^ (2 / 3 : ℝ))) := by
      simpa using (tendsto_const_nhds.sub hPow0).const_mul ((3 / 2) * c_hi⁻¹)
    exact le_of_tendsto_of_tendsto hL hgAt0 (Eventually.of_forall fun n => (hStep _ (hInIoo n)).1)
  · have hR : Tendsto (fun n : ℕ => (3 / 2) * c_lo⁻¹ * (y ^ (2 / 3 : ℝ) - (y / ((n : ℝ) + 2)) ^ (2 / 3 : ℝ)))
        atTop (𝓝 ((3 / 2) * c_lo⁻¹ * y ^ (2 / 3 : ℝ))) := by
      simpa using (tendsto_const_nhds.sub hPow0).const_mul ((3 / 2) * c_lo⁻¹)
    exact le_of_tendsto_of_tendsto hgAt0 hR (Eventually.of_forall fun n => (hStep _ (hInIoo n)).2)

/-- 1D FTC for the inverse height: if `g` is continuous and strictly decreasing on `[0, Y]` with
`g'(y) = -(r y)⁻¹ < 0` on `(0, Y]`, `T` is continuous with `T (g y) = y`, and `r 0 = 0`, then
`T (g 0 - w) = ∫ x in (g 0 - w)..(g 0), r (T x)` for every `w ∈ [0, g 0 - g Y]`. -/
private lemma tail_eq_integral_density_of_inverse {Y w : ℝ} {g r T : ℝ → ℝ}
    (hY : 0 < Y) (hw0 : 0 ≤ w) (hwLe : w ≤ g 0 - g Y)
    (hgCont : ContinuousOn g (Icc 0 Y))
    (hgStrict : StrictAntiOn g (Icc 0 Y))
    (hgD : ∀ y ∈ Ioc 0 Y, HasDerivAt g (-(r y)⁻¹) y)
    (hrCont : ContinuousOn r (Icc 0 Y))
    (hrPos : ∀ y ∈ Ioc 0 Y, 0 < r y)
    (hr0 : r 0 = 0)
    (hTCont : Continuous T)
    (hTG : ∀ y ∈ Icc 0 Y, T (g y) = y) :
    T (g 0 - w) = ∫ x in (g 0 - w)..(g 0), r (T x) := by
  rcases hw0.eq_or_lt with rfl | hwPos
  · simp [hTG 0 ⟨le_rfl, hY.le⟩]
  -- On `[g Y, g 0]`, `T` maps `[g Y, g 0]` into `[0, Y]` and `g (T x) = x`!
  have hMap (x : ℝ) (hx : x ∈ Icc (g Y) (g 0)) : T x ∈ Icc 0 Y ∧ g (T x) = x := by
    obtain ⟨y, hy, hyEq⟩ := intermediate_value_Icc' hY.le hgCont hx
    have hTy : T x = y := by rw [← hyEq]; exact hTG y hy
    exact ⟨hTy.symm ▸ hy, by rw [hTy, hyEq]⟩
  -- For every `x ∈ Ioo (g Y) (g 0)`, `HasDerivAt T (-r (T x)) x`!
  have hTDeriv (x : ℝ) (hx : x ∈ Ioo (g Y) (g 0)) : HasDerivAt T (-r (T x)) x := by
    obtain ⟨hTxIcc, hGTx⟩ := hMap x (Ioo_subset_Icc_self hx)
    have hTxPos : 0 < T x := lt_of_le_of_ne hTxIcc.1 fun h0 => by
      have : x = g 0 := by rw [← hGTx, ← h0]
      linarith [hx.2]
    have hTxLt : T x < Y := lt_of_le_of_ne hTxIcc.2 fun hEqY => by
      have : x = g Y := by rw [← hGTx, hEqY]
      linarith [hx.1]
    have hgAt : HasDerivAt g (-(r (T x))⁻¹) (T x) := hgD (T x) ⟨hTxPos, hTxLt.le⟩
    have hrP : 0 < r (T x) := hrPos (T x) ⟨hTxPos, hTxLt.le⟩
    have hInvNe : -(r (T x))⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hrP.ne')
    have hLeftInv : ∀ᶠ z in 𝓝 x, g (T z) = z := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      exact (hMap z (Ioo_subset_Icc_self hz)).2
    have hD := HasDerivAt.of_local_left_inverse hTCont.continuousAt hgAt hInvNe hLeftInv
    convert hD using 1
    field_simp [hrP.ne']
  -- Apply FTC on `[g 0 - w, g 0]`!
  have hSub : Icc (g 0 - w) (g 0) ⊆ Icc (g Y) (g 0) := fun x hx => ⟨by linarith [hwLe, hx.1], hx.2⟩
  have hContR : ContinuousOn (fun x => r (T x)) (Icc (g 0 - w) (g 0)) :=
    hrCont.comp hTCont.continuousOn fun x hx => (hMap x (hSub hx)).1
  have hInt : IntervalIntegrable (fun x => r (T x)) volume (g 0 - w) (g 0) := by
    rw [← uIcc_of_le (by linarith : g 0 - w ≤ g 0)] at hContR; exact hContR.intervalIntegrable
  -- Use `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto` on `(g 0 - w, g 0)`!
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := g 0 - w) (b := g 0)
    (f := fun x => -T x) (f' := fun x => r (T x)) (by linarith)
    (fun x hx => by
      have hxIoo : x ∈ Ioo (g Y) (g 0) := ⟨by linarith [hwLe, hx.1], hx.2⟩
      simpa only [Pi.neg_def, neg_neg] using (hTDeriv x hxIoo).neg)
    hInt
    (hTCont.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hTCont.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hT0 : T (g 0) = 0 := hTG 0 ⟨le_rfl, hY.le⟩
  simpa only [Pi.neg_def, hT0, neg_zero, zero_sub, neg_neg] using hFTC.symm

set_option maxHeartbeats 800000 in
/-- **Master Section 10 Assembly Theorem (Sections 10.3–10.4 → Uniform Centered Edge Expansion)**:
Given ONLY the uniform Section 9 quantitative bounds `(Δ, Y₀, B₀, B₁, c_lo, c_hi, M_ty, M_f, M_γ)`
(with `t₀ = 1/2 - 2 Δ`, `t₁ = 1/2 - Δ`, `t₂ = 1/2 + Δ`), there exist **explicit uniform constants**
`C > 1` and `ε ∈ Ioo 0 (1/4)` depending ONLY on these 9 parameters such that for EVERY measure flow
`ν : UnitTime → Measure ℝ` whose inverse height `G(t, y) = invertedHeight (ν t) y` satisfies the
Section 9 interior `C³` PDE, edge concavity, and two-sided `y^{1/3}` scaling bounds on
`[t₁, t₂] × [0, Y₀]`, there exist `a, b ∈ [-C, C]` and `c ∈ [C⁻¹, C]` such that for all
`τ ∈ [-ε, ε]` and `y ∈ [0, ε]`:
- `(∃ z, (ν (projIcc 0 1 zero_le_one (1/2 + τ))).real (Ici z) = 0)`
- `|invertedHeight (ν (projIcc 0 1 zero_le_one (1/2 + τ))) y - normalizedAiryProfile a b c τ y| ≤ C * (|τ|^3 + |τ| * y^(2/3) + y)`. -/
theorem centeredEdgeExpansion_of_section9_bounds
    {Δ Y₀ B₀ B₁ c_lo c_hi M_ty M_f M_γ : ℝ}
    (hΔ : 0 < Δ) (hΔ8 : Δ ≤ 1 / 8) (hY0 : 0 < Y₀)
    (hB0 : 0 < B₀) (hB01 : B₀ ≤ B₁)
    (hcLo : 0 < c_lo) (hcLoHi : c_lo ≤ c_hi) (hMty : 0 ≤ M_ty) (hMf : 0 ≤ M_f) (hMγ : 0 ≤ M_γ) :
    ∃ C > 1, ∃ ε ∈ Ioo (0 : ℝ) (1 / 4),
      ∀ (ν : UnitTime → Measure ℝ) (U : Set (ℝ × ℝ)) (G u ρ : ℝ × ℝ → ℝ),
        let t₀ : ℝ := 1 / 2 - 2 * Δ
        let t₁ : ℝ := 1 / 2 - Δ
        let t₂ : ℝ := 1 / 2 + Δ
        IsOpen U →
        Icc t₁ t₂ ×ˢ Ioc 0 Y₀ ⊆ U →
        ContDiffOn ℝ 3 G U →
        (∀ p ∈ U, fderiv ℝ G p (0, 1) < 0) →
        (∀ p ∈ U,
          fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p (1, 0) +
          Real.pi ^ 2 * (fderiv ℝ G p (0, 1))⁻¹ ^ 4 *
            fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (0, 1) = 0) →
        ContinuousOn G (Icc t₁ t₂ ×ˢ Icc 0 Y₀) →
        ContinuousOn u (Icc t₁ t₂ ×ˢ Icc 0 Y₀) →
        ContinuousOn ρ (Icc t₁ t₂ ×ˢ Icc 0 Y₀) →
        (∀ p ∈ U, u p = fderiv ℝ G p (1, 0)) →
        (∀ p ∈ U, ρ p = -(fderiv ℝ G p (0, 1))⁻¹) →
        (∀ t ∈ Icc t₁ t₂, ρ (t, 0) = 0) →
        (∀ p ∈ Icc t₁ t₂ ×ˢ Icc 0 Y₀, ‖(u p : ℂ) + (Real.pi * ρ p : ℂ) * I‖ ≤ M_f) →
        -- Edge `C¹` derivative and two-sided concavity
        (∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s => G (s, 0)) (u (t, 0)) t) →
        (∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂, s ≤ t →
          -B₁ * (t - s) ≤ u (t, 0) - u (s, 0) ∧ u (t, 0) - u (s, 0) ≤ -B₀ * (t - s)) →
        |G (1 / 2, 0)| ≤ M_γ →
        |u (1 / 2, 0)| ≤ M_γ →
        -- Prop 9.6/9.7 two-sided `y^{1/3}` density and velocity Hölder bounds
        (∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 Y₀,
          c_lo * y ^ (1 / 3 : ℝ) ≤ ρ (t, y) ∧
          ρ (t, y) ≤ c_hi * y ^ (1 / 3 : ℝ) ∧
          |u (t, y) - u (t, 0)| ≤ M_ty * y ^ (1 / 3 : ℝ)) →
        -- Link to the measure flow `ν`: finite upper edge `G(t, 0)` and exact right-tail inversion
        (∀ t ∈ Icc t₁ t₂,
          let tU := projIcc 0 1 zero_le_one t
          Continuous (fun z => (ν tU).real (Ici z)) ∧
          (∀ z > G (t, 0), (ν tU).real (Ici z) = 0) ∧
          (∀ y ∈ Icc 0 Y₀, G (t, y) = invertedHeight (ν tU) y) ∧
          (∀ y ∈ Icc 0 Y₀, (ν tU).real (Ici (G (t, y))) = y)) →
        ∃ a ∈ Icc (-C) C, ∃ b ∈ Icc (-C) C, ∃ c ∈ Icc C⁻¹ C,
          ∀ τ ∈ Icc (-ε) ε,
            let tU := projIcc 0 1 zero_le_one (1 / 2 + τ)
            (∃ z : ℝ, (ν tU).real (Ici z) = 0) ∧
            ∀ y ∈ Icc 0 ε,
              |invertedHeight (ν tU) y - normalizedAiryProfile a b c τ y| ≤
                C * (|τ| ^ 3 + |τ| * y ^ (2 / 3 : ℝ) + y) := by
  have hcHi : 0 < c_hi := hcLo.trans_le hcLoHi
  have hB1 : 0 < B₁ := hB0.trans_le hB01
  -- All uniform constants depending ONLY on `(Δ, Y₀, B₀, B₁, c_lo, c_hi, M_ty, M_f, M_γ)`!
  let c_gap : ℝ := (3 / 2) * c_hi⁻¹
  let C_gap : ℝ := (3 / 2) * c_lo⁻¹
  have hcGap : 0 < c_gap := by dsimp only [c_gap]; positivity
  have hCGap : 0 < C_gap := by dsimp only [C_gap]; positivity
  let S_err : ℝ := C_gap * (Y₀ ^ (1 / 3 : ℝ) + 1) + 3 * Δ * M_ty + 1
  have hSerr : 0 < S_err := by dsimp only [S_err]; positivity
  let Y_box : ℝ := min Y₀ ((B₀ * Δ ^ 2 / (2 * S_err)) ^ 3)
  have hYboxPos : 0 < Y_box := lt_min hY0 (pow_pos (by positivity) 3)
  have hYboxLe : Y_box ≤ Y₀ := min_le_left _ _
  let R_disk : ℝ := min ((1 / 2) * B₀ * Δ ^ 2) (Real.pi * Δ * c_lo * Y_box ^ (1 / 3 : ℝ))
  have hRdiskPos : 0 < R_disk := lt_min (by positivity) (by positivity)
  let V_unif : ℝ := 3 * B₁ / Δ + 6 * M_f * (3 * Δ) ^ 4 * B₁ ^ 3 / (R_disk / 4) ^ 3
  have hVunif0 : 0 ≤ V_unif := by dsimp only [V_unif]; positivity
  let ε₀ : ℝ := min (Δ / 2) (R_disk / (16 * B₁ * Δ))
  have hε₀Pos : 0 < ε₀ := lt_min (half_pos hΔ) (by positivity)
  let W_gap : ℝ := c_gap * Y_box ^ (2 / 3 : ℝ)
  have hWgapPos : 0 < W_gap := by dsimp only [W_gap]; positivity
  let C_w : ℝ := Real.sqrt W_gap + 3 * Δ * (M_ty + Real.pi * c_hi) / Real.sqrt c_gap + 1
  have hCwPos : 0 < C_w := by dsimp only [C_w]; positivity
  let W₀ : ℝ := min W_gap ((R_disk / (4 * C_w)) ^ 2)
  have hW₀Pos : 0 < W₀ := lt_min hWgapPos (sq_pos_of_pos (by positivity))
  let M_rem : ℝ := 2 * M_f / (R_disk / 2) ^ 3
  have hMrem0 : 0 ≤ M_rem := by dsimp only [M_rem]; positivity
  let K_E : ℝ := 3 * Δ * M_rem * C_w ^ 3
  have hKE0 : 0 ≤ K_E := by dsimp only [K_E]; positivity
  let K_dens : ℝ := K_E * (2 * Real.sqrt (B₁ / 2) / Real.pi) +
    2 * (V_unif / 2) / (Real.pi * Real.sqrt (B₀ / 2))
  have hKdens0 : 0 ≤ K_dens := by dsimp only [K_dens]; positivity
  let A_min : ℝ := continuumEdgeTailCoefficient (B₀ / 2)
  have hAminPos : 0 < A_min := continuumEdgeTailCoefficient_pos (half_pos hB0)
  let d_min : ℝ := A_min / (4 * (K_dens + 1))
  have hdMinPos : 0 < d_min := div_pos hAminPos (mul_pos (by norm_num) (by linarith))
  let W_min : ℝ := min W₀ (d_min ^ 2)
  have hWMinPos : 0 < W_min := lt_min hW₀Pos (sq_pos_of_pos hdMinPos)
  let ε_unif : ℝ := min (1 / 8) (min ε₀ (min d_min (A_min / 2 * W_min ^ (3 / 2 : ℝ))))
  let C_unif : ℝ := V_unif + K_dens / A_min * (2 * localAiryDepth (B₀ / 2) + 4 / A_min) + 2
  let C : ℝ := max C_unif (max (M_γ + 1) (max (B₁ / 2 + 1) (2 / B₀ + 1)))
  let ε : ℝ := min ε_unif (Y_box / 2)
  have hεUnifPos : 0 < ε_unif := lt_min (by norm_num) (lt_min hε₀Pos (lt_min hdMinPos
    (mul_pos (half_pos hAminPos) (Real.rpow_pos_of_pos hWMinPos _))))
  have hCUnifGt1 : 1 < C_unif := by
    dsimp only [C_unif]
    have hD0 := localAiryDepth_nonneg (c := B₀ / 2)
    have hT0 : 0 ≤ K_dens / A_min * (2 * localAiryDepth (B₀ / 2) + 4 / A_min) := by positivity
    linarith only [hVunif0, hT0]
  have hCGt1 : 1 < C := hCUnifGt1.trans_le (le_max_left _ _)
  have hεMem : ε ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min hεUnifPos (half_pos hYboxPos),
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))⟩
  refine ⟨C, hCGt1, ε, hεMem, ?_⟩
  intro ν U G u ρ t₀ t₁ t₂ hU hBoxU hG3 hGyNeg hPDE hGCont huCont hρCont huEq hρEq hρZero hBound
    hγD hConc hGmidBnd humidBnd hScaling hNuLink
  have ht : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
  have ht0 : t₀ < t₁ := by dsimp only [t₀, t₁]; linarith
  have htDiff1 : t₁ - t₀ = Δ := by dsimp only [t₀, t₁]; ring
  have htDiff2 : t₂ - t₀ = 3 * Δ := by dsimp only [t₀, t₂]; ring
  let ξ_edge : ℝ → ℝ := fun t => G (t, 0) - (t - t₀) * u (t, 0)
  let ξ_star : ℝ := ξ_edge (1 / 2)
  have hHalfIcc : (1 / 2 : ℝ) ∈ Icc t₁ t₂ := ⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩
  -- Step 1: Rank-depth two-sided bounds `c_gap y^{2/3} ≤ G(t, 0) - G(t, y) ≤ C_gap y^{2/3}`!
  have hDepthBnd (t : ℝ) (htM : t ∈ Icc t₁ t₂) (y : ℝ) (hyM : y ∈ Icc 0 Y₀) :
      c_gap * y ^ (2 / 3 : ℝ) ≤ G (t, 0) - G (t, y) ∧ G (t, 0) - G (t, y) ≤ C_gap * y ^ (2 / 3 : ℝ) := by
    refine rank_depth_bounds_of_density_rpow hY0 hcLo hcHi
      (hGCont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨htM, hs⟩)
      (fun s hs => by
        have hMem : (t, s) ∈ U := hBoxU ⟨htM, hs⟩
        have hD : HasDerivAt (fun r => G (t, r)) (fderiv ℝ G (t, s) (0, 1)) s :=
          ((hG3.contDiffAt (hU.mem_nhds hMem)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
        have hEq : fderiv ℝ G (t, s) (0, 1) = -(ρ (t, s))⁻¹ := by
          rw [hρEq (t, s) hMem, inv_neg, inv_inv, neg_neg]
        rwa [hEq] at hD)
      (hρCont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨htM, Ioc_subset_Icc_self hs⟩)
      (fun s hs => ⟨(hScaling t htM s (Ioc_subset_Icc_self hs)).1, (hScaling t htM s (Ioc_subset_Icc_self hs)).2.1⟩)
      y hyM
  -- Step 2: Bi-Lipschitz bounds on `ξ_edge` on `[t₁, t₂]`
  have hξBiLip (s t : ℝ) (hsM : s ∈ Icc t₁ t₂) (htM : t ∈ Icc t₁ t₂) (hle : s ≤ t) :
      B₀ * Δ * (t - s) ≤ ξ_edge t - ξ_edge s ∧ ξ_edge t - ξ_edge s ≤ B₁ * (3 * Δ) * (t - s) := by
    rcases hle.eq_or_lt with rfl | hLt
    · simp
    have hSub : Icc s t ⊆ Icc t₁ t₂ := fun r hr => ⟨hsM.1.trans hr.1, hr.2.trans htM.2⟩
    obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope (fun r => G (r, 0)) (fun r => u (r, 0)) hLt
      (fun r hr => (hγD r (hSub hr)).continuousAt.continuousWithinAt)
      (fun r hr => hγD r (hSub (Ioo_subset_Icc_self hr)))
    have hDiffγ : G (t, 0) - G (s, 0) = (t - s) * u (c, 0) := by
      have := (eq_div_iff (sub_ne_zero.mpr hLt.ne')).mp hSlope; linarith only [this]
    have hucLo : u (t, 0) ≤ u (c, 0) := by
      have h1 := (hConc c (hSub (Ioo_subset_Icc_self hc)) t htM hc.2.le).2
      nlinarith only [h1, hB0, hc.2]
    have hucHi : u (c, 0) ≤ u (s, 0) := by
      have h1 := (hConc s hsM c (hSub (Ioo_subset_Icc_self hc)) hc.1.le).2
      nlinarith only [h1, hB0, hc.1]
    obtain ⟨hLo, hHi⟩ := hConc s hsM t htM hLt.le
    have hD1 : ξ_edge t - ξ_edge s = (G (t, 0) - G (s, 0) - (t - s) * u (t, 0)) + (s - t₀) * (u (s, 0) - u (t, 0)) := by
      dsimp only [ξ_edge]; ring
    have hD2 : ξ_edge t - ξ_edge s = (G (t, 0) - G (s, 0) - (t - s) * u (s, 0)) + (t - t₀) * (u (s, 0) - u (t, 0)) := by
      dsimp only [ξ_edge]; ring
    constructor
    · rw [hD1, hDiffγ]
      have h1 : 0 ≤ (t - s) * u (c, 0) - (t - s) * u (t, 0) := by nlinarith only [hLt, hucLo]
      have hsΔ : Δ ≤ s - t₀ := by linarith only [hsM.1, htDiff1]
      have huG : B₀ * (t - s) ≤ u (s, 0) - u (t, 0) := by linarith only [hHi]
      have h2 : Δ * (B₀ * (t - s)) ≤ (s - t₀) * (u (s, 0) - u (t, 0)) :=
        mul_le_mul hsΔ huG (by nlinarith only [hB0, hLt]) (by linarith only [hsΔ, hΔ])
      linarith only [h1, h2]
    · rw [hD2, hDiffγ]
      have h1 : (t - s) * u (c, 0) - (t - s) * u (s, 0) ≤ 0 := by nlinarith only [hLt, hucHi]
      have ht3Δ : t - t₀ ≤ 3 * Δ := by linarith only [htM.2, htDiff2]
      have huG : u (s, 0) - u (t, 0) ≤ B₁ * (t - s) := by linarith only [hLo]
      have huG0 : 0 ≤ u (s, 0) - u (t, 0) := by nlinarith only [hB0, hLt, hHi]
      nlinarith only [h1, ht3Δ, huG, huG0, hB1, hΔ, hLt]
  -- Step 3: Invoke `exists_characteristic_holomorphic_slope` on `[t₁, t₂] × [0, Y_box]`!
  have hYboxRpow : Y_box ^ (1 / 3 : ℝ) ≤ B₀ * Δ ^ 2 / (2 * S_err) := by
    have h1 := Real.rpow_le_rpow hYboxPos.le (min_le_right Y₀ ((B₀ * Δ ^ 2 / (2 * S_err)) ^ 3)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have hEdgeDev (t : ℝ) (htM : t ∈ Icc t₁ t₂) (y : ℝ) (hyM : y ∈ Icc 0 Y_box) :
      |(G (t, y) - (t - t₀) * u (t, y)) - ξ_edge t| ≤ (1 / 2) * B₀ * Δ ^ 2 := by
    have hy0 : y ∈ Icc 0 Y₀ := ⟨hyM.1, hyM.2.trans hYboxLe⟩
    have hEq : (G (t, y) - (t - t₀) * u (t, y)) - ξ_edge t =
        -(G (t, 0) - G (t, y)) - (t - t₀) * (u (t, y) - u (t, 0)) := by dsimp only [ξ_edge]; ring
    rw [hEq]
    have hD := hDepthBnd t htM y hy0
    have hD0 : 0 ≤ G (t, 0) - G (t, y) := (mul_nonneg hcGap.le (Real.rpow_nonneg hyM.1 _)).trans hD.1
    have hS := hScaling t htM y hy0
    have htPos : 0 < t - t₀ := by linarith [htM.1, htDiff1]
    have htLe : t - t₀ ≤ 3 * Δ := by linarith [htM.2, htDiff2]
    have hY23 : y ^ (2 / 3 : ℝ) ≤ Y₀ ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := by
      have hSq : y ^ (2 / 3 : ℝ) = y ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add' hyM.1 (by norm_num)]; norm_num
      rw [hSq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hyM.1 hy0.2 (by norm_num)) (Real.rpow_nonneg hyM.1 _)
    have hY13Le : y ^ (1 / 3 : ℝ) ≤ B₀ * Δ ^ 2 / (2 * S_err) :=
      (Real.rpow_le_rpow hyM.1 hyM.2 (by norm_num)).trans hYboxRpow
    calc |-(G (t, 0) - G (t, y)) - (t - t₀) * (u (t, y) - u (t, 0))|
        ≤ |G (t, 0) - G (t, y)| + |(t - t₀) * (u (t, y) - u (t, 0))| := by
          have := abs_sub (-(G (t, 0) - G (t, y))) ((t - t₀) * (u (t, y) - u (t, 0)))
          rwa [abs_neg] at this
      _ ≤ C_gap * y ^ (2 / 3 : ℝ) + (3 * Δ) * (M_ty * y ^ (1 / 3 : ℝ)) := by
          rw [abs_of_nonneg hD0, abs_mul, abs_of_pos htPos]
          exact add_le_add hD.2 (mul_le_mul htLe hS.2.2 (abs_nonneg _) (by positivity))
      _ ≤ S_err * y ^ (1 / 3 : ℝ) := by
          have h1 : C_gap * y ^ (2 / 3 : ℝ) ≤ C_gap * (Y₀ ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hY23 hCGap.le
          have hY13NN : 0 ≤ y ^ (1 / 3 : ℝ) := Real.rpow_nonneg hyM.1 _
          dsimp only [S_err]; nlinarith [h1, hY13NN, hCGap]
      _ ≤ S_err * (B₀ * Δ ^ 2 / (2 * S_err)) := mul_le_mul_of_nonneg_left hY13Le hSerr.le
      _ = (1 / 2) * B₀ * Δ ^ 2 := by field_simp [hSerr.ne']
  have hSubBox : Icc t₁ t₂ ×ˢ Icc 0 Y_box ⊆ Icc t₁ t₂ ×ˢ Icc 0 Y₀ := prod_mono Subset.rfl (Icc_subset_Icc le_rfl hYboxLe)
  have hSubBoxU : Icc t₁ t₂ ×ˢ Ioc 0 Y_box ⊆ U := (prod_mono Subset.rfl (Ioc_subset_Ioc le_rfl hYboxLe)).trans hBoxU
  obtain ⟨F, hFDiff, hFBound, hFSymm, hFId⟩ :=
    exists_characteristic_holomorphic_slope (ξ_star := ξ_star) ht ht0 hYboxPos hRdiskPos hMf hU hSubBoxU hG3 hGyNeg hPDE
      (hGCont.mono hSubBox) (huCont.mono hSubBox) (hρCont.mono hSubBox) huEq hρEq hρZero
      (fun p hp => hBound p (hSubBox hp))
      (fun s hs t ht' hlt => by
        have h1 := (hξBiLip s t hs ht' hlt.le).1
        have hPos : 0 < B₀ * Δ * (t - s) := mul_pos (mul_pos hB0 hΔ) (sub_pos.mpr hlt)
        linarith only [h1, hPos])
      (fun y hy => by
        have hDev := (abs_le.mp (hEdgeDev t₁ ⟨le_rfl, ht.le⟩ y hy)).2
        have hSep := (hξBiLip t₁ (1 / 2) ⟨le_rfl, ht.le⟩ hHalfIcc (by dsimp only [t₁]; linarith)).1
        have hStep : (1 / 2 : ℝ) - t₁ = Δ := by dsimp only [t₁]; ring
        rw [hStep] at hSep
        have hRLe : R_disk ≤ (1 / 2) * B₀ * Δ ^ 2 := min_le_left _ _
        dsimp only [ξ_star]; nlinarith only [hDev, hSep, hRLe])
      (fun y hy => by
        have hDev := (abs_le.mp (hEdgeDev t₂ ⟨ht.le, le_rfl⟩ y hy)).1
        have hSep := (hξBiLip (1 / 2) t₂ hHalfIcc ⟨ht.le, le_rfl⟩ (by dsimp only [t₂]; linarith)).1
        have hStep : t₂ - (1 / 2 : ℝ) = Δ := by dsimp only [t₂]; ring
        rw [hStep] at hSep
        have hRLe : R_disk ≤ (1 / 2) * B₀ * Δ ^ 2 := min_le_left _ _
        dsimp only [ξ_star]; nlinarith only [hDev, hSep, hRLe])
      (fun t htM => by
        have hRLe : R_disk ≤ Real.pi * Δ * c_lo * Y_box ^ (1 / 3 : ℝ) := min_le_right _ _
        have hρB := (hScaling t htM Y_box ⟨hYboxPos.le, hYboxLe⟩).1
        have htGe : Δ ≤ t - t₀ := by linarith only [htM.1, htDiff1]
        have h1 : Real.pi * Δ * (c_lo * Y_box ^ (1 / 3 : ℝ)) ≤ Real.pi * (t - t₀) * ρ (t, Y_box) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htGe Real.pi_pos.le) hρB
            (mul_nonneg hcLo.le (Real.rpow_nonneg hYboxPos.le _))
            (mul_nonneg Real.pi_pos.le (by linarith only [htGe, hΔ]))
        linarith only [hRLe, h1])
  -- Step 4: Invoke `edgeCurve_smooth_and_taylor_bounds` (Lemma 10.7 `gamma123`)!
  have hEdgeSmooth := edgeCurve_smooth_and_taylor_bounds ht ht0 hRdiskPos hMf hB0 hB01
    hγD hConc hFDiff hFBound hFSymm fun t htM hBall => by
      have hId := hFId (t, 0) ⟨htM, ⟨le_rfl, hYboxPos.le⟩⟩ (by
        dsimp only
        have hEq : (G (t, 0) : ℂ) - ((t - t₀ : ℝ) : ℂ) * ((u (t, 0) : ℂ) + (Real.pi : ℂ) * (ρ (t, 0) : ℂ) * I) =
            ((G (t, 0) - (t - t₀) * u (t, 0) : ℝ) : ℂ) := by
          rw [hρZero t htM]; simp [Complex.ofReal_sub, Complex.ofReal_mul]
        rwa [hEq])
      dsimp only at hId
      rw [hρZero t htM] at hId
      simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hId
  -- Note `V_unif` in `hEdgeSmooth` matches our `V_unif` since `t₁ - t₀ = Δ` and `t₂ - t₀ = 3 * Δ`!
  have hEpsInIoo (τ : ℝ) (hτ : τ ∈ Icc (-ε₀) ε₀) :
      (1 / 2 + τ) ∈ Ioo t₁ t₂ ∧ |ξ_edge (1 / 2 + τ) - ξ_star| < R_disk / 4 := by
    have hτAbs : |τ| ≤ ε₀ := abs_le.mpr hτ
    have hτΔ : |τ| ≤ Δ / 2 := hτAbs.trans (min_le_left _ _)
    have hInIoo : 1 / 2 + τ ∈ Ioo t₁ t₂ := by
      rw [abs_le] at hτΔ; dsimp only [t₁, t₂]; exact ⟨by linarith, by linarith⟩
    refine ⟨hInIoo, ?_⟩
    have hτR : |τ| ≤ R_disk / (16 * B₁ * Δ) := hτAbs.trans (min_le_right _ _)
    have hLip : |ξ_edge (1 / 2 + τ) - ξ_star| ≤ B₁ * (3 * Δ) * |τ| := by
      rcases le_total 0 τ with hGe | hLe
      · have hB := hξBiLip (1 / 2) (1 / 2 + τ) hHalfIcc (Ioo_subset_Icc_self hInIoo) (by linarith)
        rw [abs_of_nonneg (by dsimp only [ξ_star]; linarith [hB.1, mul_nonneg (mul_nonneg hB0.le hΔ.le) hGe]), abs_of_nonneg hGe]
        dsimp only [ξ_star]; linarith only [hB.2]
      · have hB := hξBiLip (1 / 2 + τ) (1 / 2) (Ioo_subset_Icc_self hInIoo) hHalfIcc (by linarith)
        rw [abs_sub_comm, abs_of_nonneg (by dsimp only [ξ_star]; linarith [hB.1, mul_nonneg (mul_nonneg hB0.le hΔ.le) (neg_nonneg.mpr hLe)]),
          abs_of_nonpos hLe]
        dsimp only [ξ_star]; linarith only [hB.2]
    calc |ξ_edge (1 / 2 + τ) - ξ_star| ≤ B₁ * (3 * Δ) * (R_disk / (16 * B₁ * Δ)) :=
          hLip.trans (mul_le_mul_of_nonneg_left hτR (by positivity))
      _ = (3 / 16) * R_disk := by field_simp [hB1.ne', hΔ.ne']
      _ < R_disk / 4 := by linarith only [hRdiskPos]
  -- Define `(a, b, c)` at `t = 1 / 2` and verify bounds `a, b ∈ [-C, C]`, `c ∈ [C⁻¹, C]`!
  let γ_c : ℝ → ℝ := fun τ => G (1 / 2 + τ, 0)
  let γ₁_c : ℝ → ℝ := fun τ => u (1 / 2 + τ, 0)
  let γ₂_c : ℝ → ℝ := fun τ => deriv (fun s => u (s, 0)) (1 / 2 + τ)
  let γ₃_c : ℝ → ℝ := fun τ => deriv (deriv (fun s => u (s, 0))) (1 / 2 + τ)
  let a : ℝ := G (1 / 2, 0)
  let b : ℝ := u (1 / 2, 0)
  let c : ℝ := -(deriv (fun s => u (s, 0)) (1 / 2)) / 2
  have hAtMid := hEdgeSmooth (1 / 2) (by simpa using (hEpsInIoo 0 ⟨by linarith, hε₀Pos.le⟩).1)
    (by dsimp only [ξ_star, ξ_edge]; rw [sub_self, abs_zero]; linarith only [hRdiskPos])
  have hcBnd : B₀ / 2 ≤ c ∧ c ≤ B₁ / 2 := by
    dsimp only [c]; constructor <;> linarith only [hAtMid.2.2.1.1, hAtMid.2.2.1.2]
  have hcPos : 0 < c := lt_of_lt_of_le (half_pos hB0) hcBnd.1
  have haMem : a ∈ Icc (-C) C := abs_le.mp (hGmidBnd.trans (by
    have h1 : M_γ + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    linarith))
  have hbMem : b ∈ Icc (-C) C := abs_le.mp (humidBnd.trans (by
    have h1 : M_γ + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    linarith))
  have hcMem : c ∈ Icc C⁻¹ C := by
    have hC1 : B₁ / 2 + 1 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hC2 : 2 / B₀ + 1 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    constructor
    · have hInv : C⁻¹ ≤ (2 / B₀)⁻¹ := (inv_le_inv₀ (by linarith) (by positivity)).mpr (by linarith)
      rw [inv_div] at hInv; exact hInv.trans hcBnd.1
    · exact hcBnd.2.trans (by linarith)
  -- Step 5: Cubic Taylor bound for `γ_c` and Lipschitz bound for `c_τ = -γ₂_c τ / 2` on `[-ε₀, ε₀]`!
  have hTaylorRes := cubic_taylor_remainder_of_C3 hε₀Pos hVunif0
    (g := γ_c) (g₁ := γ₁_c) (g₂ := γ₂_c) (g₃ := γ₃_c)
    (fun s hs => by
      have hShift : HasDerivAt (fun r => (1 / 2 : ℝ) + r) 1 s := (hasDerivAt_id' s).const_add (1 / 2 : ℝ)
      simpa [γ_c, γ₁_c, Function.comp_def] using (hγD (1 / 2 + s) (Ioo_subset_Icc_self (hEpsInIoo s hs).1)).comp s hShift)
    (fun s hs => by
      have hShift : HasDerivAt (fun r => (1 / 2 : ℝ) + r) 1 s := (hasDerivAt_id' s).const_add (1 / 2 : ℝ)
      have hSm := hEdgeSmooth (1 / 2 + s) (hEpsInIoo s hs).1 ((hEpsInIoo s hs).2.trans (by linarith only [hRdiskPos]))
      simpa [γ₁_c, γ₂_c, Function.comp_def] using hSm.1.comp s hShift)
    (fun s hs => by
      have hShift : HasDerivAt (fun r => (1 / 2 : ℝ) + r) 1 s := (hasDerivAt_id' s).const_add (1 / 2 : ℝ)
      have hSm := hEdgeSmooth (1 / 2 + s) (hEpsInIoo s hs).1 ((hEpsInIoo s hs).2.trans (by linarith only [hRdiskPos]))
      simpa [γ₂_c, γ₃_c, Function.comp_def] using hSm.2.1.comp s hShift)
    (fun s hs => by
      have hSm := hEdgeSmooth (1 / 2 + s) (hEpsInIoo s hs).1 ((hEpsInIoo s hs).2.trans (by linarith only [hRdiskPos]))
      have hVeq : 3 * B₁ / (t₁ - t₀) + 6 * M_f * (t₂ - t₀) ^ 4 * B₁ ^ 3 / (R_disk / 4) ^ 3 = V_unif := by
        rw [htDiff1, htDiff2]
      exact hSm.2.2.2.1.trans_eq hVeq)
  have hγTaylor (τ : ℝ) (hτ : τ ∈ Icc (-ε₀) ε₀) : |γ_c τ - (a + b * τ - c * τ ^ 2)| ≤ V_unif * |τ| ^ 3 := by
    have h1 := hTaylorRes.2 τ hτ
    convert h1 using 2
    dsimp only [γ_c, γ₁_c, γ₂_c, a, b, c]; simp; ring
  -- Step 6: Density estimate (Lemma 10.8) and cumulative mass bound (10.55) on `[-ε₀, ε₀] × [0, W₀]`!
  let T_flow (τ : ℝ) (z : ℝ) : ℝ := (ν (projIcc 0 1 zero_le_one (1 / 2 + τ))).real (Ici z)
  have hMassEst (τ : ℝ) (hτ : τ ∈ Icc (-ε₀) ε₀) (w : ℝ) (hw : w ∈ Icc 0 W₀) :
      |T_flow τ (γ_c τ - w) - continuumEdgeTailCoefficient c * w ^ (3 / 2 : ℝ)| ≤
        K_dens * (|τ| * w ^ (3 / 2 : ℝ) + w ^ 2) := by
    let t : ℝ := 1 / 2 + τ
    have htInfo := hEpsInIoo τ hτ
    have htIoo : t ∈ Ioo t₁ t₂ := htInfo.1
    have htIcc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self htIoo
    have hSm := hEdgeSmooth t htIoo (htInfo.2.trans (by linarith only [hRdiskPos]))
    obtain ⟨hTCont, hTZero, hGInv, hTG⟩ := hNuLink t htIcc
    -- Strict decrease of `y ↦ G (t, y)` on `[0, Y_box]`
    have hGStrict : StrictAntiOn (fun y => G (t, y)) (Icc 0 Y_box) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 Y_box)
        (hGCont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htIcc, ⟨hy.1, hy.2.trans hYboxLe⟩⟩)
        fun y hy => ?_
      rw [interior_Icc] at hy
      have hMem : (t, y) ∈ U := hSubBoxU ⟨htIcc, Ioo_subset_Ioc_self hy⟩
      have hD : HasDerivAt (fun s => G (t, s)) (fderiv ℝ G (t, y) (0, 1)) y :=
        ((hG3.contDiffAt (hU.mem_nhds hMem)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
      rw [hD.deriv]; exact hGyNeg (t, y) hMem
    have hwGap : w ≤ G (t, 0) - G (t, Y_box) :=
      hw.2.trans ((min_le_left _ _).trans (hDepthBnd t htIcc Y_box ⟨hYboxPos.le, hYboxLe⟩).1)
    -- Express `T_flow τ (γ_c τ - w)` as `∫ x in (γ_c τ - w)..(γ_c τ), ρ (t, T_flow τ x)`!
    have hFTC := tail_eq_integral_density_of_inverse hYboxPos hw.1 hwGap
      (hGCont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htIcc, ⟨hy.1, hy.2.trans hYboxLe⟩⟩)
      hGStrict
      (fun y hy => by
        have hMem : (t, y) ∈ U := hSubBoxU ⟨htIcc, hy⟩
        have hD : HasDerivAt (fun s => G (t, s)) (fderiv ℝ G (t, y) (0, 1)) y :=
          ((hG3.contDiffAt (hU.mem_nhds hMem)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
            ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
        have hEq : fderiv ℝ G (t, y) (0, 1) = -(ρ (t, y))⁻¹ := by rw [hρEq (t, y) hMem, inv_neg, inv_inv, neg_neg]
        rwa [hEq] at hD)
      (hρCont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htIcc, ⟨hy.1, hy.2.trans hYboxLe⟩⟩)
      (fun y hy => lt_of_lt_of_le (mul_pos hcLo (Real.rpow_pos_of_pos hy.1 _)) (hScaling t htIcc y ⟨hy.1.le, hy.2.trans hYboxLe⟩).1)
      (hρZero t htIcc) hTCont (fun y hy => hTG y ⟨hy.1, hy.2.trans hYboxLe⟩)
    rw [show T_flow τ (γ_c τ - w) = ∫ s in (γ_c τ - w)..(γ_c τ), ρ (t, T_flow τ s) from hFTC]
    -- Apply `cumulativeEdgeMass_error_of_density` with `ρ_phys x := ρ (t, T_flow τ x)`!
    have hMapT (s : ℝ) (hs : s ∈ Icc 0 w) :
        T_flow τ (γ_c τ - s) ∈ Icc 0 Y_box ∧ G (t, T_flow τ (γ_c τ - s)) = γ_c τ - s := by
      have hIn : γ_c τ - s ∈ Icc (G (t, Y_box)) (G (t, 0)) := ⟨by dsimp only [γ_c, t]; linarith [hs.2, hwGap], by dsimp only [γ_c, t]; linarith [hs.1]⟩
      obtain ⟨y, hy, hyEq⟩ := intermediate_value_Icc' hYboxPos.le
        (hGCont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨htIcc, ⟨hy.1, hy.2.trans hYboxLe⟩⟩) hIn
      dsimp only [Function.comp_apply, id_eq] at hyEq
      have hTy : T_flow τ (γ_c τ - s) = y := by rw [← hyEq]; exact hTG y ⟨hy.1, hy.2.trans hYboxLe⟩
      exact ⟨hTy.symm ▸ hy, by rw [hTy]; exact hyEq⟩
    have hIntρ : IntervalIntegrable (fun s : ℝ => ρ (t, T_flow τ (γ_c τ - s))) volume 0 w := by
      have hYMap : MapsTo (fun y : ℝ => (t, y)) (Icc 0 Y_box) (Icc t₁ t₂ ×ˢ Icc 0 Y₀) :=
        fun y hy => ⟨htIcc, ⟨hy.1, hy.2.trans hYboxLe⟩⟩
      have hC : ContinuousOn (fun s => ρ (t, T_flow τ (γ_c τ - s))) (Icc 0 w) :=
        (hρCont.comp (continuous_const.prodMk continuous_id).continuousOn hYMap).comp
          (hTCont.comp (continuous_const.sub continuous_id)).continuousOn fun s hs => (hMapT s hs).1
      rw [← uIcc_of_le hw.1] at hC; exact hC.intervalIntegrable
    refine cumulativeEdgeMass_error_of_density hKdens0 hw.1 hIntρ fun s hs => ?_
    rcases hs.1.eq_or_lt with rfl | hsPos
    · have h0 : T_flow τ (γ_c τ - 0) = 0 := by rw [sub_zero]; exact hTG 0 ⟨le_rfl, hY0.le⟩
      rw [h0, hρZero t htIcc, Real.sqrt_zero, mul_zero, sub_zero, abs_zero]
      positivity
    -- Now `s ∈ Ioc 0 w` (`s > 0`): let `y_s := T_flow τ (γ_c τ - s)` and apply `characteristic_quadratic_of_taylor` + `density_estimate_of_characteristic`!
    let y_s : ℝ := T_flow τ (γ_c τ - s)
    obtain ⟨hysBox, hGys⟩ := hMapT s hs
    have hys0 : y_s ∈ Icc 0 Y₀ := ⟨hysBox.1, hysBox.2.trans hYboxLe⟩
    let s_t : ℝ := t - t₀
    have hstPos : 0 < s_t := by dsimp only [s_t]; linarith [htIoo.1, htDiff1]
    have hstLe : s_t ≤ 3 * Δ := by dsimp only [s_t]; linarith [htIoo.2, htDiff2]
    let c_τ : ℝ := -(deriv (fun r => u (r, 0)) t) / 2
    have hcτPos : 0 < c_τ := by dsimp only [c_τ]; linarith [hB0, hSm.2.2.1.2]
    have hcτLe : c_τ ≤ B₁ / 2 := by dsimp only [c_τ]; linarith [hSm.2.2.1.1]
    have hCurv : |c_τ - c| ≤ (V_unif / 2) * |τ| := by
      have h1 := hTaylorRes.1 τ hτ
      have hEq : c_τ - c = -(γ₂_c τ - γ₂_c 0) / 2 := by dsimp only [c_τ, c, γ₂_c, t]; simp; ring
      rw [hEq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h1]
    let f_ch_s : ℂ := (u (t, y_s) : ℂ) + (Real.pi * ρ (t, y_s) : ℂ) * I
    let z_ch_s : ℂ := (G (t, y_s) : ℂ) - (s_t : ℂ) * f_ch_s
    let w_s : ℂ := z_ch_s - (ξ_edge t : ℂ)
    -- Bound `‖w_s‖ ≤ C_w * √s`!
    have hysNN : 0 ≤ y_s := hysBox.1
    have hys13 : y_s ^ (1 / 3 : ℝ) ≤ Real.sqrt s / Real.sqrt c_gap := by
      have h1 : c_gap * y_s ^ (2 / 3 : ℝ) ≤ s := by
        have hD := (hDepthBnd t htIcc y_s hys0).1; dsimp only [γ_c, t] at hGys; linarith only [hD, hGys]
      have hSq : (y_s ^ (1 / 3 : ℝ)) ^ 2 = y_s ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hysNN]; norm_num
      have hSqLe : (Real.sqrt c_gap * y_s ^ (1 / 3 : ℝ)) ^ 2 ≤ (Real.sqrt s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hcGap.le, hSq, Real.sq_sqrt hsPos.le]; exact h1
      have hProdNN : 0 ≤ Real.sqrt c_gap * y_s ^ (1 / 3 : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg c_gap) (Real.rpow_nonneg hysNN _)
      have hProdLe : Real.sqrt c_gap * y_s ^ (1 / 3 : ℝ) ≤ Real.sqrt s := by
        have hAbs := sq_le_sq.mp hSqLe
        rwa [abs_of_nonneg hProdNN, abs_of_nonneg (Real.sqrt_nonneg s)] at hAbs
      exact (le_div_iff₀ (Real.sqrt_pos.mpr hcGap)).mpr (by linarith only [hProdLe])
    have hwNorm : ‖w_s‖ ≤ C_w * Real.sqrt s := by
      have hDecomp : w_s = ((-s : ℝ) : ℂ) - (s_t : ℂ) * (((u (t, y_s) - u (t, 0) : ℝ) : ℂ) + ((Real.pi * ρ (t, y_s) : ℝ) : ℂ) * I) := by
        dsimp only [w_s, z_ch_s, f_ch_s, ξ_edge, s_t]
        rw [hGys]; dsimp only [γ_c, t]; push_cast; ring
      rw [hDecomp]
      have hN1 : ‖((-s : ℝ) : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hsPos]
      have hN2 : ‖(s_t : ℂ) * (((u (t, y_s) - u (t, 0) : ℝ) : ℂ) + ((Real.pi * ρ (t, y_s) : ℝ) : ℂ) * I)‖ ≤
          3 * Δ * (|u (t, y_s) - u (t, 0)| + Real.pi * ρ (t, y_s)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hstPos.le]
        have hTri := norm_add_le (((u (t, y_s) - u (t, 0) : ℝ) : ℂ)) (((Real.pi * ρ (t, y_s) : ℝ) : ℂ) * I)
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le
            ((mul_nonneg hcLo.le (Real.rpow_nonneg hysNN _)).trans (hScaling t htIcc y_s hys0).1))] at hTri
        exact mul_le_mul hstLe hTri (norm_nonneg _) (by positivity)
      have hSc := hScaling t htIcc y_s hys0
      have hsLeGap : s ≤ W_gap := hs.2.trans (hw.2.trans (min_le_left _ _))
      have hsSqrt : s ≤ Real.sqrt W_gap * Real.sqrt s := by
        have h1 : Real.sqrt s ≤ Real.sqrt W_gap := Real.sqrt_le_sqrt hsLeGap
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg s)
        rwa [Real.mul_self_sqrt hsPos.le] at h2
      have hRest : 3 * Δ * (|u (t, y_s) - u (t, 0)| + Real.pi * ρ (t, y_s)) ≤
          (3 * Δ * (M_ty + Real.pi * c_hi) / Real.sqrt c_gap) * Real.sqrt s := by
        have h1 : |u (t, y_s) - u (t, 0)| + Real.pi * ρ (t, y_s) ≤ (M_ty + Real.pi * c_hi) * y_s ^ (1 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hSc.2.1 Real.pi_pos.le
          linarith only [hSc.2.2, this]
        calc 3 * Δ * (|u (t, y_s) - u (t, 0)| + Real.pi * ρ (t, y_s))
            ≤ 3 * Δ * ((M_ty + Real.pi * c_hi) * (Real.sqrt s / Real.sqrt c_gap)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hys13 (by positivity))) (by positivity)
          _ = (3 * Δ * (M_ty + Real.pi * c_hi) / Real.sqrt c_gap) * Real.sqrt s := by ring
      have hTriW := norm_sub_le ((-s : ℝ) : ℂ) ((s_t : ℂ) * (((u (t, y_s) - u (t, 0) : ℝ) : ℂ) + ((Real.pi * ρ (t, y_s) : ℝ) : ℂ) * I))
      rw [hN1] at hTriW
      dsimp only [C_w]
      have hSqS0 := Real.sqrt_nonneg s
      nlinarith only [hTriW, hN2, hsSqrt, hRest, hSqS0]
    -- Verify `‖w_s‖ ≤ R_disk / 4` and `z_ch_s ∈ ball (ξ_star : ℂ) R_disk`!
    have hwQuarter : ‖w_s‖ ≤ R_disk / 4 := by
      have hsLe : s ≤ (R_disk / (4 * C_w)) ^ 2 := hs.2.trans (hw.2.trans (min_le_right _ _))
      have hSqrt : Real.sqrt s ≤ R_disk / (4 * C_w) := by
        have h1 := Real.sqrt_le_sqrt hsLe
        rwa [Real.sqrt_sq (by positivity)] at h1
      calc ‖w_s‖ ≤ C_w * (R_disk / (4 * C_w)) := hwNorm.trans (mul_le_mul_of_nonneg_left hSqrt hCwPos.le)
        _ = R_disk / 4 := by field_simp [hCwPos.ne']
    have hzBall : z_ch_s ∈ Metric.ball (ξ_star : ℂ) R_disk := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hEq : z_ch_s - (ξ_star : ℂ) = w_s + ((ξ_edge t - ξ_star : ℝ) : ℂ) := by
        dsimp only [w_s]; push_cast; ring
      rw [hEq]
      have h1 := norm_add_le w_s ((ξ_edge t - ξ_star : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith only [h1, hwQuarter, htInfo.2, hRdiskPos]
    have hFzs : F ((ξ_edge t : ℂ) + w_s) = f_ch_s := by
      have hAdd : (ξ_edge t : ℂ) + w_s = z_ch_s := by dsimp only [w_s]; ring
      rw [hAdd]; exact hFId (t, y_s) ⟨htIcc, hysBox⟩ hzBall
    have hFedge : F (ξ_edge t : ℂ) = (u (t, 0) : ℂ) := by
      have hMemE : (ξ_edge t : ℂ) ∈ Metric.ball (ξ_star : ℂ) R_disk := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact htInfo.2.trans (by linarith only [hRdiskPos])
      have hId := hFId (t, 0) ⟨htIcc, ⟨le_rfl, hYboxPos.le⟩⟩ (by
        dsimp only
        have hEq : (G (t, 0) : ℂ) - ((t - t₀ : ℝ) : ℂ) * ((u (t, 0) : ℂ) + (Real.pi : ℂ) * (ρ (t, 0) : ℂ) * I) = (ξ_edge t : ℂ) := by
          rw [hρZero t htIcc]; dsimp only [ξ_edge]; push_cast; ring
        rwa [hEq])
      dsimp only at hId
      rw [hρZero t htIcc] at hId
      simpa [ξ_edge, Complex.ofReal_sub, Complex.ofReal_mul] using hId
    -- Apply `characteristicCauchy_quadratic_remainder` on `closedBall (ξ_edge t : ℂ) (R_disk / 2) ⊆ ball (ξ_star : ℂ) R_disk`!
    let R_half : ℝ≥0 := ⟨R_disk / 2, by positivity⟩
    have hRhalfPos : 0 < R_half := by change (0 : ℝ) < R_disk / 2; positivity
    have hCBSub : Metric.closedBall (ξ_edge t : ℂ) R_half ⊆ Metric.ball (ξ_star : ℂ) R_disk := fun v hv => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      rw [Metric.mem_ball, dist_eq_norm]
      have hEq : v - (ξ_star : ℂ) = (v - (ξ_edge t : ℂ)) + ((ξ_edge t - ξ_star : ℝ) : ℂ) := by push_cast; ring
      rw [hEq]
      have h1 := norm_add_le (v - (ξ_edge t : ℂ)) ((ξ_edge t - ξ_star : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have hrV : (R_half : ℝ) = R_disk / 2 := rfl
      linarith only [hv, h1, htInfo.2, hrV, hRdiskPos]
    have hTaylorF := characteristicCauchy_quadratic_remainder hRhalfPos hMf
      (hFDiff.mono hCBSub) (fun v hv => hFBound v (hCBSub hv)) (w := w_s) (by
        change ‖w_s‖ ≤ (R_disk / 2) / 2; linarith only [hwQuarter])
    rw [hSm.2.2.2.2.1, hSm.2.2.2.2.2] at hTaylorF
    have hQuadCoef : ((-((t - t₀) ^ 3 * deriv (fun r => u (r, 0)) t)⁻¹ : ℝ) : ℂ) / 2 =
        (((4 * c_τ * s_t ^ 3)⁻¹ : ℝ) : ℂ) := by
      have hR : -((t - t₀) ^ 3 * deriv (fun r => u (r, 0)) t)⁻¹ / 2 = (4 * c_τ * s_t ^ 3)⁻¹ := by
        dsimp only [c_τ, s_t]
        have hNe1 : (t - t₀) ^ 3 ≠ 0 := pow_ne_zero 3 hstPos.ne'
        have hNe2 : deriv (fun r => u (r, 0)) t ≠ 0 := by linarith only [hB0, hSm.2.2.1.2]
        field_simp [hNe1, hNe2]; ring
      rw [← hR]; push_cast; rfl
    rw [hQuadCoef] at hTaylorF
    -- Apply `characteristic_quadratic_of_taylor` and `density_estimate_of_characteristic`!
    have hXEq : ((γ_c τ - s : ℝ) : ℂ) = (ξ_edge t : ℂ) + w_s + (s_t : ℂ) * F ((ξ_edge t : ℂ) + w_s) := by
      rw [hFzs]; dsimp only [w_s, z_ch_s]; rw [hGys]; ring
    have hEdgeEq : (γ_c τ : ℂ) = (ξ_edge t : ℂ) + (s_t : ℂ) * F (ξ_edge t : ℂ) := by
      rw [hFedge]; dsimp only [ξ_edge, s_t, γ_c, t]; push_cast; ring
    have hρEqC : ρ (t, y_s) = (F ((ξ_edge t : ℂ) + w_s)).im / Real.pi := by
      rw [hFzs]; dsimp only [f_ch_s]; simp [mul_div_cancel_left₀ _ Real.pi_ne_zero]
    obtain ⟨E, hEEq, hEBnd, hρIm⟩ := characteristic_quadratic_of_taylor
      (hr := (by linarith only [hsPos] : 0 < γ_c τ - (γ_c τ - s)))
      hstPos hcτPos hstLe hMrem0 hXEq hEdgeEq hρEqC
      (by simpa only [sub_sub_cancel] using hwNorm) hTaylorF
    rw [sub_sub_cancel] at hEEq hEBnd
    have hImLe0 : w_s.im ≤ 0 := by
      dsimp only [w_s, z_ch_s, f_ch_s]; simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.add_im, Complex.add_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
        add_zero, zero_mul, zero_add, sub_zero]
      have hρ0 : 0 ≤ ρ (t, y_s) := (mul_nonneg hcLo.le (Real.rpow_nonneg hysNN _)).trans (hScaling t htIcc y_s hys0).1
      have h1 : 0 ≤ Real.pi * ρ (t, y_s) := mul_nonneg Real.pi_pos.le hρ0
      nlinarith only [hstPos, h1]
    exact density_estimate_of_characteristic hsPos hstPos hcτPos hcPos hcτLe hKE0 (by positivity)
      hCurv hImLe0 hEEq hEBnd hρIm |>.trans (mul_le_mul_of_nonneg_right (add_le_add_right (by
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (half_pos hB0)))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcBnd.1) Real.pi_pos.le)) _) (by positivity))
  -- Step 7: Apply `continuumEdgeExpansion_uniform_of_cumulativeMass` and wrap into `(C, ε)`!
  obtain ⟨_, _, hUnifExp⟩ := continuumEdgeExpansion_uniform_of_cumulativeMass
    (T := T_flow) (G := fun t y => invertedHeight (ν (projIcc 0 1 zero_le_one t)) y) (γ := γ_c)
    (a := a) (b := b) (c := c) (c_min := B₀ / 2) (W₀ := W₀) (ε₀ := ε₀) (K := K_dens) (V := V_unif)
    (half_pos hB0) hcBnd.1 hW₀Pos hε₀Pos hKdens0 hVunif0
    (fun τ hτ => (hNuLink (1 / 2 + τ) (Ioo_subset_Icc_self (hEpsInIoo τ hτ).1)).1)
    (fun τ hτ => (hNuLink (1 / 2 + τ) (Ioo_subset_Icc_self (hEpsInIoo τ hτ).1)).2.1)
    (fun τ hτ => (hNuLink (1 / 2 + τ) (Ioo_subset_Icc_self (hEpsInIoo τ hτ).1)).2.2.1 0 ⟨le_rfl, hY0.le⟩ |>.symm)
    (fun τ _ y hy => invertedHeight_of_pos _ hy)
    hMassEst hγTaylor
  refine ⟨a, haMem, b, hbMem, c, hcMem, fun τ hτ => ?_⟩
  have hτUnif : τ ∈ Icc (-ε_unif) ε_unif := ⟨(neg_le_neg (min_le_left _ _)).trans hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hτEps0 : τ ∈ Icc (-ε₀) ε₀ := by
    have hLe : ε_unif ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨(neg_le_neg hLe).trans hτUnif.1, hτUnif.2.trans hLe⟩
  refine ⟨⟨γ_c τ + 1, (hNuLink (1 / 2 + τ) (Ioo_subset_Icc_self (hEpsInIoo τ hτEps0).1)).2.1 _ (by linarith)⟩,
    fun y hy => ?_⟩
  have hyUnif : y ∈ Icc 0 ε_unif := ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
  exact (hUnifExp τ hτUnif y hyUnif).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (add_nonneg (add_nonneg (pow_nonneg (abs_nonneg τ) 3)
      (mul_nonneg (abs_nonneg τ) (Real.rpow_nonneg hy.1 _))) hy.1))

end

end AggarwalHuang
