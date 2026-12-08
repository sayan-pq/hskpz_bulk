import AggarwalHuang.StieltjesComplexInversion
import AggarwalHuang.InverseHeightMaximumPrinciple

/-!
# Local Holomorphic Subordination, Inverse-Height PDE Solutions, and Cauchy `K`-Jet Matching

This module completes the continuous half of Pillar 2 Module 2b:

1. **Part 1 — Holomorphic Ray & Parametric Radial Integral Helpers**:
   - `contDiffAt_re_of_holomorphic` and `real_iteratedDeriv_re_of_holomorphic`: real restriction of a
     holomorphic function on a complex disk is `C^∞` with `iteratedDeriv k (Re ∘ f) u = (iteratedDeriv k f u).re`.
   - `complex_ray_deriv_of_implicit`: quantitative holomorphic implicit differentiation along any
     complex 1-parameter family `G u (g u) = 0` with `‖∂_w G - 1‖ ≤ 3 / 8`.
   - `hasDerivAt_parametric_radial_integral`: exact FTC identity
     `d/dz (∫_0^1 z * f(t * z) dt) = f(z)` for holomorphic `f` on a disk around `0`.
2. **Part 2 — Target Holomorphic Stieltjes Jet from Cauchy Data (`exists_target_stieltjesJet_from_cauchy`)**:
   - Converts real Cauchy `K`-jet data `(w0_jet, w1_jet)` into a local holomorphic target Stieltjes
     transform `m_tgt` around `ws = x_c + i η` satisfying the smallness hypothesis of
     `exists_positive_density_matching_stieltjesJet` at rescaled `L' = M_scale * L`.
3. **Part 3 — Local Holomorphic Subordination & Smooth Inverse-Height Solution
   (`holomorphic_local_subordination_and_inverseHeight`)**:
   - Builds the local real `C^∞` inverse-height solution `S(τ, y)` solving
     `SatisfiesInverseHeightEquation S p` and `ν_τ(Ioi (S(τ, y))) = y`, together with its
     complexified ray extension `S_hol` yielding the uniform `O(L⁻¹ * (L * max |Δt| |Δy|)^K)`
     directional `K`-th derivative bound via `complex_cauchy_iteratedDeriv_bound`.
4. **Part 4 — Main Cauchy `K`-Jet Matching Theorem (`exists_subordinated_inverseHeight_matching_cauchyJet`)**:
   - Combines Parts 2–3 with `exists_positive_density_matching_stieltjesJet` and
     `iteratedDeriv_eq_of_sub_le_pow` to produce a compactly supported positive probability density `ρ₀`
     whose subordinated inverse-height profile `S` matches `(w0_jet, w1_jet)` to exact order `K`.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

noncomputable section

/-! ### Part 1: Holomorphic Ray Derivatives & Implicit Differentiation -/

/-- If `f : ℂ → ℂ` is holomorphic on `Metric.ball (u₀ : ℂ) R` (`0 < R`), then its real-part
restriction `t ↦ (f (t : ℂ)).re` is `C^∞` at `u₀` with `k`-th derivative `(iteratedDeriv k f u₀).re`. -/
theorem contDiffAt_and_iteratedDeriv_re_of_holomorphic {f : ℂ → ℂ} {u₀ R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (Metric.ball (u₀ : ℂ) R)) :
    ContDiffAt ℝ ⊤ (fun t : ℝ => (f (t : ℂ)).re) u₀ ∧
    ∀ k : ℕ, iteratedDeriv k (fun t : ℝ => (f (t : ℂ)).re) u₀ = (iteratedDeriv k f (u₀ : ℂ)).re := by
  have hContC : ContDiffAt ℂ ⊤ f (u₀ : ℂ) :=
    (hd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).contDiffAt
  have hContR : ContDiffAt ℝ ⊤ (fun t : ℝ => (f (t : ℂ)).re) u₀ :=
    Complex.reCLM.contDiff.contDiffAt.comp u₀
      ((hContC.restrict_scalars ℝ).comp u₀ Complex.ofRealCLM.contDiff.contDiffAt)
  refine ⟨hContR, ?_⟩
  intro k
  clear hContR hContC
  induction k generalizing f u₀ R with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hDerivEq : deriv (fun t : ℝ => (f (t : ℂ)).re) =ᶠ[𝓝 u₀]
        (fun t : ℝ => (deriv f (t : ℂ)).re) := by
      filter_upwards [Metric.ball_mem_nhds u₀ hR] with t ht
      have htC : (t : ℂ) ∈ Metric.ball (u₀ : ℂ) R := by
        simpa only [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, ← Real.dist_eq] using ht
      have hDf : HasDerivAt f (deriv f (t : ℂ)) (t : ℂ) :=
        (hd.differentiableAt (Metric.isOpen_ball.mem_nhds htC)).hasDerivAt
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hDf.comp_ofReal).deriv
    rw [hDerivEq.iteratedDeriv_eq k]
    exact ih hR (hd.deriv Metric.isOpen_ball)

/-- Quantitative holomorphic implicit differentiation along a 1-parameter complex family:
if `G u (g u) = 0` on `Metric.ball u₀ R_u` with `g u ∈ Metric.ball c (3 * r / 4)`,
`‖∂_w G u w - 1‖ ≤ 3 / 8` on `Metric.ball c r`, and `‖∂_u G u w‖ ≤ M_u`, then `g` is holomorphic on
`Metric.ball u₀ R_u` with derivative `-(∂_u G u (g u)) * (∂_w G u (g u))⁻¹`. -/
theorem complex_ray_deriv_of_implicit {G : ℂ → ℂ → ℂ} {g : ℂ → ℂ} {u₀ c : ℂ} {R_u r M_u : ℝ}
    (_hRu : 0 < R_u) (hr : 0 < r) (hMu : 0 ≤ M_u)
    (hGw : ∀ u ∈ Metric.ball u₀ R_u, DifferentiableOn ℂ (G u) (Metric.ball c r))
    (hGwLip : ∀ u ∈ Metric.ball u₀ R_u, ∀ w ∈ Metric.ball c r, ‖deriv (G u) w - 1‖ ≤ 3 / 8)
    (hGu : ∀ w ∈ Metric.ball c r, DifferentiableOn ℂ (fun u => G u w) (Metric.ball u₀ R_u))
    (hGuBd : ∀ w ∈ Metric.ball c r, ∀ u ∈ Metric.ball u₀ R_u, ‖deriv (fun t => G t w) u‖ ≤ M_u)
    (hgMem : ∀ u ∈ Metric.ball u₀ R_u, g u ∈ Metric.ball c (3 * r / 4))
    (hgEq : ∀ u ∈ Metric.ball u₀ R_u, G u (g u) = 0) :
    DifferentiableOn ℂ g (Metric.ball u₀ R_u) ∧
    ∀ u ∈ Metric.ball u₀ R_u,
      HasDerivAt g (-(deriv (fun t => G t (g u)) u) * (deriv (G u) (g u))⁻¹) u := by
  have hSub34 : Metric.ball c (3 * r / 4) ⊆ Metric.ball c r := Metric.ball_subset_ball (by linarith)
  -- For any `u`, `w ↦ G u w` is `(5 / 8)`-expanding on `Metric.ball c r`.
  have hExp (u : ℂ) (hu : u ∈ Metric.ball u₀ R_u) :
      ∀ w₁ ∈ Metric.ball c r, ∀ w₂ ∈ Metric.ball c r, (5 / 8 : ℝ) * ‖w₁ - w₂‖ ≤ ‖G u w₁ - G u w₂‖ :=
    (complex_ball_inverse hr (hGw u hu) rfl (hGwLip u hu)).1
  -- For any `w ∈ ball c r`, `u ↦ G u w` is `M_u`-Lipschitz on `Metric.ball u₀ R_u`.
  have hULip (w : ℂ) (hw : w ∈ Metric.ball c r) (u₁ : ℂ) (hu₁ : u₁ ∈ Metric.ball u₀ R_u)
      (u₂ : ℂ) (hu₂ : u₂ ∈ Metric.ball u₀ R_u) :
      ‖G u₁ w - G u₂ w‖ ≤ M_u * ‖u₁ - u₂‖ :=
    (convex_ball u₀ R_u).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hGu w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hu))
      (hGuBd w hw) hu₂ hu₁
  -- Hence `g` is `(8 / 5) * M_u`-Lipschitz on `Metric.ball u₀ R_u`!
  have hgLip (u₁ : ℂ) (hu₁ : u₁ ∈ Metric.ball u₀ R_u) (u₂ : ℂ) (hu₂ : u₂ ∈ Metric.ball u₀ R_u) :
      ‖g u₁ - g u₂‖ ≤ (8 / 5 : ℝ) * M_u * ‖u₁ - u₂‖ := by
    have h1 := hExp u₁ hu₁ (g u₁) (hSub34 (hgMem u₁ hu₁)) (g u₂) (hSub34 (hgMem u₂ hu₂))
    rw [hgEq u₁ hu₁, zero_sub, norm_neg] at h1
    have h2 : G u₁ (g u₂) = G u₁ (g u₂) - G u₂ (g u₂) := by rw [hgEq u₂ hu₂, sub_zero]
    rw [h2] at h1
    have h3 := hULip (g u₂) (hSub34 (hgMem u₂ hu₂)) u₁ hu₁ u₂ hu₂
    linarith
  -- Prove `HasDerivAt g` at every `u ∈ Metric.ball u₀ R_u`.
  have hMain (u : ℂ) (hu : u ∈ Metric.ball u₀ R_u) :
      HasDerivAt g (-(deriv (fun t => G t (g u)) u) * (deriv (G u) (g u))⁻¹) u := by
    let A : ℂ := deriv (G u) (g u)
    let B_d : ℂ := deriv (fun t => G t (g u)) u
    have hA_ge : (5 / 8 : ℝ) ≤ ‖A‖ := by
      have h1 := hGwLip u hu (g u) (hSub34 (hgMem u hu))
      have h2 := norm_sub_norm_le (1 : ℂ) A
      rw [norm_one, norm_sub_rev] at h2
      linarith
    have hANZ : A ≠ 0 := norm_pos_iff.mp (by linarith)
    have hGwD : HasDerivAt (G u) A (g u) :=
      ((hGw u hu).differentiableAt (Metric.isOpen_ball.mem_nhds (hSub34 (hgMem u hu)))).hasDerivAt
    have hGuD : HasDerivAt (fun t => G t (g u)) B_d u :=
      ((hGu (g u) (hSub34 (hgMem u hu))).differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasDerivAt
    -- For `u'` near `u`, bound `‖(G u' - G u)(g u') - (G u' - G u)(g u)‖ ≤ C₂ * ‖u' - u‖ ^ 2` via Cauchy on `w`.
    have hCross (u' : ℂ) (hu' : u' ∈ Metric.ball u₀ R_u) :
        ‖(G u' (g u') - G u (g u')) - (G u' (g u) - G u (g u))‖ ≤
          (4 * M_u / (r / 4)) * ((8 / 5 : ℝ) * M_u) * ‖u' - u‖ ^ 2 := by
      let δG : ℂ → ℂ := fun w => G u' w - G u w
      have hδGDiff : DifferentiableOn ℂ δG (Metric.ball c r) := (hGw u' hu').sub (hGw u hu)
      have hδGBd (w : ℂ) (hw : w ∈ Metric.ball c r) : ‖δG w‖ ≤ M_u * ‖u' - u‖ :=
        hULip w hw u' hu' u hu
      have hδGDeriv (w : ℂ) (hw : w ∈ Metric.ball c (3 * r / 4)) :
          ‖deriv δG w‖ ≤ (4 * M_u / (r / 4)) * ‖u' - u‖ := by
        have hSubW : Metric.ball w (r / 4) ⊆ Metric.ball c r := by
          intro z hz; rw [Metric.mem_ball] at hw hz ⊢
          calc dist z c ≤ dist z w + dist w c := dist_triangle z w c
            _ < r / 4 + 3 * r / 4 := add_lt_add hz hw
            _ = r := by ring
        have hC := complex_cauchy_iteratedDeriv_bound 1 (by positivity : 0 < r / 4)
          (mul_nonneg hMu (norm_nonneg _)) (hδGDiff.mono hSubW) (fun z hz => hδGBd z (hSubW hz))
        rw [iteratedDeriv_one, cauchyConst, cauchyConst, pow_zero, mul_one, mul_one, pow_one] at hC
        exact hC.trans_eq (by ring)
      have hMVT := (convex_ball c (3 * r / 4)).norm_image_sub_le_of_norm_deriv_le
        (fun w hw => hδGDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hSub34 hw)))
        hδGDeriv (hgMem u hu) (hgMem u' hu')
      have hLipG := hgLip u' hu' u hu
      calc ‖δG (g u') - δG (g u)‖ ≤ (4 * M_u / (r / 4)) * ‖u' - u‖ * ‖g u' - g u‖ := hMVT
        _ ≤ (4 * M_u / (r / 4)) * ‖u' - u‖ * ((8 / 5 : ℝ) * M_u * ‖u' - u‖) := by gcongr
        _ = (4 * M_u / (r / 4)) * ((8 / 5 : ℝ) * M_u) * ‖u' - u‖ ^ 2 := by ring
    -- Verify `HasDerivAt` directly via `hasDerivAt_iff_isLittleO`!
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    let L_g : ℝ := (8 / 5 : ℝ) * M_u + 1
    have hLgPos : 0 < L_g := by dsimp only [L_g]; positivity
    have hε1 : 0 < ε * (5 / 8 : ℝ) / (3 * L_g) := by positivity
    have hε2 : 0 < ε * (5 / 8 : ℝ) / 3 := by positivity
    have hLo1 := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hGwD)) hε1
    have hLo2 := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hGuD)) hε2
    obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hLo1
    obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hLo2
    obtain ⟨δ₃, hδ₃Pos, hδ₃⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hu)
    let C₂ : ℝ := (4 * M_u / (r / 4)) * ((8 / 5 : ℝ) * M_u) + 1
    have hC₂Pos : 0 < C₂ := by dsimp only [C₂]; positivity
    let δ : ℝ := min (min (δ₁ / L_g) δ₂) (min δ₃ (ε * (5 / 8 : ℝ) / (3 * C₂)))
    have hδPos : 0 < δ := lt_min (lt_min (div_pos hδ₁Pos hLgPos) hδ₂Pos) (lt_min hδ₃Pos (by positivity))
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδPos, fun u' hu' => ?_⟩
    have hu'Dist : ‖u' - u‖ < δ := by simpa only [dist_eq_norm] using hu'
    have hu'Ball : u' ∈ Metric.ball u₀ R_u := hδ₃ (by
      rw [Metric.mem_ball, dist_eq_norm]; exact hu'Dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hStep1 : ‖g u' - g u‖ < δ₁ := by
      have h1 := hgLip u' hu'Ball u hu
      have h2 : (8 / 5 : ℝ) * M_u ≤ L_g := by dsimp only [L_g]; linarith
      have h3 : ‖u' - u‖ < δ₁ / L_g := hu'Dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      calc ‖g u' - g u‖ ≤ L_g * ‖u' - u‖ := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        _ < L_g * (δ₁ / L_g) := by gcongr
        _ = δ₁ := mul_div_cancel₀ δ₁ hLgPos.ne'
    have hT1 : ‖G u (g u') - G u (g u) - (g u' - g u) • A‖ ≤ (ε * (5 / 8 : ℝ) / 3) * ‖u' - u‖ := by
      have h1 := hδ₁ (by simpa only [dist_eq_norm] using hStep1)
      have h2 : ‖g u' - g u‖ ≤ L_g * ‖u' - u‖ :=
        (hgLip u' hu'Ball u hu).trans (mul_le_mul_of_nonneg_right (by dsimp only [L_g]; linarith) (norm_nonneg _))
      calc ‖G u (g u') - G u (g u) - (g u' - g u) • A‖
          ≤ (ε * (5 / 8 : ℝ) / (3 * L_g)) * ‖g u' - g u‖ := h1
        _ ≤ (ε * (5 / 8 : ℝ) / (3 * L_g)) * (L_g * ‖u' - u‖) := by gcongr
        _ = (ε * (5 / 8 : ℝ) / 3) * ‖u' - u‖ := by field_simp [hLgPos.ne']
    have hT2 : ‖G u' (g u) - G u (g u) - (u' - u) • B_d‖ ≤ (ε * (5 / 8 : ℝ) / 3) * ‖u' - u‖ :=
      hδ₂ (by simpa only [dist_eq_norm] using hu'Dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hT3 : ‖(G u' (g u') - G u (g u')) - (G u' (g u) - G u (g u))‖ ≤ (ε * (5 / 8 : ℝ) / 3) * ‖u' - u‖ := by
      have h1 := hCross u' hu'Ball
      have h2 : (4 * M_u / (r / 4)) * ((8 / 5 : ℝ) * M_u) ≤ C₂ := by dsimp only [C₂]; linarith
      have h3 : ‖u' - u‖ ≤ ε * (5 / 8 : ℝ) / (3 * C₂) :=
        hu'Dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖(G u' (g u') - G u (g u')) - (G u' (g u) - G u (g u))‖
          ≤ C₂ * ‖u' - u‖ ^ 2 := h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
        _ = (C₂ * ‖u' - u‖) * ‖u' - u‖ := by ring
        _ ≤ (C₂ * (ε * (5 / 8 : ℝ) / (3 * C₂))) * ‖u' - u‖ := by gcongr
        _ = (ε * (5 / 8 : ℝ) / 3) * ‖u' - u‖ := by field_simp [hC₂Pos.ne']
    -- Combine via `A * (g u' - g u + B_d * A⁻¹ * (u' - u))`!
    have hAlg : A * ((g u' - g u) - (u' - u) • (-B_d * A⁻¹)) =
        -((G u (g u') - G u (g u) - (g u' - g u) • A) +
          (G u' (g u) - G u (g u) - (u' - u) • B_d) +
          ((G u' (g u') - G u (g u')) - (G u' (g u) - G u (g u)))) := by
      rw [hgEq u' hu'Ball, hgEq u hu, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp [hANZ]; ring
    have hNormProd : ‖A‖ * ‖(g u' - g u) - (u' - u) • (-B_d * A⁻¹)‖ ≤ (ε * (5 / 8 : ℝ)) * ‖u' - u‖ := by
      rw [← norm_mul, hAlg, norm_neg]
      calc ‖(G u (g u') - G u (g u) - (g u' - g u) • A) +
              (G u' (g u) - G u (g u) - (u' - u) • B_d) +
              ((G u' (g u') - G u (g u')) - (G u' (g u) - G u (g u)))‖
          ≤ ‖G u (g u') - G u (g u) - (g u' - g u) • A‖ +
            ‖G u' (g u) - G u (g u) - (u' - u) • B_d‖ +
            ‖(G u' (g u') - G u (g u')) - (G u' (g u) - G u (g u))‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ (ε * (5 / 8 : ℝ)) * ‖u' - u‖ := by linarith
    have h58 : (5 / 8 : ℝ) * ‖(g u' - g u) - (u' - u) • (-B_d * A⁻¹)‖ ≤ (ε * (5 / 8 : ℝ)) * ‖u' - u‖ :=
      (mul_le_mul_of_nonneg_right hA_ge (norm_nonneg _)).trans hNormProd
    linarith
  exact ⟨fun u hu => (hMain u hu).differentiableAt.differentiableWithinAt, hMain⟩

/-- Exact complex radial FTC identity: if `f : ℂ → ℂ` is holomorphic on `Metric.ball 0 R`, then
`z ↦ ∫ t in (0 : ℝ)..1, z * f ((t : ℂ) * z)` has complex derivative `f z` on `Metric.ball 0 R`. -/
theorem hasDerivAt_parametric_radial_integral {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    HasDerivAt (fun w : ℂ => ∫ t in (0 : ℝ)..1, w * f ((t : ℂ) * w)) (f z) z := by
  have hzNorm : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  let ρ : ℝ := (R - ‖z‖) / 2
  have hρPos : 0 < ρ := by dsimp only [ρ]; linarith
  have hBallSub (w : ℂ) (hw : w ∈ Metric.ball z ρ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (t : ℂ) * w ∈ Metric.ball 0 (R - ρ / 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hwDist : ‖w - z‖ < ρ := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have hwNorm : ‖w‖ < ‖z‖ + ρ := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < ρ + ‖z‖ := by linarith
        _ = ‖z‖ + ρ := by ring
    calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < ‖z‖ + ρ := by linarith
      _ < R - ρ / 2 := by dsimp only [ρ]; linarith
  have hClosedSub : Metric.closedBall (0 : ℂ) (R - ρ / 2) ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball (by linarith)
  have hCompK : IsCompact (Metric.closedBall (0 : ℂ) (R - ρ / 2)) := isCompact_closedBall _ _
  obtain ⟨M₀, hM₀⟩ := hCompK.exists_bound_of_continuousOn (hd.continuousOn.mono hClosedSub)
  obtain ⟨M₁, hM₁⟩ := hCompK.exists_bound_of_continuousOn
    (((hd.deriv Metric.isOpen_ball).continuousOn).mono hClosedSub)
  let C_bd : ℝ := max M₀ 0 + R * max M₁ 0
  let ν_01 : Measure ℝ := volume.restrict (Ioc 0 1)
  haveI : IsFiniteMeasure ν_01 := ⟨by simp [ν_01, Real.volume_Ioc]⟩
  let F' (w : ℂ) (t : ℝ) : ℂ := f ((t : ℂ) * w) + w * ((t : ℂ) * deriv f ((t : ℂ) * w))
  have hDerivPt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (w : ℂ) (hw : w ∈ Metric.ball z ρ) :
      HasDerivAt (fun w' : ℂ => w' * f ((t : ℂ) * w')) (F' w t) w ∧ ‖F' w t‖ ≤ C_bd := by
    have htwMem : (t : ℂ) * w ∈ Metric.ball 0 R :=
      hClosedSub (Metric.ball_subset_closedBall (hBallSub w hw t ⟨ht.1.le, ht.2⟩))
    have hfD : HasDerivAt f (deriv f ((t : ℂ) * w)) ((t : ℂ) * w) :=
      (hd.differentiableAt (Metric.isOpen_ball.mem_nhds htwMem)).hasDerivAt
    have hComp : HasDerivAt (fun w' : ℂ => f ((t : ℂ) * w')) (deriv f ((t : ℂ) * w) * (t : ℂ)) w := by
      have h1 := hfD.comp w ((hasDerivAt_id' w).const_mul (t : ℂ))
      simpa only [mul_one,Function.comp_def] using h1
    have hProd := (hasDerivAt_id' w).mul hComp
    refine ⟨by convert hProd using 1; dsimp only [F']; ring, ?_⟩
    have hInCl : (t : ℂ) * w ∈ Metric.closedBall (0 : ℂ) (R - ρ / 2) :=
      Metric.ball_subset_closedBall (hBallSub w hw t ⟨ht.1.le, ht.2⟩)
    have h0 : ‖f ((t : ℂ) * w)‖ ≤ max M₀ 0 := (hM₀ _ hInCl).trans (le_max_left _ _)
    have h1 : ‖deriv f ((t : ℂ) * w)‖ ≤ max M₁ 0 := (hM₁ _ hInCl).trans (le_max_left _ _)
    have hwNorm : ‖w‖ ≤ R := by
      have hwDist : ‖w - z‖ < ρ := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
      dsimp only [ρ] at hwDist
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ R := by linarith
    dsimp only [F', C_bd]
    refine (norm_add_le _ _).trans (add_le_add h0 ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    calc ‖w‖ * (t * ‖deriv f ((t : ℂ) * w)‖)
        ≤ R * (1 * max M₁ 0) :=
          mul_le_mul hwNorm (mul_le_mul ht.2 h1 (norm_nonneg _) zero_le_one)
            (mul_nonneg ht.1.le (norm_nonneg _)) hR.le
      _ = R * max M₁ 0 := by ring
  have hContIn (w : ℂ) (hw : w ∈ Metric.ball z ρ) : ContinuousOn (fun t : ℝ => w * f ((t : ℂ) * w)) (Icc 0 1) := by
    refine continuousOn_const.mul (hd.continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn) fun t ht =>
        hClosedSub (Metric.ball_subset_closedBall (hBallSub w hw t ht)))
  have hContF' : ContinuousOn (F' z) (Icc 0 1) := by
    have hMap : MapsTo (fun t : ℝ => (t : ℂ) * z) (Icc 0 1) (Metric.ball 0 R) := fun t ht =>
      hClosedSub (Metric.ball_subset_closedBall (hBallSub z (Metric.mem_ball_self hρPos) t ht))
    exact (hd.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hMap).add
      (continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).mul
        ((hd.deriv Metric.isOpen_ball).continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn hMap)))
  have hDom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν_01)
    (s := Metric.ball z ρ) (F := fun w t => w * f ((t : ℂ) * w)) (F' := F')
    (Metric.ball_mem_nhds z hρPos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z hρPos) fun w hw =>
      ((hContIn w hw).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hContIn z (Metric.mem_ball_self hρPos)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hContF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht w hw => (hDerivPt t ht w hw).2))
    (integrable_const C_bd)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht w hw => (hDerivPt t ht w hw).1))).2
  -- Evaluate `∫ t in 0..1, F' z t = [t * f (t * z)]_0^1 = f z`!
  have hEval : ∫ t, F' z t ∂ν_01 = f z := by
    dsimp only [ν_01]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hFTC (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ => (s : ℂ) * f ((s : ℂ) * z)) (F' z t) t := by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htzMem : (t : ℂ) * z ∈ Metric.ball 0 R :=
        hClosedSub (Metric.ball_subset_closedBall (hBallSub z (Metric.mem_ball_self hρPos) t ht))
      have hfD : HasDerivAt f (deriv f ((t : ℂ) * z)) ((t : ℂ) * z) :=
        (hd.differentiableAt (Metric.isOpen_ball.mem_nhds htzMem)).hasDerivAt
      have hC1 : HasDerivAt (fun s : ℂ => s * f (s * z)) (F' z t) (t : ℂ) := by
        have hLin : HasDerivAt (fun s : ℂ => s * z) z (t : ℂ) := by
          simpa only [one_mul] using (hasDerivAt_id' (t : ℂ)).mul_const z
        have hProd := (hasDerivAt_id' (t : ℂ)).mul (hfD.comp (t : ℂ) hLin)
        have hEqDeriv : (1 : ℂ) * (f ∘ fun s : ℂ => s * z) (t : ℂ) +
            (t : ℂ) * (deriv f ((t : ℂ) * z) * z) = F' z t := by
          dsimp only [F', Function.comp_apply]; ring
        rw [hEqDeriv] at hProd
        exact hProd
      exact hC1.comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC (hContF'.intervalIntegrable_of_Icc zero_le_one)]
    simp
  rw [hEval] at hDom
  have hEqFun : (fun w : ℂ => ∫ t in (0 : ℝ)..1, w * f ((t : ℂ) * w)) =
      (fun w : ℂ => ∫ t, w * f ((t : ℂ) * w) ∂ν_01) := by
    funext w; exact intervalIntegral.integral_of_le zero_le_one
  rwa [hEqFun]

/-! ### Part 2: Target Holomorphic Stieltjes Jet from Cauchy Data -/

set_option maxHeartbeats 3600000 in
/-- Given real Cauchy `K`-jet data `(w0_jet, w1_jet)` at scale `L ≥ B⁻¹`, constructs a universal
rescaling factor `M_scale ≥ 1` and a local holomorphic target Stieltjes transform `m_tgt` around
`ws = (x_star + τs * us) + i η` (`τs = c₁ * (M_scale * L)⁻¹`) satisfying the exact jet smallness
bound required by `exists_positive_density_matching_stieltjesJet`. -/
theorem exists_target_stieltjesJet_from_cauchy (K : ℕ) (hK : 2 ≤ K) {B c₁ : ℝ}
    (hB : 2 ≤ B) (hc₁Pos : 0 < c₁) (hc₁Le : c₁ ≤ 1) :
    ∃ (M_scale r_x_tgt r_m_tgt : ℝ),
      1 ≤ M_scale ∧ 0 < r_x_tgt ∧ 0 < r_m_tgt ∧
      ∀ {L x_star : ℝ}, B⁻¹ ≤ L →
        ∀ (w0_jet w1_jet : Fin K → ℝ),
          w0_jet ⟨0, by omega⟩ = x_star →
          B⁻¹ ≤ -w0_jet ⟨1, hK⟩ → -w0_jet ⟨1, hK⟩ ≤ B →
          |w1_jet ⟨0, by omega⟩| ≤ B →
          (∀ j : Fin K, 1 ≤ j.val → |w0_jet j| ≤ B * L ^ (j.val - 1)) →
          (∀ j : Fin K, |w1_jet j| ≤ B * L ^ j.val) →
          let ρs := (-w0_jet ⟨1, hK⟩)⁻¹
          let us := -w1_jet ⟨0, by omega⟩
          let τs := c₁ * (M_scale * L)⁻¹
          let η := Real.pi * τs * ρs
          let x_c := x_star + τs * us
          let ws : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
          let P₀ (z : ℝ) : ℝ := ∑ j : Fin K, (w0_jet j / (j.val.factorial : ℝ)) * z ^ j.val
          let P₁ (z : ℝ) : ℝ := ∑ j : Fin K, (w1_jet j / (j.val.factorial : ℝ)) * z ^ j.val
          ∃ (y_tgt : ℝ → ℝ) (m_tgt : ℂ → ℂ),
            DifferentiableOn ℂ m_tgt (Metric.ball ws (r_m_tgt * L⁻¹)) ∧
            m_tgt ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I ∧
            (∀ j : Fin K, 1 ≤ j.val → η ^ j.val * ‖iteratedDeriv j m_tgt ws‖ ≤ c₁) ∧
            y_tgt x_star = 0 ∧
            ContDiffOn ℝ ⊤ y_tgt (Metric.ball x_star (r_x_tgt * L⁻¹)) ∧
            ∀ x ∈ Metric.ball x_star (r_x_tgt * L⁻¹),
              P₀ (y_tgt x) = x ∧
              deriv y_tgt x < 0 ∧
              let g_x : ℂ := ((-P₁ (y_tgt x) : ℝ) : ℂ) +
                ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I
              let w_x : ℂ := (x : ℂ) + (τs : ℂ) * g_x
              w_x ∈ Metric.ball ws (r_m_tgt * L⁻¹ / 2) ∧
              m_tgt w_x = g_x ∧
              ‖w_x - ws‖ ≤ (2 * B) * |x - x_star| := by
  have hBPos : 0 < B := by linarith
  have hKPos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  let r₀ : ℝ := (8 * (K : ℝ) * B ^ 2)⁻¹
  have hr₀Pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀Le1 : r₀ ≤ 1 := by
    dsimp only [r₀]; exact inv_le_one_of_one_le₀ (by nlinarith [hK1, hB])
  let r₁ : ℝ := r₀ / (3 * B)
  have hr₁Pos : 0 < r₁ := div_pos hr₀Pos (by positivity)
  let M_g : ℝ := ((K : ℝ) + 2 * Real.pi) * B
  have hMgPos : 0 < M_g := by dsimp only [M_g]; positivity
  let M_g' : ℝ := 8 * M_g / r₁
  have hMg'Pos : 0 < M_g' := div_pos (by positivity) hr₁Pos
  let r_m_tgt : ℝ := r₁ / 6
  have hrmPos : 0 < r_m_tgt := div_pos hr₁Pos (by norm_num)
  let C_top : ℝ := 1 + ∑ j : Fin K, (Real.pi * B / r_m_tgt) ^ j.val * cauchyConst j.val * M_g
  have hCtopPos : 0 < C_top := by
    have hS : 0 ≤ ∑ j : Fin K, (Real.pi * B / r_m_tgt) ^ j.val * cauchyConst j.val * M_g :=
      Finset.sum_nonneg fun j _ => by have := cauchyConst_pos j.val; positivity
    dsimp only [C_top]; linarith
  let M_scale : ℝ := max 1 (max (4 * c₁ * M_g') C_top)
  have hMge1 : 1 ≤ M_scale := le_max_left _ _
  have hMPos : 0 < M_scale := lt_of_lt_of_le zero_lt_one hMge1
  let r_x_tgt : ℝ := min (r₁ / 4) (r_m_tgt / (4 * B))
  have hrxPos : 0 < r_x_tgt := lt_min (by positivity) (by positivity)
  refine ⟨M_scale, r_x_tgt, r_m_tgt, hMge1, hrxPos, hrmPos, ?_⟩
  intro L x_star hL w0_jet w1_jet hw00 hw01Lo hw01Hi hw10 hw0Bd hw1Bd
  intro ρs us τs η x_c ws P₀ P₁
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hL
  have hNeg1Pos : 0 < -w0_jet ⟨1, hK⟩ := lt_of_lt_of_le (inv_pos.mpr hBPos) hw01Lo
  have hρPos : 0 < ρs := inv_pos.mpr hNeg1Pos
  have hρLo : B⁻¹ ≤ ρs := (inv_le_inv₀ hBPos hNeg1Pos).mpr hw01Hi
  have hρHi : ρs ≤ B := by
    calc ρs = (-w0_jet ⟨1, hK⟩)⁻¹ := rfl
      _ ≤ (B⁻¹)⁻¹ := (inv_le_inv₀ hNeg1Pos (inv_pos.mpr hBPos)).mpr hw01Lo
      _ = B := inv_inv B
  let c₀ : ℝ := c₁ / M_scale
  have hc₀Pos : 0 < c₀ := div_pos hc₁Pos hMPos
  have hτEq : τs = c₀ * L⁻¹ := by dsimp only [τs, c₀]; rw [mul_inv]; ring
  have hτPos : 0 < τs := by rw [hτEq]; positivity
  have hηPos : 0 < η := mul_pos (mul_pos Real.pi_pos hτPos) hρPos
  -- Rescaled complex polynomials `Q₀(s)` and `Q₁(s)`!
  let Q₀ (s : ℂ) : ℂ := ∑ j : Fin K,
    if 1 ≤ j.val then (((L⁻¹ ^ (j.val - 1) * w0_jet j / (j.val.factorial : ℝ)) : ℝ) : ℂ) * s ^ j.val else 0
  let Q₁ (s : ℂ) : ℂ := ∑ j : Fin K,
    (((L⁻¹ ^ j.val * w1_jet j / (j.val.factorial : ℝ)) : ℝ) : ℂ) * s ^ j.val
  have hQ₀Real (s : ℂ) : Q₀ (conj s) = conj (Q₀ s) := by
    dsimp only [Q₀]; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_mul, map_pow, Complex.conj_ofReal]
  have hQ₀EvalReal (z : ℝ) : Q₀ ((L * z : ℝ) : ℂ) = ((L * (P₀ z - x_star) : ℝ) : ℂ) := by
    have hP0Sub : P₀ z - x_star = ∑ j : Fin K,
        if 1 ≤ j.val then (w0_jet j / (j.val.factorial : ℝ)) * z ^ j.val else 0 := by
      dsimp only [P₀]
      have h0Mem : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0Mem]
      have hTerm0 : (w0_jet ⟨0, by omega⟩ / ((0 : ℕ).factorial : ℝ)) * z ^ 0 = x_star := by
        simp [hw00]
      rw [hTerm0, add_sub_cancel_left]
      have hErase : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin K),
          (w0_jet j / (j.val.factorial : ℝ)) * z ^ j.val =
          ∑ j : Fin K, if 1 ≤ j.val then (w0_jet j / (j.val.factorial : ℝ)) * z ^ j.val else 0 := by
        rw [← Finset.add_sum_erase (s := Finset.univ)
          (f := fun j : Fin K => if 1 ≤ j.val then (w0_jet j / (j.val.factorial : ℝ)) * z ^ j.val else 0)
          h0Mem]
        have hZeroTerm : (if 1 ≤ (⟨0, by omega⟩ : Fin K).val then
            (w0_jet ⟨0, by omega⟩ / ((⟨0, by omega⟩ : Fin K).val.factorial : ℝ)) * z ^ (⟨0, by omega⟩ : Fin K).val
          else 0) = 0 := by simp
        rw [hZeroTerm, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjNe : j.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        simp [Nat.one_le_iff_ne_zero.mpr hjNe]
      exact hErase
    rw [hP0Sub, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · push_cast
      have hLPow : (L : ℂ) ^ j.val = (L : ℂ) * (L : ℂ) ^ (j.val - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [mul_pow, hLPow]
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLPos.ne'
      rw [inv_pow]; field_simp [hLC]
    · simp
  have hQ₁EvalReal (z : ℝ) : Q₁ ((L * z : ℝ) : ℂ) = ((P₁ z : ℝ) : ℂ) := by
    dsimp only [Q₁, P₁]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [mul_pow, inv_pow]
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLPos.ne'
    field_simp [hLC]
  -- Invert `f₀(s) := -(ρs : ℂ) * Q₀(s)` on `Metric.ball 0 r₀` via `complex_ball_inverse`!
  let f₀ (s : ℂ) : ℂ := -((ρs : ℂ)) * Q₀ s
  have hf₀0 : f₀ 0 = 0 := by
    dsimp only [f₀, Q₀]
    have hZ : ∑ j : Fin K,
        (if 1 ≤ j.val then (((L⁻¹ ^ (j.val - 1) * w0_jet j / (j.val.factorial : ℝ)) : ℝ) : ℂ) * (0 : ℂ) ^ j.val else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by split_ifs with hj; rw [zero_pow (by omega), mul_zero]; rfl
    rw [hZ, mul_zero]
  have hf₀HasDeriv (s : ℂ) : HasDerivAt f₀
      (-(ρs : ℂ) * ∑ j : Fin K,
        if 1 ≤ j.val then
          (((L⁻¹ ^ (j.val - 1) * w0_jet j / ((j.val - 1).factorial : ℝ)) : ℝ) : ℂ) * s ^ (j.val - 1)
        else 0) s := by
    have hSum : HasDerivAt Q₀
        (∑ j : Fin K,
          if 1 ≤ j.val then
            (((L⁻¹ ^ (j.val - 1) * w0_jet j / ((j.val - 1).factorial : ℝ)) : ℝ) : ℂ) * s ^ (j.val - 1)
          else 0) s := by
      have hTerm (j : Fin K) : HasDerivAt
          (fun z : ℂ => if 1 ≤ j.val then
            (((L⁻¹ ^ (j.val - 1) * w0_jet j / (j.val.factorial : ℝ)) : ℝ) : ℂ) * z ^ j.val else 0)
          (if 1 ≤ j.val then
            (((L⁻¹ ^ (j.val - 1) * w0_jet j / ((j.val - 1).factorial : ℝ)) : ℝ) : ℂ) * s ^ (j.val - 1)
          else 0) s := by
        split_ifs with hj
        · have h1 := ((hasDerivAt_id' s).pow j.val).const_mul
            (((L⁻¹ ^ (j.val - 1) * w0_jet j / (j.val.factorial : ℝ)) : ℝ) : ℂ)
          convert h1 using 1
          have hFac : (j.val.factorial : ℝ) = (j.val : ℝ) * ((j.val - 1).factorial : ℝ) := by
            cases hjv : j.val with
            | zero => omega
            | succ m => simp [Nat.factorial_succ]
          have hJNe : (j.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hFNe : (((j.val - 1).factorial : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          rw [hFac]; push_cast; field_simp [hJNe, hFNe]
        · exact hasDerivAt_const s 0
      simpa only [Q₀] using HasDerivAt.fun_sum fun j _ => hTerm j
    exact hSum.const_mul (-(ρs : ℂ))
  have hf₀Lip (s : ℂ) (hs : s ∈ Metric.ball 0 r₀) : ‖deriv f₀ s - 1‖ ≤ 3 / 8 := by
    rw [(hf₀HasDeriv s).deriv]
    have h1Mem : (⟨1, hK⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
    have hSplit : (-(ρs : ℂ) * ∑ j : Fin K,
        if 1 ≤ j.val then
          (((L⁻¹ ^ (j.val - 1) * w0_jet j / ((j.val - 1).factorial : ℝ)) : ℝ) : ℂ) * s ^ (j.val - 1)
        else 0) - 1 =
        -(ρs : ℂ) * ∑ j ∈ Finset.univ.erase (⟨1, hK⟩ : Fin K),
          if 1 ≤ j.val then
            (((L⁻¹ ^ (j.val - 1) * w0_jet j / ((j.val - 1).factorial : ℝ)) : ℝ) : ℂ) * s ^ (j.val - 1)
          else 0 := by
      rw [← Finset.add_sum_erase _ _ h1Mem, mul_add]
      have hTerm1 : -(ρs : ℂ) *
          (if 1 ≤ (⟨1, hK⟩ : Fin K).val then
            (((L⁻¹ ^ ((⟨1, hK⟩ : Fin K).val - 1) * w0_jet ⟨1, hK⟩ / (((⟨1, hK⟩ : Fin K).val - 1).factorial : ℝ)) : ℝ) : ℂ) *
              s ^ ((⟨1, hK⟩ : Fin K).val - 1) else 0) = 1 := by
        dsimp only
        simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero,
          Nat.cast_one, div_one, mul_one, ρs]
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul,
          show -(-w0_jet ⟨1, hK⟩)⁻¹ * w0_jet ⟨1, hK⟩ = (-w0_jet ⟨1, hK⟩)⁻¹ * (-w0_jet ⟨1, hK⟩) by ring,
          inv_mul_cancel₀ hNeg1Pos.ne', Complex.ofReal_one]
      rw [hTerm1, add_sub_cancel_left]
    rw [hSplit, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρPos.le]
    have hsNorm : ‖s‖ ≤ r₀ := by simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hs).le
    have hSumBd : ‖∑ j ∈ Finset.univ.erase (⟨1, hK⟩ : Fin K),
        if 1 ≤ j.val then
          (((L⁻¹ ^ (j.val - 1) * w0_jet j / ((j.val - 1).factorial : ℝ)) : ℝ) : ℂ) * s ^ (j.val - 1)
        else 0‖ ≤ (K : ℝ) * (B * r₀) := by
      refine (norm_sum_le _ _).trans ?_
      have hEach (j : Fin K) (hjE : j ∈ Finset.univ.erase (⟨1, hK⟩ : Fin K)) :
          ‖if 1 ≤ j.val then
            (((L⁻¹ ^ (j.val - 1) * w0_jet j / ((j.val - 1).factorial : ℝ)) : ℝ) : ℂ) * s ^ (j.val - 1)
          else 0‖ ≤ B * r₀ := by
        split_ifs with hj1
        · have hj2 : 2 ≤ j.val := by
            have hNe1 : j.val ≠ 1 := fun h => (Finset.mem_erase.mp hjE).1 (Fin.ext h)
            omega
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_div, abs_mul,
            abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hLPos.le) _),
            abs_of_pos (a := ((j.val - 1).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
          have hCoeff : L⁻¹ ^ (j.val - 1) * |w0_jet j| / ((j.val - 1).factorial : ℝ) ≤ B := by
            have h1 : L⁻¹ ^ (j.val - 1) * |w0_jet j| ≤ B := by
              calc L⁻¹ ^ (j.val - 1) * |w0_jet j|
                  ≤ L⁻¹ ^ (j.val - 1) * (B * L ^ (j.val - 1)) :=
                    mul_le_mul_of_nonneg_left (hw0Bd j hj1) (by positivity)
                _ = B * (L⁻¹ * L) ^ (j.val - 1) := by rw [mul_pow]; ring
                _ = B := by rw [inv_mul_cancel₀ hLPos.ne', one_pow, mul_one]
            exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans h1
          have hPowR : ‖s‖ ^ (j.val - 1) ≤ r₀ := by
            calc ‖s‖ ^ (j.val - 1) ≤ r₀ ^ (j.val - 1) := pow_le_pow_left₀ (norm_nonneg _) hsNorm _
              _ ≤ r₀ := pow_le_of_le_one hr₀Pos.le hr₀Le1 (by omega)
          exact mul_le_mul hCoeff hPowR (pow_nonneg (norm_nonneg _) _) hBPos.le
        · rw [norm_zero]; positivity
      calc ∑ j ∈ Finset.univ.erase (⟨1, hK⟩ : Fin K), _
          ≤ ∑ _j ∈ Finset.univ.erase (⟨1, hK⟩ : Fin K), (B * r₀) := Finset.sum_le_sum hEach
        _ ≤ ∑ _j : Fin K, (B * r₀) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by positivity)
        _ = (K : ℝ) * (B * r₀) := by simp [nsmul_eq_mul]
    calc ρs * _ ≤ B * ((K : ℝ) * (B * r₀)) := mul_le_mul hρHi hSumBd (norm_nonneg _) hBPos.le
      _ = 1 / 8 := by dsimp only [r₀]; field_simp [hKPos.ne', hBPos.ne']
      _ ≤ 3 / 8 := by norm_num
  obtain ⟨hf₀Exp, Y_inv, hYinv0, hYinvDiff, hYinvSpec⟩ :=
    complex_ball_inverse hr₀Pos (fun s _ => (hf₀HasDeriv s).differentiableAt.differentiableWithinAt) hf₀0 hf₀Lip
  let Y_tilde (ζ : ℂ) : ℂ := Y_inv (-(ρs : ℂ) * ζ)
  have hYMap (ζ : ℂ) (hζ : ζ ∈ Metric.ball 0 r₁) : -(ρs : ℂ) * ζ ∈ Metric.ball 0 (r₀ / 3) := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hρPos.le]
    have h1 : ‖ζ‖ < r₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hζ
    calc ρs * ‖ζ‖ ≤ B * ‖ζ‖ := mul_le_mul_of_nonneg_right hρHi (norm_nonneg _)
      _ < B * r₁ := mul_lt_mul_of_pos_left h1 hBPos
      _ = r₀ / 3 := by dsimp only [r₁]; field_simp [hBPos.ne']
  have hYDiff : DifferentiableOn ℂ Y_tilde (Metric.ball 0 r₁) := fun ζ hζ =>
    ((hYinvDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hYMap ζ hζ))).comp ζ
      ((differentiableAt_id).const_mul (-(ρs : ℂ)))).differentiableWithinAt
  have hYSpec (ζ : ℂ) (hζ : ζ ∈ Metric.ball 0 r₁) :
      Y_tilde ζ ∈ Metric.ball 0 (3 * r₀ / 4) ∧ Q₀ (Y_tilde ζ) = ζ ∧ ‖deriv Y_tilde ζ‖ ≤ 2 * B := by
    obtain ⟨hIn, hEq, hDer⟩ := hYinvSpec (-(ρs : ℂ) * ζ) (hYMap ζ hζ)
    have hQ : Q₀ (Y_tilde ζ) = ζ := by
      have h1 : -(ρs : ℂ) * Q₀ (Y_tilde ζ) = -(ρs : ℂ) * ζ := hEq
      exact mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hρPos.ne')) h1
    have hD : HasDerivAt Y_tilde (deriv Y_inv (-(ρs : ℂ) * ζ) * (-(ρs : ℂ))) ζ :=
      ((hYinvDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hYMap ζ hζ))).hasDerivAt).comp ζ
        (by simpa only [mul_one,id_eq] using (hasDerivAt_id ζ).const_mul (-(ρs : ℂ)))
    have hDerBd : ‖deriv Y_tilde ζ‖ ≤ 2 * B := by
      rw [hD.deriv, hDer, norm_mul, norm_inv, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρPos.le]
      have hGe : (5 / 8 : ℝ) ≤ ‖deriv f₀ (Y_tilde ζ)‖ := by
        have h1 := hf₀Lip (Y_tilde ζ) (Metric.ball_subset_ball (by linarith) hIn)
        have h2 := norm_sub_norm_le (1 : ℂ) (deriv f₀ (Y_tilde ζ))
        rw [norm_one, norm_sub_rev] at h2; linarith
      have hInvLe : ‖deriv f₀ (Y_tilde ζ)‖⁻¹ ≤ 8 / 5 := by
        rw [show (8 / 5 : ℝ) = (5 / 8 : ℝ)⁻¹ by norm_num]
        exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr hGe
      calc ‖deriv f₀ (Y_tilde ζ)‖⁻¹ * ρs ≤ (8 / 5 : ℝ) * B :=
            mul_le_mul hInvLe hρHi hρPos.le (by norm_num)
        _ ≤ 2 * B := by linarith
    exact ⟨hIn, hQ, hDerBd⟩
  have hY0 : Y_tilde 0 = 0 := by simp [Y_tilde, hYinv0]
  have hYDeriv0 : deriv Y_tilde 0 = -(ρs : ℂ) := by
    have h0Ball : (0 : ℂ) ∈ Metric.ball 0 (r₀ / 3) := Metric.mem_ball_self (by positivity)
    have hD : HasDerivAt Y_tilde (deriv Y_inv 0 * (-(ρs : ℂ))) 0 := by
      have hOuter : HasDerivAt Y_inv (deriv Y_inv (-(ρs : ℂ) * 0)) (-(ρs : ℂ) * 0) := by
        rw [mul_zero]; exact (hYinvDiff.differentiableAt (Metric.isOpen_ball.mem_nhds h0Ball)).hasDerivAt
      have hInner : HasDerivAt (fun ζ : ℂ => -(ρs : ℂ) * ζ) (-(ρs : ℂ)) 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul (-(ρs : ℂ))
      unfold Y_tilde
      simpa only [mul_zero,Function.comp_def] using hOuter.comp 0 hInner
    rw [hD.deriv, (hYinvSpec 0 h0Ball).2.2, hYinv0]
    have hf₀D0 : deriv f₀ 0 = 1 := by
      rw [(hf₀HasDeriv 0).deriv]
      have h1Mem : (⟨1, hK⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h1Mem]
      have hRest : ∑ j ∈ Finset.univ.erase (⟨1, hK⟩ : Fin K),
          (if 1 ≤ j.val then
            (((L⁻¹ ^ (j.val - 1) * w0_jet j / ((j.val - 1).factorial : ℝ)) : ℝ) : ℂ) * (0 : ℂ) ^ (j.val - 1)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        split_ifs with hj1
        · have hNe1 : j.val ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          rw [zero_pow (by omega), mul_zero]
        · rfl
      rw [hRest, add_zero]
      dsimp only
      simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, ρs]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul,
        show -(-w0_jet ⟨1, hK⟩)⁻¹ * w0_jet ⟨1, hK⟩ = (-w0_jet ⟨1, hK⟩)⁻¹ * (-w0_jet ⟨1, hK⟩) by ring,
        inv_mul_cancel₀ hNeg1Pos.ne', Complex.ofReal_one]
    rw [hf₀D0, inv_one, one_mul]
  -- Real-valuedness of `Y_tilde (t : ℂ)` for real `t ∈ (-r₁, r₁)`!
  have hYReal (t : ℝ) (ht : (t : ℂ) ∈ Metric.ball 0 r₁) : (Y_tilde (t : ℂ)).im = 0 := by
    obtain ⟨hIn, hQ, _⟩ := hYSpec (t : ℂ) ht
    have hInConj : conj (Y_tilde (t : ℂ)) ∈ Metric.ball 0 r₀ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]
      have h1 : ‖Y_tilde (t : ℂ)‖ < 3 * r₀ / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hIn
      linarith
    have hEqF : f₀ (conj (Y_tilde (t : ℂ))) = f₀ (Y_tilde (t : ℂ)) := by
      dsimp only [f₀]
      rw [hQ₀Real, hQ, Complex.conj_ofReal]
    have hExp0 := hf₀Exp (conj (Y_tilde (t : ℂ))) hInConj (Y_tilde (t : ℂ))
      (Metric.ball_subset_ball (by linarith) hIn)
    rw [hEqF, sub_self, norm_zero] at hExp0
    have hEqC : conj (Y_tilde (t : ℂ)) = Y_tilde (t : ℂ) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
    have hIm := congrArg Complex.im hEqC
    simp only [Complex.conj_im] at hIm
    linarith
  -- Define holomorphic `g_tilde(ζ) := -Q₁(Y_tilde ζ) + π * I * (-deriv Y_tilde ζ)` on `Metric.ball 0 r₁`!
  let g_tilde (ζ : ℂ) : ℂ := -Q₁ (Y_tilde ζ) + ((Real.pi : ℝ) : ℂ) * Complex.I * (-deriv Y_tilde ζ)
  have hgDiff : DifferentiableOn ℂ g_tilde (Metric.ball 0 r₁) := by
    have hQ₁D : Differentiable ℂ Q₁ := Differentiable.fun_sum fun (j : Fin K) _ =>
      (differentiable_id.pow j.val).const_mul _
    exact (hQ₁D.comp_differentiableOn hYDiff).neg.add
      ((hYDiff.deriv Metric.isOpen_ball).neg.const_mul _)
  have hgBd (ζ : ℂ) (hζ : ζ ∈ Metric.ball 0 r₁) : ‖g_tilde ζ‖ ≤ M_g := by
    obtain ⟨hIn, _, hDerBd⟩ := hYSpec ζ hζ
    have hYNorm : ‖Y_tilde ζ‖ ≤ 1 := by
      have h1 : ‖Y_tilde ζ‖ < 3 * r₀ / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hIn
      linarith
    have hQ₁Bd : ‖Q₁ (Y_tilde ζ)‖ ≤ (K : ℝ) * B := by
      dsimp only [Q₁]
      refine (norm_sum_le _ _).trans ?_
      have hEach (j : Fin K) : ‖(((L⁻¹ ^ j.val * w1_jet j / (j.val.factorial : ℝ)) : ℝ) : ℂ) *
          Y_tilde ζ ^ j.val‖ ≤ B := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_div, abs_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hLPos.le) _),
          abs_of_pos (a := (j.val.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        have hC : L⁻¹ ^ j.val * |w1_jet j| / (j.val.factorial : ℝ) ≤ B := by
          have h1 : L⁻¹ ^ j.val * |w1_jet j| ≤ B := by
            calc L⁻¹ ^ j.val * |w1_jet j| ≤ L⁻¹ ^ j.val * (B * L ^ j.val) :=
                  mul_le_mul_of_nonneg_left (hw1Bd j) (by positivity)
              _ = B * (L⁻¹ * L) ^ j.val := by rw [mul_pow]; ring
              _ = B := by rw [inv_mul_cancel₀ hLPos.ne', one_pow, mul_one]
          exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans h1
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hYNorm) (by positivity)).trans
          (by simpa only [mul_one] using hC)
      calc ∑ j : Fin K, _ ≤ ∑ _j : Fin K, B := Finset.sum_le_sum fun j _ => hEach j
        _ = (K : ℝ) * B := by simp [nsmul_eq_mul]
    dsimp only [g_tilde]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, norm_neg]
    have h2 : Real.pi * ‖deriv Y_tilde ζ‖ ≤ 2 * Real.pi * B := by nlinarith [Real.pi_pos, hBPos]
    dsimp only [M_g]; linarith
  have hg0 : g_tilde 0 = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I := by
    have hQ₁0 : Q₁ 0 = (w1_jet ⟨0, by omega⟩ : ℂ) := by
      dsimp only [Q₁]
      have h0Mem : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0Mem]
      have hRest : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin K),
          (((L⁻¹ ^ j.val * w1_jet j / (j.val.factorial : ℝ)) : ℝ) : ℂ) * (0 : ℂ) ^ j.val = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hNe0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        rw [zero_pow hNe0, mul_zero]
      rw [hRest, add_zero]; simp
    dsimp only [g_tilde, us]
    rw [hY0, hQ₁0, hYDeriv0]; push_cast; ring
  have hgDerivBd (ζ : ℂ) (hζ : ζ ∈ Metric.ball 0 (r₁ / 2)) : ‖deriv g_tilde ζ‖ ≤ M_g' := by
    have hSub : Metric.ball ζ (r₁ / 2) ⊆ Metric.ball 0 r₁ := by
      intro z hz; rw [Metric.mem_ball] at hζ hz ⊢
      calc dist z 0 ≤ dist z ζ + dist ζ 0 := dist_triangle z ζ 0
        _ < r₁ / 2 + r₁ / 2 := add_lt_add hz hζ
        _ = r₁ := add_halves r₁
    have hC := complex_cauchy_iteratedDeriv_bound 1 (half_pos hr₁Pos) hMgPos.le
      (hgDiff.mono hSub) (fun z hz => hgBd z (hSub hz))
    rw [iteratedDeriv_one, cauchyConst, cauchyConst, pow_zero, mul_one, mul_one, pow_one] at hC
    exact hC.trans_eq (by dsimp only [M_g']; field_simp [hr₁Pos.ne']; ring)
  -- Invert `Φ_tilde(ζ) := ζ + (c₀ : ℂ) * g_tilde ζ` on `Metric.ball 0 (r₁ / 2)`!
  let Φ_tilde (ζ : ℂ) : ℂ := ζ + (c₀ : ℂ) * g_tilde ζ
  have hΦDiff : DifferentiableOn ℂ Φ_tilde (Metric.ball 0 (r₁ / 2)) :=
    differentiableOn_id.add ((hgDiff.mono (Metric.ball_subset_ball (by linarith))).const_mul _)
  have hΦLip (ζ : ℂ) (hζ : ζ ∈ Metric.ball 0 (r₁ / 2)) : ‖deriv Φ_tilde ζ - 1‖ ≤ 3 / 8 := by
    have hD : HasDerivAt Φ_tilde (1 + (c₀ : ℂ) * deriv g_tilde ζ) ζ :=
      (hasDerivAt_id ζ).add
        ((hgDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hζ))).hasDerivAt.const_mul _)
    rw [hD.deriv, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀Pos.le]
    have hMge2 : 4 * c₁ * M_g' ≤ M_scale := le_trans (le_max_left _ _) (le_max_right _ _)
    calc c₀ * ‖deriv g_tilde ζ‖ ≤ (c₁ / M_scale) * M_g' := by gcongr; exact hgDerivBd ζ hζ
      _ ≤ (c₁ / (4 * c₁ * M_g')) * M_g' := by
          gcongr
      _ = 1 / 4 := by field_simp [hc₁Pos.ne', hMg'Pos.ne']
      _ ≤ 3 / 8 := by norm_num
  obtain ⟨_, Ψ_tilde, hΨ0, hΨDiff, hΨSpec⟩ := complex_ball_inverse (half_pos hr₁Pos) hΦDiff rfl hΦLip
  have hΦ0Eq : Φ_tilde 0 = ((L : ℂ) * (ws - (x_star : ℂ))) := by
    dsimp only [Φ_tilde, ws, x_c, η]; rw [hg0, hτEq]; push_cast
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLPos.ne'
    field_simp [hLC]; ring
  -- Define `m_tilde(ω) := g_tilde (Ψ_tilde ω)` on `Metric.ball (Φ_tilde 0) r_m_tgt` and rescale to `m_tgt`!
  let m_tilde (ω : ℂ) : ℂ := g_tilde (Ψ_tilde ω)
  have hrmEq : (r₁ / 2) / 3 = r_m_tgt := by dsimp only [r_m_tgt]; ring
  rw [hrmEq] at hΨDiff hΨSpec
  have hmTildeDiff : DifferentiableOn ℂ m_tilde (Metric.ball (Φ_tilde 0) r_m_tgt) := fun ω hω =>
    ((hgDiff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (by linarith) (hΨSpec ω hω).1))).comp ω
      (hΨDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hω))).differentiableWithinAt
  let m_tgt (w : ℂ) : ℂ := m_tilde ((L : ℂ) * (w - (x_star : ℂ)))
  have hMapW (w : ℂ) (hw : w ∈ Metric.ball ws (r_m_tgt * L⁻¹)) :
      (L : ℂ) * (w - (x_star : ℂ)) ∈ Metric.ball (Φ_tilde 0) r_m_tgt := by
    rw [hΦ0Eq, Metric.mem_ball, dist_eq_norm, ← mul_sub, show w - (x_star : ℂ) - (ws - (x_star : ℂ)) = w - ws by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hLPos.le]
    have hwD : ‖w - ws‖ < r_m_tgt * L⁻¹ := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    calc L * ‖w - ws‖ < L * (r_m_tgt * L⁻¹) := by gcongr
      _ = r_m_tgt := by field_simp [hLPos.ne']
  have hAffine : Differentiable ℂ (fun w : ℂ => (L : ℂ) * (w - (x_star : ℂ))) :=
    (differentiable_id.sub_const (x_star : ℂ)).const_mul (L : ℂ)
  have hAffineMaps : MapsTo (fun w : ℂ => (L : ℂ) * (w - (x_star : ℂ)))
      (Metric.ball ws (r_m_tgt * L⁻¹)) (Metric.ball (Φ_tilde 0) r_m_tgt) := hMapW
  have hmTgtDiff : DifferentiableOn ℂ m_tgt (Metric.ball ws (r_m_tgt * L⁻¹)) := by
    have h := hmTildeDiff.comp hAffine.differentiableOn hAffineMaps
    exact h
  have hmTgtWs : m_tgt ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I := by
    dsimp only [m_tgt, m_tilde]; rw [← hΦ0Eq, hΨ0, hg0]
  -- Derivative scale relation `iteratedDeriv j m_tgt ws = L^j * iteratedDeriv j m_tilde (Φ_tilde 0)`!
  have hIterConst (n : ℕ) (c : ℂ) : ∀ (g : ℂ → ℂ) (z : ℂ),
      iteratedDeriv n (fun w => c * g w) z = c * iteratedDeriv n g z := by
    induction n with
    | zero => intro g z; simp
    | succ n ihn =>
      intro g z
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hEqD : deriv (fun w => c * g w) = fun w => c * deriv g w := by
        ext w; exact deriv_const_mul_field c
      rw [hEqD, ihn]
  have hIterScale (k : ℕ) : ∀ (f_c : ℂ → ℂ) (c_c : ℂ),
      DifferentiableOn ℂ f_c (Metric.ball ((L : ℂ) * (c_c - (x_star : ℂ))) r_m_tgt) →
      iteratedDeriv k (fun w : ℂ => f_c ((L : ℂ) * (w - (x_star : ℂ)))) c_c =
        (L : ℂ) ^ k * iteratedDeriv k f_c ((L : ℂ) * (c_c - (x_star : ℂ))) := by
    induction k with
    | zero => intro f_c c_c _; simp
    | succ k ih =>
      intro f_c c_c hf_c
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hEv : deriv (fun w : ℂ => f_c ((L : ℂ) * (w - (x_star : ℂ)))) =ᶠ[𝓝 c_c]
          (fun w : ℂ => (L : ℂ) * deriv f_c ((L : ℂ) * (w - (x_star : ℂ)))) := by
        filter_upwards [Metric.ball_mem_nhds c_c (mul_pos hrmPos (inv_pos.mpr hLPos))] with w hw
        have hwIn : (L : ℂ) * (w - (x_star : ℂ)) ∈ Metric.ball ((L : ℂ) * (c_c - (x_star : ℂ))) r_m_tgt := by
          rw [Metric.mem_ball, dist_eq_norm, ← mul_sub,
            show w - (x_star : ℂ) - (c_c - (x_star : ℂ)) = w - c_c by ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hLPos.le]
          have h1 : ‖w - c_c‖ < r_m_tgt * L⁻¹ := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
          calc L * ‖w - c_c‖ < L * (r_m_tgt * L⁻¹) := by gcongr
            _ = r_m_tgt := by field_simp [hLPos.ne']
        have hD1 : HasDerivAt f_c (deriv f_c ((L : ℂ) * (w - (x_star : ℂ)))) ((L : ℂ) * (w - (x_star : ℂ))) :=
          (hf_c.differentiableAt (Metric.isOpen_ball.mem_nhds hwIn)).hasDerivAt
        have hD2 : HasDerivAt (fun z : ℂ => (L : ℂ) * (z - (x_star : ℂ))) (L : ℂ) w := by
          simpa only [mul_one] using ((hasDerivAt_id' w).sub_const _).const_mul (L : ℂ)
        change deriv (f_c ∘ fun z : ℂ => (L : ℂ) * (z - (x_star : ℂ))) w = _
        rw [(hD1.comp w hD2).deriv, mul_comm]
      rw [hEv.iteratedDeriv_eq k, hIterConst k (L : ℂ)]
      have hStep := ih (deriv f_c) c_c (hf_c.deriv Metric.isOpen_ball)
      rw [hStep, pow_succ']
      ring
  have hmJetBd (j : Fin K) (hj : 1 ≤ j.val) : η ^ j.val * ‖iteratedDeriv j m_tgt ws‖ ≤ c₁ := by
    have hEq := hIterScale j.val m_tilde ws (by rwa [← hΦ0Eq])
    rw [hEq, ← hΦ0Eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hLPos.le]
    have hC := complex_cauchy_iteratedDeriv_bound j.val hrmPos hMgPos.le hmTildeDiff
      (fun ω hω => hgBd (Ψ_tilde ω) (Metric.ball_subset_ball (by linarith) (hΨSpec ω hω).1))
    have hηL : η * L = Real.pi * c₀ * ρs := by
      dsimp only [η]; rw [hτEq]; field_simp [hLPos.ne']
    have hηLLe : η * L ≤ Real.pi * B * (c₁ / M_scale) := by
      rw [hηL, mul_right_comm]; dsimp only [c₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρHi Real.pi_pos.le) (by positivity)
    have hcDivLe1 : c₁ / M_scale ≤ 1 := (div_le_one hMPos).mpr (hc₁Le.trans hMge1)
    have hPowC : (c₁ / M_scale) ^ j.val ≤ c₁ / M_scale :=
      pow_le_of_le_one (div_nonneg hc₁Pos.le hMPos.le) hcDivLe1 (by omega)
    have hTermLeCtop : (Real.pi * B / r_m_tgt) ^ j.val * cauchyConst j.val * M_g ≤ C_top := by
      have h1 : (Real.pi * B / r_m_tgt) ^ j.val * cauchyConst j.val * M_g ≤
          ∑ i : Fin K, (Real.pi * B / r_m_tgt) ^ i.val * cauchyConst i.val * M_g :=
        Finset.single_le_sum
          (f := fun i : Fin K => (Real.pi * B / r_m_tgt) ^ i.val * cauchyConst i.val * M_g)
          (fun i _ => by have := cauchyConst_pos i.val; positivity) (Finset.mem_univ j)
      dsimp only [C_top]; linarith
    have hCtopLeM : C_top ≤ M_scale := le_trans (le_max_right _ _) (le_max_right _ _)
    calc η ^ j.val * (L ^ j.val * ‖iteratedDeriv j m_tilde (Φ_tilde 0)‖)
        = (η * L) ^ j.val * ‖iteratedDeriv j m_tilde (Φ_tilde 0)‖ := by rw [mul_pow]; ring
      _ ≤ (Real.pi * B * (c₁ / M_scale)) ^ j.val * (cauchyConst j.val * M_g / r_m_tgt ^ j.val) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hηLLe _) hC (norm_nonneg _) (by positivity)
      _ = (c₁ / M_scale) ^ j.val * ((Real.pi * B / r_m_tgt) ^ j.val * cauchyConst j.val * M_g) := by
          rw [mul_pow, div_pow]; simp only [div_eq_mul_inv]; ring
      _ ≤ (c₁ / M_scale) * C_top :=
          mul_le_mul hPowC hTermLeCtop (by have := cauchyConst_pos j.val; positivity) (by positivity)
      _ ≤ (c₁ / M_scale) * M_scale := by gcongr
      _ = c₁ := div_mul_cancel₀ c₁ hMPos.ne'
  -- Define `y_tgt(x) := L⁻¹ * (Y_tilde (L * (x - x_star))).re` and verify all properties!
  let y_tgt (x : ℝ) : ℝ := L⁻¹ * (Y_tilde ((L * (x - x_star) : ℝ) : ℂ)).re
  have hyTgt0 : y_tgt x_star = 0 := by simp [y_tgt, hY0]
  have hMapX (x : ℝ) (hx : x ∈ Metric.ball x_star (r_x_tgt * L⁻¹)) :
      ((L * (x - x_star) : ℝ) : ℂ) ∈ Metric.ball 0 (r₁ / 4) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hLPos]
    have h1 : |x - x_star| < r_x_tgt * L⁻¹ := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
    calc L * |x - x_star| < L * (r_x_tgt * L⁻¹) := by gcongr
      _ = r_x_tgt := by field_simp [hLPos.ne']
      _ ≤ r₁ / 4 := min_le_left _ _
  have hyTgtCont : ContDiffOn ℝ ⊤ y_tgt (Metric.ball x_star (r_x_tgt * L⁻¹)) := by
    intro x hx
    have hScaleCont : ContDiffAt ℝ ⊤ (fun t : ℝ => L * (t - x_star)) x :=
      contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)
    have hIn : ((L * (x - x_star) : ℝ) : ℂ) ∈ Metric.ball 0 r₁ :=
      Metric.ball_subset_ball (by linarith) (hMapX x hx)
    obtain ⟨ρx, hρxPos, hρxSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hIn)
    have hReCont := (contDiffAt_and_iteratedDeriv_re_of_holomorphic hρxPos (hYDiff.mono hρxSub)).1
    exact (contDiffAt_const.mul (hReCont.comp x hScaleCont)).contDiffWithinAt
  refine ⟨y_tgt, m_tgt, hmTgtDiff, hmTgtWs, hmJetBd, hyTgt0, hyTgtCont, fun x hx => ?_⟩
  let ζ : ℂ := ((L * (x - x_star) : ℝ) : ℂ)
  have hζ4 : ζ ∈ Metric.ball 0 (r₁ / 4) := hMapX x hx
  have hζ1 : ζ ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball (by linarith) hζ4
  have hIm0 : (Y_tilde ζ).im = 0 := hYReal (L * (x - x_star)) hζ1
  have hYEqReal : Y_tilde ζ = ((L * y_tgt x : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re, y_tgt, ζ]; field_simp [hLPos.ne']
    · simp only [Complex.ofReal_im, hIm0]
  have hP0Eq : P₀ (y_tgt x) = x := by
    have h1 := (hYSpec ζ hζ1).2.1
    rw [hYEqReal, hQ₀EvalReal] at h1
    have hRe := congrArg Complex.re h1
    simp only [Complex.ofReal_re, ζ] at hRe
    have hSub : P₀ (y_tgt x) - x_star = x - x_star := mul_left_cancel₀ hLPos.ne' hRe
    linarith
  have hDerivY : deriv y_tgt x = (deriv Y_tilde ζ).re ∧ (deriv Y_tilde ζ).im = 0 := by
    have hD1 : HasDerivAt (fun t : ℝ => Y_tilde ((L * (t - x_star) : ℝ) : ℂ))
        (deriv Y_tilde ζ * (L : ℂ)) x := by
      have hYD : HasDerivAt Y_tilde (deriv Y_tilde ζ) ζ :=
        (hYDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ1)).hasDerivAt
      have hR : HasDerivAt (fun t : ℝ => L * (t - x_star)) L x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x_star).const_mul L
      have hComp := hYD.comp_ofReal.scomp x hR
      simpa only [Function.comp_def, Complex.real_smul, mul_comm] using hComp
    have hDRe : HasDerivAt y_tgt (deriv Y_tilde ζ).re x := by
      have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hD1).const_mul L⁻¹
      convert h2 using 1
      · rfl
      · simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        field_simp [hLPos.ne']
    have hDIm : HasDerivAt (fun t : ℝ => (Y_tilde ((L * (t - x_star) : ℝ) : ℂ)).im)
        ((deriv Y_tilde ζ).im * L) x := by
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hD1
      convert h2 using 1
      · rfl
      · simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_add]
    have hEvZero : (fun t : ℝ => (Y_tilde ((L * (t - x_star) : ℝ) : ℂ)).im) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with t ht
      exact hYReal (L * (t - x_star)) (Metric.ball_subset_ball (by linarith) (hMapX t ht))
    have hImD0 : (deriv Y_tilde ζ).im * L = 0 := by
      rw [← hDIm.deriv, hEvZero.deriv_eq]; simp
    exact ⟨hDRe.deriv, (mul_eq_zero.mp hImD0).resolve_right hLPos.ne'⟩
  have hDerivYNeg : deriv y_tgt x < 0 := by
    have hD := (hYinvSpec (-(ρs : ℂ) * ζ) (hYMap ζ hζ1)).2.2
    have hYD : HasDerivAt Y_tilde (deriv Y_inv (-(ρs : ℂ) * ζ) * (-(ρs : ℂ))) ζ :=
      ((hYinvDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hYMap ζ hζ1))).hasDerivAt).comp ζ
        (by simpa only [mul_one,id_eq] using (hasDerivAt_id ζ).const_mul (-(ρs : ℂ)))
    rw [hDerivY.1, hYD.deriv, hD]
    have hLipF := hf₀Lip (Y_tilde ζ) (Metric.ball_subset_ball (by linarith) (hYSpec ζ hζ1).1)
    have hReGe : (5 / 8 : ℝ) ≤ (deriv f₀ (Y_tilde ζ)).re := by
      have h1 := (Complex.abs_re_le_norm (deriv f₀ (Y_tilde ζ) - 1)).trans hLipF
      rw [Complex.sub_re, Complex.one_re, abs_le] at h1; linarith
    have hInvRePos : 0 < (deriv f₀ (Y_tilde ζ))⁻¹.re := by
      rw [Complex.inv_re]
      have hPosSq : 0 < Complex.normSq (deriv f₀ (Y_tilde ζ)) :=
        Complex.normSq_pos.mpr (by intro h0; rw [h0, Complex.zero_re] at hReGe; linarith)
      exact div_pos (by linarith) hPosSq
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, mul_zero, sub_zero]
    nlinarith [hρPos]
  -- Match `g_x = g_tilde ζ` and `w_x = x_star + L⁻¹ * Φ_tilde ζ`!
  have hgEqX : (((-P₁ (y_tgt x) : ℝ) : ℂ) + ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I) = g_tilde ζ := by
    dsimp only [g_tilde]
    rw [hYEqReal, hQ₁EvalReal]
    have hDerC : deriv Y_tilde ζ = ((deriv y_tgt x : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hDerivY.1, hDerivY.2]
    rw [hDerC]; push_cast; ring
  have hwEqX : (x : ℂ) + (τs : ℂ) * (((-P₁ (y_tgt x) : ℝ) : ℂ) +
      ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I) =
      (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * Φ_tilde ζ := by
    rw [hgEqX]; dsimp only [Φ_tilde, ζ]; rw [hτEq]
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLPos.ne'
    push_cast; field_simp [hLC]; ring
  have hΦDist : ‖Φ_tilde ζ - Φ_tilde 0‖ ≤ (11 / 8 : ℝ) * ‖ζ‖ := by
    have hDΦ (z : ℂ) (hz : z ∈ Metric.ball 0 (r₁ / 2)) : ‖deriv Φ_tilde z‖ ≤ 11 / 8 := by
      have h1 := hΦLip z hz
      calc ‖deriv Φ_tilde z‖ = ‖(deriv Φ_tilde z - 1) + 1‖ := by ring_nf
        _ ≤ ‖deriv Φ_tilde z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 3 / 8 + 1 := by rw [norm_one]; linarith
        _ = 11 / 8 := by norm_num
    have hMVT := (convex_ball (0 : ℂ) (r₁ / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hΦDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)) hDΦ
      (Metric.mem_ball_self (half_pos hr₁Pos)) (Metric.ball_subset_ball (by linarith) hζ4)
    simpa only [sub_zero] using hMVT
  have hwDist : ‖((x : ℂ) + (τs : ℂ) * (((-P₁ (y_tgt x) : ℝ) : ℂ) +
      ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I)) - ws‖ ≤ (2 * B) * |x - x_star| := by
    rw [hwEqX]
    have hSub : ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * Φ_tilde ζ) - ws =
        ((L⁻¹ : ℝ) : ℂ) * (Φ_tilde ζ - Φ_tilde 0) := by
      rw [hΦ0Eq]; have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLPos.ne'
      push_cast; field_simp [hLC]; ring
    rw [hSub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hLPos.le)]
    have hζNorm : ‖ζ‖ = L * |x - x_star| := by
      simp only [ζ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hLPos]
    calc L⁻¹ * ‖Φ_tilde ζ - Φ_tilde 0‖ ≤ L⁻¹ * ((11 / 8 : ℝ) * (L * |x - x_star|)) := by
          gcongr; rwa [← hζNorm]
      _ = (11 / 8 : ℝ) * |x - x_star| := by field_simp [hLPos.ne']
      _ ≤ (2 * B) * |x - x_star| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hwInBall : ((x : ℂ) + (τs : ℂ) * (((-P₁ (y_tgt x) : ℝ) : ℂ) +
      ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I)) ∈ Metric.ball ws (r_m_tgt * L⁻¹ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hxD : |x - x_star| < r_x_tgt * L⁻¹ := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
    have hrx2 : r_x_tgt ≤ r_m_tgt / (4 * B) := min_le_right _ _
    calc _ ≤ (2 * B) * |x - x_star| := hwDist
      _ < (2 * B) * (r_x_tgt * L⁻¹) := by gcongr
      _ ≤ (2 * B) * ((r_m_tgt / (4 * B)) * L⁻¹) := by gcongr
      _ = r_m_tgt * L⁻¹ / 2 := by field_simp [hBPos.ne']; ring
  have hmMatch : m_tgt ((x : ℂ) + (τs : ℂ) * (((-P₁ (y_tgt x) : ℝ) : ℂ) +
      ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I)) =
      (((-P₁ (y_tgt x) : ℝ) : ℂ) + ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I) := by
    rw [hwEqX, hgEqX]
    dsimp only [m_tgt, m_tilde]
    have hArg : (L : ℂ) * ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * Φ_tilde ζ - (x_star : ℂ)) = Φ_tilde ζ := by
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLPos.ne'
      push_cast; field_simp [hLC]; ring
    rw [hArg]
    have hΦMem : Φ_tilde ζ ∈ Metric.ball (Φ_tilde 0) r_m_tgt := by
      have h1 := hMapW _ (Metric.ball_subset_ball (by linarith [mul_pos hrmPos (inv_pos.mpr hLPos)]) hwInBall)
      rwa [hwEqX, hArg] at h1
    have hΨEq : Ψ_tilde (Φ_tilde ζ) = ζ := by
      obtain ⟨hInΨ, hEqΨ, _⟩ := hΨSpec (Φ_tilde ζ) hΦMem
      have hExpΦ := (complex_ball_inverse (half_pos hr₁Pos) hΦDiff rfl hΦLip).1
      have h0 := hExpΦ (Ψ_tilde (Φ_tilde ζ)) (Metric.ball_subset_ball (by linarith) hInΨ)
        ζ (Metric.ball_subset_ball (by linarith) hζ4)
      rw [hEqΨ, sub_self, norm_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
    rw [hΨEq]
  exact ⟨hP0Eq, hDerivYNeg, hwInBall, hmMatch, hwDist⟩

end

end AggarwalHuang
