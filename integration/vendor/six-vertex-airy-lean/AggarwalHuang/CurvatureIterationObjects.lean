import AggarwalHuang.CurvatureBoundaryPerturbation
import AggarwalHuang.AiryInverseHeightPDE
import AggarwalHuang.CriticalSpatialProfiles
import AggarwalHuang.InverseHeightHigherRegularity
import AggarwalHuang.InverseHeightRegularity

/-!
# Pillar 3 Module 2: Curvature Iteration PDE Triple, Interior Uniform Bounds, & Finite Profile Net

This module packages the deterministic analytic engine for each step of the Section 17.3
curvature iteration so that all PDE regularity constants stay **uniformly bounded across all
`K = O(√(log n))` steps** (zero constant drift):

1. **Fixed-Scale 1D Landau–Kolmogorov (`abs_deriv_le_of_sup_and_secondDeriv_scale`)** and
   **Interior `C¹` Gradient Stability (`inverseHeight_interior_C1_diff_bound`)**:
   controls `|(F - G)_t|` and `|(F - G)_y|` linearly in `L * θ` (not `√θ`) on the interior
   sub-rectangle `[-1/(4L), 1/(4L)] × [-3/8, 3/8]`.
2. **Uniform Interior `C⁴⁰` Regularity (`inverseHeight_interior_C40_uniform`)**:
   upgrades any `C²` solution on `(-1/(2L), 1/(2L)) × (-5/4, 5/4)` with `-F_y ∈ [1/8, 8]`
   and `|F_t| ≤ M_t + 4` to `ContDiffOn ℝ 40` on `(-1/(4L), 1/(4L)) × (-3/8, 3/8)` with
   `‖D^k F‖ ≤ M_G_univ * L^{k-1}` where `M_G_univ` depends ONLY on `M_t` (independent of `L`
   and the iteration step `k`).
3. **One-Step PDE Triple (`exists_curvatureStep_pde_triple`)**:
   given `(G, g_L, g_R)` on `[-1/(2L), 1/(2L)] × [-5/4, 5/4]` (`L ≥ 12`, `θ * L^20 ≤ θ₀`),
   produces the center solution `F` together with upper and lower wall barriers `F_up, F_lo`
   (matching `g_L, g_R` on `[-3/4, 3/4]`, dominating `g_L, g_R` on `[-7/8, 7/8]`, lying at
   `G ± 12 θ + O(exp(-c L^{1/8}))` on the walls `y = ±7/8`, and agreeing with `F` to within
   `O(exp(-c L^{1/8}))` on the middle strip `[-1/(2L), 1/(2L)] × [-1/2, 1/2]`).
4. **Finite `ε`-Net of Bounded Spatial Profiles (`exists_spatialProfile_finite_net`)** and
   **Zoomed Reference Airy Properties (`normalizedCurvatureProfile_zoom_props`)**.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter
open scoped BigOperators Topology Real

noncomputable section

/-! ### Part 1: Fixed-Scale 1D Landau–Kolmogorov & Interior `C¹`/`C²` Difference Stability -/

/-- Fixed-step 1D Landau–Kolmogorov bound: if `f` is `C²` on an open set containing `[a, b]`
with `|f| ≤ ε` and `|f''| ≤ M` on `[a, b]`, then for every `0 < h ≤ (b - a) / 2` and `x ∈ [a, b]`,
`|f'(x)| ≤ 2 * ε / h + M * h / 2`. -/
theorem abs_deriv_le_of_sup_and_secondDeriv_scale {a b ε M : ℝ} (hab : a < b) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {U : Set ℝ} (hU : IsOpen U) (hSub : Icc a b ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hf0 : ∀ x ∈ Icc a b, |f x| ≤ ε)
    (hf2 : ∀ x ∈ Icc a b, |deriv (deriv f) x| ≤ M)
    {h : ℝ} (hh : 0 < h) (hhLe : h ≤ (b - a) / 2) :
    ∀ x ∈ Icc a b, |deriv f x| ≤ 2 * ε / h + M * h / 2 := by
  have hDiff1 : ∀ z ∈ Icc a b, HasDerivAt f (deriv f z) z := fun z hz =>
    ((hf.contDiffAt (hU.mem_nhds (hSub hz))).differentiableAt (by simp)).hasDerivAt
  have hDiff2 : ∀ z ∈ Icc a b, HasDerivAt (deriv f) (deriv (deriv f) z) z := fun z hz =>
    (((hf.deriv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds (hSub hz))).differentiableAt one_ne_zero).hasDerivAt
  have hLipF' : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, |deriv f x₁ - deriv f x₂| ≤ M * |x₁ - x₂| := by
    intro x₁ hx₁ x₂ hx₂
    have hL := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hDiff2 z hz).differentiableAt)
      (fun z hz => by rw [(hDiff2 z hz).deriv, Real.norm_eq_abs]; exact hf2 z hz) hx₂ hx₁
    simpa only [Real.norm_eq_abs] using hL
  intro x hx
  by_cases hRight : x + h ≤ b
  · have hSeg : ∀ s ∈ Icc (0 : ℝ) h, x + s ∈ Icc a b := fun s hs =>
      ⟨by linarith [hx.1, hs.1], by linarith [hs.2, hRight]⟩
    have hCont : ContinuousOn (fun s : ℝ => deriv f (x + s) - deriv f x) (Icc 0 h) :=
      (((hf.continuousOn_deriv_of_isOpen hU (by norm_num)).comp
        (continuous_const.add continuous_id).continuousOn fun s hs => hSub (hSeg s hs)).sub continuousOn_const)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
      (f := fun s : ℝ => f (x + s) - f x - s * deriv f x)
      (f' := fun s : ℝ => deriv f (x + s) - deriv f x)
      (fun s hs => by
        rw [Set.uIcc_of_le hh.le] at hs
        have h1 : HasDerivAt (fun r : ℝ => f (x + r)) (deriv f (x + s) * 1) s :=
          (hDiff1 (x + s) (hSeg s hs)).comp s ((hasDerivAt_const s x).add (hasDerivAt_id' s) |>.congr_deriv (by ring))
        have h2 : HasDerivAt (fun r : ℝ => r * deriv f x) (1 * deriv f x) s :=
          (hasDerivAt_id' s).mul_const (deriv f x)
        exact ((h1.sub_const (f x)).sub h2).congr_deriv (by ring))
      (hCont.intervalIntegrable_of_Icc hh.le)
    simp only [add_zero, sub_self, zero_mul, sub_zero] at hFTC
    have hIntBd : |∫ s in (0 : ℝ)..h, (deriv f (x + s) - deriv f x)| ≤ M * h ^ 2 / 2 := by
      rw [← Real.norm_eq_abs]
      have hLe := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hh.le (g := fun s : ℝ => M * s)
        (ae_of_all _ fun s hs => by
          rw [Real.norm_eq_abs]
          have hL := hLipF' (x + s) (hSeg s (Ioc_subset_Icc_self hs)) x hx
          rw [add_sub_cancel_left, abs_of_nonneg hs.1.le] at hL; exact hL)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      refine hLe.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hEq : h * deriv f x = (f (x + h) - f x) - ∫ s in (0 : ℝ)..h, (deriv f (x + s) - deriv f x) := by
      linarith only [hFTC]
    have hAbs : h * |deriv f x| ≤ 2 * ε + M * h ^ 2 / 2 := by
      have hEqAbs : h * |deriv f x| = |h * deriv f x| := by rw [abs_mul, abs_of_pos hh]
      rw [hEqAbs, hEq]
      have h1 := abs_sub (f (x + h) - f x) (∫ s in (0 : ℝ)..h, (deriv f (x + s) - deriv f x))
      have h2 := abs_sub (f (x + h)) (f x)
      have hf1 := hf0 (x + h) ⟨by linarith [hx.1, hh], hRight⟩
      have hf2' := hf0 x hx
      linarith only [h1, h2, hf1, hf2', hIntBd]
    have hDiv := div_le_div_of_nonneg_right hAbs hh.le
    rw [mul_div_cancel_left₀ _ hh.ne'] at hDiv
    refine hDiv.trans_eq ?_; field_simp [hh.ne']
  · have hLeft : a ≤ x - h := by linarith
    have hSeg : ∀ s ∈ Icc (0 : ℝ) h, x - s ∈ Icc a b := fun s hs =>
      ⟨by linarith [hs.2, hLeft], by linarith [hx.2, hs.1]⟩
    have hCont : ContinuousOn (fun s : ℝ => deriv f x - deriv f (x - s)) (Icc 0 h) :=
      continuousOn_const.sub ((hf.continuousOn_deriv_of_isOpen hU (by norm_num)).comp
        (continuous_const.sub continuous_id).continuousOn fun s hs => hSub (hSeg s hs))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
      (f := fun s : ℝ => f (x - s) - f x + s * deriv f x)
      (f' := fun s : ℝ => deriv f x - deriv f (x - s))
      (fun s hs => by
        rw [Set.uIcc_of_le hh.le] at hs
        have h1 : HasDerivAt (fun r : ℝ => f (x - r)) (deriv f (x - s) * (-1)) s :=
          (hDiff1 (x - s) (hSeg s hs)).comp s ((hasDerivAt_const s x).sub (hasDerivAt_id' s) |>.congr_deriv (by ring))
        have h2 : HasDerivAt (fun r : ℝ => r * deriv f x) (1 * deriv f x) s :=
          (hasDerivAt_id' s).mul_const (deriv f x)
        exact ((h1.sub_const (f x)).add h2).congr_deriv (by ring))
      (hCont.intervalIntegrable_of_Icc hh.le)
    simp only [sub_zero, sub_self, zero_mul, add_zero] at hFTC
    have hIntBd : |∫ s in (0 : ℝ)..h, (deriv f x - deriv f (x - s))| ≤ M * h ^ 2 / 2 := by
      rw [← Real.norm_eq_abs]
      have hLe := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hh.le (g := fun s : ℝ => M * s)
        (ae_of_all _ fun s hs => by
          rw [Real.norm_eq_abs]
          have hL := hLipF' x hx (x - s) (hSeg s (Ioc_subset_Icc_self hs))
          rw [sub_sub_cancel, abs_of_nonneg hs.1.le] at hL; exact hL)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      refine hLe.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hEq : h * deriv f x = (f x - f (x - h)) + ∫ s in (0 : ℝ)..h, (deriv f x - deriv f (x - s)) := by
      linarith only [hFTC]
    have hAbs : h * |deriv f x| ≤ 2 * ε + M * h ^ 2 / 2 := by
      have hEqAbs : h * |deriv f x| = |h * deriv f x| := by rw [abs_mul, abs_of_pos hh]
      rw [hEqAbs, hEq]
      have h1 := abs_add_le (f x - f (x - h)) (∫ s in (0 : ℝ)..h, (deriv f x - deriv f (x - s)))
      have h2 := abs_sub (f x) (f (x - h))
      have hf1 := hf0 (x - h) ⟨hLeft, by linarith [hx.2, hh]⟩
      have hf2' := hf0 x hx
      linarith only [h1, h2, hf1, hf2', hIntBd]
    have hDiv := div_le_div_of_nonneg_right hAbs hh.le
    rw [mul_div_cancel_left₀ _ hh.ne'] at hDiv
    refine hDiv.trans_eq ?_; field_simp [hh.ne']

/-- Interior `C¹` and `C²` difference stability on `[-1/(4L), 1/(4L)] × [-3/8, 3/8]` for any two
classical solutions `F, G` on `(-1/(2L), 1/(2L)) × (-5/4, 5/4)` with `|F - G| ≤ θ`. -/
theorem inverseHeight_interior_C1_C2_diff_bound {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) :
    ∃ (C_grad C_d2 : ℝ), 0 < C_grad ∧ 0 < C_d2 ∧
      ∀ {L θ : ℝ}, 1 ≤ L → 0 ≤ θ →
        let w_t : ℝ := 1 / (2 * L)
        let R_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4)
        ∀ {F G : ℝ × ℝ → ℝ},
          ContDiffOn ℝ 2 F R_open → ContDiffOn ℝ 2 G R_open →
          (∀ p ∈ R_open, SatisfiesInverseHeightEquation F p) →
          (∀ p ∈ R_open, SatisfiesInverseHeightEquation G p) →
          (∀ p ∈ R_open, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
          (∀ p ∈ R_open, c_lo ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ c_hi) →
          (∀ p ∈ R_open, |F p - G p| ≤ θ) →
          ∀ p ∈ Icc (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Icc (-(3 / 8 : ℝ)) (3 / 8),
            |fderiv ℝ F p (1, 0) - fderiv ℝ G p (1, 0)| ≤ C_grad * L * θ ∧
            |inverseHeightPartialY F p - inverseHeightPartialY G p| ≤ C_grad * L * θ ∧
            |inverseHeightSecondT F p - inverseHeightSecondT G p| ≤ C_d2 * L ^ 2 * θ ∧
            |inverseHeightSecondY F p - inverseHeightSecondY G p| ≤ C_d2 * L ^ 2 * θ := by
  obtain ⟨C_d0, hCd0Pos, hDiffReg⟩ := inverseHeight_difference_secondDeriv_bound hclo hchi
  let C_d2 : ℝ := 256 * C_d0
  let C_grad : ℝ := 16 + 16 * C_d0
  refine ⟨C_grad, C_d2, by positivity, by positivity, ?_⟩
  intro L θ hL hθ w_t R_open F G hFCD hGCD hFPDE hGPDE hFy hGy hClose p hp
  have hLPos : 0 < L := by linarith
  have hROpen : IsOpen R_open := isOpen_Ioo.prod isOpen_Ioo
  -- Step 1: Second-derivative difference on the enlarged interior box `[-3/(8L), 3/(8L)] × [-1/2, 1/2]`!
  have hBoxD2 : ∀ q ∈ Icc (-(3 / (8 * L))) (3 / (8 * L)) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |inverseHeightSecondT (fun z => F z - G z) q| ≤ C_d2 * L ^ 2 * θ ∧
      |inverseHeightSecondY (fun z => F z - G z) q| ≤ C_d2 * L ^ 2 * θ := by
    intro q hq
    let r_b : ℝ := 1 / (16 * L)
    have hrbPos : 0 < r_b := by dsimp only [r_b]; positivity
    have hClosIn : Metric.closedBall q r_b ⊆ R_open := fun z hz => by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hz
      have h1 : 3 / (8 * L) + 1 / (16 * L) < w_t := by
        dsimp only [w_t]
        rw [show 3 / (8 * L) + 1 / (16 * L) = 7 / (16 * L) by field_simp [hLPos.ne']; ring,
            show 1 / (2 * L) = 8 / (16 * L) by field_simp [hLPos.ne']; ring]
        exact div_lt_div_of_pos_right (by norm_num) (by positivity)
      have h2 : r_b ≤ 1 / 16 := by
        dsimp only [r_b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact ⟨⟨by linarith [hq.1.1, hz.1.1, h1], by linarith [hq.1.2, hz.1.2, h1]⟩,
             ⟨by linarith [hq.2.1, hz.2.1, h2], by linarith [hq.2.2, hz.2.2, h2]⟩⟩
    have hD2 := hDiffReg hROpen hrbPos hθ hClosIn hFCD hGCD hFPDE hGPDE hFy hGy
      (fun z hz => hClose z (hClosIn (Metric.ball_subset_closedBall hz))) q (Metric.mem_ball_self (half_pos hrbPos))
    have hEqC : C_d0 * r_b⁻¹ ^ 2 * θ = C_d2 * L ^ 2 * θ := by
      dsimp only [C_d2, r_b]; field_simp [hLPos.ne']; ring
    rw [hEqC] at hD2
    exact hD2
  -- Step 2: Convert `SecondT/SecondY (F - G)` to differences at `p`:
  have hpEnl : p ∈ Icc (-(3 / (8 * L))) (3 / (8 * L)) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    have h1 : 1 / (4 * L) ≤ 3 / (8 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact ⟨⟨by linarith [hp.1.1, h1], by linarith [hp.1.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hpOpen : p ∈ R_open := by
    have h1 : 1 / (4 * L) < w_t := by dsimp only [w_t]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    exact ⟨⟨by linarith [hp.1.1, h1], by linarith [hp.1.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hSubTT : inverseHeightSecondT (fun z => F z - G z) p =
      inverseHeightSecondT F p - inverseHeightSecondT G p := by
    unfold inverseHeightSecondT
    have hFt : ContDiffAt ℝ 2 (fun s => F (s, p.2)) p.1 :=
      (hFCD.contDiffAt (hROpen.mem_nhds hpOpen)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    have hGt : ContDiffAt ℝ 2 (fun s => G (s, p.2)) p.1 :=
      (hGCD.contDiffAt (hROpen.mem_nhds hpOpen)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Pi.sub_def] using! iteratedDeriv_sub (𝕜 := ℝ) (n := 2) (x := p.1) hFt hGt
  have hSubYY : inverseHeightSecondY (fun z => F z - G z) p =
      inverseHeightSecondY F p - inverseHeightSecondY G p := by
    unfold inverseHeightSecondY
    have hFyAt : ContDiffAt ℝ 2 (fun y => F (p.1, y)) p.2 :=
      (hFCD.contDiffAt (hROpen.mem_nhds hpOpen)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    have hGyAt : ContDiffAt ℝ 2 (fun y => G (p.1, y)) p.2 :=
      (hGCD.contDiffAt (hROpen.mem_nhds hpOpen)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Pi.sub_def] using! iteratedDeriv_sub (𝕜 := ℝ) (n := 2) (x := p.2) hFyAt hGyAt
  -- Step 3: 1D fixed-scale Landau–Kolmogorov with `h = 1 / (8 * L)` in `t` and in `y`!
  have hGradT : |fderiv ℝ F p (1, 0) - fderiv ℝ G p (1, 0)| ≤ C_grad * L * θ := by
    let uT (s : ℝ) : ℝ := F (s, p.2) - G (s, p.2)
    have hUT : IsOpen {s : ℝ | (s, p.2) ∈ R_open} := hROpen.preimage (continuous_id.prodMk continuous_const)
    have hSubT : Icc (-(3 / (8 * L))) (3 / (8 * L)) ⊆ {s : ℝ | (s, p.2) ∈ R_open} := fun s hs => by
      have h1 : 3 / (8 * L) < w_t := by dsimp only [w_t]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      exact ⟨⟨by linarith [hs.1, h1], by linarith [hs.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have huTCD : ContDiffOn ℝ 2 uT {s : ℝ | (s, p.2) ∈ R_open} :=
      (hFCD.sub hGCD).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => hs
    have hLK := abs_deriv_le_of_sup_and_secondDeriv_scale (a := -(3 / (8 * L))) (b := 3 / (8 * L))
      (ε := θ) (M := C_d2 * L ^ 2 * θ) (by linarith [show (0 : ℝ) < 3 / (8 * L) by positivity])
      hθ (by positivity) hUT hSubT huTCD
      (fun s hs => hClose (s, p.2) (hSubT hs))
      (fun s hs => (hBoxD2 (s, p.2) ⟨hs, hpEnl.2⟩).1)
      (h := 1 / (8 * L)) (by positivity) (by
        have h1 : (3 / (8 * L) - -(3 / (8 * L))) / 2 = 3 / (8 * L) := by ring
        rw [h1]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
      p.1 hpEnl.1
    have hLine : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hDF := ((hFCD.contDiffAt (hROpen.mem_nhds hpOpen)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 hLine
    change HasDerivAt (fun s : ℝ => F (s, p.2)) (fderiv ℝ F p (1, 0)) p.1 at hDF
    have hDG := ((hGCD.contDiffAt (hROpen.mem_nhds hpOpen)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 hLine
    change HasDerivAt (fun s : ℝ => G (s, p.2)) (fderiv ℝ G p (1, 0)) p.1 at hDG
    dsimp only [uT] at hLK
    rw [show (fun s : ℝ => F (s, p.2) - G (s, p.2)) = (fun s => F (s, p.2)) - fun s => G (s, p.2) from rfl,
      (hDF.sub hDG).deriv] at hLK
    refine hLK.trans_eq ?_
    dsimp only [C_grad, C_d2]; field_simp [hLPos.ne']; ring
  have hGradY : |inverseHeightPartialY F p - inverseHeightPartialY G p| ≤ C_grad * L * θ := by
    let uY (y : ℝ) : ℝ := F (p.1, y) - G (p.1, y)
    have hUY : IsOpen {y : ℝ | (p.1, y) ∈ R_open} := hROpen.preimage (continuous_const.prodMk continuous_id)
    have hSubY : Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ {y : ℝ | (p.1, y) ∈ R_open} := fun y hy =>
      ⟨hpOpen.1, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have huYCD : ContDiffOn ℝ 2 uY {y : ℝ | (p.1, y) ∈ R_open} :=
      (hFCD.sub hGCD).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => hy
    have hLK := abs_deriv_le_of_sup_and_secondDeriv_scale (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      (ε := θ) (M := C_d2 * L ^ 2 * θ) (by norm_num) hθ (by positivity) hUY hSubY huYCD
      (fun y hy => hClose (p.1, y) (hSubY hy))
      (fun y hy => (hBoxD2 (p.1, y) ⟨hpEnl.1, hy⟩).2)
      (h := 1 / (8 * L)) (by positivity) (by
        have h1 : (1 / (8 * L) : ℝ) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith)
      p.2 hpEnl.2
    have hDFCD : ContDiffAt ℝ 2 (fun y : ℝ => F (p.1, y)) p.2 :=
      (hFCD.contDiffAt (hROpen.mem_nhds hpOpen)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    have hDGCD : ContDiffAt ℝ 2 (fun y : ℝ => G (p.1, y)) p.2 :=
      (hGCD.contDiffAt (hROpen.mem_nhds hpOpen)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    have hDF : HasDerivAt (fun y : ℝ => F (p.1, y)) (inverseHeightPartialY F p) p.2 :=
      (hDFCD.differentiableAt (by norm_num)).hasDerivAt
    have hDG : HasDerivAt (fun y : ℝ => G (p.1, y)) (inverseHeightPartialY G p) p.2 :=
      (hDGCD.differentiableAt (by norm_num)).hasDerivAt
    dsimp only [uY] at hLK
    rw [show (fun y : ℝ => F (p.1, y) - G (p.1, y)) = (fun y => F (p.1, y)) - fun y => G (p.1, y) from rfl,
      (hDF.sub hDG).deriv] at hLK
    refine hLK.trans_eq ?_
    dsimp only [C_grad, C_d2]; field_simp [hLPos.ne']; ring
  have ⟨hD2T, hD2Y⟩ := hBoxD2 p hpEnl
  rw [hSubTT] at hD2T
  rw [hSubYY] at hD2Y
  exact ⟨hGradT, hGradY, hD2T, hD2Y⟩

/-! ### Part 2: Uniform Interior `C⁴⁰` Regularity (Independent of `L` and Iteration Depth) -/

/-- Any `C²` inverse-height PDE solution `F` on `(-1/(2L), 1/(2L)) × (-5/4, 5/4)` (`L ≥ 1`) with
`-F_y ∈ [c_lo, c_hi]` and `|F_t| ≤ M_t` is automatically `C⁴⁰` on the interior rectangle
`Ω_int = (-1/(4L), 1/(4L)) × (-3/8, 3/8)` with `‖iteratedFDeriv ℝ k F p‖ ≤ M_G * L^{k-1}`
for all `1 ≤ k ≤ 40`, where `M_G` depends ONLY on `(c_lo, c_hi, M_t)`. -/
theorem inverseHeight_interior_C40_uniform {c_lo c_hi M_t : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    (hMt : 0 ≤ M_t) :
    ∃ M_G : ℝ, 1 ≤ M_G ∧
      ∀ {L : ℝ}, 1 ≤ L →
        let w_t : ℝ := 1 / (2 * L)
        let R_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4)
        let Ω_int : Set (ℝ × ℝ) := Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)
        ∀ {F : ℝ × ℝ → ℝ},
          ContDiffOn ℝ 2 F R_open →
          (∀ p ∈ R_open, SatisfiesInverseHeightEquation F p) →
          (∀ p ∈ R_open, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
          (∀ p ∈ R_open, |fderiv ℝ F p (1, 0)| ≤ M_t) →
          ContDiffOn ℝ 40 F Ω_int ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ Ω_int, ‖iteratedFDeriv ℝ k F p‖ ≤ M_G * L ^ (k - 1)) := by
  -- Extract `C_k` from `inverseHeight_interior_higher_regularity` for every `k ∈ {2, ..., 40}`!
  have hExK (k : ℕ) : ∃ C : ℝ, 0 < C ∧ (2 ≤ k →
      ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω →
        ∀ {p₀ : ℝ × ℝ} {r : ℝ}, 0 < r → Metric.closedBall p₀ r ⊆ Ω →
          ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F Ω →
            (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
            (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
            ContDiffOn ℝ k F (Metric.ball p₀ (r / 2)) ∧
            ∀ p ∈ Metric.ball p₀ (r / 2), ‖iteratedFDeriv ℝ k F p‖ ≤ C * r ^ (1 - (k : ℤ))) := by
    by_cases hk : 2 ≤ k
    · obtain ⟨C, hC, hReg⟩ := inverseHeight_interior_higher_regularity hclo hchi k hk
      exact ⟨C, hC, fun _ => hReg⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose C_k hCkPos hCkReg using hExK
  let C_max : ℝ := (Finset.range 41).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ C_k
  have hCmaxPos : 0 < C_max := lt_of_lt_of_le (hCkPos 0) (Finset.le_sup' C_k (Finset.mem_range.mpr (by omega)))
  let M_G : ℝ := max (M_t + c_hi + 1) (C_max * (8 : ℝ) ^ (39 : ℕ))
  refine ⟨M_G, le_trans (by linarith [hclo.trans_le hchi]) (le_max_left _ _), ?_⟩
  intro L hL w_t R_open Ω_int F hFCD hFPDE hFy hFt
  have hLPos : 0 < L := by linarith
  have hROpen : IsOpen R_open := isOpen_Ioo.prod isOpen_Ioo
  let r_b : ℝ := 1 / (8 * L)
  have hrbPos : 0 < r_b := by dsimp only [r_b]; positivity
  have hBallSub (p : ℝ × ℝ) (hp : p ∈ Ω_int) : Metric.closedBall p r_b ⊆ R_open := fun q hq => by
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hq
    have h1 : 1 / (4 * L) + 1 / (8 * L) < w_t := by
      dsimp only [w_t]; rw [show 1 / (4 * L) + 1 / (8 * L) = 3 / (8 * L) by field_simp [hLPos.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2 : r_b ≤ 1 / 8 := by dsimp only [r_b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact ⟨⟨by linarith [hp.1.1, hq.1.1, h1], by linarith [hp.1.2, hq.1.2, h1]⟩,
           ⟨by linarith [hp.2.1, hq.2.1, h2], by linarith [hp.2.2, hq.2.2, h2]⟩⟩
  have hCD40 : ContDiffOn ℝ 40 F Ω_int := fun p hp =>
    ((hCkReg 40 (by omega) hROpen hrbPos (hBallSub p hp) hFCD hFPDE hFy).1.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hrbPos)))).contDiffWithinAt
  refine ⟨hCD40, fun k hk1 hk40 p hp => ?_⟩
  by_cases hk2 : 2 ≤ k
  · have hNorm := (hCkReg k hk2 hROpen hrbPos (hBallSub p hp) hFCD hFPDE hFy).2 p
      (Metric.mem_ball_self (half_pos hrbPos))
    have hPowEq : r_b ^ (1 - (k : ℤ)) = (8 : ℝ) ^ (k - 1) * L ^ (k - 1) := by
      have h1 : (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_natCast, ← inv_pow, show r_b⁻¹ = 8 * L by dsimp only [r_b]; field_simp [hLPos.ne'], mul_pow]
    rw [hPowEq] at hNorm
    have hCkLe : C_k k ≤ C_max := Finset.le_sup' C_k (Finset.mem_range.mpr (by omega))
    have hPow8 : (8 : ℝ) ^ (k - 1) ≤ (8 : ℝ) ^ (39 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc ‖iteratedFDeriv ℝ k F p‖ ≤ C_k k * ((8 : ℝ) ^ (k - 1) * L ^ (k - 1)) := hNorm
      _ = (C_k k * (8 : ℝ) ^ (k - 1)) * L ^ (k - 1) := by ring
      _ ≤ (C_max * (8 : ℝ) ^ (39 : ℕ)) * L ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCkLe hPow8 (by positivity) hCmaxPos.le) (by positivity)
      _ ≤ M_G * L ^ (k - 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hkEq1 : k = 1 := by omega
    subst hkEq1
    rw [Nat.sub_self, pow_zero, mul_one, ← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
    have hpR : p ∈ R_open := hBallSub p hp (Metric.mem_closedBall_self hrbPos.le)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hvEq : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hvEq]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
    have hFyEq : fderiv ℝ F p (0, 1) = inverseHeightPartialY F p :=
      (inverseHeightPartialY_eq_fderiv ((hFCD.contDiffAt (hROpen.mem_nhds hpR)).differentiableAt (by simp))).symm
    have hFyAbs : |fderiv ℝ F p (0, 1)| ≤ c_hi := by
      rw [hFyEq, ← abs_neg, abs_of_pos (lt_of_lt_of_le hclo (hFy p hpR).1)]; exact (hFy p hpR).2
    have hv1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
    calc |v.1 * fderiv ℝ F p (1, 0) + v.2 * fderiv ℝ F p (0, 1)|
        ≤ |v.1| * |fderiv ℝ F p (1, 0)| + |v.2| * |fderiv ℝ F p (0, 1)| := by
          simpa only [abs_mul] using abs_add_le (v.1 * fderiv ℝ F p (1, 0)) (v.2 * fderiv ℝ F p (0, 1))
      _ ≤ ‖v‖ * M_t + ‖v‖ * c_hi := add_le_add (mul_le_mul hv1 (hFt p hpR) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hv2 hFyAbs (abs_nonneg _) (norm_nonneg _))
      _ = (M_t + c_hi) * ‖v‖ := by ring
      _ ≤ M_G * ‖v‖ := mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) (norm_nonneg _)

/-! ### Part 3: Smooth Wall Cutoff & One-Step PDE Triple `(F, F_up, F_lo)` -/

/-- Smooth `C^∞` wall-transition cutoff on `ℝ`: equals `0` on `[-3/4, 3/4]`, equals `1` on
`|y| ≥ 13/16`, and takes values in `[0, 1]` everywhere. -/
def curvatureWallCutoff (y : ℝ) : ℝ :=
  1 - Real.smoothTransition (16 * (y + 13 / 16)) * Real.smoothTransition (16 * (13 / 16 - y))

lemma curvatureWallCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) curvatureWallCutoff := by
  unfold curvatureWallCutoff
  exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))

lemma curvatureWallCutoff_mem_Icc (y : ℝ) : curvatureWallCutoff y ∈ Icc (0 : ℝ) 1 := by
  unfold curvatureWallCutoff
  have h0 : 0 ≤ Real.smoothTransition (16 * (y + 13 / 16)) * Real.smoothTransition (16 * (13 / 16 - y)) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : Real.smoothTransition (16 * (y + 13 / 16)) * Real.smoothTransition (16 * (13 / 16 - y)) ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  exact ⟨by linarith, by linarith⟩

lemma curvatureWallCutoff_eq_zero {y : ℝ} (hy : y ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) :
    curvatureWallCutoff y = 0 := by
  unfold curvatureWallCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith [hy.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hy.2]), mul_one, sub_self]

lemma curvatureWallCutoff_eq_one {y : ℝ} (hy : 13 / 16 ≤ |y|) :
    curvatureWallCutoff y = 1 := by
  unfold curvatureWallCutoff
  rcases le_or_gt 0 y with hPos | hNeg
  · rw [abs_of_nonneg hPos] at hy
    rw [Real.smoothTransition.zero_of_nonpos (show 16 * (13 / 16 - y) ≤ 0 by linarith), mul_zero, sub_zero]
  · rw [abs_of_neg hNeg] at hy
    rw [Real.smoothTransition.zero_of_nonpos (show 16 * (y + 13 / 16) ≤ 0 by linarith), zero_mul, sub_zero]

private lemma exists_curvatureWallCutoff_deriv_bounds (K : ℕ) :
    ∃ C_w : ℝ, 1 ≤ C_w ∧ ∀ j ≤ K, ∀ y : ℝ, |iteratedDeriv j curvatureWallCutoff y| ≤ C_w := by
  have hOneZero (k : ℕ) (hk : 1 ≤ k) (y : ℝ) : iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) y = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hD1 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
    rw [iteratedDeriv_succ', hD1]
    clear hD1 hk
    induction j generalizing y with
    | zero => simp [iteratedDeriv_zero]
    | succ m ih =>
      rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
  have hBoundJ (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv j curvatureWallCutoff y| ≤ M := by
    have hCont : Continuous (fun y => |iteratedDeriv j curvatureWallCutoff y|) :=
      ((curvatureWallCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedDeriv j le_rfl).abs
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hCont.continuousOn
    refine ⟨max 1 M, by positivity, fun y => ?_⟩
    by_cases hy : |y| ≤ 1
    · have h1 := hM y (abs_le.mp hy)
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_right _ _)
    · push_neg at hy
      have hEv : curvatureWallCutoff =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) := by
        have hOpen : IsOpen {z : ℝ | (13 / 16 : ℝ) < |z|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hOpen.mem_nhds (by linarith : (13 / 16 : ℝ) < |y|)] with z hz
        exact curvatureWallCutoff_eq_one hz.le
      rw [hEv.iteratedDeriv_eq j]
      by_cases hj : j = 0
      · subst hj; simp [iteratedDeriv_zero]
      · rw [hOneZero j (by omega) y, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  choose M_j hM_jNN hM_j using hBoundJ
  let C_w : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ M_j + 1
  refine ⟨C_w, ?_, fun j hj y => ?_⟩
  · have h0 : M_j 0 ≤ (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ M_j :=
      Finset.le_sup' M_j (Finset.mem_range.mpr (Nat.succ_pos K))
    dsimp only [C_w]; linarith [hM_jNN 0, h0]
  · have hLe : M_j j ≤ (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ M_j :=
      Finset.le_sup' M_j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (hM_j j y).trans (by dsimp only [C_w]; linarith)

set_option maxHeartbeats 1000000 in
/-- Helper: affine vertical-and-horizontal rescaling `H(q) = s⁻¹ * F(t₀ + s * q.1, y₀ + s * q.2)`
preserves `SatisfiesInverseHeightEquation` and `inverseHeightPartialY`, and scales second
derivatives by `s` and `k`-th `iteratedFDeriv` by `s^(k - 1)`. -/
private lemma inverseHeight_rescale_derivs {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    {t₀ y₀ s : ℝ} (hs : 0 < s)
    (hMaps : MapsTo (fun q : ℝ × ℝ => (t₀ + s * q.1, y₀ + s * q.2)) V U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (q : ℝ × ℝ) (hq : q ∈ V) :
    let Φ (r : ℝ × ℝ) : ℝ × ℝ := (t₀ + s * r.1, y₀ + s * r.2)
    let H (r : ℝ × ℝ) : ℝ := s⁻¹ * F (Φ r)
    inverseHeightPartialY H q = inverseHeightPartialY F (Φ q) ∧
    inverseHeightSecondT H q = s * inverseHeightSecondT F (Φ q) ∧
    inverseHeightSecondY H q = s * inverseHeightSecondY F (Φ q) ∧
    fderiv ℝ H q (1, 0) = fderiv ℝ F (Φ q) (1, 0) := by
  intro Φ H
  have hΦCD : ContDiff ℝ 2 Φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have hHCD : ContDiffOn ℝ 2 H V := contDiffOn_const.mul (hF.comp hΦCD.contDiffOn hMaps)
  have hHy : inverseHeightPartialY H q = inverseHeightPartialY F (Φ q) := by
    change deriv (fun y => s⁻¹ * F (t₀ + s * q.1, y₀ + s * y)) q.2 = _
    have hD1CD : ContDiffAt ℝ 2 (fun y : ℝ => F (t₀ + s * q.1, y)) (y₀ + s * q.2) :=
      (hF.contDiffAt (hU.mem_nhds (hMaps hq))).comp (y₀ + s * q.2) (contDiffAt_const.prodMk contDiffAt_id)
    have hD1 : HasDerivAt (fun y => F (t₀ + s * q.1, y)) (inverseHeightPartialY F (Φ q)) (y₀ + s * q.2) :=
      (hD1CD.differentiableAt (by norm_num)).hasDerivAt
    have hComp := (hD1.comp q.2 (((hasDerivAt_id' q.2).const_mul s).const_add y₀)).const_mul s⁻¹
    change HasDerivAt (fun y : ℝ => s⁻¹ * F (t₀ + s * q.1, y₀ + s * y)) _ q.2 at hComp
    rw [hComp.deriv]; field_simp [hs.ne']
  have hHyy : inverseHeightSecondY H q = s * inverseHeightSecondY F (Φ q) := by
    change deriv (deriv (fun y => H (q.1, y))) q.2 = _
    have hOpenY : IsOpen {y : ℝ | (q.1, y) ∈ V} := hV.preimage (continuous_const.prodMk continuous_id)
    have hEv : deriv (fun y => H (q.1, y)) =ᶠ[𝓝 q.2] fun y => inverseHeightPartialY F (t₀ + s * q.1, y₀ + s * y) := by
      filter_upwards [hOpenY.mem_nhds hq] with y hy
      have hD1CD : ContDiffAt ℝ 2 (fun z : ℝ => F (t₀ + s * q.1, z)) (y₀ + s * y) :=
        (hF.contDiffAt (hU.mem_nhds (hMaps hy))).comp (y₀ + s * y) (contDiffAt_const.prodMk contDiffAt_id)
      have hD1 : HasDerivAt (fun z => F (t₀ + s * q.1, z)) (inverseHeightPartialY F (t₀ + s * q.1, y₀ + s * y)) (y₀ + s * y) :=
        (hD1CD.differentiableAt (by norm_num)).hasDerivAt
      have hComp := (hD1.comp y (((hasDerivAt_id' y).const_mul s).const_add y₀)).const_mul s⁻¹
      change HasDerivAt (fun z : ℝ => H (q.1, z)) _ y at hComp
      rw [hComp.deriv]; field_simp [hs.ne']
    rw [hEv.deriv_eq]
    have hOpenFY : IsOpen {y : ℝ | (t₀ + s * q.1, y) ∈ U} := hU.preimage (continuous_const.prodMk continuous_id)
    have hFSliceY : ContDiffOn ℝ 2 (fun y => F (t₀ + s * q.1, y)) {y : ℝ | (t₀ + s * q.1, y) ∈ U} :=
      hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => hy
    have hD2 : HasDerivAt (fun y => inverseHeightPartialY F (t₀ + s * q.1, y)) (inverseHeightSecondY F (Φ q)) (y₀ + s * q.2) :=
      (((hFSliceY.deriv_of_isOpen hOpenFY (by norm_num)).contDiffAt (hOpenFY.mem_nhds (hMaps hq))).differentiableAt one_ne_zero).hasDerivAt
    have hComp2 := hD2.comp q.2 (((hasDerivAt_id' q.2).const_mul s).const_add y₀)
    change HasDerivAt (fun y : ℝ => inverseHeightPartialY F (t₀ + s * q.1, y₀ + s * y)) _ q.2 at hComp2
    rw [hComp2.deriv]; ring
  have hHtt : inverseHeightSecondT H q = s * inverseHeightSecondT F (Φ q) := by
    change deriv (deriv (fun t => H (t, q.2))) q.1 = _
    have hOpenT : IsOpen {t : ℝ | (t, q.2) ∈ V} := hV.preimage (continuous_id.prodMk continuous_const)
    have hEv : deriv (fun t => H (t, q.2)) =ᶠ[𝓝 q.1] fun t => deriv (fun r => F (r, y₀ + s * q.2)) (t₀ + s * t) := by
      filter_upwards [hOpenT.mem_nhds hq] with t ht
      have hD1CD : ContDiffAt ℝ 2 (fun r : ℝ => F (r, y₀ + s * q.2)) (t₀ + s * t) :=
        (hF.contDiffAt (hU.mem_nhds (hMaps ht))).comp (t₀ + s * t) (contDiffAt_id.prodMk contDiffAt_const)
      have hD1 : HasDerivAt (fun r => F (r, y₀ + s * q.2))
          (deriv (fun r => F (r, y₀ + s * q.2)) (t₀ + s * t)) (t₀ + s * t) :=
        (hD1CD.differentiableAt (by norm_num)).hasDerivAt
      have hComp := (hD1.comp t (((hasDerivAt_id' t).const_mul s).const_add t₀)).const_mul s⁻¹
      change HasDerivAt (fun r : ℝ => H (r, q.2)) _ t at hComp
      rw [hComp.deriv]; field_simp [hs.ne']
    rw [hEv.deriv_eq]
    have hOpenFT : IsOpen {r : ℝ | (r, y₀ + s * q.2) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
    have hFSliceT : ContDiffOn ℝ 2 (fun r => F (r, y₀ + s * q.2)) {r : ℝ | (r, y₀ + s * q.2) ∈ U} :=
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hr => hr
    have hD2 : HasDerivAt (fun r => deriv (fun u => F (u, y₀ + s * q.2)) r) (inverseHeightSecondT F (Φ q)) (t₀ + s * q.1) :=
      (((hFSliceT.deriv_of_isOpen hOpenFT (by norm_num)).contDiffAt (hOpenFT.mem_nhds (hMaps hq))).differentiableAt one_ne_zero).hasDerivAt
    have hComp2 := hD2.comp q.1 (((hasDerivAt_id' q.1).const_mul s).const_add t₀)
    change HasDerivAt (fun t : ℝ => deriv (fun r => F (r, y₀ + s * q.2)) (t₀ + s * t)) _ q.1 at hComp2
    rw [hComp2.deriv]; ring
  have hHt : fderiv ℝ H q (1, 0) = fderiv ℝ F (Φ q) (1, 0) := by
    have hLineV : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hLineU : HasDerivAt (fun r : ℝ => (r, y₀ + s * q.2)) ((1 : ℝ), (0 : ℝ)) (t₀ + s * q.1) :=
      (hasDerivAt_id' (t₀ + s * q.1)).prodMk (hasDerivAt_const (t₀ + s * q.1) (y₀ + s * q.2))
    have hDH := ((hHCD.contDiffAt (hV.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1 hLineV
    change HasDerivAt (fun t : ℝ => H (t, q.2)) (fderiv ℝ H q (1, 0)) q.1 at hDH
    have hDF := ((hF.contDiffAt (hU.mem_nhds (hMaps hq))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (t₀ + s * q.1) hLineU
    change HasDerivAt (fun r : ℝ => F (r, y₀ + s * q.2)) (fderiv ℝ F (Φ q) (1, 0)) (t₀ + s * q.1) at hDF
    have hArg : HasDerivAt (fun t : ℝ => t₀ + s * t) s q.1 := by
      simpa only [mul_one, add_comm] using ((hasDerivAt_id' q.1).const_mul s).const_add t₀
    have hComp := (hDF.comp q.1 hArg).const_mul s⁻¹
    change HasDerivAt (fun t : ℝ => H (t, q.2)) _ q.1 at hComp
    have hEq := hDH.unique hComp
    rw [hEq]; field_simp [hs.ne']
  exact ⟨hHy, hHtt, hHyy, hHt⟩

set_option maxHeartbeats 2400000 in
/-- **Main PDE Step Export (`exists_curvatureStep_pde_triple`):**
For any uniform bounds `M_t ≥ 1, M_G ≥ 1, B_g ≥ 1, M_yy ≥ 1` (with fixed ellipticity
`[1/4, 4]` for `G`), there exist universal constants `θ₀_step, C_36_step, C_grad_step, C_d2_step,
M_G_univ, c_bar > 0` such that for any `L ≥ 12` and `0 < θ` with `θ * L ^ 20 ≤ θ₀_step`, any
`C⁴⁰` reference solution `G` on `Ω_G ⊇ R_54 := [-1/(2L), 1/(2L)] × [-5/4, 5/4]` with
`-G_y ∈ [1/4, 4]`, `|G_t| ≤ M_t`, `|G_yy| ≤ M_yy`, `‖D^k G‖ ≤ M_G * L^{k-1}`, and any `C⁴⁰`
vertical profiles `g_L, g_R` on `U_y ⊇ [-5/4, 5/4]` within `θ` of `G(±w_t, ·)` with
`|g_{L/R}^{(k)}| ≤ B_g * L^{k-1}`, there exist three classical solutions `F, F_up, F_lo` on `R_54`
satisfying:
1. `F` matches `g_L, g_R` on `[-1, 1]`, `|F - G| ≤ θ`, `-F_y ∈ [1/8, 8]`, `|F_t| ≤ M_t + 4`,
   interior `C¹`/`C²` stability on `[-1/(4L), 1/(4L)] × [-3/8, 3/8]`, second-derivative stability
   on `[-1/(3L), 1/(3L)] × {0}`, and uniform interior `C⁴⁰` bound `‖D^k F‖ ≤ M_G_univ * L^{k-1}`
   on `(-1/(4L), 1/(4L)) × (-3/8, 3/8)`.
2. `F_up` and `F_lo` are `ContDiffOn ℝ 36` on `S_1516 := [-w_t, w_t] × [-15/16, 15/16]` with
   `-∂_y ∈ [1/8, 8]` and `‖iteratedFDerivWithin ℝ k‖ ≤ C_36_step * L^{k-1}` (`1 ≤ k ≤ 36`),
   satisfy `F_lo(±w_t, y) ≤ g_{L/R}(y) ≤ F_up(±w_t, y)` on `[-7/8, 7/8]`, satisfy the wall bounds
   `G(t, ±7/8) + 12 θ - c_bar⁻¹ * exp(-c_bar * L^{1/8}) ≤ F_up(t, ±7/8)` and
   `F_lo(t, ±7/8) ≤ G(t, ±7/8) - 12 θ + c_bar⁻¹ * exp(-c_bar * L^{1/8})`, and agree with `F` to
   within `c_bar⁻¹ * exp(-c_bar * L^{1/8})` everywhere on `[-w_t, w_t] × [-1/2, 1/2]`. -/
theorem exists_curvatureStep_pde_triple
    {M_t M_G B_g M_yy : ℝ} (hMt : 1 ≤ M_t) (hMG : 1 ≤ M_G) (hBg : 1 ≤ B_g) (hMyy : 1 ≤ M_yy) :
    ∃ (θ₀_step C_36_step C_grad_step C_d2_step M_G_univ c_bar : ℝ),
      0 < θ₀_step ∧ θ₀_step ≤ 1 ∧ 0 < C_36_step ∧ 0 < C_grad_step ∧ 0 < C_d2_step ∧
      1 ≤ M_G_univ ∧ 0 < c_bar ∧
      ∀ {L θ : ℝ}, 12 ≤ L → 0 < θ → θ * L ^ (8 : ℕ) ≤ θ₀_step →
        let w_t : ℝ := 1 / (2 * L)
        let R_54 : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4)
        let R_54_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4)
        let S_1516 : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)
        let Ω_int : Set (ℝ × ℝ) := Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)
        ∀ {Ω_G : Set (ℝ × ℝ)} {U_y : Set ℝ} {G : ℝ × ℝ → ℝ} {g_L g_R : ℝ → ℝ},
          IsOpen Ω_G → R_54 ⊆ Ω_G → IsOpen U_y → Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ U_y →
          ContDiffOn ℝ 40 G Ω_G →
          (∀ p ∈ Ω_G, SatisfiesInverseHeightEquation G p) →
          (∀ p ∈ Ω_G, (1 / 4 : ℝ) ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ 4) →
          (∀ p ∈ R_54, |fderiv ℝ G p (1, 0)| ≤ M_t) →
          (∀ p ∈ R_54, |inverseHeightSecondY G p| ≤ M_yy) →
          (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ R_54, ‖iteratedFDeriv ℝ k G p‖ ≤ M_G * L ^ (k - 1)) →
          ContDiffOn ℝ 40 g_L U_y → ContDiffOn ℝ 40 g_R U_y →
          (∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), |g_L y - G (-w_t, y)| ≤ θ ∧ |g_R y - G (w_t, y)| ≤ θ) →
          (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
            |iteratedDeriv k g_L y| ≤ B_g * L ^ (k - 1) ∧ |iteratedDeriv k g_R y| ≤ B_g * L ^ (k - 1)) →
          ∃ (F F_up F_lo : ℝ × ℝ → ℝ),
            -- Center solution `F`:
            ContinuousOn F R_54 ∧
            ContDiffOn ℝ 2 F R_54_open ∧
            (∀ p ∈ R_54_open, SatisfiesInverseHeightEquation F p) ∧
            (∀ p ∈ R_54, |F p - G p| ≤ θ) ∧
            (∀ p ∈ R_54_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ 8 ∧
              |fderiv ℝ F p (1, 0)| ≤ M_t + 4) ∧
            ContDiffOn ℝ 40 F Ω_int ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ Ω_int, ‖iteratedFDeriv ℝ k F p‖ ≤ M_G_univ * L ^ (k - 1)) ∧
            (∀ p ∈ Icc (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Icc (-(3 / 8 : ℝ)) (3 / 8),
              |fderiv ℝ F p (1, 0) - fderiv ℝ G p (1, 0)| ≤ C_grad_step * L * θ ∧
              |inverseHeightPartialY F p - inverseHeightPartialY G p| ≤ C_grad_step * L * θ ∧
              |inverseHeightSecondT F p - inverseHeightSecondT G p| ≤ C_d2_step * L ^ 2 * θ ∧
              |inverseHeightSecondY F p - inverseHeightSecondY G p| ≤ C_d2_step * L ^ 2 * θ) ∧
            (∀ t ∈ Icc (-(1 / (3 * L))) (1 / (3 * L)),
              |inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0)| ≤ C_d2_step * L ^ 2 * θ) ∧
            -- Upper barrier `F_up`:
            ContinuousOn F_up S_1516 ∧
            ContDiffOn ℝ 36 F_up S_1516 ∧
            (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation F_up p) ∧
            (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
              (1 / 8 : ℝ) ≤ -inverseHeightPartialY F_up p ∧ -inverseHeightPartialY F_up p ≤ 8) ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k F_up S_1516 p‖ ≤ C_36_step * L ^ (k - 1)) ∧
            (∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), g_L y ≤ F_up (-w_t, y) ∧ g_R y ≤ F_up (w_t, y)) ∧
            (∀ t ∈ Icc (-w_t) w_t,
              G (t, -(7 / 8 : ℝ)) + 12 * θ - c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ≤ F_up (t, -(7 / 8 : ℝ)) ∧
              G (t, 7 / 8) + 12 * θ - c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ≤ F_up (t, 7 / 8)) ∧
            (∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
              |F_up p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) ∧
            -- Lower barrier `F_lo`:
            ContinuousOn F_lo S_1516 ∧
            ContDiffOn ℝ 36 F_lo S_1516 ∧
            (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation F_lo p) ∧
            (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
              (1 / 8 : ℝ) ≤ -inverseHeightPartialY F_lo p ∧ -inverseHeightPartialY F_lo p ≤ 8) ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k F_lo S_1516 p‖ ≤ C_36_step * L ^ (k - 1)) ∧
            (∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), F_lo (-w_t, y) ≤ g_L y ∧ F_lo (w_t, y) ≤ g_R y) ∧
            (∀ t ∈ Icc (-w_t) w_t,
              F_lo (t, -(7 / 8 : ℝ)) ≤ G (t, -(7 / 8 : ℝ)) - 12 * θ + c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ∧
              F_lo (t, 7 / 8) ≤ G (t, 7 / 8) - 12 * θ + c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) ∧
            (∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
              |F_lo p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) := by
  -- Universal constants from Pillar 1 & `CurvatureBoundaryPerturbation`:
  obtain ⟨C_w, hCw1, hCwBd⟩ := exists_curvatureWallCutoff_deriv_bounds 40
  let B_g_bar : ℝ := B_g + (2 : ℝ) ^ (40 : ℕ) * C_w * (B_g + M_G + 1)
  have hBgBar1 : 1 ≤ B_g_bar := by dsimp only [B_g_bar]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * C_w * (B_g + M_G + 1) by positivity]
  -- Rescaling by `4/5` scales `k`-th derivatives by `(5/4)^(k-1)`, which cancels `(L_big = (5/4) * L)^(k-1)` identically!
  obtain ⟨θ₀_p, C_36_p, C_diff_p, hθ₀p, hθ₀p1, hC36p, hCdiffp, hPert⟩ :=
    exists_inverseHeight_perturbed_strip (c_lo := 1 / 4) (c_hi := 4) (M_t := M_t) (M_G := M_G) (B_g := B_g_bar)
      (by norm_num) (by norm_num) hMt hMG hBgBar1
  obtain ⟨C_grad, C_d2_int, hCgrad, hCd2int, hIntDiff⟩ :=
    inverseHeight_interior_C1_C2_diff_bound (c_lo := 1 / 8) (c_hi := 8) (by norm_num) (by norm_num)
  obtain ⟨M_G_univ, hMGuniv1, hIntC40⟩ :=
    inverseHeight_interior_C40_uniform (c_lo := 1 / 8) (c_hi := 8) (M_t := M_t + 4)
      (by norm_num) (by norm_num) (by linarith)
  let C_36_step : ℝ := C_36_p * (5 / 4 : ℝ) ^ (35 : ℕ)
  -- Uniform `O(1)` bound on `|F_yy|` on `[-w_t, w_t] × [-3/4, 3/4]` via 2-step vertical Landau–Kolmogorov:
  let M_d_strip : ℝ := C_36_step + M_G + 1
  let K_s1 : ℝ := 4 + 3 * Real.sqrt M_d_strip
  let K_s2 : ℝ := 4 * K_s1 + 3 * Real.sqrt (K_s1 * M_d_strip + M_d_strip)
  let B_forg : ℝ := max (M_t + 60) (M_yy + K_s2 + 1)
  have hBforgPos : 0 < B_forg := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  -- Exponential forgetting constant at `ε = 1 / 16 < 1 / 8` and `B = B_forg`:
  obtain ⟨c_f0, hcf0Pos, hForg⟩ := inverseHeight_middleStrip_exp_forgetting (ε := 1 / 16) (B := B_forg)
    (by norm_num) hBforgPos
  -- Also forgetting constant on the `1/12`-scaled wall strip (height `1/8`, `L_wall = L / 12`, `|F'| ≤ 12 * B_forg`, `|G_yy'| ≤ (1/12) * M_yy ≤ B_forg`):
  obtain ⟨c_fw, hcfwPos, hForgW⟩ := inverseHeight_middleStrip_exp_forgetting (ε := 1 / 16) (B := 12 * B_forg)
    (by norm_num) (by positivity)
  let c_bar : ℝ := min (min c_f0 c_fw * ((1 / 16 : ℝ) ^ ((1 : ℝ) / 8))) (1 / 2)
  have hcbarPos : 0 < c_bar := lt_min (mul_pos (lt_min hcf0Pos hcfwPos) (by positivity)) (by norm_num)
  let θ₀_step : ℝ := min 1 (θ₀_p / (13 * (5 / 4 : ℝ) ^ (8 : ℕ)))
  have hθ₀StepPos : 0 < θ₀_step := lt_min one_pos (by positivity)
  have hθ₀Step1 : θ₀_step ≤ 1 := min_le_left _ _
  let C_d2_step : ℝ := max C_d2_int (2 * C_diff_p)
  refine ⟨θ₀_step, C_36_step, C_grad, C_d2_step, M_G_univ, c_bar,
    hθ₀StepPos, hθ₀Step1, by positivity, hCgrad, by positivity, hMGuniv1, hcbarPos, ?_⟩
  intro L θ hL12 hθPos hθSmall w_t R_54 R_54_open S_1516 Ω_int Ω_G U_y G g_L g_R
    hΩG hR54Sub hUy hIccUy hGCD hGPDE hGSlope hGMt hGyy hGDeriv hgLCD hgRCD hgClose hgDeriv
  have hLPos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hwtPos : 0 < w_t := by dsimp only [w_t]; positivity
  have hθLe1 : θ ≤ 1 := by
    have hL8 : 1 ≤ L ^ (8 : ℕ) := one_le_pow₀ hL1
    exact (le_mul_of_one_le_right hθPos.le hL8).trans (hθSmall.trans hθ₀Step1)
  have h13θLe1 : 13 * θ ≤ 1 := by
    have h1 : 13 * θ * (5 / 4 : ℝ) ^ (8 : ℕ) * L ^ (8 : ℕ) ≤ θ₀_p := by
      have hSub := hθSmall.trans (min_le_right _ _)
      have hMul := mul_le_mul_of_nonneg_left hSub (by positivity : (0 : ℝ) ≤ 13 * (5 / 4 : ℝ) ^ (8 : ℕ))
      rw [mul_div_cancel₀ _ (by positivity : (13 : ℝ) * (5 / 4 : ℝ) ^ (8 : ℕ) ≠ 0)] at hMul
      linarith
    have hGe1 : 1 ≤ (5 / 4 : ℝ) ^ (8 : ℕ) * L ^ (8 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hL1)
    have h2 : 13 * θ ≤ 13 * θ * ((5 / 4 : ℝ) ^ (8 : ℕ) * L ^ (8 : ℕ)) :=
      le_mul_of_one_le_right (by positivity) hGe1
    linarith [h1, h2, hθ₀p1]
  -- Helper: solve a rescaled perturbed problem on `R_54` for ANY reference `G_ref = G + c_shift` and
  -- vertical boundary `(b_L, b_R)` within `θ_loc ≤ 13 * θ` of `G_ref(±w_t, ·)`!
  let L_big : ℝ := (5 / 4 : ℝ) * L
  have hLbig1 : 1 ≤ L_big := by dsimp only [L_big]; linarith
  have hLbigPos : 0 < L_big := by linarith
  let Φ_54 (q : ℝ × ℝ) : ℝ × ℝ := ((5 / 4 : ℝ) * q.1, (5 / 4 : ℝ) * q.2)
  let Φ_54_inv (p : ℝ × ℝ) : ℝ × ℝ := ((4 / 5 : ℝ) * p.1, (4 / 5 : ℝ) * p.2)
  have hΦ54Inv (p : ℝ × ℝ) : Φ_54 (Φ_54_inv p) = p := by dsimp only [Φ_54, Φ_54_inv]; ext <;> ring
  have hΦ54Inv' (q : ℝ × ℝ) : Φ_54_inv (Φ_54 q) = q := by dsimp only [Φ_54, Φ_54_inv]; ext <;> ring
  have hWtBig : (5 / 4 : ℝ) * (1 / (2 * L_big)) = w_t := by
    dsimp only [L_big, w_t]; field_simp [hLPos.ne']
  have hSolve54 (c_shift θ_loc : ℝ) (hθLocPos : 0 < θ_loc) (hθLocLe : θ_loc ≤ 13 * θ)
      (U_b : Set ℝ) (hUbOpen : IsOpen U_b) (hUbSub : Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ U_b)
      (b_L b_R : ℝ → ℝ) (hbLCD : ContDiffOn ℝ 40 b_L U_b) (hbRCD : ContDiffOn ℝ 40 b_R U_b)
      (hbClose : ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
        |b_L y - (G (-w_t, y) + c_shift)| ≤ θ_loc ∧ |b_R y - (G (w_t, y) + c_shift)| ≤ θ_loc)
      (hbDeriv : ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
        |iteratedDeriv k b_L y| ≤ B_g_bar * L ^ (k - 1) ∧ |iteratedDeriv k b_R y| ≤ B_g_bar * L ^ (k - 1)) :
      ∃ H : ℝ × ℝ → ℝ,
        ContinuousOn H R_54 ∧
        ContDiffOn ℝ 2 H R_54_open ∧
        (∀ p ∈ R_54_open, SatisfiesInverseHeightEquation H p) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, H (-w_t, y) = b_L y ∧ H (w_t, y) = b_R y) ∧
        (∀ t ∈ Icc (-w_t) w_t, H (t, -(5 / 4 : ℝ)) = G (t, -(5 / 4 : ℝ)) + c_shift ∧
          H (t, 5 / 4) = G (t, 5 / 4) + c_shift) ∧
        (∀ p ∈ R_54, |H p - (G p + c_shift)| ≤ θ_loc) ∧
        (∀ p ∈ R_54_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY H p ∧ -inverseHeightPartialY H p ≤ 8 ∧
          |fderiv ℝ H p (1, 0)| ≤ M_t + 4) ∧
        ContDiffOn ℝ 36 H S_1516 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k H S_1516 p‖ ≤ C_36_step * L ^ (k - 1)) ∧
        (∀ t ∈ Icc (-(1 / (3 * L))) (1 / (3 * L)),
          |inverseHeightSecondT H (t, 0) - inverseHeightSecondT G (t, 0)| ≤ (2 * C_diff_p) * L ^ 2 * θ_loc) := by
    let G_sh (p : ℝ × ℝ) : ℝ := G p + c_shift
    let G_1 (q : ℝ × ℝ) : ℝ := (4 / 5 : ℝ) * G_sh (Φ_54 q)
    let bL_1 (y : ℝ) : ℝ := (4 / 5 : ℝ) * b_L ((5 / 4 : ℝ) * y)
    let bR_1 (y : ℝ) : ℝ := (4 / 5 : ℝ) * b_R ((5 / 4 : ℝ) * y)
    let Ω_G1 : Set (ℝ × ℝ) := Φ_54 ⁻¹' Ω_G
    let U_y1 : Set ℝ := (fun y : ℝ => (5 / 4 : ℝ) * y) ⁻¹' U_b
    have hΦ54Cont : Continuous Φ_54 := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
    have hΩG1Open : IsOpen Ω_G1 := hΩG.preimage hΦ54Cont
    have hUy1Open : IsOpen U_y1 := hUbOpen.preimage (continuous_const.mul continuous_id)
    have hΦMapsR : MapsTo Φ_54 (Icc (-(1 / (2 * L_big))) (1 / (2 * L_big)) ×ˢ Icc (-1 : ℝ) 1) R_54 := fun q hq => by
      dsimp only [Φ_54, R_54]
      exact ⟨⟨by nlinarith [hq.1.1, hWtBig], by nlinarith [hq.1.2, hWtBig]⟩,
             ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
    have hθBigSmall : ((4 / 5 : ℝ) * θ_loc) * L_big ^ (8 : ℕ) ≤ θ₀_p := by
      have h1 : θ_loc * L ^ (8 : ℕ) ≤ 13 * θ * L ^ (8 : ℕ) :=
        mul_le_mul_of_nonneg_right hθLocLe (by positivity)
      have h2 : 13 * θ * L ^ (8 : ℕ) ≤ θ₀_p / (5 / 4 : ℝ) ^ (8 : ℕ) := by
        have hSub := hθSmall.trans (min_le_right _ _)
        have hMul := mul_le_mul_of_nonneg_left hSub (by norm_num : (0 : ℝ) ≤ 13)
        calc 13 * θ * L ^ (8 : ℕ) = 13 * (θ * L ^ (8 : ℕ)) := by ring
          _ ≤ 13 * (θ₀_p / (13 * (5 / 4 : ℝ) ^ (8 : ℕ))) := hMul
          _ = θ₀_p / (5 / 4 : ℝ) ^ (8 : ℕ) := by field_simp
      calc ((4 / 5 : ℝ) * θ_loc) * L_big ^ (8 : ℕ)
          = (4 / 5 : ℝ) * ((θ_loc * L ^ (8 : ℕ)) * (5 / 4 : ℝ) ^ (8 : ℕ)) := by dsimp only [L_big]; rw [mul_pow]; ring
        _ ≤ 1 * ((θ₀_p / (5 / 4 : ℝ) ^ (8 : ℕ)) * (5 / 4 : ℝ) ^ (8 : ℕ)) :=
            mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)) (by positivity) zero_le_one
        _ = θ₀_p := by field_simp
    have hGshCD : ContDiffOn ℝ 40 G_sh Ω_G := hGCD.add contDiffOn_const
    have hG1CD : ContDiffOn ℝ 40 G_1 Ω_G1 :=
      contDiffOn_const.mul (hGshCD.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn fun _ h => h)
    have hGshDerivs (p : ℝ × ℝ) :
        inverseHeightPartialY G_sh p = inverseHeightPartialY G p ∧
        inverseHeightSecondT G_sh p = inverseHeightSecondT G p ∧
        inverseHeightSecondY G_sh p = inverseHeightSecondY G p := by
      refine ⟨deriv_add_const _, ?_, ?_⟩
      · unfold inverseHeightSecondT G_sh
        have h1 : deriv (fun t => G (t, p.2) + c_shift) = deriv (fun t => G (t, p.2)) := by ext t; exact deriv_add_const _
        rw [h1]
      · unfold inverseHeightSecondY G_sh
        have h1 : deriv (fun y => G (p.1, y) + c_shift) = deriv (fun y => G (p.1, y)) := by ext y; exact deriv_add_const _
        rw [h1]
    have hG1Der (q : ℝ × ℝ) (hq : q ∈ Ω_G1) :=
      inverseHeight_rescale_derivs hΩG hΩG1Open (t₀ := 0) (y₀ := 0) (s := 5 / 4) (by norm_num)
        (fun r hr => by simpa only [zero_add, Ω_G1, Set.mem_preimage, Φ_54] using hr) (hGshCD.of_le (by norm_num)) q hq
    have hG1Eq (r : ℝ × ℝ) : (5 / 4 : ℝ)⁻¹ * G_sh (0 + (5 / 4 : ℝ) * r.1, 0 + (5 / 4 : ℝ) * r.2) = G_1 r := by
      dsimp only [G_1, Φ_54]; norm_num
    have hG1Norm (k : ℕ) (hk1 : 1 ≤ k) (hk40 : k ≤ 40) (q : ℝ × ℝ)
        (hq : q ∈ Icc (-(1 / (2 * L_big))) (1 / (2 * L_big)) ×ˢ Icc (-1 : ℝ) 1) :
        ‖iteratedFDeriv ℝ k G_1 q‖ ≤ M_G * L_big ^ (k - 1) := by
      let S_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (5 / 4 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
      have hSlinEq : Φ_54 = fun r => S_lin r := by funext r; ext <;> simp [Φ_54, S_lin]
      have hPreOpen : IsOpen (S_lin ⁻¹' Ω_G) := hΩG.preimage S_lin.continuous
      have hSlinPt : S_lin q = Φ_54 q := (congrFun hSlinEq q).symm
      have hInS : S_lin q ∈ Ω_G := hSlinPt.symm ▸ hR54Sub (hΦMapsR hq)
      have hAt : ContDiffAt ℝ k G_sh (S_lin q) :=
        (hGshCD.of_le (by exact_mod_cast hk40)).contDiffAt (hΩG.mem_nhds hInS)
      have hComp : iteratedFDeriv ℝ k G_1 q = (4 / 5 : ℝ) • (iteratedFDeriv ℝ k G_sh (Φ_54 q)).compContinuousLinearMap (fun _ => S_lin) := by
        have hEq1 : G_1 = (4 / 5 : ℝ) • (G_sh ∘ S_lin) := by funext r; simp [G_1, hSlinEq]
        have hCompW := S_lin.iteratedFDerivWithin_comp_right (hGshCD.of_le (by exact_mod_cast hk40))
          hΩG.uniqueDiffOn hPreOpen.uniqueDiffOn hInS le_rfl
        rw [iteratedFDerivWithin_of_isOpen k hPreOpen hInS,
            iteratedFDerivWithin_of_isOpen k hΩG hInS] at hCompW
        rw [hEq1, iteratedFDeriv_const_smul_apply (hAt.comp q S_lin.contDiff.contDiffAt), hCompW, hSlinPt]
      have hGshIter : iteratedFDeriv ℝ k G_sh (Φ_54 q) = iteratedFDeriv ℝ k G (Φ_54 q) := by
        have hAtG : ContDiffAt ℝ k G (Φ_54 q) := (hGCD.of_le (by exact_mod_cast hk40)).contDiffAt (hΩG.mem_nhds (hR54Sub (hΦMapsR hq)))
        rw [show G_sh = G + fun _ => c_shift from rfl, iteratedFDeriv_add_apply hAtG contDiffAt_const,
          iteratedFDeriv_const_of_ne (by omega) _]
        simp only [Pi.zero_apply, add_zero]
      rw [hComp, hGshIter, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      have hOp : ‖(iteratedFDeriv ℝ k G (Φ_54 q)).compContinuousLinearMap (fun _ => S_lin)‖ ≤
          (5 / 4 : ℝ) ^ k * ‖iteratedFDeriv ℝ k G (Φ_54 q)‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
        rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        have hN (j : Fin k) : ‖S_lin (v j)‖ = (5 / 4 : ℝ) * ‖v j‖ := by
          simp [S_lin, norm_smul]
        simp_rw [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        linarith
      calc (4 / 5 : ℝ) * ‖(iteratedFDeriv ℝ k G (Φ_54 q)).compContinuousLinearMap (fun _ => S_lin)‖
          ≤ (4 / 5 : ℝ) * ((5 / 4 : ℝ) ^ k * (M_G * L ^ (k - 1))) :=
            mul_le_mul_of_nonneg_left (hOp.trans (mul_le_mul_of_nonneg_left (hGDeriv k hk1 hk40 (Φ_54 q) (hΦMapsR hq)) (by positivity))) (by norm_num)
        _ = M_G * L_big ^ (k - 1) := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            dsimp only [L_big]; rw [Nat.succ_sub_one, pow_succ', mul_pow]; ring
    have hb1Deriv (b : ℝ → ℝ) (hbCD : ContDiffOn ℝ 40 b U_b)
        (hbD : ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), |iteratedDeriv k b y| ≤ B_g_bar * L ^ (k - 1))
        (k : ℕ) (hk1 : 1 ≤ k) (hk40 : k ≤ 40) (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
        |iteratedDeriv k (fun z : ℝ => (4 / 5 : ℝ) * b ((5 / 4 : ℝ) * z)) y| ≤ B_g_bar * L_big ^ (k - 1) := by
      have hy54 : (5 / 4 : ℝ) * y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      let S1 : ℝ →L[ℝ] ℝ := (5 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      have hPre1 : IsOpen (S1 ⁻¹' U_b) := hUbOpen.preimage S1.continuous
      have hIn1 : S1 y ∈ U_b := by simpa [S1] using hUbSub hy54
      have hAtB : ContDiffAt ℝ k b (S1 y) := (hbCD.of_le (by exact_mod_cast hk40)).contDiffAt (hUbOpen.mem_nhds hIn1)
      have hEqB : (fun z : ℝ => (4 / 5 : ℝ) * b ((5 / 4 : ℝ) * z)) = (4 / 5 : ℝ) • (b ∘ S1) := by
        funext z; simp [S1]
      have hCompW := S1.iteratedFDerivWithin_comp_right (hbCD.of_le (by exact_mod_cast hk40))
        hUbOpen.uniqueDiffOn hPre1.uniqueDiffOn hIn1 le_rfl
      rw [iteratedFDerivWithin_of_isOpen k hPre1 hIn1,
          iteratedFDerivWithin_of_isOpen k hUbOpen hIn1] at hCompW
      rw [hEqB, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ),
        iteratedFDeriv_const_smul_apply (hAtB.comp y S1.contDiff.contDiffAt), hCompW,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      have hOp : ‖(iteratedFDeriv ℝ k b (S1 y)).compContinuousLinearMap (fun _ => S1)‖ ≤
          (5 / 4 : ℝ) ^ k * ‖iteratedFDeriv ℝ k b (S1 y)‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
        rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        have hN (j : Fin k) : ‖S1 (v j)‖ = (5 / 4 : ℝ) * ‖v j‖ := by
          simp [S1, Real.norm_eq_abs]
        simp_rw [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        linarith
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hOp
      have hS1y : S1 y = (5 / 4 : ℝ) * y := by simp [S1]
      rw [hS1y] at hOp
      calc (4 / 5 : ℝ) * ‖(iteratedFDeriv ℝ k b (S1 y)).compContinuousLinearMap (fun _ => S1)‖
          ≤ (4 / 5 : ℝ) * ((5 / 4 : ℝ) ^ k * (B_g_bar * L ^ (k - 1))) :=
            mul_le_mul_of_nonneg_left (hOp.trans (mul_le_mul_of_nonneg_left (hbD k hk1 hk40 _ hy54) (by positivity))) (by norm_num)
        _ = B_g_bar * L_big ^ (k - 1) := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            dsimp only [L_big]; rw [Nat.succ_sub_one, pow_succ', mul_pow]; ring
    -- Invoke `exists_inverseHeight_perturbed_strip` at `(L_big, (4/5) * θ_loc)`!
    obtain ⟨H₁, hH1Cont, hH1CD2, hH1PDE, hH1Side, hH1TB, hH1Close, hH1Grad, hH1CD36, hH1Norm36, hH1D2⟩ :=
      hPert hLbig1 (by positivity) hθBigSmall hΩG1Open (fun q hq => hR54Sub (hΦMapsR hq)) hUy1Open
        (fun y hy => hUbSub ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        hG1CD
        (fun q hq => by
          have ⟨h1, h2, h3, _⟩ := hG1Der q hq
          have hEq : (fun r => (5 / 4 : ℝ)⁻¹ * G_sh (0 + (5 / 4 : ℝ) * r.1, 0 + (5 / 4 : ℝ) * r.2)) = G_1 := funext hG1Eq
          rw [hEq] at h1 h2 h3
          dsimp only [SatisfiesInverseHeightEquation] at *
          rw [h1, h2, h3, (hGshDerivs _).1, (hGshDerivs _).2.1, (hGshDerivs _).2.2]
          linear_combination (5 / 4 : ℝ) * hGPDE (0 + (5 / 4 : ℝ) * q.1, 0 + (5 / 4 : ℝ) * q.2) (by simpa only [zero_add, Ω_G1, Set.mem_preimage, Φ_54] using hq))
        (fun q hq => by
          have h1 := (hG1Der q hq).1
          have hEq : (fun r => (5 / 4 : ℝ)⁻¹ * G_sh (0 + (5 / 4 : ℝ) * r.1, 0 + (5 / 4 : ℝ) * r.2)) = G_1 := funext hG1Eq
          rw [hEq] at h1; rw [h1, (hGshDerivs _).1]
          exact hGSlope _ (by simpa only [zero_add, Ω_G1, Set.mem_preimage, Φ_54] using hq))
        (fun q hq => by
          have h4 := (hG1Der q (hR54Sub (hΦMapsR hq))).2.2.2
          have hEq : (fun r => (5 / 4 : ℝ)⁻¹ * G_sh (0 + (5 / 4 : ℝ) * r.1, 0 + (5 / 4 : ℝ) * r.2)) = G_1 := funext hG1Eq
          dsimp only at h4
          rw [hEq, show (0 + (5 / 4 : ℝ) * q.1, 0 + (5 / 4 : ℝ) * q.2) = Φ_54 q by ext <;> simp [Φ_54]] at h4
          rw [h4]
          have hFD : fderiv ℝ G_sh (Φ_54 q) = fderiv ℝ G (Φ_54 q) := fderiv_add_const c_shift
          rw [hFD]
          exact hGMt (Φ_54 q) (hΦMapsR hq))
        hG1Norm
        (contDiffOn_const.mul (hbLCD.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ h => h))
        (contDiffOn_const.mul (hbRCD.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ h => h))
        (fun y hy => by
          have hy54 : (5 / 4 : ℝ) * y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have ⟨hL', hR'⟩ := hbClose _ hy54
          dsimp only [bL_1, bR_1, G_1, G_sh, Φ_54]
          rw [show (5 / 4 : ℝ) * -(1 / (2 * L_big)) = -w_t by linarith [hWtBig], hWtBig,
            ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
          exact ⟨mul_le_mul_of_nonneg_left hL' (by norm_num), mul_le_mul_of_nonneg_left hR' (by norm_num)⟩)
        (fun k hk1 hk40 y hy => ⟨hb1Deriv b_L hbLCD (fun j hj1 hj40 z hz => (hbDeriv j hj1 hj40 z hz).1) k hk1 hk40 y hy,
          hb1Deriv b_R hbRCD (fun j hj1 hj40 z hz => (hbDeriv j hj1 hj40 z hz).2) k hk1 hk40 y hy⟩)
    -- Rescale `H₁` back to `R_54`: `H(p) := (5 / 4) * H₁(Φ_54_inv p)`!
    let H (p : ℝ × ℝ) : ℝ := (5 / 4 : ℝ) * H₁ (Φ_54_inv p)
    have hΦInvCont : Continuous Φ_54_inv := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
    have hΦInvCD : ContDiff ℝ 36 Φ_54_inv :=
      (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    have hInvMapsR : MapsTo Φ_54_inv R_54 (Icc (-(1 / (2 * L_big))) (1 / (2 * L_big)) ×ˢ Icc (-1 : ℝ) 1) := fun p hp => by
      dsimp only [Φ_54_inv]
      have h1 : (4 / 5 : ℝ) * w_t = 1 / (2 * L_big) := by dsimp only [w_t, L_big]; field_simp [hLPos.ne']
      exact ⟨⟨by nlinarith [hp.1.1, h1], by nlinarith [hp.1.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hInvMapsOp : MapsTo Φ_54_inv R_54_open (Ioo (-(1 / (2 * L_big))) (1 / (2 * L_big)) ×ˢ Ioo (-1 : ℝ) 1) := fun p hp => by
      dsimp only [Φ_54_inv]
      have h1 : (4 / 5 : ℝ) * w_t = 1 / (2 * L_big) := by dsimp only [w_t, L_big]; field_simp [hLPos.ne']
      exact ⟨⟨by nlinarith [hp.1.1, h1], by nlinarith [hp.1.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hInvMapsS : MapsTo Φ_54_inv S_1516 (Icc (-(1 / (2 * L_big))) (1 / (2 * L_big)) ×ˢ Icc (-(3 / 4 : ℝ)) (3 / 4)) := fun p hp => by
      dsimp only [Φ_54_inv]
      have h1 : (4 / 5 : ℝ) * w_t = 1 / (2 * L_big) := by dsimp only [w_t, L_big]; field_simp [hLPos.ne']
      exact ⟨⟨by nlinarith [hp.1.1, h1], by nlinarith [hp.1.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hHDer (p : ℝ × ℝ) (hp : p ∈ R_54_open) :=
      inverseHeight_rescale_derivs (isOpen_Ioo.prod isOpen_Ioo) (isOpen_Ioo.prod isOpen_Ioo)
        (t₀ := 0) (y₀ := 0) (s := 4 / 5) (by norm_num)
        (fun r hr => by simpa only [zero_add] using hInvMapsOp hr) hH1CD2 p hp
    have hHEq (r : ℝ × ℝ) : (4 / 5 : ℝ)⁻¹ * H₁ (0 + (4 / 5 : ℝ) * r.1, 0 + (4 / 5 : ℝ) * r.2) = H r := by
      dsimp only [H, Φ_54_inv]; norm_num
    refine ⟨H, continuousOn_const.mul (hH1Cont.comp hΦInvCont.continuousOn hInvMapsR),
      contDiffOn_const.mul (hH1CD2.comp (hΦInvCD.of_le (by norm_num)).contDiffOn hInvMapsOp),
      fun p hp => ?_, fun y hy => ?_, fun t ht => ?_, fun p hp => ?_, fun p hp => ?_,
      contDiffOn_const.mul (hH1CD36.comp hΦInvCD.contDiffOn hInvMapsS),
      fun k hk1 hk36 p hp => ?_, fun t ht => ?_⟩
    · have ⟨h1, h2, h3, _⟩ := hHDer p hp
      have hE : (fun r => (4 / 5 : ℝ)⁻¹ * H₁ (0 + (4 / 5 : ℝ) * r.1, 0 + (4 / 5 : ℝ) * r.2)) = H := funext hHEq
      have hPt0 : (0 + (4 / 5 : ℝ) * p.1, 0 + (4 / 5 : ℝ) * p.2) = Φ_54_inv p := by ext <;> simp [Φ_54_inv]
      dsimp only at h1 h2 h3
      rw [hE, hPt0] at h1 h2 h3; dsimp only [SatisfiesInverseHeightEquation] at *
      rw [h1, h2, h3]
      linear_combination (4 / 5 : ℝ) * hH1PDE (Φ_54_inv p) (hInvMapsOp hp)
    · have hy13 : (4 / 5 : ℝ) * y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have ⟨hL', hR'⟩ := hH1Side _ hy13
      have h1 : (4 / 5 : ℝ) * w_t = 1 / (2 * L_big) := by dsimp only [w_t, L_big]; field_simp [hLPos.ne']
      dsimp only [H, Φ_54_inv]
      rw [show (4 / 5 : ℝ) * (-w_t) = -(1 / (2 * L_big)) by linarith [h1], h1, hL', hR']
      dsimp only [Function.comp_apply, id_eq]
      exact ⟨by rw [show (5 / 4 : ℝ) * ((4 / 5 : ℝ) * y) = y by ring]; ring,
             by rw [show (5 / 4 : ℝ) * ((4 / 5 : ℝ) * y) = y by ring]; ring⟩
    · have h1 : (4 / 5 : ℝ) * w_t = 1 / (2 * L_big) := by dsimp only [w_t, L_big]; field_simp [hLPos.ne']
      have htBig : (4 / 5 : ℝ) * t ∈ Icc (-(1 / (2 * L_big))) (1 / (2 * L_big)) := ⟨by nlinarith [ht.1, h1], by nlinarith [ht.2, h1]⟩
      have ⟨hB', hT'⟩ := hH1TB _ htBig
      dsimp only [H, Φ_54_inv]
      rw [show (4 / 5 : ℝ) * -(5 / 4 : ℝ) = -1 by ring, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by ring, hB', hT']
      dsimp only [G_1, G_sh, Φ_54]
      exact ⟨by rw [show (5 / 4 : ℝ) * ((4 / 5 : ℝ) * t) = t by ring, show (5 / 4 : ℝ) * (-1 : ℝ) = -(5 / 4) by ring]; ring,
             by rw [show (5 / 4 : ℝ) * ((4 / 5 : ℝ) * t) = t by ring, mul_one]; ring⟩
    · have h1 := hH1Close (Φ_54_inv p) (hInvMapsR hp)
      have hEq : H p - (G p + c_shift) = (5 / 4 : ℝ) * (H₁ (Φ_54_inv p) - G_1 (Φ_54_inv p)) := by
        dsimp only [H, G_1, G_sh]; rw [hΦ54Inv p]; ring
      rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      linarith
    · have ⟨h1, _, _, h4⟩ := hHDer p hp
      have hE : (fun r => (4 / 5 : ℝ)⁻¹ * H₁ (0 + (4 / 5 : ℝ) * r.1, 0 + (4 / 5 : ℝ) * r.2)) = H := funext hHEq
      have hPt0 : (0 + (4 / 5 : ℝ) * p.1, 0 + (4 / 5 : ℝ) * p.2) = Φ_54_inv p := by ext <;> simp [Φ_54_inv]
      dsimp only at h1 h4
      rw [hE, hPt0] at h1 h4; rw [h1, h4]
      have hG := hH1Grad (Φ_54_inv p) (hInvMapsOp hp)
      exact ⟨by linarith [hG.1], by linarith [hG.2.1], hG.2.2⟩
    · -- `‖iteratedFDerivWithin ℝ k H S_1516 p‖ ≤ C_36_step * L ^ (k - 1)` via `Φ_54_inv`:
      let S_big : Set (ℝ × ℝ) := Icc (-(1 / (2 * L_big))) (1 / (2 * L_big)) ×ˢ Icc (-(3 / 4 : ℝ)) (3 / 4)
      let T_lin : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse
        ((4 / 5 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
        ((5 / 4 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (fun r => by
          change (5 / 4 : ℝ) • ((4 / 5 : ℝ) • r) = r
          rw [smul_smul, show (5 / 4 : ℝ) * (4 / 5 : ℝ) = 1 by norm_num, one_smul])
        (fun r => by
          change (4 / 5 : ℝ) • ((5 / 4 : ℝ) • r) = r
          rw [smul_smul, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, one_smul])
      have hTlinEq : (T_lin : ℝ × ℝ → ℝ × ℝ) = Φ_54_inv := by funext r; ext <;> simp [T_lin, Φ_54_inv]
      have hPreS : T_lin ⁻¹' S_big = S_1516 := by
        ext r; simp only [mem_preimage, hTlinEq, Φ_54_inv, S_big, S_1516, mem_prod, mem_Icc]
        have h1 : (4 / 5 : ℝ) * w_t = 1 / (2 * L_big) := by dsimp only [w_t, L_big]; field_simp [hLPos.ne']
        constructor <;> intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩
      have hUDSbig : UniqueDiffOn ℝ S_big :=
        (uniqueDiffOn_Icc (by linarith [show (0 : ℝ) < 1 / (2 * L_big) by positivity])).prod (uniqueDiffOn_Icc (by norm_num))
      have hUDS15 : UniqueDiffOn ℝ S_1516 :=
        (uniqueDiffOn_Icc (by linarith [hwtPos])).prod (uniqueDiffOn_Icc (by norm_num))
      have hEqH : H = (5 / 4 : ℝ) • (H₁ ∘ T_lin) := by funext r; simp [H, hTlinEq]
      have hCompCD : ContDiffWithinAt ℝ k (H₁ ∘ T_lin) S_1516 p :=
        ((hH1CD36.of_le (by exact_mod_cast hk36)).comp T_lin.contDiff.contDiffOn (fun r hr => by rw [← hPreS] at hr; exact hr) p hp)
      have hCompT : iteratedFDerivWithin ℝ k (H₁ ∘ T_lin) S_1516 p =
          (iteratedFDerivWithin ℝ k H₁ S_big (T_lin p)).compContinuousLinearMap (fun _ => (T_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) := by
        rw [← hPreS]
        exact T_lin.iteratedFDerivWithin_comp_right H₁ hUDSbig (by rw [← hPreS] at hp; exact hp) k
      rw [hEqH, iteratedFDerivWithin_const_smul_apply hCompCD hUDS15 hp, hCompT,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      have hOp : ‖(iteratedFDerivWithin ℝ k H₁ S_big (T_lin p)).compContinuousLinearMap (fun _ => (T_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))‖ ≤
          (4 / 5 : ℝ) ^ k * ‖iteratedFDerivWithin ℝ k H₁ S_big (T_lin p)‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
        rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        have hN (j : Fin k) : ‖(T_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (v j)‖ = (4 / 5 : ℝ) * ‖v j‖ := by
          simp [T_lin, norm_smul]
        simp_rw [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        linarith
      have hN36 := hH1Norm36 k hk1 hk36 (T_lin p) (by rw [← hPreS] at hp; exact hp)
      calc (5 / 4 : ℝ) * ‖(iteratedFDerivWithin ℝ k H₁ S_big (T_lin p)).compContinuousLinearMap _‖
          ≤ (5 / 4 : ℝ) * ((4 / 5 : ℝ) ^ k * (C_36_p * L_big ^ (k - 1))) :=
            mul_le_mul_of_nonneg_left (hOp.trans (mul_le_mul_of_nonneg_left hN36 (by positivity))) (by norm_num)
        _ = C_36_p * L ^ (k - 1) := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            dsimp only [L_big]
            rw [Nat.succ_sub_one, pow_succ', mul_pow]
            have hCanc : (4 / 5 : ℝ) ^ j * (5 / 4 : ℝ) ^ j = 1 := by
              rw [← mul_pow]; norm_num
            calc (5 / 4 : ℝ) * ((4 / 5 : ℝ) * (4 / 5 : ℝ) ^ j * (C_36_p * ((5 / 4 : ℝ) ^ j * L ^ j)))
                = C_36_p * L ^ j * ((4 / 5 : ℝ) ^ j * (5 / 4 : ℝ) ^ j) := by ring
              _ = C_36_p * L ^ j := by rw [hCanc, mul_one]
        _ ≤ C_36_step * L ^ (k - 1) := by
            dsimp only [C_36_step]
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC36p.le (one_le_pow₀ (by norm_num))) (by positivity)
    · have htBig : (4 / 5 : ℝ) * t ∈ Icc (-(1 / (3 * L_big))) (1 / (3 * L_big)) := by
        have h1 : (4 / 5 : ℝ) * (1 / (3 * L)) = 1 / (3 * L_big) := by dsimp only [L_big]; field_simp [hLPos.ne']
        exact ⟨by nlinarith [ht.1, h1], by nlinarith [ht.2, h1]⟩
      have hD := hH1D2 _ htBig
      have hpOp : (t, (0 : ℝ)) ∈ R_54_open := by
        have h1 : 1 / (3 * L) < w_t := by dsimp only [w_t]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        exact ⟨⟨by linarith [ht.1, h1], by linarith [ht.2, h1]⟩, by norm_num⟩
      have hHtt := (hHDer (t, 0) hpOp).2.1
      have hE : (fun r => (4 / 5 : ℝ)⁻¹ * H₁ (0 + (4 / 5 : ℝ) * r.1, 0 + (4 / 5 : ℝ) * r.2)) = H := funext hHEq
      rw [hE] at hHtt
      have hG1tt := (hG1Der ((4 / 5 : ℝ) * t, 0) (by
        show Φ_54 ((4 / 5 : ℝ) * t, 0) ∈ Ω_G
        have : Φ_54 ((4 / 5 : ℝ) * t, 0) = (t, 0) := by dsimp only [Φ_54]; ext <;> ring
        rw [this]; exact hR54Sub (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hpOp))).2.1
      have hEG : (fun r => (5 / 4 : ℝ)⁻¹ * G_sh (0 + (5 / 4 : ℝ) * r.1, 0 + (5 / 4 : ℝ) * r.2)) = G_1 := funext hG1Eq
      rw [hEG] at hG1tt
      simp only [zero_add, mul_zero] at hHtt hG1tt
      rw [show (5 / 4 : ℝ) * ((4 / 5 : ℝ) * t) = t by ring, (hGshDerivs _).2.1] at hG1tt
      have hDiffEq : inverseHeightSecondT H (t, 0) - inverseHeightSecondT G (t, 0) =
          (4 / 5 : ℝ) * (inverseHeightSecondT H₁ ((4 / 5 : ℝ) * t, 0) - inverseHeightSecondT G_1 ((4 / 5 : ℝ) * t, 0)) := by
        linarith [hHtt, hG1tt]
      rw [hDiffEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      calc (4 / 5 : ℝ) * |inverseHeightSecondT H₁ ((4 / 5 : ℝ) * t, 0) - inverseHeightSecondT G_1 ((4 / 5 : ℝ) * t, 0)|
          ≤ (4 / 5 : ℝ) * (C_diff_p * L_big ^ 2 * ((4 / 5 : ℝ) * θ_loc)) := mul_le_mul_of_nonneg_left hD (by norm_num)
        _ = C_diff_p * L ^ 2 * θ_loc := by dsimp only [L_big]; ring
        _ ≤ (2 * C_diff_p) * L ^ 2 * θ_loc := by
            have hNN : 0 ≤ C_diff_p * L ^ 2 * θ_loc := by positivity
            linarith
  -- Step 1: Construct the center solution `F`!
  obtain ⟨F, hFCont, hFCD2, hFPDE, hFSide, _, hFClose, hFGrad, hFCD36, hFNorm36, hFD2Center⟩ :=
    hSolve54 0 θ hθPos (by linarith) U_y hUy hIccUy g_L g_R hgLCD hgRCD
      (fun y hy => by simpa only [add_zero] using hgClose y hy)
      (fun k hk1 hk40 y hy => ⟨(hgDeriv k hk1 hk40 y hy).1.trans (mul_le_mul_of_nonneg_right (by dsimp only [B_g_bar]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * C_w * (B_g + M_G + 1) by positivity]) (by positivity)),
        (hgDeriv k hk1 hk40 y hy).2.trans (mul_le_mul_of_nonneg_right (by dsimp only [B_g_bar]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * C_w * (B_g + M_G + 1) by positivity]) (by positivity))⟩)
  simp only [add_zero] at hFClose
  -- Interior `C⁴⁰` bound & interior `C¹`/`C²` difference bound for `F`:
  have ⟨hFCD40Int, hFNorm40Int⟩ := hIntC40 hL1 hFCD2 hFPDE
    (fun p hp => ⟨(hFGrad p hp).1, (hFGrad p hp).2.1⟩) (fun p hp => (hFGrad p hp).2.2)
  have hFIntDiff := hIntDiff hL1 hθPos.le hFCD2
    ((hGCD.of_le (by norm_num)).mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self |>.trans hR54Sub))
    hFPDE (fun p hp => hGPDE p (hR54Sub (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)))
    (fun p hp => ⟨(hFGrad p hp).1, (hFGrad p hp).2.1⟩)
    (fun p hp => let h := hGSlope p (hR54Sub (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)); ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun p hp => hFClose p (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp))
  -- Step 2: Uniform `O(1)` bound on `|F_yy|` over `Ioo (-w_t) w_t ×ˢ Ioo (-3/4) (3/4)` via 2-step vertical Landau–Kolmogorov!
  have hFyyStrip : ∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4), |inverseHeightSecondY F p| ≤ M_yy + K_s2 := by
    intro p hp
    have hSOpen : IsOpen (Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16)) := isOpen_Ioo.prod isOpen_Ioo
    have hSubS15 : Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16) ⊆ S_1516 :=
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hFCD36Op : ContDiffOn ℝ 36 F (Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16)) := hFCD36.mono hSubS15
    -- For `k ∈ {2, 3}` and `y ∈ [-3/4, 3/4]`, bound `|iteratedDeriv k (fun z => F (p.1, z) - G (p.1, z)) y| ≤ (C_36_step + M_G) * L^(k-1)`:
    let u (y : ℝ) : ℝ := F (p.1, y) - G (p.1, y)
    have huCD : ContDiffOn ℝ 3 u (Ioo (-(15 / 16 : ℝ)) (15 / 16)) :=
      ((hFCD36Op.of_le (by norm_num)).sub ((hGCD.of_le (by norm_num)).mono (hSubS15.trans ((Set.prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))).trans hR54Sub)))).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hp.1, hy⟩
    have huK (k : ℕ) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (y : ℝ) (hy : y ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) :
        |iteratedDeriv k u y| ≤ (C_36_step + M_G) * L ^ (k - 1) := by
      have hyOp : (p.1, y) ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16) :=
        ⟨hp.1, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have hAtF : ContDiffAt ℝ k (fun z => F (p.1, z)) y :=
        ((hFCD36Op.of_le (m := (k : ℕ)) (by exact_mod_cast (by omega : k ≤ 36))).contDiffAt (hSOpen.mem_nhds hyOp)).comp y
          (contDiffAt_const.prodMk contDiffAt_id)
      have hInR54 : (p.1, y) ∈ R_54 :=
        ⟨Ioo_subset_Icc_self hp.1, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have hAtG : ContDiffAt ℝ k (fun z => G (p.1, z)) y :=
        ((hGCD.of_le (m := (k : ℕ)) (by exact_mod_cast (by omega : k ≤ 40))).contDiffAt
          (hΩG.mem_nhds (hR54Sub hInR54))).comp y
          (contDiffAt_const.prodMk contDiffAt_id)
      rw [show u = (fun z => F (p.1, z)) - (fun z => G (p.1, z)) from rfl, iteratedDeriv_sub hAtF hAtG]
      have hSlice (H : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)) (hWOpen : IsOpen W) (hHW : ContDiffOn ℝ k H W)
          (hInW : (p.1, y) ∈ W) :
          |iteratedDeriv k (fun z => H (p.1, z)) y| ≤ ‖iteratedFDeriv ℝ k H (p.1, y)‖ := by
        let ι : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ ℝ
        let s : Set (ℝ × ℝ) := {w : ℝ × ℝ | (p.1, (0 : ℝ)) + w ∈ W}
        have hsOpen : IsOpen s := hWOpen.preimage (continuous_const.add continuous_id)
        have hPreOpen : IsOpen (ι ⁻¹' s) := hsOpen.preimage ι.continuous
        have hInS : ι y ∈ s := by show (p.1, (0 : ℝ)) + ι y ∈ W; simpa [ι] using hInW
        have hEq : (fun z => H (p.1, z)) = (fun w => H ((p.1, (0 : ℝ)) + w)) ∘ ι := by funext z; simp [ι]
        have hfCD : ContDiffOn ℝ k (fun w => H ((p.1, (0 : ℝ)) + w)) s :=
          hHW.comp (contDiffOn_const.add contDiffOn_id) fun _ hw => hw
        have hCompW := ι.iteratedFDerivWithin_comp_right hfCD hsOpen.uniqueDiffOn hPreOpen.uniqueDiffOn hInS le_rfl
        rw [iteratedFDerivWithin_of_isOpen k hPreOpen hInS,
            iteratedFDerivWithin_of_isOpen k hsOpen hInS] at hCompW
        rw [hEq, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ),
          hCompW, iteratedFDeriv_comp_add_left k (p.1, (0 : ℝ)) (ι y),
          show (p.1, (0 : ℝ)) + ι y = (p.1, y) by simp [ι]]
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
        rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
        congr 1; refine Finset.prod_congr rfl fun j _ => by simp [ι, Prod.norm_def]
      have hUDS15 : UniqueDiffOn ℝ S_1516 :=
        (uniqueDiffOn_Icc (by linarith [hwtPos])).prod (uniqueDiffOn_Icc (by norm_num))
      have hFeqW : iteratedFDeriv ℝ k F (p.1, y) = iteratedFDerivWithin ℝ k F S_1516 (p.1, y) :=
        (iteratedFDerivWithin_eq_iteratedFDeriv hUDS15
          ((hFCD36Op.of_le (by norm_cast; omega)).contDiffAt (hSOpen.mem_nhds hyOp))
          (hSubS15 hyOp)).symm
      have h1 : |iteratedDeriv k (fun z => F (p.1, z)) y| ≤ C_36_step * L ^ (k - 1) :=
        (hSlice F _ hSOpen (hFCD36Op.of_le (by norm_cast; omega)) hyOp).trans
          (hFeqW ▸ hFNorm36 k (by omega) (by omega) (p.1, y) (hSubS15 hyOp))
      have h2 : |iteratedDeriv k (fun z => G (p.1, z)) y| ≤ M_G * L ^ (k - 1) :=
        (hSlice G Ω_G hΩG (hGCD.of_le (by norm_cast; omega))
          (hR54Sub ⟨Ioo_subset_Icc_self hp.1, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)).trans
          (hGDeriv k (by omega) (by omega) (p.1, y) ⟨Ioo_subset_Icc_self hp.1, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    -- 1st Landau–Kolmogorov on `[-3/4, 3/4]` (`b - a = 3/2 ≥ 1`):
    have hu1 (y : ℝ) (hy : y ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) : |deriv u y| ≤ K_s1 * Real.sqrt θ * L := by
      have hLK := abs_deriv_le_of_sup_and_secondDeriv (a := -(3 / 4 : ℝ)) (b := 3 / 4) (ε := θ)
        (M := (C_36_step + M_G) * L) (by norm_num) hθPos.le (by positivity) isOpen_Ioo
        (Icc_subset_Ioo (by norm_num) (by norm_num)) (huCD.of_le (by norm_num))
        (fun z hz => hFClose (p.1, z) ⟨Ioo_subset_Icc_self hp.1, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩)
        (fun z hz => by
          have h2 := huK 2 le_rfl (by omega) z hz
          simpa only [iteratedDeriv_succ, iteratedDeriv_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one] using h2) y hy
      have hMLe : (C_36_step + M_G) * L + 1 ≤ M_d_strip * L ^ 2 := by
        have hL2 : L ≤ L ^ 2 := by nlinarith [hL1]
        have h1L : 1 ≤ L ^ 2 := one_le_pow₀ hL1
        dsimp only [M_d_strip]; nlinarith [hL2, h1L, hMG, show (0 : ℝ) < C_36_step by positivity]
      have hSq : Real.sqrt (θ * ((C_36_step + M_G) * L + 1)) ≤ Real.sqrt M_d_strip * Real.sqrt θ * L := by
        calc _ ≤ Real.sqrt (θ * (M_d_strip * L ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMLe hθPos.le)
          _ = Real.sqrt M_d_strip * Real.sqrt θ * L := by
              rw [show θ * (M_d_strip * L ^ 2) = M_d_strip * θ * L ^ 2 by ring, Real.sqrt_mul (by positivity),
                Real.sqrt_mul (by positivity), Real.sqrt_sq hLPos.le]
      have hθSq : θ ≤ Real.sqrt θ := by
        have h1 : θ ^ 2 ≤ θ := by nlinarith [hθPos, hθLe1]
        have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hθPos.le] at h2
      have hθL : θ ≤ Real.sqrt θ * L := hθSq.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hL1)
      have h4 : 4 * θ / ((3 / 4 : ℝ) - -(3 / 4 : ℝ)) ≤ 4 * (Real.sqrt θ * L) := by
        rw [show (3 / 4 : ℝ) - -(3 / 4 : ℝ) = 3 / 2 by norm_num]; linarith
      dsimp only [K_s1]; linarith only [hLK, hSq, h4]
    -- 2nd Landau–Kolmogorov on `[-3/4, 3/4]`:
    have hu2 (y : ℝ) (hy : y ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) : |deriv (deriv u) y| ≤ K_s2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
      have hLK := abs_deriv_le_of_sup_and_secondDeriv (a := -(3 / 4 : ℝ)) (b := 3 / 4)
        (ε := K_s1 * Real.sqrt θ * L) (M := (C_36_step + M_G) * L ^ 2) (by norm_num) (by positivity) (by positivity)
        isOpen_Ioo (Icc_subset_Ioo (by norm_num) (by norm_num)) (huCD.deriv_of_isOpen isOpen_Ioo (by norm_num)) hu1
        (fun z hz => by
          have h3 := huK 3 (by omega) le_rfl z hz
          simpa only [iteratedDeriv_succ, iteratedDeriv_zero, show (3 : ℕ) - 1 = 2 by rfl] using h3) y hy
      have hSq4 : Real.sqrt (Real.sqrt θ) = θ ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hθPos.le]; norm_num
      have hSq4Le : Real.sqrt θ ≤ θ ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hθPos hθLe1 (by norm_num)
      have hMLe : (C_36_step + M_G) * L ^ 2 + 1 ≤ M_d_strip * L ^ 2 := by
        have h1L : 1 ≤ L ^ 2 := one_le_pow₀ hL1
        dsimp only [M_d_strip]; nlinarith [h1L, hMG, show (0 : ℝ) < C_36_step by positivity]
      have hSq : Real.sqrt ((K_s1 * Real.sqrt θ * L) * ((C_36_step + M_G) * L ^ 2 + 1)) ≤
          Real.sqrt (K_s1 * M_d_strip + M_d_strip) * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
        have hL34 : L ^ 3 ≤ L ^ 4 := by
          have h1 : 1 ≤ L := hL1; nlinarith [pow_nonneg hLPos.le 3, show L ^ 4 = L ^ 3 * L by ring]
        calc _ ≤ Real.sqrt ((K_s1 * Real.sqrt θ * L) * (M_d_strip * L ^ 2)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMLe (by positivity))
          _ = Real.sqrt ((K_s1 * M_d_strip) * Real.sqrt θ * L ^ 3) := by congr 1; ring
          _ ≤ Real.sqrt ((K_s1 * M_d_strip + M_d_strip) * Real.sqrt θ * L ^ 4) :=
              Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) < M_d_strip by positivity])
                (Real.sqrt_nonneg _)) hL34 (by positivity) (by positivity))
          _ = Real.sqrt (K_s1 * M_d_strip + M_d_strip) * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hSq4,
                show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg L)]
      have hT1 : 4 * (K_s1 * Real.sqrt θ * L) / ((3 / 4 : ℝ) - -(3 / 4 : ℝ)) ≤
          4 * K_s1 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) := by
        rw [show (3 / 4 : ℝ) - -(3 / 4 : ℝ) = 3 / 2 by norm_num]
        have hL12 : L ≤ L ^ (2 : ℕ) := by nlinarith [hL1]
        have h1 : Real.sqrt θ * L ≤ θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) :=
          mul_le_mul hSq4Le hL12 hLPos.le (by positivity)
        have hKs1 : 0 ≤ K_s1 := by dsimp only [K_s1]; positivity
        have h2 : K_s1 * (Real.sqrt θ * L) ≤ K_s1 * (θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left h1 hKs1
        have hNN : 0 ≤ K_s1 * (θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) := by positivity
        linarith only [h2, hNN]
      dsimp only [K_s2]; linarith only [hLK, hSq, hT1]
    have hθL8 : θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) ≤ 1 := by
      have hPow : (θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) ^ (4 : ℕ) ≤ 1 ^ (4 : ℕ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hθPos.le, show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num,
          Real.rpow_one, ← pow_mul, one_pow]
        have hL8 : L ^ (2 * 4) ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL1 (by omega)
        exact ((mul_le_mul_of_nonneg_left hL8 hθPos.le).trans hθSmall).trans hθ₀Step1
      exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 4 ≠ 0)).mp hPow
    have hu2p := (hu2 p.2 (Ioo_subset_Icc_self hp.2)).trans (by
      have hKs2 : 0 ≤ K_s2 := by dsimp only [K_s2, K_s1]; positivity
      have hMul := mul_le_mul_of_nonneg_left hθL8 hKs2
      calc K_s2 * θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ) = K_s2 * (θ ^ ((1 : ℝ) / 4) * L ^ (2 : ℕ)) := by ring
        _ ≤ K_s2 * 1 := hMul
        _ = K_s2 := mul_one _)
    have hEqD2 : deriv (deriv u) p.2 = inverseHeightSecondY F p - inverseHeightSecondY G p := by
      have hpOp : p ∈ R_54_open := ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
      have hFyAt : ContDiffAt ℝ 2 (fun y => F (p.1, y)) p.2 :=
        (hFCD2.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpOp)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
      have hGyAt : ContDiffAt ℝ 2 (fun y => G (p.1, y)) p.2 :=
        ((hGCD.of_le (by norm_num)).contDiffAt (hΩG.mem_nhds (hR54Sub (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hpOp)))).comp p.2
          (contDiffAt_const.prodMk contDiffAt_id)
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero, inverseHeightSecondY, Pi.sub_def] using!
        iteratedDeriv_sub (𝕜 := ℝ) (n := 2) (x := p.2) hFyAt hGyAt
    rw [hEqD2] at hu2p
    have hGyyP := hGyy p ⟨Ioo_subset_Icc_self hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hTri : |inverseHeightSecondY F p| ≤ |inverseHeightSecondY F p - inverseHeightSecondY G p| + |inverseHeightSecondY G p| := by
      simpa only [sub_add_cancel] using abs_add_le (inverseHeightSecondY F p - inverseHeightSecondY G p) (inverseHeightSecondY G p)
    linarith only [hTri, hu2p, hGyyP]
  -- Step 3: Unified construction of signed wall barrier `F_sgn` (`sgn = 1` → `F_up`, `sgn = -1` → `F_lo`)!
  have hSignedBarrier (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ∃ H : ℝ × ℝ → ℝ,
        ContinuousOn H S_1516 ∧
        ContDiffOn ℝ 36 H S_1516 ∧
        (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation H p) ∧
        (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
          (1 / 8 : ℝ) ≤ -inverseHeightPartialY H p ∧ -inverseHeightPartialY H p ≤ 8) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k H S_1516 p‖ ≤ C_36_step * L ^ (k - 1)) ∧
        (∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), sgn * (g_L y - H (-w_t, y)) ≤ 0 ∧ sgn * (g_R y - H (w_t, y)) ≤ 0) ∧
        (∀ t ∈ Icc (-w_t) w_t,
          |H (t, -(7 / 8 : ℝ)) - (G (t, -(7 / 8 : ℝ)) + sgn * (12 * θ))| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ∧
          |H (t, 7 / 8) - (G (t, 7 / 8) + sgn * (12 * θ))| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) ∧
        (∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
          |H p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) := by
    have hsgnAbs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    let b_L (y : ℝ) : ℝ := (1 - curvatureWallCutoff y) * g_L y + curvatureWallCutoff y * (G (-w_t, y) + sgn * (12 * θ))
    let b_R (y : ℝ) : ℝ := (1 - curvatureWallCutoff y) * g_R y + curvatureWallCutoff y * (G (w_t, y) + sgn * (12 * θ))
    let V_y : Set ℝ := U_y ∩ {y : ℝ | (-w_t, y) ∈ Ω_G ∧ (w_t, y) ∈ Ω_G}
    have hVyOpen : IsOpen V_y := hUy.inter ((hΩG.preimage (continuous_const.prodMk continuous_id)).inter
      (hΩG.preimage (continuous_const.prodMk continuous_id)))
    have hVySub : Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ V_y := fun y hy =>
      ⟨hIccUy hy, hR54Sub ⟨⟨le_rfl, by linarith⟩, hy⟩, hR54Sub ⟨⟨by linarith, le_rfl⟩, hy⟩⟩
    have hGSliceSide (s_t : ℝ) (hs_t : s_t ∈ Icc (-w_t) w_t)
        (hSubOpen : ∀ y ∈ V_y, (s_t, y) ∈ Ω_G) :
        ContDiffOn ℝ 40 (fun y => G (s_t, y) + sgn * (12 * θ)) V_y ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
          |iteratedDeriv k (fun z => G (s_t, z) + sgn * (12 * θ)) y| ≤ M_G * L ^ (k - 1) := by
      refine ⟨(hGCD.comp (contDiffOn_const.prodMk contDiffOn_id) hSubOpen).add contDiffOn_const, fun k hk1 hk40 y hy => ?_⟩
      have hAtG : ContDiffAt ℝ k G (s_t, y) := (hGCD.of_le (by exact_mod_cast hk40)).contDiffAt (hΩG.mem_nhds (hR54Sub ⟨hs_t, hy⟩))
      have hAddC : iteratedDeriv k (fun z => G (s_t, z) + sgn * (12 * θ)) y = iteratedDeriv k (fun z => G (s_t, z)) y := by
        have h1 : ContDiffAt ℝ k (fun z => G (s_t, z)) y := hAtG.comp y (contDiffAt_const.prodMk contDiffAt_id)
        rw [show (fun z => G (s_t, z) + sgn * (12 * θ)) = (fun z => G (s_t, z)) + fun _ => sgn * (12 * θ) from rfl,
          iteratedDeriv_add h1 contDiffAt_const]
        have hZeroC : iteratedDeriv k (fun _ : ℝ => sgn * (12 * θ)) y = 0 := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => sgn * (12 * θ)) = fun _ => (0 : ℝ) from funext fun _ => deriv_const _ _]
          clear h1 hAtG hk1 hk40 hy
          induction j generalizing y with
          | zero => simp [iteratedDeriv_zero]
          | succ m ih => rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext fun z => ih z, deriv_const]
        rw [hZeroC, add_zero]
      rw [hAddC]
      let ι : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ ℝ
      let s : Set (ℝ × ℝ) := {w : ℝ × ℝ | (s_t, (0 : ℝ)) + w ∈ Ω_G}
      have hsOpen : IsOpen s := hΩG.preimage (continuous_const.add continuous_id)
      have hPreOpen : IsOpen (ι ⁻¹' s) := hsOpen.preimage ι.continuous
      have hInS : ι y ∈ s := by show (s_t, (0 : ℝ)) + ι y ∈ Ω_G; simpa [ι] using hR54Sub ⟨hs_t, hy⟩
      have hEq : (fun z => G (s_t, z)) = (fun w => G ((s_t, (0 : ℝ)) + w)) ∘ ι := by funext z; simp [ι]
      have hfCD : ContDiffOn ℝ k (fun w => G ((s_t, (0 : ℝ)) + w)) s :=
        (hGCD.of_le (by exact_mod_cast hk40)).comp (contDiffOn_const.add contDiffOn_id) fun _ hw => hw
      have hCompW := ι.iteratedFDerivWithin_comp_right hfCD hsOpen.uniqueDiffOn hPreOpen.uniqueDiffOn hInS le_rfl
      rw [iteratedFDerivWithin_of_isOpen k hPreOpen hInS,
          iteratedFDerivWithin_of_isOpen k hsOpen hInS] at hCompW
      rw [hEq, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ),
        hCompW, iteratedFDeriv_comp_add_left k (s_t, (0 : ℝ)) (ι y),
        show (s_t, (0 : ℝ)) + ι y = (s_t, y) by simp [ι]]
      refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_).trans (hGDeriv k hk1 hk40 (s_t, y) ⟨hs_t, hy⟩)
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
      congr 1; refine Finset.prod_congr rfl fun j _ => by simp [ι, Prod.norm_def]
    have ⟨hGLCD, hGLD⟩ := hGSliceSide (-w_t) ⟨le_rfl, by linarith⟩ fun _ hy => hy.2.1
    have ⟨hGRCD, hGRD⟩ := hGSliceSide w_t ⟨by linarith, le_rfl⟩ fun _ hy => hy.2.2
    have hV_y_sub : V_y ⊆ U_y := inter_subset_left
    have hbLCD : ContDiffOn ℝ 40 b_L V_y :=
      ((contDiffOn_const.sub (curvatureWallCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn).mul
        (hgLCD.mono hV_y_sub)).add
      ((curvatureWallCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn.mul hGLCD)
    have hbRCD : ContDiffOn ℝ 40 b_R V_y :=
      ((contDiffOn_const.sub (curvatureWallCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn).mul
        (hgRCD.mono hV_y_sub)).add
      ((curvatureWallCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn.mul hGRCD)
    have hDiff0L (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) : |(G (-w_t, y) + sgn * (12 * θ)) - g_L y| ≤ 13 * θ := by
      have h1 : (G (-w_t, y) + sgn * (12 * θ)) - g_L y = -(g_L y - G (-w_t, y)) + sgn * (12 * θ) := by ring
      rw [h1]
      calc _ ≤ |g_L y - G (-w_t, y)| + |sgn * (12 * θ)| := by
            simpa only [abs_neg] using abs_add_le (-(g_L y - G (-w_t, y))) (sgn * (12 * θ))
        _ ≤ θ + 12 * θ := by
            rw [abs_mul, hsgnAbs, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 12 * θ)]
            exact add_le_add (hgClose y hy).1 le_rfl
        _ = 13 * θ := by ring
    have hDiff0R (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) : |(G (w_t, y) + sgn * (12 * θ)) - g_R y| ≤ 13 * θ := by
      have h1 : (G (w_t, y) + sgn * (12 * θ)) - g_R y = -(g_R y - G (w_t, y)) + sgn * (12 * θ) := by ring
      rw [h1]
      calc _ ≤ |g_R y - G (w_t, y)| + |sgn * (12 * θ)| := by
            simpa only [abs_neg] using abs_add_le (-(g_R y - G (w_t, y))) (sgn * (12 * θ))
        _ ≤ θ + 12 * θ := by
            rw [abs_mul, hsgnAbs, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 12 * θ)]
            exact add_le_add (hgClose y hy).2 le_rfl
        _ = 13 * θ := by ring
    have hBlendPt (s_t : ℝ) (g_s : ℝ → ℝ) (hgsCD : ContDiffOn ℝ 40 g_s U_y)
        (hGsCD : ContDiffOn ℝ 40 (fun z => G (s_t, z) + sgn * (12 * θ)) V_y)
        (hgsD : ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), |iteratedDeriv k g_s y| ≤ B_g * L ^ (k - 1))
        (hGsD : ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), |iteratedDeriv k (fun z => G (s_t, z) + sgn * (12 * θ)) y| ≤ M_G * L ^ (k - 1))
        (hD0 : ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), |(G (s_t, y) + sgn * (12 * θ)) - g_s y| ≤ 13 * θ)
        (k : ℕ) (hk1 : 1 ≤ k) (hk40 : k ≤ 40) (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
        |iteratedDeriv k (fun z => (1 - curvatureWallCutoff z) * g_s z + curvatureWallCutoff z * (G (s_t, z) + sgn * (12 * θ))) y| ≤
          B_g_bar * L ^ (k - 1) := by
      have hLeibPt (n : ℕ) : ∀ {f₁ f₂ : ℝ → ℝ}, ContDiffOn ℝ n f₁ V_y → ContDiffOn ℝ n f₂ V_y →
          ∀ z ∈ V_y, iteratedDeriv n (fun w => f₁ w * f₂ w) z =
            ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f₁ z * iteratedDeriv (n - i) f₂ z := by
        induction n with
        | zero => intro f₁ f₂ _ _ z _; simp [iteratedDeriv_zero]
        | succ n ih =>
          intro f₁ f₂ hf₁ hf₂ z hz
          have hEv : iteratedDeriv n (fun w => f₁ w * f₂ w) =ᶠ[𝓝 z]
              fun w => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f₁ w * iteratedDeriv (n - i) f₂ w := by
            filter_upwards [hVyOpen.mem_nhds hz] with w hw
            exact ih (hf₁.of_le (by norm_cast; omega)) (hf₂.of_le (by norm_cast; omega)) w hw
          rw [iteratedDeriv_succ, hEv.deriv_eq]
          have hDI (f : ℝ → ℝ) (hf : ContDiffOn ℝ (n + 1 : ℕ) f V_y) (j : ℕ) (hj : j ≤ n) :
              HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f z) z := by
            have hIterCD : ∀ m ≤ j, ContDiffOn ℝ ((n + 1 - m : ℕ) : WithTop ℕ∞) (iteratedDeriv m f) V_y := by
              intro m
              induction m with
              | zero => intro _; simpa only [iteratedDeriv_zero, Nat.sub_zero] using hf
              | succ m ihm => intro hm; rw [iteratedDeriv_succ]; exact (ihm (by omega)).deriv_of_isOpen hVyOpen (by norm_cast; omega)
            have hC : ContDiffOn ℝ 1 (iteratedDeriv j f) V_y := (hIterCD j le_rfl).of_le (by norm_cast; omega)
            rw [iteratedDeriv_succ]
            exact ((hC.contDiffAt (hVyOpen.mem_nhds hz)).differentiableAt one_ne_zero).hasDerivAt
          have hSumD : HasDerivAt
              (fun w => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f₁ w * iteratedDeriv (n - i) f₂ w)
              (∑ i ∈ Finset.range (n + 1),
                ((n.choose i : ℝ) * iteratedDeriv (i + 1) f₁ z * iteratedDeriv (n - i) f₂ z +
                 (n.choose i : ℝ) * iteratedDeriv i f₁ z * iteratedDeriv (n - i + 1) f₂ z)) z :=
            HasDerivAt.fun_sum fun i hi => by
              have hiLe : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 := ((hDI f₁ hf₁ i hiLe).const_mul (n.choose i : ℝ)).mul (hDI f₂ hf₂ (n - i) (by omega))
              convert h1 using 1
          rw [hSumD.deriv, Finset.sum_add_distrib]
          have hS1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv (i + 1) f₁ z * iteratedDeriv (n - i) f₂ z =
              ∑ i ∈ Finset.range (n + 2), (if h0 : i = 0 then 0 else (n.choose (i - 1) : ℝ) * iteratedDeriv i f₁ z * iteratedDeriv (n + 1 - i) f₂ z) := by
            symm
            rw [Finset.sum_range_succ', dif_pos rfl, add_zero]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiLe : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [dif_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, show n + 1 - (i + 1) = n - i by omega]
          have hS2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f₁ z * iteratedDeriv (n - i + 1) f₂ z =
              ∑ i ∈ Finset.range (n + 2), (if hN : i = n + 1 then 0 else (n.choose i : ℝ) * iteratedDeriv i f₁ z * iteratedDeriv (n + 1 - i) f₂ z) := by
            symm
            rw [Finset.sum_range_succ, dif_pos rfl, add_zero]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiLe : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [dif_neg (by omega), show n + 1 - i = n - i + 1 by omega]
          rw [hS1, hS2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hiLe : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h0 : i = 0
          · subst h0; simp
          · by_cases hN : i = n + 1
            · subst hN; simp
            · rw [dif_neg h0, dif_neg hN]
              have hPasc : ((n + 1).choose i : ℝ) = (n.choose (i - 1) : ℝ) + (n.choose i : ℝ) := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
                rw [Nat.choose_succ_succ, Nat.succ_sub_one]; push_cast; ring
              rw [hPasc]; ring
      have hEqF : (fun z => (1 - curvatureWallCutoff z) * g_s z + curvatureWallCutoff z * (G (s_t, z) + sgn * (12 * θ))) =
          g_s + fun z => curvatureWallCutoff z * ((G (s_t, z) + sgn * (12 * θ)) - g_s z) := by funext z; simp only [Pi.add_apply]; ring
      rw [hEqF]
      have hAtg : ContDiffAt ℝ k g_s y := (hgsCD.of_le (by exact_mod_cast hk40)).contDiffAt (hUy.mem_nhds (hIccUy hy))
      have hAtG : ContDiffAt ℝ k (fun z => G (s_t, z) + sgn * (12 * θ)) y :=
        (hGsCD.of_le (by exact_mod_cast hk40)).contDiffAt (hVyOpen.mem_nhds (hVySub hy))
      rw [iteratedDeriv_add hAtg (((curvatureWallCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).mul (hAtG.sub hAtg)),
        hLeibPt k ((curvatureWallCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
          ((hGsCD.of_le (by exact_mod_cast hk40)).sub ((hgsCD.of_le (by exact_mod_cast hk40)).mono fun _ hz => hz.1)) y (hVySub hy)]
      have hTerm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
          |(k.choose i : ℝ) * iteratedDeriv i curvatureWallCutoff y *
            iteratedDeriv (k - i) (fun z => (G (s_t, z) + sgn * (12 * θ)) - g_s z) y| ≤
            (k.choose i : ℝ) * C_w * (B_g + M_G + 1) * L ^ (k - 1) := by
        have hiLe : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : |iteratedDeriv i curvatureWallCutoff y| ≤ C_w := hCwBd i (hiLe.trans hk40) y
        have h2 : |iteratedDeriv (k - i) (fun z => (G (s_t, z) + sgn * (12 * θ)) - g_s z) y| ≤
            (B_g + M_G + 1) * L ^ (k - 1) := by
          by_cases hki : k - i = 0
          · rw [hki, iteratedDeriv_zero]
            have hL1p : 1 ≤ L ^ (k - 1) := one_le_pow₀ hL1
            exact (hD0 y hy).trans (h13θLe1.trans (by nlinarith [hBg, hMG, hL1p]))
          · have hAtH' : ContDiffAt ℝ ((k - i : ℕ) : WithTop ℕ∞) (fun z => G (s_t, z) + sgn * (12 * θ)) y :=
              (hGsCD.of_le (by norm_cast; omega)).contDiffAt (hVyOpen.mem_nhds (hVySub hy))
            have hAtg' : ContDiffAt ℝ ((k - i : ℕ) : WithTop ℕ∞) g_s y :=
              (hgsCD.of_le (by norm_cast; omega)).contDiffAt (hUy.mem_nhds (hIccUy hy))
            rw [show (fun z => (G (s_t, z) + sgn * (12 * θ)) - g_s z) = (fun z => G (s_t, z) + sgn * (12 * θ)) - g_s from rfl,
              iteratedDeriv_sub (n := k - i) hAtH' hAtg']
            have hPow : L ^ (k - i - 1) ≤ L ^ (k - 1) := pow_le_pow_right₀ hL1 (by omega)
            calc _ ≤ M_G * L ^ (k - i - 1) + B_g * L ^ (k - i - 1) :=
                  (abs_sub _ _).trans (add_le_add (hGsD (k - i) (by omega) (by omega) y hy) (hgsD (k - i) (by omega) (by omega) y hy))
              _ = (M_G + B_g) * L ^ (k - i - 1) := by ring
              _ ≤ (B_g + M_G + 1) * L ^ (k - 1) := mul_le_mul (by linarith) hPow (by positivity) (by linarith)
        calc _ ≤ (k.choose i : ℝ) * C_w * ((B_g + M_G + 1) * L ^ (k - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (abs_nonneg _) (by positivity)
          _ = (k.choose i : ℝ) * C_w * (B_g + M_G + 1) * L ^ (k - 1) := by ring
      have hSumBd : |∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i curvatureWallCutoff y *
          iteratedDeriv (k - i) (fun z => (G (s_t, z) + sgn * (12 * θ)) - g_s z) y| ≤
          (2 : ℝ) ^ (40 : ℕ) * C_w * (B_g + M_G + 1) * L ^ (k - 1) := by
        calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C_w * (B_g + M_G + 1) * L ^ (k - 1) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hTerm)
          _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * C_w * (B_g + M_G + 1) * L ^ (k - 1) := by simp only [← Finset.sum_mul]
          _ = (2 : ℝ) ^ k * C_w * (B_g + M_G + 1) * L ^ (k - 1) := by
              have hBin : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by exact_mod_cast Nat.sum_range_choose k
              rw [hBin]
          _ ≤ (2 : ℝ) ^ (40 : ℕ) * C_w * (B_g + M_G + 1) * L ^ (k - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hk40) (by positivity)) (by positivity)) (by positivity)
      calc _ ≤ B_g * L ^ (k - 1) + (2 : ℝ) ^ (40 : ℕ) * C_w * (B_g + M_G + 1) * L ^ (k - 1) :=
            (abs_add_le _ _).trans (add_le_add (hgsD k hk1 hk40 y hy) hSumBd)
        _ = B_g_bar * L ^ (k - 1) := by dsimp only [B_g_bar]; ring
    have hbCloseB (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
        |b_L y - (G (-w_t, y) + sgn * (12 * θ))| ≤ 13 * θ ∧
        |b_R y - (G (w_t, y) + sgn * (12 * θ))| ≤ 13 * θ := by
      have hχ := curvatureWallCutoff_mem_Icc y
      have h1 : b_L y - (G (-w_t, y) + sgn * (12 * θ)) = -(1 - curvatureWallCutoff y) * ((G (-w_t, y) + sgn * (12 * θ)) - g_L y) := by
        dsimp only [b_L]; ring
      have h2 : b_R y - (G (w_t, y) + sgn * (12 * θ)) = -(1 - curvatureWallCutoff y) * ((G (w_t, y) + sgn * (12 * θ)) - g_R y) := by
        dsimp only [b_R]; ring
      rw [h1, h2, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith [hχ.2] : 0 ≤ 1 - curvatureWallCutoff y)]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) (by linarith [hχ.1])).trans (hDiff0L y hy),
             (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hχ.1])).trans (hDiff0R y hy)⟩
    have hbDerivB (k : ℕ) (hk1 : 1 ≤ k) (hk40 : k ≤ 40) (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
        |iteratedDeriv k b_L y| ≤ B_g_bar * L ^ (k - 1) ∧ |iteratedDeriv k b_R y| ≤ B_g_bar * L ^ (k - 1) :=
      ⟨hBlendPt (-w_t) g_L hgLCD hGLCD (fun j hj1 hj40 z hz => (hgDeriv j hj1 hj40 z hz).1) hGLD hDiff0L k hk1 hk40 y hy,
       hBlendPt w_t g_R hgRCD hGRCD (fun j hj1 hj40 z hz => (hgDeriv j hj1 hj40 z hz).2) hGRD hDiff0R k hk1 hk40 y hy⟩
    -- Solve for `H` on `R_54` with `c_shift = sgn * (12 * θ)` and `U_b = V_y`!
    obtain ⟨H, hHCont, hHCD2, hHPDE, hHSide, _, hHClose, hHGrad, hHCD36, hHNorm36, _⟩ :=
      hSolve54 (sgn * (12 * θ)) (13 * θ) (by positivity) le_rfl V_y hVyOpen hVySub b_L b_R hbLCD hbRCD hbCloseB hbDerivB
    have hSub15R54 : S_1516 ⊆ R_54 := Set.prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))
    have hSub15Op : Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16) ⊆ R_54_open :=
      Set.prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
    -- Oscillation bound `|G p - G (0, 0)| ≤ M_t / 2 + 5` on `R_54` via 2-segment MVT!
    have hGOsc (p : ℝ × ℝ) (hp : p ∈ R_54) : |G p - G (0, 0)| ≤ M_t / 2 + 5 := by
      have hSegT : |G (p.1, 0) - G (0, 0)| ≤ M_t / 2 := by
        have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => G (t, 0))
          (f' := fun t : ℝ => fderiv ℝ G (t, 0) (1, 0)) (C := M_t)
          (fun t ht => by
            have hLine : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t 0)
            have hD := (((hGCD.of_le (m := 1) (by norm_num)).contDiffAt (hΩG.mem_nhds (hR54Sub ⟨ht, by norm_num⟩))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hLine
            change HasDerivAt (fun s : ℝ => G (s, 0)) (fderiv ℝ G (t, 0) (1, 0)) t at hD
            exact hD.hasDerivWithinAt)
          (fun t ht => by rw [Real.norm_eq_abs]; exact hGMt (t, 0) ⟨ht, by norm_num⟩)
          (convex_Icc (-w_t) w_t) (show (0 : ℝ) ∈ Icc (-w_t) w_t from ⟨by linarith [hwtPos], by linarith [hwtPos]⟩) hp.1
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hLip
        have hp1 : |p.1| ≤ 1 / 2 := by
          have hwtLe : w_t ≤ 1 / 2 := by dsimp only [w_t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact abs_le.mpr ⟨by linarith [hp.1.1, hwtLe], by linarith [hp.1.2, hwtLe]⟩
        exact hLip.trans (by nlinarith [hMt, hp1])
      have hSegY : |G p - G (p.1, 0)| ≤ 5 := by
        have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y : ℝ => G (p.1, y))
          (f' := fun y : ℝ => inverseHeightPartialY G (p.1, y)) (C := 4)
          (fun y hy => by
            have hInR54 : (p.1, y) ∈ R_54 := ⟨hp.1, hy⟩
            have hCD : ContDiffAt ℝ 1 (fun z : ℝ => G (p.1, z)) y :=
              ((hGCD.of_le (m := 1) (by norm_num)).contDiffAt (hΩG.mem_nhds (hR54Sub hInR54))).comp y
                (contDiffAt_const.prodMk contDiffAt_id)
            exact (hCD.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt)
          (fun y hy => by
            rw [Real.norm_eq_abs]
            have hSl := hGSlope (p.1, y) (hR54Sub ⟨hp.1, hy⟩)
            rw [← abs_neg, abs_of_pos (by linarith [hSl.1])]; exact hSl.2)
          (convex_Icc (-(5 / 4 : ℝ)) (5 / 4)) (show (0 : ℝ) ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) by norm_num) hp.2
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hLip
        have hp2 : |p.2| ≤ 5 / 4 := abs_le.mpr hp.2
        exact hLip.trans (by linarith)
      have hTri : |G p - G (0, 0)| ≤ |G p - G (p.1, 0)| + |G (p.1, 0) - G (0, 0)| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (G p - G (p.1, 0)) (G (p.1, 0) - G (0, 0))
      linarith only [hTri, hSegT, hSegY]
    have hHOsc (p : ℝ × ℝ) (hp : p ∈ R_54) : |H p - G (0, 0)| ≤ B_forg := by
      have h1 := hHClose p hp
      have h2 := hGOsc p hp
      have hEq : H p - G (0, 0) = (H p - (G p + sgn * (12 * θ))) + (G p - G (0, 0)) + sgn * (12 * θ) := by ring
      rw [hEq]
      have hT1 := abs_add_le ((H p - (G p + sgn * (12 * θ))) + (G p - G (0, 0))) (sgn * (12 * θ))
      have hT2 := abs_add_le (H p - (G p + sgn * (12 * θ))) (G p - G (0, 0))
      have hSgn12 : |sgn * (12 * θ)| ≤ 12 := by
        rw [abs_mul, hsgnAbs, one_mul, abs_of_pos (by positivity)]; linarith [hθLe1]
      have hB1 : M_t + 60 ≤ B_forg := le_max_left _ _
      linarith only [hT1, hT2, h1, h2, hSgn12, h13θLe1, hMt, hB1]
    have hFOsc (p : ℝ × ℝ) (hp : p ∈ R_54) : |F p - G (0, 0)| ≤ B_forg := by
      have h1 := hFClose p hp
      have h2 := hGOsc p hp
      have hTri : |F p - G (0, 0)| ≤ |F p - G p| + |G p - G (0, 0)| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (F p - G p) (G p - G (0, 0))
      have hB1 : M_t + 60 ≤ B_forg := le_max_left _ _
      linarith only [hTri, h1, h2, hθLe1, hMt, hB1]
    have hGsOsc (p : ℝ × ℝ) (hp : p ∈ R_54) : |G p + sgn * (12 * θ) - G (0, 0)| ≤ B_forg := by
      have h2 := hGOsc p hp
      have hSgn12 : |sgn * (12 * θ)| ≤ 12 := by
        rw [abs_mul, hsgnAbs, one_mul, abs_of_pos (by positivity)]; linarith [hθLe1]
      have hTri : |(G p - G (0, 0)) + sgn * (12 * θ)| ≤ |G p - G (0, 0)| + |sgn * (12 * θ)| := abs_add_le _ _
      rw [show G p + sgn * (12 * θ) - G (0, 0) = (G p - G (0, 0)) + sgn * (12 * θ) by ring]
      have hB1 : M_t + 60 ≤ B_forg := le_max_left _ _
      linarith only [hTri, h2, hSgn12, hMt, hB1]
    -- Helper: convert any `c_f ∈ {c_f0, c_fw}` forgetting bound at `((3/4) * L_eff)` (with `L / 12 ≤ L_eff`) to `c_bar`!
    have hExpConv (c_f L_eff : ℝ) (hcfPos : 0 < c_f) (hcfGe : min c_f0 c_fw ≤ c_f) (hLeffGe : L / 12 ≤ L_eff) :
        c_f⁻¹ * Real.exp (-c_f * ((3 / 4 : ℝ) * L_eff) ^ ((1 : ℝ) / 8)) ≤
          c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) := by
      have hPow16Le1 : ((1 / 16 : ℝ) ^ ((1 : ℝ) / 8)) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      have hcbarLe : c_bar ≤ c_f * ((1 / 16 : ℝ) ^ ((1 : ℝ) / 8)) := by
        refine (min_le_left _ _).trans ?_
        exact mul_le_mul_of_nonneg_right hcfGe (by positivity)
      have hcbarLeCf : c_bar ≤ c_f := hcbarLe.trans (mul_le_of_le_one_right hcfPos.le hPow16Le1)
      have hInvLe : c_f⁻¹ ≤ c_bar⁻¹ := inv_anti₀ hcbarPos hcbarLeCf
      have hProdGe : (1 / 16 : ℝ) * L ≤ (3 / 4 : ℝ) * L_eff := by linarith
      have hPowGe : ((1 / 16 : ℝ) ^ ((1 : ℝ) / 8)) * L ^ ((1 : ℝ) / 8) ≤ ((3 / 4 : ℝ) * L_eff) ^ ((1 : ℝ) / 8) := by
        rw [← Real.mul_rpow (by norm_num) hLPos.le]
        exact Real.rpow_le_rpow (by positivity) hProdGe (by norm_num)
      have hExpArg : -c_f * ((3 / 4 : ℝ) * L_eff) ^ ((1 : ℝ) / 8) ≤ -c_bar * L ^ ((1 : ℝ) / 8) := by
        have h1 : c_bar * L ^ ((1 : ℝ) / 8) ≤ c_f * (((1 / 16 : ℝ) ^ ((1 : ℝ) / 8)) * L ^ ((1 : ℝ) / 8)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcbarLe (by positivity)
        have h2 : c_f * (((1 / 16 : ℝ) ^ ((1 : ℝ) / 8)) * L ^ ((1 : ℝ) / 8)) ≤ c_f * ((3 / 4 : ℝ) * L_eff) ^ ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hPowGe hcfPos.le
        linarith
      exact mul_le_mul hInvLe (Real.exp_le_exp.mpr hExpArg) (Real.exp_pos _).le (by positivity)
    -- Wall forgetting on `y = e * (7 / 8)` (`e = ±1`) via `hForgW` at `L_wall = L / 12 ≥ 1`:
    have hWallBound (e : ℝ) (he : e = 1 ∨ e = -1) (t : ℝ) (ht : t ∈ Icc (-w_t) w_t) :
        |H (t, e * (7 / 8 : ℝ)) - (G (t, e * (7 / 8 : ℝ)) + sgn * (12 * θ))| ≤
          c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) := by
      let L_wall : ℝ := L / 12
      have hLwall1 : 1 ≤ L_wall := by dsimp only [L_wall]; linarith
      let w_wall : ℝ := 1 / (2 * L_wall)
      let S_wall : Set (ℝ × ℝ) := Icc (-w_wall) w_wall ×ˢ Icc (-(3 / 4 : ℝ)) (3 / 4)
      let S_wall_op : Set (ℝ × ℝ) := Ioo (-w_wall) w_wall ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4)
      let Ψ (q : ℝ × ℝ) : ℝ × ℝ := ((1 / 12 : ℝ) * q.1, e * (7 / 8 : ℝ) + (1 / 12 : ℝ) * q.2)
      let H_w (q : ℝ × ℝ) : ℝ := 12 * (H (Ψ q) - G (0, 0))
      let G_w (q : ℝ × ℝ) : ℝ := 12 * (G (Ψ q) + sgn * (12 * θ) - G (0, 0))
      have h12w : (1 / 12 : ℝ) * w_wall = w_t := by dsimp only [w_wall, L_wall, w_t]; field_simp [hLPos.ne']
      have hΨMapsCl : MapsTo Ψ S_wall S_1516 := fun q hq => by
        dsimp only [Ψ, S_1516]
        refine ⟨⟨by nlinarith [hq.1.1, h12w], by nlinarith [hq.1.2, h12w]⟩, ?_⟩
        rcases he with rfl | rfl <;> constructor <;> linarith [hq.2.1, hq.2.2]
      have hΨMapsOp : MapsTo Ψ S_wall_op R_54_open := fun q hq => by
        dsimp only [Ψ, R_54_open]
        refine ⟨⟨by nlinarith [hq.1.1, h12w], by nlinarith [hq.1.2, h12w]⟩, ?_⟩
        rcases he with rfl | rfl <;> constructor <;> linarith [hq.2.1, hq.2.2]
      have hΨGe13 (q : ℝ × ℝ) (hq : q ∈ S_wall) : 13 / 16 ≤ |(Ψ q).2| := by
        dsimp only [Ψ]
        rcases he with rfl | rfl
        · rw [abs_of_nonneg (by linarith [hq.2.1])]; linarith [hq.2.1]
        · rw [abs_of_neg (by linarith [hq.2.2])]; linarith [hq.2.2]
      have hΨCD : ContDiff ℝ 2 Ψ :=
        (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
      have hSubCD (H0 : ℝ × ℝ → ℝ) (c0 : ℝ) (h0 : ContDiffOn ℝ 2 H0 R_54_open) (q : ℝ × ℝ) (hq : q ∈ S_wall_op) :
          let Hw := fun r => 12 * (H0 (Ψ r) + c0)
          inverseHeightPartialY Hw q = inverseHeightPartialY H0 (Ψ q) ∧
          inverseHeightSecondT Hw q = (1 / 12 : ℝ) * inverseHeightSecondT H0 (Ψ q) ∧
          inverseHeightSecondY Hw q = (1 / 12 : ℝ) * inverseHeightSecondY H0 (Ψ q) := by
        intro Hw
        have hDer := inverseHeight_rescale_derivs (isOpen_Ioo.prod isOpen_Ioo) (isOpen_Ioo.prod isOpen_Ioo)
          (t₀ := 0) (y₀ := e * (7 / 8 : ℝ)) (s := 1 / 12) (by norm_num)
          (fun r hr => by simpa only [zero_add] using hΨMapsOp hr) (h0.add (contDiffOn_const (c := c0))) q hq
        have hEqHw : (fun r => (1 / 12 : ℝ)⁻¹ * (H0 (0 + (1 / 12 : ℝ) * r.1, e * (7 / 8 : ℝ) + (1 / 12 : ℝ) * r.2) + c0)) = Hw := by
          funext r; dsimp only [Hw, Ψ]; norm_num
        dsimp only at hDer
        rw [hEqHw] at hDer
        have hPt : (0 + (1 / 12 : ℝ) * q.1, e * (7 / 8 : ℝ) + (1 / 12 : ℝ) * q.2) = Ψ q := by dsimp only [Ψ]; ext <;> ring
        rw [hPt] at hDer
        have hAddY : inverseHeightPartialY (fun r => H0 r + c0) (Ψ q) = inverseHeightPartialY H0 (Ψ q) := deriv_add_const _
        have hAddTT : inverseHeightSecondT (fun r => H0 r + c0) (Ψ q) = inverseHeightSecondT H0 (Ψ q) := by
          unfold inverseHeightSecondT
          rw [show deriv (fun r => H0 (r, (Ψ q).2) + c0) = deriv (fun r => H0 (r, (Ψ q).2)) from by ext r; exact deriv_add_const _]
        have hAddYY : inverseHeightSecondY (fun r => H0 r + c0) (Ψ q) = inverseHeightSecondY H0 (Ψ q) := by
          unfold inverseHeightSecondY
          rw [show deriv (fun r => H0 ((Ψ q).1, r) + c0) = deriv (fun r => H0 ((Ψ q).1, r)) from by ext r; exact deriv_add_const _]
        exact ⟨hDer.1.trans hAddY, hDer.2.1.trans (congrArg _ hAddTT), hDer.2.2.1.trans (congrArg _ hAddYY)⟩
      have hG2Op : ContDiffOn ℝ 2 G R_54_open :=
        (hGCD.of_le (by norm_num)).mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self |>.trans hR54Sub)
      have hHwEq : H_w = fun r => 12 * (H (Ψ r) + (-G (0, 0))) := by funext r; dsimp only [H_w]; ring
      have hGwEq : G_w = fun r => 12 * (G (Ψ r) + (sgn * (12 * θ) - G (0, 0))) := by funext r; dsimp only [G_w]; ring
      have hq₀In : (12 * t, (0 : ℝ)) ∈ Icc (-w_wall) w_wall ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨⟨by nlinarith [ht.1, h12w], by nlinarith [ht.2, h12w]⟩, by norm_num⟩
      have hBnd := hForgW hLwall1 (F := H_w) (G := G_w)
        (continuousOn_const.mul ((hHCont.comp hΨCD.continuous.continuousOn (hΨMapsCl.mono_right hSub15R54)).sub continuousOn_const))
        (continuousOn_const.mul ((((hGCD.continuousOn.mono hR54Sub).comp hΨCD.continuous.continuousOn (hΨMapsCl.mono_right hSub15R54)).add continuousOn_const).sub continuousOn_const))
        (contDiffOn_const.mul ((hHCD2.comp hΨCD.contDiffOn hΨMapsOp).sub contDiffOn_const))
        (contDiffOn_const.mul (((hG2Op.comp hΨCD.contDiffOn hΨMapsOp).add contDiffOn_const).sub contDiffOn_const))
        (fun q hq => by
          rw [hHwEq]; have ⟨h1, h2, h3⟩ := hSubCD H (-G (0, 0)) hHCD2 q hq
          dsimp only [SatisfiesInverseHeightEquation] at *; rw [h1, h2, h3]
          linear_combination (1 / 12 : ℝ) * hHPDE (Ψ q) (hΨMapsOp hq))
        (fun q hq => by
          rw [hGwEq]; have ⟨h1, h2, h3⟩ := hSubCD G (sgn * (12 * θ) - G (0, 0)) hG2Op q hq
          dsimp only [SatisfiesInverseHeightEquation] at *; rw [h1, h2, h3]
          linear_combination (1 / 12 : ℝ) * hGPDE (Ψ q) (hR54Sub (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hΨMapsOp hq))))
        (fun q hq => by
          rw [hHwEq, (hSubCD H (-G (0, 0)) hHCD2 q hq).1]
          linarith [(hHGrad (Ψ q) (hΨMapsOp hq)).1])
        (fun q hq => by
          rw [hGwEq, (hSubCD G (sgn * (12 * θ) - G (0, 0)) hG2Op q hq).1]
          linarith [(hGSlope (Ψ q) (hR54Sub (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hΨMapsOp hq)))).1])
        (fun q hq => by
          rw [hGwEq, (hSubCD G (sgn * (12 * θ) - G (0, 0)) hG2Op q hq).2.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
          have h1 := hGyy (Ψ q) (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hΨMapsOp hq))
          have hB2 : M_yy ≤ B_forg := le_trans (by linarith [show (0 : ℝ) ≤ K_s2 by dsimp only [K_s2, K_s1]; positivity]) (le_max_right _ _)
          linarith)
        (fun q hq => by
          dsimp only [H_w]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
          exact mul_le_mul_of_nonneg_left (hHOsc (Ψ q) (hSub15R54 (hΨMapsCl hq))) (by norm_num))
        (fun q hq => by
          dsimp only [G_w]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
          exact mul_le_mul_of_nonneg_left (hGsOsc (Ψ q) (hSub15R54 (hΨMapsCl hq))) (by norm_num))
        (fun q hq hSide => by
          dsimp only [H_w, G_w]; congr 1; congr 1
          have hy1 : (Ψ q).2 ∈ Icc (-1 : ℝ) 1 :=
            ⟨by linarith [(hΨMapsCl hq).2.1], by linarith [(hΨMapsCl hq).2.2]⟩
          have hχ1 : curvatureWallCutoff (Ψ q).2 = 1 := curvatureWallCutoff_eq_one (hΨGe13 q hq)
          rcases hSide with hL' | hR'
          · have hq1 : (Ψ q).1 = -w_t := by dsimp only [Ψ]; rw [hL']; linarith [h12w]
            rw [show Ψ q = (-w_t, (Ψ q).2) by ext; exact hq1; rfl, (hHSide (Ψ q).2 hy1).1]
            dsimp only [b_L]; rw [hχ1]; ring
          · have hq1 : (Ψ q).1 = w_t := by dsimp only [Ψ]; rw [hR']; exact h12w
            rw [show Ψ q = (w_t, (Ψ q).2) by ext; exact hq1; rfl, (hHSide (Ψ q).2 hy1).2]
            dsimp only [b_R]; rw [hχ1]; ring)
        (12 * t, 0) hq₀In
      have hΨq₀ : Ψ (12 * t, 0) = (t, e * (7 / 8 : ℝ)) := by dsimp only [Ψ]; ext <;> ring
      have hDiff12 : |H_w (12 * t, 0) - G_w (12 * t, 0)| =
          12 * |H (t, e * (7 / 8 : ℝ)) - (G (t, e * (7 / 8 : ℝ)) + sgn * (12 * θ))| := by
        dsimp only [H_w, G_w]; rw [hΨq₀, show 12 * (H (t, e * (7 / 8 : ℝ)) - G (0, 0)) -
          12 * (G (t, e * (7 / 8 : ℝ)) + sgn * (12 * θ) - G (0, 0)) =
          12 * (H (t, e * (7 / 8 : ℝ)) - (G (t, e * (7 / 8 : ℝ)) + sgn * (12 * θ))) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      rw [hDiff12] at hBnd
      have hLe : |H (t, e * (7 / 8 : ℝ)) - (G (t, e * (7 / 8 : ℝ)) + sgn * (12 * θ))| ≤
          c_fw⁻¹ * Real.exp (-c_fw * ((3 / 4 : ℝ) * L_wall) ^ ((1 : ℝ) / 8)) := by
        have hPos : 0 < c_fw⁻¹ * Real.exp (-c_fw * ((3 / 4 : ℝ) * L_wall) ^ ((1 : ℝ) / 8)) := by positivity
        linarith only [hBnd, hPos]
      exact hLe.trans (hExpConv c_fw L_wall hcfwPos (min_le_right _ _) le_rfl)
    -- Middle-strip forgetting on `[-w_t, w_t] × [-3/4, 3/4]` via `hForg`:
    have hMidBound (p : ℝ × ℝ) (hp : p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
        |H p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) := by
      let H_0 (q : ℝ × ℝ) : ℝ := H q - G (0, 0)
      let F_0 (q : ℝ × ℝ) : ℝ := F q - G (0, 0)
      have hSub34 : Icc (-w_t) w_t ×ˢ Icc (-(3 / 4 : ℝ)) (3 / 4) ⊆ R_54 :=
        Set.prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))
      have hSub34Op : Ioo (-w_t) w_t ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4) ⊆ R_54_open :=
        Set.prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
      have hSubDer (H0 : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
          inverseHeightPartialY (fun r => H0 r - G (0, 0)) q = inverseHeightPartialY H0 q ∧
          inverseHeightSecondT (fun r => H0 r - G (0, 0)) q = inverseHeightSecondT H0 q ∧
          inverseHeightSecondY (fun r => H0 r - G (0, 0)) q = inverseHeightSecondY H0 q := by
        refine ⟨deriv_sub_const _, ?_, ?_⟩
        · unfold inverseHeightSecondT
          rw [show deriv (fun r => H0 (r, q.2) - G (0, 0)) = deriv (fun r => H0 (r, q.2)) from by ext r; exact deriv_sub_const _]
        · unfold inverseHeightSecondY
          rw [show deriv (fun r => H0 (q.1, r) - G (0, 0)) = deriv (fun r => H0 (q.1, r)) from by ext r; exact deriv_sub_const _]
      have hBnd := hForg hL1 (F := H_0) (G := F_0)
        ((hHCont.mono hSub34).sub continuousOn_const)
        ((hFCont.mono hSub34).sub continuousOn_const)
        ((hHCD2.mono hSub34Op).sub contDiffOn_const)
        ((hFCD2.mono hSub34Op).sub contDiffOn_const)
        (fun q hq => by
          dsimp only [SatisfiesInverseHeightEquation, H_0] at *
          rw [(hSubDer H q).1, (hSubDer H q).2.1, (hSubDer H q).2.2]; exact hHPDE q (hSub34Op hq))
        (fun q hq => by
          dsimp only [SatisfiesInverseHeightEquation, F_0] at *
          rw [(hSubDer F q).1, (hSubDer F q).2.1, (hSubDer F q).2.2]; exact hFPDE q (hSub34Op hq))
        (fun q hq => by dsimp only [H_0]; rw [(hSubDer H q).1]; linarith [(hHGrad q (hSub34Op hq)).1])
        (fun q hq => by dsimp only [F_0]; rw [(hSubDer F q).1]; linarith [(hFGrad q (hSub34Op hq)).1])
        (fun q hq => by
          dsimp only [F_0]; rw [(hSubDer F q).2.2]
          exact (hFyyStrip q hq).trans (le_trans (by linarith) (le_max_right _ _)))
        (fun q hq => hHOsc q (hSub34 hq))
        (fun q hq => hFOsc q (hSub34 hq))
        (fun q hq hSide => by
          dsimp only [H_0, F_0]; congr 1
          have hy1 : q.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
          have hχ0 : curvatureWallCutoff q.2 = 0 := curvatureWallCutoff_eq_zero hq.2
          rcases hSide with hL' | hR'
          · rw [show q = (-w_t, q.2) by ext; exact hL'; rfl, (hHSide q.2 hy1).1, (hFSide q.2 hy1).1]
            dsimp only [b_L]; rw [hχ0]; ring
          · rw [show q = (w_t, q.2) by ext; exact hR'; rfl, (hHSide q.2 hy1).2, (hFSide q.2 hy1).2]
            dsimp only [b_R]; rw [hχ0]; ring)
        p hp
      have hEqDiff : H_0 p - F_0 p = H p - F p := by dsimp only [H_0, F_0]; ring
      rw [hEqDiff] at hBnd
      exact hBnd.trans (hExpConv c_f0 L hcf0Pos (min_le_left _ _) (by linarith))
    refine ⟨H, hHCont.mono hSub15R54, hHCD36,
      fun p hp => hHPDE p (hSub15Op hp),
      fun p hp => ⟨(hHGrad p (hSub15Op hp)).1, (hHGrad p (hSub15Op hp)).2.1⟩,
      hHNorm36, ?_, fun t ht => ?_, hMidBound⟩
    · intro y hy
      have hy1 : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hy54 : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hχ := curvatureWallCutoff_mem_Icc y
      have hsgnSq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      constructor
      · rw [(hHSide y hy1).1]
        have hAlg : sgn * (g_L y - b_L y) = curvatureWallCutoff y * (sgn * (g_L y - G (-w_t, y)) - 12 * θ) := by
          dsimp only [b_L]; linear_combination -12 * θ * curvatureWallCutoff y * hsgnSq
        rw [hAlg]
        have hNeg : sgn * (g_L y - G (-w_t, y)) - 12 * θ ≤ 0 := by
          have h1 : sgn * (g_L y - G (-w_t, y)) ≤ θ :=
            (le_abs_self _).trans (by rw [abs_mul, hsgnAbs, one_mul]; exact (hgClose y hy54).1)
          linarith [hθPos]
        exact mul_nonpos_of_nonneg_of_nonpos hχ.1 hNeg
      · rw [(hHSide y hy1).2]
        have hAlg : sgn * (g_R y - b_R y) = curvatureWallCutoff y * (sgn * (g_R y - G (w_t, y)) - 12 * θ) := by
          dsimp only [b_R]; linear_combination -12 * θ * curvatureWallCutoff y * hsgnSq
        rw [hAlg]
        have hNeg : sgn * (g_R y - G (w_t, y)) - 12 * θ ≤ 0 := by
          have h1 : sgn * (g_R y - G (w_t, y)) ≤ θ :=
            (le_abs_self _).trans (by rw [abs_mul, hsgnAbs, one_mul]; exact (hgClose y hy54).2)
          linarith [hθPos]
        exact mul_nonpos_of_nonneg_of_nonpos hχ.1 hNeg
    · exact ⟨by simpa only [neg_one_mul] using hWallBound (-1) (Or.inr rfl) t ht,
             by simpa only [one_mul] using hWallBound 1 (Or.inl rfl) t ht⟩
  -- Instantiate `F_up` (`sgn = 1`) and `F_lo` (`sgn = -1`) and assemble all conclusions!
  obtain ⟨F_up, hUpCont, hUpCD36, hUpPDE, hUpSlope, hUpNorm, hUpSide, hUpWall, hUpMid⟩ :=
    hSignedBarrier 1 (Or.inl rfl)
  obtain ⟨F_lo, hLoCont, hLoCD36, hLoPDE, hLoSlope, hLoNorm, hLoSide, hLoWall, hLoMid⟩ :=
    hSignedBarrier (-1) (Or.inr rfl)
  refine ⟨F, F_up, F_lo, hFCont, hFCD2, hFPDE, hFClose, hFGrad, hFCD40Int, hFNorm40Int,
    fun p hp => let h := hFIntDiff p hp; ⟨h.1, h.2.1,
      h.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg L)) hθPos.le),
      h.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg L)) hθPos.le)⟩,
    fun t ht => (hFD2Center t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L)) hθPos.le),
    hUpCont, hUpCD36, hUpPDE, hUpSlope, hUpNorm,
    fun y hy => ⟨by linarith [(hUpSide y hy).1], by linarith [(hUpSide y hy).2]⟩,
    fun t ht => ⟨by have h := (abs_le.mp (hUpWall t ht).1).1; simp only [one_mul] at h; linarith,
                 by have h := (abs_le.mp (hUpWall t ht).2).1; simp only [one_mul] at h; linarith⟩,
    hUpMid,
    hLoCont, hLoCD36, hLoPDE, hLoSlope, hLoNorm,
    fun y hy => ⟨by linarith [(hLoSide y hy).1], by linarith [(hLoSide y hy).2]⟩,
    fun t ht => ⟨by have h := (abs_le.mp (hLoWall t ht).1).2; simp only [neg_one_mul] at h; linarith,
                 by have h := (abs_le.mp (hLoWall t ht).2).2; simp only [neg_one_mul] at h; linarith⟩,
    hLoMid⟩

/-! ### Part 4: Finite `ε`-Net of Spatial Profiles, Zoomed Profiles, & Zoomed Airy Reference -/

/-- **Finite `ε`-Net of Bounded Spatial Profiles:**
For any `m : ℕ`, `B, R : ℝ`, and `ε > 0`, there exists a finite set `Net : Finset (Fin (m+1) → ℝ)`
of actual `spatialProfileVectors m B` points covering `spatialProfileVectors m B ∩ closedBall 0 R`
to sup-norm accuracy `< ε`. -/
theorem exists_spatialProfile_finite_net (m : ℕ) (B R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Net : Finset (Fin (m + 1) → ℝ),
      (∀ u ∈ Net, u ∈ spatialProfileVectors m B) ∧
      ∀ v ∈ spatialProfileVectors m B, (∀ i : Fin (m + 1), |v i| ≤ R) →
        ∃ u ∈ Net, ∀ i : Fin (m + 1), |v i - u i| < ε := by
  let S : Set (Fin (m + 1) → ℝ) := spatialProfileVectors m B ∩ Metric.closedBall (0 : Fin (m + 1) → ℝ) (max 0 R)
  have hTB : TotallyBounded S := (isCompact_closedBall (0 : Fin (m + 1) → ℝ) (max 0 R)).totallyBounded.subset Set.inter_subset_right
  obtain ⟨t, htFin, htCov⟩ := Metric.totallyBounded_iff.mp hTB (ε / 2) (half_pos hε)
  classical
  let tGood : Finset (Fin (m + 1) → ℝ) := htFin.toFinset.filter fun y => (S ∩ Metric.ball y (ε / 2)).Nonempty
  let pick (y : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
    if h : (S ∩ Metric.ball y (ε / 2)).Nonempty then h.choose else 0
  let Net : Finset (Fin (m + 1) → ℝ) := tGood.image pick
  refine ⟨Net, fun u hu => ?_, fun v hv hvR => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    have hNE : (S ∩ Metric.ball y (ε / 2)).Nonempty := (Finset.mem_filter.mp hy).2
    dsimp only [pick]; rw [dif_pos hNE]
    exact hNE.choose_spec.1.1
  · have hvS : v ∈ S := by
      refine ⟨hv, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_pi_le_iff (le_max_left 0 R)]
      intro i; simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using (hvR i).trans (le_max_right 0 R)
    obtain ⟨y, hyt, hvy⟩ := Set.mem_iUnion₂.mp (htCov hvS)
    have hNE : (S ∩ Metric.ball y (ε / 2)).Nonempty := ⟨v, hvS, hvy⟩
    have hyGood : y ∈ tGood := Finset.mem_filter.mpr ⟨htFin.mem_toFinset.mpr hyt, hNE⟩
    refine ⟨pick y, Finset.mem_image.mpr ⟨y, hyGood, rfl⟩, fun i => ?_⟩
    have huBall : pick y ∈ Metric.ball y (ε / 2) := by
      dsimp only [pick]; rw [dif_pos hNE]; exact hNE.choose_spec.2
    have hDist : dist v (pick y) < ε := by
      calc dist v (pick y) ≤ dist v y + dist y (pick y) := dist_triangle _ _ _
        _ = dist v y + dist (pick y) y := by rw [dist_comm y (pick y)]
        _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hvy) (Metric.mem_ball.mp huBall)
        _ = ε := add_halves ε
    have hPi := (dist_pi_lt_iff hε).mp hDist i
    simpa only [Real.dist_eq] using hPi

/-- Zooming a `spatialProfileClass B g` profile around `x₀ ∈ [1/3, 2/3]` at scale `w ∈ (0, 1/4]`
produces a `C⁴⁰` function on an open set `U_y ⊇ [-5/4, 5/4]` with `k`-th derivatives bounded by `B`. -/
theorem spatialProfileClass_zoom_contDiffOn {B x₀ w : ℝ} (hB : 0 ≤ B)
    (hx₀ : x₀ ∈ Icc (1 / 3 : ℝ) (2 / 3)) (hwPos : 0 < w) (hwLe : w ≤ 1 / 4)
    {g : ℝ → ℝ} (hg : spatialProfileClass B g) :
    let U_y : Set ℝ := (fun y : ℝ => x₀ + w * y) ⁻¹' Ioo (0 : ℝ) 1
    let g_z (y : ℝ) : ℝ := w⁻¹ * g (x₀ + w * y)
    IsOpen U_y ∧ Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ U_y ∧
    ContDiffOn ℝ 40 g_z U_y ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
      |iteratedDeriv k g_z y| ≤ B := by
  intro U_y g_z
  have hAffCont : Continuous (fun y : ℝ => x₀ + w * y) := continuous_const.add (continuous_const.mul continuous_id)
  have hUyOpen : IsOpen U_y := isOpen_Ioo.preimage hAffCont
  have hUySub : Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ U_y := fun y hy => by
    show x₀ + w * y ∈ Ioo (0 : ℝ) 1
    have hwy : |w * y| ≤ 5 / 16 := by
      rw [abs_mul, abs_of_pos hwPos]
      have hyAbs : |y| ≤ 5 / 4 := abs_le.mpr hy
      calc w * |y| ≤ (1 / 4 : ℝ) * (5 / 4 : ℝ) := mul_le_mul hwLe hyAbs (abs_nonneg _) (by norm_num)
        _ = 5 / 16 := by norm_num
    have h1 := abs_le.mp hwy
    exact ⟨by linarith [hx₀.1, h1.1], by linarith [hx₀.2, h1.2]⟩
  have hgCD40 : ContDiffOn ℝ 40 g (Ioo (0 : ℝ) 1) :=
    (hg.1.of_le (by norm_num)).mono Ioo_subset_Icc_self
  have hgzCD : ContDiffOn ℝ 40 g_z U_y :=
    contDiffOn_const.mul (hgCD40.comp (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) fun _ hy => hy)
  refine ⟨hUyOpen, hUySub, hgzCD, fun k hk1 hk40 y hy => ?_⟩
  have hxIn : x₀ + w * y ∈ Ioo (0 : ℝ) 1 := hUySub hy
  -- Express `g_z` as `w⁻¹ • ((fun z => g (x₀ + z) - g 0) ∘ (w • id)) + const`!
  let S1 : ℝ →L[ℝ] ℝ := w • ContinuousLinearMap.id ℝ ℝ
  let s : Set ℝ := {z : ℝ | x₀ + z ∈ Ioo (0 : ℝ) 1}
  have hsOpen : IsOpen s := isOpen_Ioo.preimage (continuous_const.add continuous_id)
  have hPreOpen : IsOpen (S1 ⁻¹' s) := hsOpen.preimage S1.continuous
  have hInS : S1 y ∈ s := by show x₀ + S1 y ∈ Ioo (0 : ℝ) 1; simpa [S1] using hxIn
  have hShiftCD : ContDiffOn ℝ k (fun z : ℝ => g (x₀ + z)) s :=
    (hgCD40.of_le (by exact_mod_cast hk40)).comp (contDiffOn_const.add contDiffOn_id) fun _ hz => hz
  have hAtS : ContDiffAt ℝ k (fun z : ℝ => g (x₀ + z)) (S1 y) := hShiftCD.contDiffAt (hsOpen.mem_nhds hInS)
  have hEqGz : g_z = w⁻¹ • ((fun z : ℝ => g (x₀ + z)) ∘ S1) := by funext z; simp [g_z, S1]
  have hCompW := S1.iteratedFDerivWithin_comp_right hShiftCD hsOpen.uniqueDiffOn hPreOpen.uniqueDiffOn hInS le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hPreOpen hInS,
      iteratedFDerivWithin_of_isOpen k hsOpen hInS] at hCompW
  have hTrans : iteratedFDeriv ℝ k (fun z : ℝ => g (x₀ + z)) (S1 y) = iteratedFDeriv ℝ k g (x₀ + w * y) := by
    simpa [S1] using iteratedFDeriv_comp_add_left k x₀ (S1 y)
  rw [hEqGz, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ),
    iteratedFDeriv_const_smul_apply (hAtS.comp y S1.contDiff.contDiffAt), hCompW, hTrans,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwPos)]
  have hOp : ‖(iteratedFDeriv ℝ k g (x₀ + w * y)).compContinuousLinearMap (fun _ => S1)‖ ≤
      w ^ k * ‖iteratedFDeriv ℝ k g (x₀ + w * y)‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hN (j : Fin k) : ‖S1 (v j)‖ = w * ‖v j‖ := by simp [S1, Real.norm_eq_abs, abs_of_pos hwPos]
    simp_rw [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linarith
  have hNormG : ‖iteratedFDeriv ℝ k g (x₀ + w * y)‖ ≤ B := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hSubC : iteratedDeriv k g (x₀ + w * y) = iteratedDeriv k (fun x => g x - g 0) (x₀ + w * y) := by
      have hAtG : ContDiffAt ℝ k g (x₀ + w * y) := (hgCD40.of_le (by exact_mod_cast hk40)).contDiffAt (isOpen_Ioo.mem_nhds hxIn)
      rw [show (fun x => g x - g 0) = g - fun _ => g 0 from rfl, iteratedDeriv_sub hAtG contDiffAt_const]
      have hZeroC : iteratedDeriv k (fun _ : ℝ => g 0) (x₀ + w * y) = 0 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => g 0) = fun _ => (0 : ℝ) from funext fun _ => deriv_const _ _]
        have hZero0 : ∀ (m : ℕ) (z : ℝ), iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) z = 0 := by
          intro m
          induction m with
          | zero => intro z; simp [iteratedDeriv_zero]
          | succ m ih => intro z; rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
        exact hZero0 j (x₀ + w * y)
      rw [hZeroC, sub_zero]
    have hAtSub : ContDiffAt ℝ k (fun x => g x - g 0) (x₀ + w * y) :=
      ((hgCD40.of_le (by exact_mod_cast hk40)).contDiffAt (isOpen_Ioo.mem_nhds hxIn)).sub contDiffAt_const
    rw [hSubC, ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hAtSub (Ioo_subset_Icc_self hxIn)]
    exact hg.2 k (by omega) (x₀ + w * y) (Ioo_subset_Icc_self hxIn)
  have hPowW : w⁻¹ * w ^ k ≤ 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hwPos.ne', one_mul]
    exact pow_le_one₀ hwPos.le (by linarith)
  calc w⁻¹ * ‖(iteratedFDeriv ℝ k g (x₀ + w * y)).compContinuousLinearMap (fun _ => S1)‖
      ≤ w⁻¹ * (w ^ k * B) := mul_le_mul_of_nonneg_left (hOp.trans (mul_le_mul_of_nonneg_left hNormG (by positivity))) (by positivity)
    _ = (w⁻¹ * w ^ k) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hPowW hB
    _ = B := one_mul B

/-- **Zoomed Reference Airy Profile Properties (`normalizedCurvatureProfile_zoom_props`):**
For any `A ≥ 1`, there exists `M_Airy ≥ 1` such that for ANY `s₀ ∈ [-A/2, A/2]`, `x₀ ∈ [1/3, 2/3]`,
and `w ∈ [1/5, 1/4]`, the zoomed reference profile
`G₀(t, y) := w⁻¹ * normalizedCurvatureProfile (s₀ + w * t) (x₀ + w * y)` satisfies ALL
reference-solution hypotheses of `exists_curvatureStep_pde_triple` on
`Ω_zoom := Ioo (-1) 1 ×ˢ Ioo (-(4/3)) (4/3)` with `-∂_y G₀ ∈ [1/2, 2]`, `M_t = 2 * A + 1`,
`M_yy = 1`, `M_G = M_Airy`, and exact second time derivative
`w⁻¹ * inverseHeightSecondT G₀ (t, 0) = -Real.sqrt 2`. -/
theorem normalizedCurvatureProfile_zoom_props {A : ℝ} (hA : 1 ≤ A) :
    ∃ M_Airy : ℝ, 1 ≤ M_Airy ∧
      ∀ {s₀ x₀ w : ℝ}, s₀ ∈ Icc (-A / 2) (A / 2) → x₀ ∈ Icc (1 / 3 : ℝ) (2 / 3) →
        w ∈ Icc (1 / 5 : ℝ) (1 / 4) →
        let Ω_zoom : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-(4 / 3 : ℝ)) (4 / 3)
        let G₀ (p : ℝ × ℝ) : ℝ := w⁻¹ * normalizedCurvatureProfile (s₀ + w * p.1) (x₀ + w * p.2)
        IsOpen Ω_zoom ∧
        (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4)) ⊆ Ω_zoom ∧
        ContDiffOn ℝ 40 G₀ Ω_zoom ∧
        (∀ p ∈ Ω_zoom, SatisfiesInverseHeightEquation G₀ p) ∧
        (∀ p ∈ Ω_zoom, (1 / 2 : ℝ) ≤ -inverseHeightPartialY G₀ p ∧ -inverseHeightPartialY G₀ p ≤ 2) ∧
        (∀ p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4), |fderiv ℝ G₀ p (1, 0)| ≤ 2 * A + 1) ∧
        (∀ p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4), |inverseHeightSecondY G₀ p| ≤ 1) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4),
          ‖iteratedFDeriv ℝ k G₀ p‖ ≤ M_Airy) ∧
        (∀ t : ℝ, w⁻¹ * inverseHeightSecondT G₀ (t, 0) = -Real.sqrt 2) := by
  -- Use `inverseHeight_interior_higher_regularity` at fixed radius `r = 1 / 16` for `k ∈ {2, ..., 40}`!
  have hExK (k : ℕ) : ∃ C : ℝ, 0 < C ∧ (2 ≤ k →
      ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω →
        ∀ {p₀ : ℝ × ℝ} {r : ℝ}, 0 < r → Metric.closedBall p₀ r ⊆ Ω →
          ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F Ω →
            (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
            (∀ p ∈ Ω, (1 / 4 : ℝ) ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ 4) →
            ContDiffOn ℝ k F (Metric.ball p₀ (r / 2)) ∧
            ∀ p ∈ Metric.ball p₀ (r / 2), ‖iteratedFDeriv ℝ k F p‖ ≤ C * r ^ (1 - (k : ℤ))) := by
    by_cases hk : 2 ≤ k
    · obtain ⟨C, hC, hReg⟩ := inverseHeight_interior_higher_regularity (c_lo := 1 / 4) (c_hi := 4) (by norm_num) (by norm_num) k hk
      exact ⟨C, hC, fun _ => hReg⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose C_k hCkPos hCkReg using hExK
  let C_max : ℝ := (Finset.range 41).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ C_k
  have hCmaxPos : 0 < C_max := lt_of_lt_of_le (hCkPos 0) (Finset.le_sup' C_k (Finset.mem_range.mpr (by omega)))
  let M_Airy : ℝ := max (2 * A + 6) (C_max * (16 : ℝ) ^ (39 : ℕ))
  refine ⟨M_Airy, le_trans (by linarith) (le_max_left _ _), ?_⟩
  intro s₀ x₀ w hs₀ hx₀ hw Ω_zoom G₀
  have hwPos : 0 < w := by linarith [hw.1]
  have hwLe : w ≤ 1 / 4 := hw.2
  have hΩOpen : IsOpen Ω_zoom := isOpen_Ioo.prod isOpen_Ioo
  have hBoxSub : Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ Ω_zoom :=
    Set.prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hxIn01 (y : ℝ) (hy : y ∈ Ioo (-(4 / 3 : ℝ)) (4 / 3)) : x₀ + w * y ∈ Icc (0 : ℝ) 1 := by
    have hwy : |w * y| ≤ 1 / 3 := by
      rw [abs_mul, abs_of_pos hwPos]
      have hyAbs : |y| ≤ 4 / 3 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      calc w * |y| ≤ (1 / 4 : ℝ) * (4 / 3 : ℝ) := mul_le_mul hwLe hyAbs (abs_nonneg _) (by norm_num)
        _ = 1 / 3 := by norm_num
    have h1 := abs_le.mp hwy
    exact ⟨by linarith [hx₀.1, h1.1], by linarith [hx₀.2, h1.2]⟩
  have hG₀CD2 : ContDiffOn ℝ 2 G₀ Ω_zoom := by
    have hEq : G₀ = fun p : ℝ × ℝ => -(w⁻¹ * (s₀ + w * p.1) ^ 2 / Real.sqrt 2) -
        w⁻¹ * airyRankConstant * ((x₀ + w * p.2) + 1) ^ (2 / 3 : ℝ) := by
      funext p; dsimp only [G₀, normalizedCurvatureProfile, curvatureBoundaryProfile]; ring
    rw [hEq]
    have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => -(w⁻¹ * (s₀ + w * p.1) ^ 2 / Real.sqrt 2)) :=
      ((contDiff_const.mul ((contDiff_const.add (contDiff_const.mul contDiff_fst)).pow 2)).div_const (Real.sqrt 2)).neg
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => w⁻¹ * airyRankConstant * ((x₀ + w * p.2) + 1) ^ (2 / 3 : ℝ)) Ω_zoom :=
      contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne
        ((contDiff_const.add (contDiff_const.mul contDiff_snd)).add contDiff_const).contDiffOn
        fun p hp => by have h0 := (hxIn01 p.2 hp.2).1; linarith)
    exact h1.contDiffOn.sub h2
  -- Exact partial derivatives of `G₀`:
  have hG₀y (p : ℝ × ℝ) (hp : p ∈ Ω_zoom) :
      inverseHeightPartialY G₀ p = normalizedCurvatureProfileSpatialDeriv (x₀ + w * p.2) := by
    unfold inverseHeightPartialY G₀
    have hD1 := normalizedCurvatureProfile_hasDerivAt_space (s₀ + w * p.1) (x := x₀ + w * p.2) (by linarith [(hxIn01 p.2 hp.2).1])
    have hLin : HasDerivAt (fun y : ℝ => x₀ + w * y) w p.2 := by
      simpa only [mul_one] using ((hasDerivAt_id' p.2).const_mul w).const_add x₀
    have hComp := (hD1.comp p.2 hLin).const_mul w⁻¹
    change HasDerivAt (fun y : ℝ => w⁻¹ * normalizedCurvatureProfile (s₀ + w * p.1) (x₀ + w * y)) _ p.2 at hComp
    rw [hComp.deriv]; field_simp [hwPos.ne']
  have hG₀yy (p : ℝ × ℝ) (hp : p ∈ Ω_zoom) :
      inverseHeightSecondY G₀ p = w * normalizedCurvatureProfileSpatialSecond (x₀ + w * p.2) := by
    unfold inverseHeightSecondY
    have hEv : deriv (fun y => G₀ (p.1, y)) =ᶠ[𝓝 p.2] fun y => normalizedCurvatureProfileSpatialDeriv (x₀ + w * y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.2] with y hy
      exact hG₀y (p.1, y) ⟨hp.1, hy⟩
    rw [hEv.deriv_eq]
    have hD2 := normalizedCurvatureProfile_hasDerivAt_space_second (x := x₀ + w * p.2) (by linarith [(hxIn01 p.2 hp.2).1])
    have hLin : HasDerivAt (fun y : ℝ => x₀ + w * y) w p.2 := by
      simpa only [mul_one] using ((hasDerivAt_id' p.2).const_mul w).const_add x₀
    have hComp := hD2.comp p.2 hLin
    change HasDerivAt (fun y : ℝ => normalizedCurvatureProfileSpatialDeriv (x₀ + w * y)) _ p.2 at hComp
    rw [hComp.deriv]; ring
  have hG₀t (p : ℝ × ℝ) : HasDerivAt (fun t : ℝ => G₀ (t, p.2)) (-Real.sqrt 2 * (s₀ + w * p.1)) p.1 := by
    have hD1 := normalizedCurvatureProfile_hasDerivAt_time (s₀ + w * p.1) (x₀ + w * p.2)
    have hLin : HasDerivAt (fun t : ℝ => s₀ + w * t) w p.1 := by
      simpa only [mul_one] using ((hasDerivAt_id' p.1).const_mul w).const_add s₀
    have hComp := (hD1.comp p.1 hLin).const_mul w⁻¹
    change HasDerivAt (fun t : ℝ => G₀ (t, p.2)) _ p.1 at hComp
    convert hComp using 1; field_simp [hwPos.ne']
  have hG₀tt (p : ℝ × ℝ) : inverseHeightSecondT G₀ p = -Real.sqrt 2 * w := by
    unfold inverseHeightSecondT
    have hEq : deriv (fun t => G₀ (t, p.2)) = fun t => -Real.sqrt 2 * (s₀ + w * t) :=
      funext fun t => (hG₀t (t, p.2)).deriv
    rw [hEq]
    have hD : HasDerivAt (fun t : ℝ => -Real.sqrt 2 * (s₀ + w * t)) (-Real.sqrt 2 * w) p.1 := by
      have h1 := (((hasDerivAt_id' p.1).const_mul w).const_add s₀).const_mul (-Real.sqrt 2)
      convert h1 using 1; ring
    exact hD.deriv
  have hG₀PDE (p : ℝ × ℝ) (hp : p ∈ Ω_zoom) : SatisfiesInverseHeightEquation G₀ p := by
    unfold SatisfiesInverseHeightEquation
    rw [hG₀y p hp, hG₀yy p hp, hG₀tt p]
    have hEll := normalizedCurvatureProfile_elliptic (x := x₀ + w * p.2) (by linarith [(hxIn01 p.2 hp.2).1])
    linear_combination w * hEll
  have hG₀Slope (p : ℝ × ℝ) (hp : p ∈ Ω_zoom) :
      (1 / 2 : ℝ) ≤ -inverseHeightPartialY G₀ p ∧ -inverseHeightPartialY G₀ p ≤ 2 := by
    rw [hG₀y p hp]
    have hS := normalizedCurvatureProfile_spatial_slope (hxIn01 p.2 hp.2)
    exact ⟨by linarith [hS.2], by linarith [hS.1]⟩
  have hG₀SlopeWide (p : ℝ × ℝ) (hp : p ∈ Ω_zoom) :
      (1 / 4 : ℝ) ≤ -inverseHeightPartialY G₀ p ∧ -inverseHeightPartialY G₀ p ≤ 4 :=
    ⟨by linarith [(hG₀Slope p hp).1], by linarith [(hG₀Slope p hp).2]⟩
  have hG₀CD40 : ContDiffOn ℝ 40 G₀ Ω_zoom := by
    have hEq : G₀ = fun p : ℝ × ℝ => -(w⁻¹ * (s₀ + w * p.1) ^ 2 / Real.sqrt 2) -
        w⁻¹ * airyRankConstant * ((x₀ + w * p.2) + 1) ^ (2 / 3 : ℝ) := by
      funext p; dsimp only [G₀, normalizedCurvatureProfile, curvatureBoundaryProfile]; ring
    rw [hEq]
    have h1 : ContDiff ℝ 40 (fun p : ℝ × ℝ => -(w⁻¹ * (s₀ + w * p.1) ^ 2 / Real.sqrt 2)) :=
      ((contDiff_const.mul ((contDiff_const.add (contDiff_const.mul contDiff_fst)).pow 2)).div_const (Real.sqrt 2)).neg
    have h2 : ContDiffOn ℝ 40 (fun p : ℝ × ℝ => w⁻¹ * airyRankConstant * ((x₀ + w * p.2) + 1) ^ (2 / 3 : ℝ)) Ω_zoom :=
      contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne
        ((contDiff_const.add (contDiff_const.mul contDiff_snd)).add contDiff_const).contDiffOn
        fun p hp => by have h0 := (hxIn01 p.2 hp.2).1; linarith)
    exact h1.contDiffOn.sub h2
  have hG₀Ft (p : ℝ × ℝ) (hp : p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
      |fderiv ℝ G₀ p (1, 0)| ≤ 2 * A + 1 := by
    have hLine : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hDF := ((hG₀CD2.contDiffAt (hΩOpen.mem_nhds (hBoxSub hp))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 hLine
    change HasDerivAt (fun s : ℝ => G₀ (s, p.2)) (fderiv ℝ G₀ p (1, 0)) p.1 at hDF
    rw [hDF.unique (hG₀t p), abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2)]
    have hS2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hs1 : |s₀ + w * p.1| ≤ A / 2 + 1 / 8 := by
      have h1 := abs_add_le s₀ (w * p.1)
      have h2 : |s₀| ≤ A / 2 := abs_le.mpr ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
      have h3 : |w * p.1| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hwPos]
        calc w * |p.1| ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) := mul_le_mul hwLe (abs_le.mpr hp.1) (abs_nonneg _) (by norm_num)
          _ = 1 / 8 := by norm_num
      linarith
    calc Real.sqrt 2 * |s₀ + w * p.1| ≤ 2 * (A / 2 + 1 / 8) := mul_le_mul hS2 hs1 (abs_nonneg _) (by norm_num)
      _ ≤ 2 * A + 1 := by linarith
  have hG₀yyBd (p : ℝ × ℝ) (hp : p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
      |inverseHeightSecondY G₀ p| ≤ 1 := by
    rw [hG₀yy p (hBoxSub hp), normalizedCurvatureProfileSpatialSecond]
    have hxGe1 : 1 ≤ x₀ + w * p.2 + 1 := by linarith [(hxIn01 p.2 (hBoxSub hp).2).1]
    have hRpowLe1 : (x₀ + w * p.2 + 1) ^ (-(4 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hxGe1 (by norm_num)
    have hRpowPos : 0 < (x₀ + w * p.2 + 1) ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hCLe3 : airyRankConstant ≤ 3 := by
      have hCube := airyRankConstant_cube
      have hPi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      have hS1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h3 : airyRankConstant ^ 3 ≤ (3 : ℝ) ^ 3 := by
        rw [hCube, div_le_iff₀ (by positivity)]
        have hPi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, hPi4]
        nlinarith [hPi2, hS1]
      exact (pow_le_pow_iff_left₀ airyRankConstant_pos.le (by norm_num) (by decide : 3 ≠ 0)).mp h3
    rw [abs_of_pos (mul_pos hwPos (mul_pos (by have := airyRankConstant_pos; positivity) hRpowPos))]
    have hInn : 2 * airyRankConstant / 9 * (x₀ + w * p.2 + 1) ^ (-(4 / 3 : ℝ)) ≤ 2 * 3 / 9 * 1 := by
      nlinarith [hCLe3, hRpowLe1, hRpowPos, airyRankConstant_pos]
    have hInnNN : 0 ≤ 2 * airyRankConstant / 9 * (x₀ + w * p.2 + 1) ^ (-(4 / 3 : ℝ)) :=
      mul_nonneg (by have := airyRankConstant_pos; positivity) hRpowPos.le
    calc w * (2 * airyRankConstant / 9 * (x₀ + w * p.2 + 1) ^ (-(4 / 3 : ℝ)))
        ≤ (1 / 4 : ℝ) * (2 * 3 / 9 * 1) := mul_le_mul hwLe hInn hInnNN (by norm_num)
      _ ≤ 1 := by norm_num
  refine ⟨hΩOpen, hBoxSub, hG₀CD40, hG₀PDE, hG₀Slope, hG₀Ft, hG₀yyBd, fun k hk1 hk40 p hp => ?_,
    fun t => by rw [hG₀tt]; field_simp [hwPos.ne']⟩
  by_cases hk2 : 2 ≤ k
  · have hBallSub : Metric.closedBall p (1 / 16 : ℝ) ⊆ Ω_zoom := fun q hq => by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hq
      exact ⟨⟨by linarith [hp.1.1, hq.1.1], by linarith [hp.1.2, hq.1.2]⟩,
             ⟨by linarith [hp.2.1, hq.2.1], by linarith [hp.2.2, hq.2.2]⟩⟩
    have hNorm := (hCkReg k hk2 hΩOpen (by norm_num) hBallSub hG₀CD2 hG₀PDE hG₀SlopeWide).2 p
      (Metric.mem_ball_self (by norm_num))
    have hPowEq : (1 / 16 : ℝ) ^ (1 - (k : ℤ)) = (16 : ℝ) ^ (k - 1) := by
      have h1 : (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_natCast, ← inv_pow, one_div, inv_inv]
    rw [hPowEq] at hNorm
    have hCkLe : C_k k ≤ C_max := Finset.le_sup' C_k (Finset.mem_range.mpr (by omega))
    have hPow16 : (16 : ℝ) ^ (k - 1) ≤ (16 : ℝ) ^ (39 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact hNorm.trans ((mul_le_mul hCkLe hPow16 (by positivity) hCmaxPos.le).trans (le_max_right _ _))
  · have hkEq1 : k = 1 := by omega
    subst hkEq1
    rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hvEq : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hvEq]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
    have hFyEq : fderiv ℝ G₀ p (0, 1) = inverseHeightPartialY G₀ p :=
      (inverseHeightPartialY_eq_fderiv ((hG₀CD2.contDiffAt (hΩOpen.mem_nhds (hBoxSub hp))).differentiableAt (by norm_num))).symm
    have hFyAbs : |fderiv ℝ G₀ p (0, 1)| ≤ 4 := by
      rw [hFyEq, ← abs_neg, abs_of_pos (by linarith [(hG₀SlopeWide p (hBoxSub hp)).1])]; exact (hG₀SlopeWide p (hBoxSub hp)).2
    have hv1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
    calc |v.1 * fderiv ℝ G₀ p (1, 0) + v.2 * fderiv ℝ G₀ p (0, 1)|
        ≤ |v.1| * |fderiv ℝ G₀ p (1, 0)| + |v.2| * |fderiv ℝ G₀ p (0, 1)| := by
          simpa only [abs_mul] using abs_add_le (v.1 * fderiv ℝ G₀ p (1, 0)) (v.2 * fderiv ℝ G₀ p (0, 1))
      _ ≤ ‖v‖ * (2 * A + 1) + ‖v‖ * 4 := add_le_add (mul_le_mul hv1 (hG₀Ft p hp) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hv2 hFyAbs (abs_nonneg _) (norm_nonneg _))
      _ = (2 * A + 5) * ‖v‖ := by ring
      _ ≤ M_Airy * ‖v‖ := mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) (norm_nonneg _)

end

end AggarwalHuang
