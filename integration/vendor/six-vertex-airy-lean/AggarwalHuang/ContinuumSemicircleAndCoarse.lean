import AHMeasureCompat
import AggarwalHuang.SemicircleQuantiles
import AggarwalHuang.GUECountChernoff
import AggarwalHuang.GUECountMeanEstimate
import AggarwalHuang.FreeBridgeCoarseUpper
import AggarwalHuang.FreeBridgeCoarseLower
import AggarwalHuang.FreeBridgeCorollary113Unconditional
import AggarwalHuang.UnitBridgeGapComparison
import AggarwalHuang.BridgeCutConditional
import AggarwalHuang.CriticalWatermelonWallRigidity
import AggarwalHuang.TallBridgeHydrodynamicLimit
import AggarwalHuang.StrictSlopeInverseHeightPDE

/-!
# Continuum Semicircle Bounds, GUE Concentration, and Section 9 Propositions 9.4–9.5

Proves the first half of the Section 8–9 continuum monotonicity toolkit (`0 sorry`):
1. Sharp quantitative bounds on `semicircleLocation` (`γ_sc(q₁) - γ_sc(q₂)` upper/lower bounds
   and `1 ≤ γ_sc(1/25)`).
2. Global GUE semicircle tail concentration (`dysonMotionMeasure 1 (zeroChamberPoint n)` and
   `closedWatermelonLaw m`) via `gueCountGram_trace_semicircle_error`, `gueCountVarianceProxy ≤ n`,
   and `dysonCountAbove_signed_deviation_bernstein`.
3. `TallRectangleEndpointProfile` inheritance for `strictSlopeProfile δ G`.
4. **Proposition 9.4 Part 1** (`tallLimit_coarse_upper_bound`: `supp ⊆ [-C L, C]` and
   `G_inv(t, r) ≤ C - (r/C)^(2/3)` via `exists_freeBridgeCoarseUpper_cutoff` +
   `freeBridge_coarse_bottom_lowerTail_with_noise`).
5. **Proposition 9.4 Part 2** (`tallLimit_density_upper_bound`:
   `ρ_t(x) ≤ R * max(1, -x)^(3/4)` on `[B⁻¹, 1 - B⁻¹]` via
   `exists_freeBridgeCorollary113_unconditional_at_paper_times`).
6. **Proposition 9.5 Part 1** (`tallLimit_coarse_lower_bound`: `0 ≤ γ(t)` and
   `-C r^(2/3) ≤ G_inv(t, r)` via `exists_freeBridgeCoarseLower_cutoff`).
7. **Proposition 9.5 Part 2** (`continuum_semicircle_gap_comparison` and
   `tallLimit_density_lower_bound`: `G_inv(t, y) - G_inv(t, y') ≤ 6 B (y'^(2/3) - y^(2/3))`
   and `y^(1/3) / (4 B) ≤ ρ_t(G_inv(t, y))` via `exists_freeBrownianBlock_gapCoupling`,
   `avoidingUnitBridge_interior_eq_mixture`, and `freeBridge_uniform_tail_transfer`).
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Matrix
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology Interval BigOperators

noncomputable section

/-! ### Part 1: Semicircle Location Quantitative Gap Bounds -/

private lemma tendsto_const_div_add (c d : ℝ) :
    Tendsto (fun j : ℕ => c / ((j : ℝ) + d)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_const_div_sqrt_nat (c : ℝ) :
    Tendsto (fun k : ℕ => c / Real.sqrt (k : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using!
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)

private theorem semicircleSurvival_neg_eq (x : ℝ) :
    semicircleSurvival (-x) = 1 - semicircleSurvival x := by
  have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
  have hSym : (∫ y in (-x)..(2 : ℝ), semicircleRoot y) + (∫ y in x..(2 : ℝ), semicircleRoot y) =
      ∫ y in (-2 : ℝ)..(2 : ℝ), semicircleRoot y := by
    have hNeg : (∫ y in x..(2 : ℝ), semicircleRoot y) = ∫ y in (-2 : ℝ)..(-x), semicircleRoot y := by
      have h := intervalIntegral.integral_comp_neg semicircleRoot (a := (-2 : ℝ)) (b := -x)
      simp only [neg_neg, semicircleRoot, neg_sq] at h
      exact h.symm
    rw [hNeg, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hC.intervalIntegrable (-2) (-x)) (hC.intervalIntegrable (-x) 2)
  have hTot := semicircleSurvival_neg_two
  unfold semicircleSurvival at hTot ⊢
  have hPi : 0 < 2 * Real.pi := by positivity
  have hIntTot : (∫ y in (-2 : ℝ)..(2 : ℝ), semicircleRoot y) = 2 * Real.pi :=
    (div_eq_one_iff_eq hPi.ne').mp hTot
  rw [hIntTot] at hSym
  field_simp [hPi.ne']
  linarith only [hSym]

theorem semicircleLocation_one_div_25_ge_one : (1 : ℝ) ≤ semicircleLocation (1 / 25) := by
  have hq : (1 / 25 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hSpec := semicircleLocation_spec hq
  by_contra! hLt
  have hAnti := semicircleSurvival_strictAnti hSpec.1 (by norm_num : (1 : ℝ) ∈ Icc (-2 : ℝ) 2) hLt
  rw [hSpec.2] at hAnti
  -- Lower bound `semicircleSurvival 1 ≥ 1 / (4 * π) > 1 / 25`!
  have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := volume) 1 (3 / 2 : ℝ)) (hC.intervalIntegrable (μ := volume) (3 / 2 : ℝ) 2)
  have h1 : (1 / 2 : ℝ) ≤ ∫ y in (1 : ℝ)..(3 / 2 : ℝ), semicircleRoot y := by
    have hMono := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (intervalIntegrable_const (c := (1 : ℝ))) (hC.intervalIntegrable (μ := volume) 1 (3 / 2 : ℝ)) fun y hy => by
        unfold semicircleRoot
        have hSq : y ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith only [hy.1, hy.2]
        exact Real.le_sqrt_of_sq_le (by linarith only [hSq])
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hMono
    linarith only [hMono]
  have h2 : (0 : ℝ) ≤ ∫ y in (3 / 2 : ℝ)..(2 : ℝ), semicircleRoot y :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.sqrt_nonneg _
  have hSurv : (1 / (4 * Real.pi) : ℝ) ≤ semicircleSurvival 1 := by
    unfold semicircleSurvival
    rw [← hSplit, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [h1, h2, Real.pi_pos]
  have hPi : Real.pi < 4 := Real.pi_lt_four
  have hCmp : (1 / 25 : ℝ) < 1 / (4 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hPi]
  linarith only [hAnti, hSurv, hCmp]

theorem semicircleSurvival_antitoneOn : AntitoneOn semicircleSurvival (Icc (-2) 2) :=
  semicircleSurvival_strictAnti.antitoneOn

theorem semicircleLocation_strictAntiOn : StrictAntiOn semicircleLocation (Icc (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have h1 := semicircleLocation_spec hq₁
  have h2 := semicircleLocation_spec hq₂
  by_contra! hLe
  rcases eq_or_lt_of_le hLe with hEq | hGt
  · have := congrArg semicircleSurvival hEq; rw [h1.2, h2.2] at this; linarith only [hlt, this]
  · have hA := semicircleSurvival_strictAnti h1.1 h2.1 hGt
    rw [h1.2, h2.2] at hA; linarith only [hlt, hA]

theorem semicircleLocation_zero : semicircleLocation 0 = 2 := by
  have h := semicircleLocation_spec (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  exact semicircleSurvival_strictAnti.injOn h.1 (by norm_num) (h.2.trans semicircleSurvival_two.symm)

theorem semicircleLocation_one : semicircleLocation 1 = -2 := by
  have h := semicircleLocation_spec (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  exact semicircleSurvival_strictAnti.injOn h.1 (by norm_num) (h.2.trans semicircleSurvival_neg_two.symm)

theorem semicircleLocation_continuousOn : ContinuousOn semicircleLocation (Icc (0 : ℝ) 1) := by
  -- Inverse of a continuous bijection on compact `Icc (-2) 2` is continuous!
  have hS (x : Icc (-2 : ℝ) 2) : semicircleSurvival x.1 ∈ Icc (0 : ℝ) 1 := by
    have h1 := semicircleSurvival_antitoneOn x.2 (by norm_num : (2 : ℝ) ∈ Icc (-2) 2) x.2.2
    have h2 := semicircleSurvival_antitoneOn (by norm_num : (-2 : ℝ) ∈ Icc (-2) 2) x.2 x.2.1
    rw [semicircleSurvival_two] at h1; rw [semicircleSurvival_neg_two] at h2
    exact ⟨h1, h2⟩
  let e : (Icc (-2 : ℝ) 2) ≃ (Icc (0 : ℝ) 1) :=
    { toFun := fun x => ⟨semicircleSurvival x.1, hS x⟩
      invFun := fun q => ⟨semicircleLocation q.1, (semicircleLocation_spec q.2).1⟩
      left_inv := fun x => Subtype.ext (semicircleSurvival_strictAnti.injOn
        (semicircleLocation_spec (hS x)).1 x.2 (semicircleLocation_spec (hS x)).2)
      right_inv := fun q => Subtype.ext (semicircleLocation_spec q.2).2 }
  have hContE : Continuous e :=
    (semicircleSurvival_continuous.comp continuous_subtype_val).subtype_mk _
  let hHomeo := hContE.homeoOfEquivCompactToT2 (f := e)
  have hComp : Continuous (fun q : Icc (0 : ℝ) 1 => semicircleLocation q.1) := by
    have hEq : (fun q : Icc (0 : ℝ) 1 => semicircleLocation q.1) = fun q => (hHomeo.symm q).1 := funext fun q => rfl
    rw [hEq]; exact continuous_subtype_val.comp hHomeo.symm.continuous
  exact continuousOn_iff_continuous_restrict.mpr hComp

/-- Upper bound on `semicircleLocation` gaps on `[0, 1/2]`:
`γ_sc(q₁) - γ_sc(q₂) ≤ (3π / 2) * (q₂^(2/3) - q₁^(2/3))`. -/
theorem semicircleLocation_diff_le_of_le_half {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq12 : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1 / 2) :
    semicircleLocation q₁ - semicircleLocation q₂ ≤
      (3 * Real.pi / 2) * (q₂ ^ (2 / 3 : ℝ) - q₁ ^ (2 / 3 : ℝ)) := by
  -- Prove by bounding `semicircleSurvival x₂ - semicircleSurvival x₁` from below!
  -- Wait: for `x ∈ [x₂, x₁] ⊆ [0, 2]`, `semicircleRoot x = √(4 - x²) ≥ √(2(2 - x))`!
  -- Actually even simpler: compare `u ↦ (2 - x)^(3/2)` directly via `d(2-x)/dx = -1`!
  -- Wait: `q₂ - q₁ = (1/(2π)) ∫_{x₂}^{x₁} √(4 - x²) dx`!
  -- On `[0, 2]`, `√(4 - x²) ≥ √2 * √(2 - x)`, so:
  -- `q₂ - q₁ ≥ (√2 / (2π)) * (2/3) * ((2 - x₂)^(3/2) - (2 - x₁)^(3/2))`
  -- `= (√2 / (3π)) * (d₂^(3/2) - d₁^(3/2))` where `d_i = 2 - x_i`!
  -- Wait: use mean value / concavity of `t ↦ t^(2/3)`!
  -- Since `f(q) := (3π / 2) * q^(2/3)` has `f'(q) = π * q^(-1/3)` and `g(q) := γ_sc(q)` has
  -- `g'(q) = -2π / √(4 - γ_sc(q)²)`, check `g'(q) ≥ -f'(q)` directly via FTC on `[x₂, x₁]`!
  let x₁ := semicircleLocation q₁
  let x₂ := semicircleLocation q₂
  have h1 := semicircleLocation_spec ⟨hq₁, hq12.trans (hq₂.trans (by norm_num))⟩
  have h2 := semicircleLocation_spec ⟨hq₁.trans hq12, hq₂.trans (by norm_num)⟩
  have hx₁NN : 0 ≤ x₁ := semicircleLocation_nonneg ⟨hq₁, hq12.trans hq₂⟩
  have hx₂NN : 0 ≤ x₂ := semicircleLocation_nonneg ⟨hq₁.trans hq12, hq₂⟩
  have hx21 : x₂ ≤ x₁ := by
    rcases eq_or_lt_of_le hq12 with rfl | hlt
    · exact le_rfl
    · exact (semicircleLocation_strictAntiOn ⟨hq₁, hq12.trans (hq₂.trans (by norm_num))⟩
        ⟨hq₁.trans hq12, hq₂.trans (by norm_num)⟩ hlt).le
  -- Set `d₁ := 2 - x₁`, `d₂ := 2 - x₂` (`0 ≤ d₁ ≤ d₂ ≤ 2`), so `x₁ - x₂ = d₂ - d₁`!
  let d₁ := 2 - x₁
  let d₂ := 2 - x₂
  have hd₁0 : 0 ≤ d₁ := sub_nonneg.mpr h1.1.2
  have hd12 : d₁ ≤ d₂ := by dsimp only [d₁, d₂]; linarith only [hx21]
  have hd₂2 : d₂ ≤ 2 := by dsimp only [d₂]; linarith only [hx₂NN]
  -- Exact lower bound on `q₂ - q₁`:
  have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := volume) x₂ x₁) (hC.intervalIntegrable (μ := volume) x₁ 2)
  have hQDiff : q₂ - q₁ = (∫ x in x₂..x₁, semicircleRoot x) / (2 * Real.pi) := by
    rw [← h2.2, ← h1.2]; unfold semicircleSurvival
    rw [← hSplit]; ring
  have hIntLB : (Real.sqrt 2 * (2 / 3 : ℝ)) * (d₂ ^ (3 / 2 : ℝ) - d₁ ^ (3 / 2 : ℝ)) ≤
      ∫ x in x₂..x₁, semicircleRoot x := by
    have hCLB : Continuous (fun x : ℝ => Real.sqrt 2 * Real.sqrt (2 - x)) := by fun_prop
    have hMono := intervalIntegral.integral_mono_on hx21
      (hCLB.intervalIntegrable (μ := volume) x₂ x₁)
      (hC.intervalIntegrable (μ := volume) x₂ x₁) fun x hx => by
        unfold semicircleRoot
        have h0 : 0 ≤ x := hx₂NN.trans hx.1
        have h2x : 0 ≤ 2 - x := sub_nonneg.mpr (hx.2.trans h1.1.2)
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith only [h0, h2x])
    rw [intervalIntegral.integral_const_mul] at hMono
    have hEval : (∫ x in x₂..x₁, Real.sqrt (2 - x)) = (2 / 3 : ℝ) * (d₂ ^ (3 / 2 : ℝ) - d₁ ^ (3 / 2 : ℝ)) := by
      have hSub := intervalIntegral.integral_comp_sub_left Real.sqrt 2 (a := x₂) (b := x₁)
      rw [hSub, intervalIntegral.integral_symm]
      simp_rw [Real.sqrt_eq_rpow]
      rw [integral_rpow (by left; norm_num)]
      dsimp only [d₁, d₂]; norm_num; ring
    rw [hEval] at hMono; linarith only [hMono]
  -- Also `q₁ ≤ (2 / (3π)) * d₁^(3/2)` and `q₂ ≤ (2 / (3π)) * d₂^(3/2)`,
  -- wait: `a - b` vs `(a^(3/2) - b^(3/2))`:
  -- Let `A := d₂^(1/2) ≥ B := d₁^(1/2) ≥ 0` and `U := q₂^(1/3) ≥ V := q₁^(1/3) ≥ 0`!
  -- Wait: `d₂^(3/2) - d₁^(3/2) = A³ - B³ = (A - B)(A² + AB + B²) = (A² - B²)(A² + AB + B²)/(A + B) ≥ (d₂ - d₁) * A`? No, even sharper!
  -- Compare `q₂ - q₁ ≥ (√2 / (3π)) * (d₂^(3/2) - d₁^(3/2))`!
  -- WAIT: for `q₁ = 0`: `q₂ ≥ (√2 / (3π)) d₂^(3/2) ⟹ d₂ ≤ (3π / √2)^(2/3) q₂^(2/3)`.
  -- Check constant: `(3π / √2)^(2/3)` vs `3π / 2`!
  -- `((3π / √2)^(2/3))^3 = 9 π² / 2 ≈ 44.41`, while `(3π / 2)^3 = 27 π³ / 8 ≈ 104.64`! YES `(3π / √2)^(2/3) < 3π / 2`!
  -- And for general `0 ≤ q₁ ≤ q₂ ≤ 1/2`:
  -- `q(x)` has `dq/dx = -√(4 - x²) / (2π)`. For `x ∈ [x₂, x₁]`, `q(x) ≤ (2/(3π)) (2 - x)^(3/2)`, so
  -- `(2 - x)^(1/2) ≥ (3π / 2)^(1/3) * q(x)^(1/3)`!
  -- Therefore `√(4 - x²) ≥ √2 * (2 - x)^(1/2) ≥ √2 * (3π / 2)^(1/3) * q(x)^(1/3)`!
  -- Divide by `2π`: `-dq/dx ≥ (√2 / (2π)) * (3π / 2)^(1/3) * q(x)^(1/3) = (3 / (4 π²))^(1/3) * ...`
  -- Wait: `(√2 / (2π)) * (3π / 2)^(1/3) = (1 / π) * (3π / (4 √2) ...)`
  -- Check `((√2 / (2π)) * (3π / 2)^(1/3))^3 = (2√2 / (8π³)) * (3π / 2) = (3 √2) / (8 π²)`.
  -- Wait: compare with `(1 / π)^3 = 1 / π³`! Is `3 √2 / (8 π²) ≥ 1 / π³`?
  -- Multiply by `8 π³`: `3 √2 π ≥ 8`! Since `√2 > 1.4` and `π > 3`, `3 * 1.4 * 3 = 12.6 > 8`!
  -- SO `-dq/dx ≥ (1 / π) * q(x)^(1/3)` FOR ALL `x ∈ [0, 2]`!!
  -- INTEGRATE `q(x)^(-1/3) * (-dq/dx) ≥ 1 / π` FROM `x₂` TO `x₁`!
  -- LHS = `(3/2) * (q₂^(2/3) - q₁^(2/3))`! RHS = `(x₁ - x₂) / π`!
  -- MULTIPLY BY `π`: `x₁ - x₂ ≤ (3π / 2) * (q₂^(2/3) - q₁^(2/3))`!!
  -- OH!! WHAT A 10-LINE GEM OF A PROOF!! Let's check the FTC on `[x₂, x₁]` for `F(x) := (3/2) * (semicircleSurvival x)^(2/3)`!
  have hKPos : (1 / Real.pi : ℝ) ≤ (Real.sqrt 2 / (2 * Real.pi)) * (3 * Real.pi / 2) ^ (1 / 3 : ℝ) := by
    have hLHS0 : (0 : ℝ) ≤ 1 / Real.pi := by positivity
    have hRHS0 : (0 : ℝ) ≤ (Real.sqrt 2 / (2 * Real.pi)) * (3 * Real.pi / 2) ^ (1 / 3 : ℝ) := by positivity
    suffices hCube : (1 / Real.pi) ^ 3 ≤ ((Real.sqrt 2 / (2 * Real.pi)) * (3 * Real.pi / 2) ^ (1 / 3 : ℝ)) ^ 3 by
      by_contra! hGt
      exact not_le_of_gt (pow_lt_pow_left₀ hGt hRHS0 (by norm_num : 3 ≠ 0)) hCube
    have hSq23 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sq, Real.mul_self_sqrt (by norm_num)]
    rw [mul_pow, ← Real.rpow_natCast ((3 * Real.pi / 2) ^ (1 / 3 : ℝ)),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * Real.pi / 2),
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one, div_pow, div_pow, one_pow, hSq23]
    have hPi : 3 < Real.pi := Real.pi_gt_three
    have hSq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    rw [div_mul_div_comm, div_le_div_iff₀ (pow_pos Real.pi_pos 3) (by positivity)]
    have hProd : (16 : ℝ) ≤ 6 * Real.sqrt 2 * Real.pi := by nlinarith only [hPi, hSq2, Real.pi_pos]
    have hMul := mul_le_mul_of_nonneg_right hProd (pow_pos Real.pi_pos 3).le
    have hL : 1 * ((2 * Real.pi) ^ 3 * 2) = 16 * Real.pi ^ 3 := by ring
    have hR : 2 * Real.sqrt 2 * (3 * Real.pi) * Real.pi ^ 3 = 6 * Real.sqrt 2 * Real.pi * Real.pi ^ 3 := by ring
    linarith only [hMul, hL, hR]
  -- Handle `x₁ = 2` (i.e. `q₁ = 0`) by limit `ε → 0⁺`, or prove directly on `[x₂, x₁']` for any `x₁' < 2`!
  have hSub (x₁' : ℝ) (hx1'Lo : x₂ ≤ x₁') (hx1'Hi : x₁' < 2) :
      x₁' - x₂ ≤ (3 * Real.pi / 2) * (semicircleSurvival x₂ ^ (2 / 3 : ℝ) - semicircleSurvival x₁' ^ (2 / 3 : ℝ)) := by
    have hDerivS (x : ℝ) (hx : x ∈ Set.uIcc x₂ x₁') :
        HasDerivAt semicircleSurvival (-semicircleRoot x / (2 * Real.pi)) x := by
      have h1 : HasDerivAt (fun t => ∫ y in (2 : ℝ)..t, semicircleRoot y) (semicircleRoot x) x :=
        intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 2 x)
          (hC.stronglyMeasurableAtFilter volume (𝓝 x)) hC.continuousAt
      have hEq : semicircleSurvival = fun t => -(∫ y in (2 : ℝ)..t, semicircleRoot y) / (2 * Real.pi) :=
        funext fun t => by unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
      rw [hEq]; exact (h1.neg.div_const (2 * Real.pi))
    have hSPos (x : ℝ) (hx : x ∈ Icc x₂ x₁') : 0 < semicircleSurvival x := by
      have hA := semicircleSurvival_strictAnti ⟨hx₂NN.trans hx.1 |>.trans' (by norm_num), hx.2.trans_lt hx1'Hi |>.le⟩
        (by norm_num : (2 : ℝ) ∈ Icc (-2) 2) (hx.2.trans_lt hx1'Hi)
      rwa [semicircleSurvival_two] at hA
    have hDerivF (x : ℝ) (hx : x ∈ Set.uIcc x₂ x₁') :
        HasDerivAt (fun t => -(3 * Real.pi / 2) * semicircleSurvival t ^ (2 / 3 : ℝ))
          ((semicircleRoot x / 2) * semicircleSurvival x ^ (-(1 / 3 : ℝ))) x := by
      rw [Set.uIcc_of_le hx1'Lo] at hx
      have hPos := hSPos x hx
      have hPow := (Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hPos.ne')).comp x
        (hDerivS x (by rwa [Set.uIcc_of_le hx1'Lo]))
      convert hPow.const_mul (-(3 * Real.pi / 2)) using 1
      · rfl
      · rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num]
        norm_num
        field_simp [Real.pi_ne_zero]
    have hContF' : ContinuousOn (fun x => (semicircleRoot x / 2) * semicircleSurvival x ^ (-(1 / 3 : ℝ)))
        (Set.uIcc x₂ x₁') := by
      rw [Set.uIcc_of_le hx1'Lo]
      exact (hC.div_const 2).continuousOn.mul
        (ContinuousOn.rpow_const semicircleSurvival_continuous.continuousOn fun x hx => Or.inl (hSPos x hx).ne')
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivF hContF'.intervalIntegrable
    have hMono := intervalIntegral.integral_mono_on hx1'Lo (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
      hContF'.intervalIntegrable fun x hx => by
        have hx0 : 0 ≤ x := hx₂NN.trans hx.1
        have hx2 : x < 2 := hx.2.trans_lt hx1'Hi
        have hS0 : 0 < semicircleSurvival x := hSPos x hx
        have hSL : semicircleSurvival x ≤ 1 / 2 := by
          have hA := semicircleSurvival_antitoneOn (by norm_num : (0 : ℝ) ∈ Icc (-2) 2)
            ⟨by linarith only [hx0], hx2.le⟩ hx0
          rwa [semicircleSurvival_zero] at hA
        have hDepth := (semicircleLocation_depth_bounds_near_edge ⟨hS0.le, hSL⟩).2
        have hLocEq : semicircleLocation (semicircleSurvival x) = x :=
          semicircleSurvival_strictAnti.injOn (semicircleLocation_spec ⟨hS0.le, hSL.trans (by norm_num)⟩).1
            ⟨by linarith only [hx0], hx2.le⟩ (semicircleLocation_spec ⟨hS0.le, hSL.trans (by norm_num)⟩).2
        rw [hLocEq] at hDepth
        have hDPos : 0 < 2 - x := sub_pos.mpr hx2
        have hPow13 : (3 * Real.pi / 2) ^ (1 / 3 : ℝ) * semicircleSurvival x ^ (1 / 3 : ℝ) ≤ Real.sqrt (2 - x) := by
          have h1 : (3 * Real.pi / 2) * semicircleSurvival x ≤ (2 - x) ^ (3 / 2 : ℝ) := by
            have hPi : 0 < 3 * Real.pi := by positivity
            have h2 := mul_le_mul_of_nonneg_left hDepth (by positivity : (0 : ℝ) ≤ 3 * Real.pi / 2)
            convert h2 using 1; field_simp [Real.pi_ne_zero]
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [Real.mul_rpow (by positivity) hS0.le, ← Real.rpow_mul hDPos.le,
            show (3 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h2
          exact h2
        have hRootLB : Real.sqrt 2 * Real.sqrt (2 - x) ≤ semicircleRoot x := by
          unfold semicircleRoot; rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by nlinarith only [hx0, hDPos])
        have hProd : (Real.sqrt 2 * (3 * Real.pi / 2) ^ (1 / 3 : ℝ)) * semicircleSurvival x ^ (1 / 3 : ℝ) ≤
            semicircleRoot x := by
          have hTmp : (Real.sqrt 2 * (3 * Real.pi / 2) ^ (1 / 3 : ℝ)) * semicircleSurvival x ^ (1 / 3 : ℝ) ≤
              Real.sqrt 2 * Real.sqrt (2 - x) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPow13 (Real.sqrt_nonneg 2)
          exact hTmp.trans hRootLB
        have hDiv : (Real.sqrt 2 / 2) * (3 * Real.pi / 2) ^ (1 / 3 : ℝ) ≤
            (semicircleRoot x / 2) * semicircleSurvival x ^ (-(1 / 3 : ℝ)) := by
          have hSp : 0 < semicircleSurvival x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hS0 _
          rw [Real.rpow_neg hS0.le, ← div_eq_mul_inv, le_div_iff₀ hSp]
          linarith only [hProd]
        have h1Le : (1 : ℝ) ≤ (Real.sqrt 2 / 2) * (3 * Real.pi / 2) ^ (1 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hKPos Real.pi_pos.le
          have hL : Real.pi * (1 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
          have hR : Real.pi * ((Real.sqrt 2 / (2 * Real.pi)) * (3 * Real.pi / 2) ^ (1 / 3 : ℝ)) =
              (Real.sqrt 2 / 2) * (3 * Real.pi / 2) ^ (1 / 3 : ℝ) := by field_simp [Real.pi_ne_zero]
          linarith only [this, hL, hR]
        exact h1Le.trans hDiv
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hFTC] at hMono
    linarith only [hMono]
  rcases eq_or_lt_of_le h1.1.2 with hx1Eq | hx1Lt
  · -- `x₁ = 2`: pass `x₁' = 2 - (2 - x₂)/(n + 2) → 2`!
    change x₁ - x₂ ≤ _
    rcases eq_or_lt_of_le hx21 with hEq | hLt
    · rw [hEq, sub_self]; exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.rpow_le_rpow hq₁ hq12 (by norm_num)))
    · let seq (n : ℕ) : ℝ := x₁ - (x₁ - x₂) / ((n : ℝ) + 2)
      have hSeqLim : Tendsto seq atTop (𝓝 x₁) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_add (x₁ - x₂) 2)
      have hL : Tendsto (fun n => seq n - x₂) atTop (𝓝 (x₁ - x₂)) := hSeqLim.sub tendsto_const_nhds
      have hR : Tendsto (fun n => (3 * Real.pi / 2) *
          (semicircleSurvival x₂ ^ (2 / 3 : ℝ) - semicircleSurvival (seq n) ^ (2 / 3 : ℝ)))
          atTop (𝓝 ((3 * Real.pi / 2) * (q₂ ^ (2 / 3 : ℝ) - q₁ ^ (2 / 3 : ℝ)))) := by
        rw [← h1.2, ← h2.2]
        refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
        exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp
          (semicircleSurvival_continuous.continuousAt.tendsto.comp hSeqLim)
      refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => ?_)
      have hnPos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hFrac : (x₁ - x₂) / ((n : ℝ) + 2) < x₁ - x₂ := by
        rw [div_lt_iff₀ hnPos]; nlinarith only [hLt]
      exact hSub (seq n) (by dsimp only [seq]; linarith only [hFrac])
        (by
          have hPos : 0 < (x₁ - x₂) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hLt) hnPos
          change x₁ = 2 at hx1Eq
          dsimp only [seq]; linarith only [hx1Eq, hPos])
  · have h := hSub x₁ hx21 hx1Lt; rwa [h1.2, h2.2] at h

/-- Lower bound on `semicircleLocation` gaps on all of `[0, 1]`:
`(3π / (4 √2)) * (q₂^(2/3) - q₁^(2/3)) ≤ γ_sc(q₁) - γ_sc(q₂)`. -/
theorem semicircleLocation_diff_ge {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq12 : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    (3 * Real.pi / (4 * Real.sqrt 2)) * (q₂ ^ (2 / 3 : ℝ) - q₁ ^ (2 / 3 : ℝ)) ≤
      semicircleLocation q₁ - semicircleLocation q₂ := by
  let x₁ := semicircleLocation q₁
  let x₂ := semicircleLocation q₂
  have h1 := semicircleLocation_spec ⟨hq₁, hq12.trans hq₂⟩
  have h2 := semicircleLocation_spec ⟨hq₁.trans hq12, hq₂⟩
  have hx21 : x₂ ≤ x₁ := by
    rcases eq_or_lt_of_le hq12 with rfl | hlt
    · exact le_rfl
    · exact (semicircleLocation_strictAntiOn ⟨hq₁, hq12.trans hq₂⟩ ⟨hq₁.trans hq12, hq₂⟩ hlt).le
  have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
  -- For EVERY `x ∈ (-2, 2)`: `semicircleRoot x / (2π) ≤ (2√2 / π) * (semicircleSurvival x)^(1/3)`!
  -- Wait: check! `4 - x² = (2 - x)(2 + x) ≤ 4 (2 - x)`, so `√(4 - x²) ≤ 2 √(2 - x)`.
  -- Case 1: `x ∈ [0, 2)`: by `semicircleLocation_depth_bounds_near_edge.1`,
  -- `(√2 / (3π)) (2 - x)^(3/2) ≤ q`, so `√(2 - x) ≤ (3π / √2)^(1/3) * q^(1/3)`!
  -- Thus `√(4 - x²) / (2π) ≤ (1 / π) * (3π / √2)^(1/3) * q^(1/3)`.
  -- Check `(1/π) (3π/√2)^(1/3) ≤ 2 √2 / π ⟺ (3π / √2) ≤ (2 √2)^3 = 16 √2 ⟺ 3π ≤ 32`! TRUE!
  -- Case 2: `x ∈ (-2, 0]`: `q ≥ 1/2`, and `√(4 - x²) / (2π) ≤ 2 / (2π) = 1 / π`.
  -- Check `1 / π ≤ (2 √2 / π) * (1/2)^(1/3) ⟺ 1 ≤ 2 √2 * 2^(-1/3) = 2^(7/6)`! TRUE!
  -- Therefore `-dq/dx ≤ (2 √2 / π) * q(x)^(1/3)` FOR ALL `x ∈ (-2, 2)`!
  -- Integrating `q(x)^(-1/3) * (-dq/dx) ≤ 2 √2 / π` from `x₂` to `x₁`:
  -- `(3/2) * (q₂^(2/3) - q₁^(2/3)) ≤ (2 √2 / π) * (x₁ - x₂)`!
  -- Multiply by `π / (2 √2)`: `(3π / (4 √2)) * (q₂^(2/3) - q₁^(2/3)) ≤ x₁ - x₂`!!
  have hSub (x₂' x₁' : ℝ) (hx2'Lo : -2 < x₂') (hx21' : x₂' ≤ x₁') (hx1'Hi : x₁' < 2) :
      (3 * Real.pi / (4 * Real.sqrt 2)) *
          (semicircleSurvival x₂' ^ (2 / 3 : ℝ) - semicircleSurvival x₁' ^ (2 / 3 : ℝ)) ≤
        x₁' - x₂' := by
    have hDerivS (x : ℝ) (_ : x ∈ Set.uIcc x₂' x₁') :
        HasDerivAt semicircleSurvival (-semicircleRoot x / (2 * Real.pi)) x := by
      have h1' : HasDerivAt (fun t => ∫ y in (2 : ℝ)..t, semicircleRoot y) (semicircleRoot x) x :=
        intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 2 x)
          (hC.stronglyMeasurableAtFilter volume (𝓝 x)) hC.continuousAt
      have hEq : semicircleSurvival = fun t => -(∫ y in (2 : ℝ)..t, semicircleRoot y) / (2 * Real.pi) :=
        funext fun t => by unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
      rw [hEq]; exact h1'.neg.div_const (2 * Real.pi)
    have hSPos (x : ℝ) (hx : x ∈ Icc x₂' x₁') : 0 < semicircleSurvival x := by
      have hA := semicircleSurvival_strictAnti ⟨(hx2'Lo.trans_le hx.1).le, (hx.2.trans_lt hx1'Hi).le⟩
        (by norm_num : (2 : ℝ) ∈ Icc (-2) 2) (hx.2.trans_lt hx1'Hi)
      rwa [semicircleSurvival_two] at hA
    have hDerivF (x : ℝ) (hx : x ∈ Set.uIcc x₂' x₁') :
        HasDerivAt (fun t => -(3 * Real.pi / (4 * Real.sqrt 2)) * semicircleSurvival t ^ (2 / 3 : ℝ))
          ((semicircleRoot x / (4 * Real.sqrt 2)) * semicircleSurvival x ^ (-(1 / 3 : ℝ))) x := by
      rw [Set.uIcc_of_le hx21'] at hx
      have hPos := hSPos x hx
      have hPow := (Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hPos.ne')).comp x
        (hDerivS x (by rwa [Set.uIcc_of_le hx21']))
      convert hPow.const_mul (-(3 * Real.pi / (4 * Real.sqrt 2))) using 1
      · rfl
      · rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num]
        norm_num
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have hContF' : ContinuousOn (fun x => (semicircleRoot x / (4 * Real.sqrt 2)) * semicircleSurvival x ^ (-(1 / 3 : ℝ)))
        (Set.uIcc x₂' x₁') := by
      rw [Set.uIcc_of_le hx21']
      exact (hC.div_const _).continuousOn.mul
        (ContinuousOn.rpow_const semicircleSurvival_continuous.continuousOn fun x hx => Or.inl (hSPos x hx).ne')
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivF hContF'.intervalIntegrable
    have hMono := intervalIntegral.integral_mono_on hx21' hContF'.intervalIntegrable
      (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)) fun x hx => by
        have hS0 : 0 < semicircleSurvival x := hSPos x hx
        have hSp : 0 < semicircleSurvival x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hS0 _
        rw [Real.rpow_neg hS0.le, ← div_eq_mul_inv, div_le_one hSp, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)]
        by_cases hxNN : 0 ≤ x
        · have hx2 : x < 2 := hx.2.trans_lt hx1'Hi
          have hSL : semicircleSurvival x ≤ 1 / 2 := by
            have hA := semicircleSurvival_antitoneOn (by norm_num : (0 : ℝ) ∈ Icc (-2) 2)
              ⟨by linarith only [hxNN], hx2.le⟩ hxNN
            rwa [semicircleSurvival_zero] at hA
          have hDepth := (semicircleLocation_depth_bounds_near_edge ⟨hS0.le, hSL⟩).1
          have hLocEq : semicircleLocation (semicircleSurvival x) = x :=
            semicircleSurvival_strictAnti.injOn (semicircleLocation_spec ⟨hS0.le, hSL.trans (by norm_num)⟩).1
              ⟨by linarith only [hxNN], hx2.le⟩ (semicircleLocation_spec ⟨hS0.le, hSL.trans (by norm_num)⟩).2
          rw [hLocEq] at hDepth
          have hDPos : 0 < 2 - x := sub_pos.mpr hx2
          have hRootUB : semicircleRoot x ≤ 2 * Real.sqrt (2 - x) := by
            unfold semicircleRoot
            have hSq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
            calc Real.sqrt (4 - x ^ 2) ≤ Real.sqrt (4 * (2 - x)) := Real.sqrt_le_sqrt (by nlinarith only [hxNN, hDPos])
              _ = 2 * Real.sqrt (2 - x) := by rw [Real.sqrt_mul (by norm_num), hSq4]
          have hPow13 : Real.sqrt (2 - x) ≤ (3 * Real.pi / Real.sqrt 2) ^ (1 / 3 : ℝ) * semicircleSurvival x ^ (1 / 3 : ℝ) := by
            have h1 : (2 - x) ^ (3 / 2 : ℝ) ≤ (3 * Real.pi / Real.sqrt 2) * semicircleSurvival x := by
              have h2 := mul_le_mul_of_nonneg_left hDepth (by positivity : (0 : ℝ) ≤ 3 * Real.pi / Real.sqrt 2)
              convert h2 using 1; field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
            have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hDPos.le _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
            rw [← Real.rpow_mul hDPos.le, show (3 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 2 by norm_num,
              ← Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hS0.le] at h2
            exact h2
          have hConst : 2 * (3 * Real.pi / Real.sqrt 2) ^ (1 / 3 : ℝ) ≤ 4 * Real.sqrt 2 := by
            suffices hCube : (2 * (3 * Real.pi / Real.sqrt 2) ^ (1 / 3 : ℝ)) ^ 3 ≤ (4 * Real.sqrt 2) ^ 3 by
              by_contra! hGt
              exact not_le_of_gt (pow_lt_pow_left₀ hGt (by positivity) (by norm_num : 3 ≠ 0)) hCube
            have hSq23 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sq, Real.mul_self_sqrt (by norm_num)]
            rw [mul_pow, ← Real.rpow_natCast ((3 * Real.pi / Real.sqrt 2) ^ (1 / 3 : ℝ)),
              ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
              mul_pow, hSq23]
            have hPi : Real.pi < 4 := Real.pi_lt_four
            rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            nlinarith only [hPi, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          calc semicircleRoot x ≤ 2 * ((3 * Real.pi / Real.sqrt 2) ^ (1 / 3 : ℝ) * semicircleSurvival x ^ (1 / 3 : ℝ)) :=
                hRootUB.trans (mul_le_mul_of_nonneg_left hPow13 (by norm_num))
            _ = (2 * (3 * Real.pi / Real.sqrt 2) ^ (1 / 3 : ℝ)) * semicircleSurvival x ^ (1 / 3 : ℝ) := by ring
            _ ≤ (4 * Real.sqrt 2) * semicircleSurvival x ^ (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right hConst hSp.le
            _ = semicircleSurvival x ^ (1 / 3 : ℝ) * (4 * Real.sqrt 2) := by ring
        · have hxNeg : x ≤ 0 := le_of_not_ge hxNN
          have hSG : 1 / 2 ≤ semicircleSurvival x := by
            have hA := semicircleSurvival_antitoneOn ⟨(hx2'Lo.trans_le hx.1).le, by linarith only [hxNeg]⟩
              (by norm_num : (0 : ℝ) ∈ Icc (-2) 2) hxNeg
            rwa [semicircleSurvival_zero] at hA
          have hRoot2 : semicircleRoot x ≤ 2 := by
            unfold semicircleRoot
            calc Real.sqrt (4 - x ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith only [sq_nonneg x])
              _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hP : (1 / 2 : ℝ) ^ (1 / 3 : ℝ) ≤ semicircleSurvival x ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hSG (by norm_num)
          have hC2 : (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 3 : ℝ) * (4 * Real.sqrt 2) := by
            suffices hCube : (2 : ℝ) ^ 3 ≤ ((1 / 2 : ℝ) ^ (1 / 3 : ℝ) * (4 * Real.sqrt 2)) ^ 3 by
              by_contra! hGt
              exact not_le_of_gt (pow_lt_pow_left₀ hGt (by positivity) (by norm_num : 3 ≠ 0)) hCube
            have hSq23 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sq, Real.mul_self_sqrt (by norm_num)]
            rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)),
              ← Real.rpow_mul (by norm_num), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
              mul_pow, hSq23]
            have hSq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
            nlinarith only [hSq2]
          exact hRoot2.trans (hC2.trans (mul_le_mul_of_nonneg_right hP (by positivity)))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hFTC] at hMono
    linarith only [hMono]
  -- Pass interior endpoints `x₂' → x₂`, `x₁' → x₁`!
  change _ ≤ x₁ - x₂
  rcases eq_or_lt_of_le hx21 with hEq | hLt
  · have hqEq : q₁ = q₂ := by
      have h1' : semicircleSurvival x₁ = q₁ := h1.2
      have h2' : semicircleSurvival x₂ = q₂ := h2.2
      rw [← h1', ← h2', hEq]
    rw [hqEq, sub_self, mul_zero, hEq, sub_self]
  · let a_n (n : ℕ) : ℝ := x₂ + (x₁ - x₂) / ((n : ℝ) + 4)
    let b_n (n : ℕ) : ℝ := x₁ - (x₁ - x₂) / ((n : ℝ) + 4)
    have hDiv0 : Tendsto (fun n : ℕ => (x₁ - x₂) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_div_add (x₁ - x₂) 4
    have haLim : Tendsto a_n atTop (𝓝 x₂) := by simpa only [add_zero] using tendsto_const_nhds.add hDiv0
    have hbLim : Tendsto b_n atTop (𝓝 x₁) := by simpa only [sub_zero] using tendsto_const_nhds.sub hDiv0
    have hL : Tendsto (fun n => (3 * Real.pi / (4 * Real.sqrt 2)) *
        (semicircleSurvival (a_n n) ^ (2 / 3 : ℝ) - semicircleSurvival (b_n n) ^ (2 / 3 : ℝ)))
        atTop (𝓝 ((3 * Real.pi / (4 * Real.sqrt 2)) * (q₂ ^ (2 / 3 : ℝ) - q₁ ^ (2 / 3 : ℝ)))) := by
      rw [← h1.2, ← h2.2]
      refine tendsto_const_nhds.mul (Tendsto.sub ?_ ?_)
      · exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp
          (semicircleSurvival_continuous.continuousAt.tendsto.comp haLim)
      · exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp
          (semicircleSurvival_continuous.continuousAt.tendsto.comp hbLim)
    refine le_of_tendsto_of_tendsto hL (hbLim.sub haLim) (Eventually.of_forall fun n => ?_)
    have hn4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hStepPos : 0 < (x₁ - x₂) / ((n : ℝ) + 4) := div_pos (sub_pos.mpr hLt) (by positivity)
    have hStepLe : (x₁ - x₂) / ((n : ℝ) + 4) ≤ (x₁ - x₂) / 4 :=
      div_le_div_of_nonneg_left (sub_pos.mpr hLt).le (by norm_num) hn4
    exact hSub (a_n n) (b_n n) (by dsimp only [a_n]; linarith only [h2.1.1, hStepPos])
      (by dsimp only [a_n, b_n]; linarith only [hStepLe, hLt])
      (by dsimp only [b_n]; linarith only [h1.1.2, hStepPos])

/-! ### Part 2: Global GUE & Watermelon Semicircle Tail Concentration -/

/-- Simple `O(n)` upper bound on `gueCountVarianceProxy n s` valid for ALL `s ∈ ℝ`. -/
theorem gueCountVarianceProxy_le_card (n : ℕ) (s : ℝ) :
    gueCountVarianceProxy n s ≤ (n : ℝ) := by
  have hSym : ∀ i j : Fin n, gueCountGram n s i j = gueCountGram n s j i := fun i j => by
    unfold gueCountGram; simp only [Matrix.of_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => mul_comm _ _
  have hSqNN : 0 ≤ (gueCountGram n s * gueCountGram n s).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hSym j i]; exact mul_self_nonneg _
  have hTrLe : (gueCountGram n s).trace ≤ (n : ℝ) := by
    rw [Matrix.trace]
    have hEach (i : Fin n) : gueCountGram n s i i ≤ 1 := by
      unfold gueCountGram; simp only [Matrix.of_apply]
      have hInt : Integrable (fun x => gaussianHermite i.val x * gaussianHermite i.val x) (gaussianReal 0 1) :=
        integrable_gaussianHermite_mul i.val i.val
      have h1 := setIntegral_le_integral (s := Ioi s) hInt (Eventually.of_forall fun x => mul_self_nonneg _)
      rwa [integral_gaussianHermite_mul, if_pos rfl] at h1
    exact (Finset.sum_le_sum fun i _ => hEach i).trans_eq (by simp)
  unfold gueCountVarianceProxy
  linarith only [hSqNN, hTrLe]

/-- Reflection symmetry `(gueCountGram n (-s)).trace = n - (gueCountGram n s).trace`. -/
theorem gueCountGram_trace_neg (n : ℕ) (s : ℝ) :
    (gueCountGram n (-s)).trace = (n : ℝ) - (gueCountGram n s).trace := by
  rw [gueCountGram_trace_eq_integralKernel_diag, gueCountGram_trace_eq_integralKernel_diag]
  let μ := gaussianReal 0 1
  let K (x : ℝ) := gaussianHermiteKernel n x x
  have hI : Integrable K μ := integrable_finsetSum _ fun j _ => integrable_gaussianHermite_mul j.val j.val
  have hTot : (∫ x, K x ∂μ) = (n : ℝ) := by
    unfold K gaussianHermiteKernel
    rw [integral_finsetSum _ fun j _ => integrable_gaussianHermite_mul j.val j.val]
    simp only [μ, integral_gaussianHermite_mul, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  letI : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hMap : (μ.restrict (Iio s)).map Neg.neg = μ.restrict (Ioi (-s)) := by
    have hPre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (-s) = Iio s := by ext x; simp
    rw [← hPre, ← Measure.restrict_map measurable_neg measurableSet_Ioi]
    simp [μ, gaussianReal_map_neg]
  have hEq : (∫ x in Ioi (-s), K x ∂μ) = ∫ x in Iic s, K x ∂μ := by
    have hASM : AEStronglyMeasurable K ((μ.restrict (Iio s)).map Neg.neg) := by
      rw [hMap]; exact (hI.restrict (s := Ioi (-s))).aestronglyMeasurable
    rw [← restrict_Iio_eq_restrict_Iic, ← hMap, integral_map measurable_neg.aemeasurable hASM]
    refine setIntegral_congr_fun measurableSet_Iio fun x _ => gaussianHermiteKernel_diag_neg n x
  have hAdd := integral_add_compl measurableSet_Ioi hI (s := Ioi s)
  rw [compl_Ioi, hTot] at hAdd
  linarith only [hEq, hAdd]

/-- Global uniform GUE semicircle count concentration on ALL of `ℝ`:
for any `ε > 0`, with probability `→ 1` as `n → ∞`, the empirical count of `standardGaussianCoordinates`
matches `n * semicircleSurvival (s / √n)` within `ε * n` simultaneously for all `s ∈ ℝ`! -/
theorem eventually_standardGUE_semicircle_tailApprox {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      standardGaussianCoordinates (HermitianCoordinate n)
        {z | ¬ TallTailApprox ε
          (fun s => (gueCountAbove (Real.sqrt (n : ℝ) * s)
            (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) / (n : ℝ))
          semicircleSurvival} ≤ ENNReal.ofReal (ε / 8) := by
  -- Choose a finite deterministic mesh of `M` thresholds in `(-2 + η, 2 - η)` with `semicircleSurvival (2 - η) < ε / 4`!
  let η : ℝ := min (1 / 2) (ε / 4)
  have hηPos : 0 < η := lt_min (by norm_num) (by positivity)
  have hηHalf : η ≤ 1 / 2 := min_le_left _ _
  have hSurvEdge : semicircleSurvival (2 - η) ≤ ε / 4 := by
    have hMem2 : (2 - η : ℝ) ∈ Icc (-2 : ℝ) 2 := ⟨by linarith only [hηHalf], by linarith only [hηPos]⟩
    have hqIn : semicircleSurvival (2 - η) ∈ Icc (0 : ℝ) (1 / 2) := by
      have h1 := semicircleSurvival_antitoneOn hMem2 (by norm_num : (2 : ℝ) ∈ Icc (-2) 2) (by linarith only [hηPos])
      rw [semicircleSurvival_two] at h1
      have h2 := semicircleSurvival_antitoneOn (by norm_num : (0 : ℝ) ∈ Icc (-2) 2) hMem2 (by linarith only [hηHalf])
      rw [semicircleSurvival_zero] at h2
      exact ⟨h1, h2⟩
    have h := (semicircleLocation_depth_bounds_near_edge hqIn).2
    have hqIn01 : semicircleSurvival (2 - η) ∈ Icc (0 : ℝ) 1 := ⟨hqIn.1, hqIn.2.trans (by norm_num)⟩
    have hLoc : semicircleLocation (semicircleSurvival (2 - η)) = 2 - η :=
      semicircleSurvival_strictAnti.injOn (semicircleLocation_spec hqIn01).1 hMem2 (semicircleLocation_spec hqIn01).2
    rw [hLoc, sub_sub_cancel] at h
    have hPow : η ^ (3 / 2 : ℝ) ≤ η := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hηPos (hηHalf.trans (by norm_num)) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hPi : (2 : ℝ) / (3 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    calc semicircleSurvival (2 - η) ≤ 1 * η := h.trans (mul_le_mul hPi hPow (Real.rpow_nonneg hηPos.le _) zero_le_one)
      _ = η := one_mul _
      _ ≤ ε / 4 := min_le_right _ _
  -- Mesh points `g_j = -2 + η + j * (4 - 2η) / M` covering `[-(2-η), 2-η]` with step `< ε / 2`!
  let M : ℕ := max 2 ⌈(8 : ℝ) / ε⌉₊
  have hMPos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have hStep : (4 - 2 * η) / (M : ℝ) ≤ ε / 2 := by
    have hMGe : 8 / ε ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    rw [div_le_iff₀ (by exact_mod_cast hMPos)]
    have h1 := mul_le_mul_of_nonneg_left hMGe (half_pos hε).le
    have h2 : ε / 2 * (8 / ε) = 4 := by field_simp [hε.ne']; ring
    linarith only [h1, h2, hηPos]
  let g (j : Fin (M + 1)) : ℝ := -(2 - η) + (j.val : ℝ) * ((4 - 2 * η) / (M : ℝ))
  have hgBnd (j : Fin (M + 1)) : |g j| ≤ 2 - η := by
    have h0 : (0 : ℝ) ≤ (j.val : ℝ) * ((4 - 2 * η) / (M : ℝ)) := by
      have : 0 ≤ 4 - 2 * η := by linarith only [hηHalf]
      positivity
    have h1 : (j.val : ℝ) * ((4 - 2 * η) / (M : ℝ)) ≤ 4 - 2 * η := by
      have hj : (j.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have h2 := mul_le_mul_of_nonneg_right hj (div_nonneg (show 0 ≤ 4 - 2 * η by linarith only [hηHalf]) (Nat.cast_nonneg M))
      rwa [mul_div_cancel₀ _ (by exact_mod_cast hMPos.ne' : (M : ℝ) ≠ 0)] at h2
    exact abs_le.mpr ⟨by dsimp only [g]; linarith only [h0], by dsimp only [g]; linarith only [h1]⟩
  -- For large `n`, at EVERY grid point `g j`, `hermiteWaveAction n (√n * |g j|) ≤ 1`,
  -- mean error `≤ (ε / 8) * n`, and Bernstein tail at `r = (ε / 8) * n` is `≤ (ε / 8) / (2 * (M + 1))`!
  let r_c : ℝ := ε / 8
  have hrcPos : 0 < r_c := by positivity
  let c_exp : ℝ := r_c ^ 2 / (4 * (1 + r_c))
  have hcexpPos : 0 < c_exp := by positivity
  have hExp0 : Tendsto (fun n : ℕ => ((2 * (M + 1) : ℕ) : ℝ) * Real.exp (-c_exp * (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-c_exp * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcexpPos) tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using h1.const_mul ((2 * (M + 1) : ℕ) : ℝ)
  have hMeanN : Tendsto (fun n : ℕ => (26 / Real.pi) * Real.log (2 / η) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hActN : Tendsto (fun n : ℕ => (2 - η) / ((η / 2) ^ (3 / 2 : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat ((2 - η) / (η / 2) ^ (3 / 2 : ℝ))
    exact h1.congr fun n => by rw [div_div]
  filter_upwards [eventually_gt_atTop (0 : ℕ), hExp0.eventually (gt_mem_nhds hrcPos),
    hMeanN.eventually (gt_mem_nhds hrcPos), hActN.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hExpSmall hMeanSmall hActSmall
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hSqNPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  -- Bad event at each grid point `j`: count deviates from `n * semicircleSurvival (g j)` by `≥ (ε/4) * n`
  let Bad (j : Fin (M + 1)) : Set (HermitianCoordinate n → ℝ) :=
    {z | (ε / 4) * (n : ℝ) ≤ |((gueCountAbove (Real.sqrt (n : ℝ) * g j)
        (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ)) - (n : ℝ) * semicircleSurvival (g j)|}
  have hBadEach (j : Fin (M + 1)) :
      standardGaussianCoordinates (HermitianCoordinate n) (Bad j) ≤
        ENNReal.ofReal (2 * Real.exp (-c_exp * (n : ℝ))) := by
    let s := Real.sqrt (n : ℝ) * g j
    -- Mean error `|trace - n * semicircleSurvival (g j)| ≤ r_c * n`:
    have hMeanErr : |(gueCountGram n s).trace - (n : ℝ) * semicircleSurvival (g j)| ≤ r_c * (n : ℝ) := by
      have hAbsGj := hgBnd j
      have hActPos (u : ℝ) (hu0 : 0 ≤ u) (huLe : u ≤ 2 - η) :
          hermiteWaveAction n (Real.sqrt (n : ℝ) * u) ≤ 1 := by
        unfold hermiteWaveAction hermiteWaveFrequencySq
        have hFreq : (n : ℝ) * (η / 2) ≤ (n : ℝ) + 1 / 2 - (Real.sqrt (n : ℝ) * u) ^ 2 / 4 := by
          rw [mul_pow, Real.sq_sqrt hnPos.le]
          have h1 : u ^ 2 ≤ (2 - η) ^ 2 := by nlinarith only [hu0, huLe, hηHalf]
          have h2 : η / 2 ≤ 1 - (2 - η) ^ 2 / 4 := by nlinarith only [hηPos, hηHalf]
          nlinarith only [h1, h2, hnPos]
        have hFreqPos : 0 < (n : ℝ) + 1 / 2 - (Real.sqrt (n : ℝ) * u) ^ 2 / 4 := by
          have : 0 < (n : ℝ) * (η / 2) := by positivity
          linarith only [this, hFreq]
        rw [div_le_one (mul_pos (mul_pos (by norm_num) hFreqPos) (Real.sqrt_pos.mpr hFreqPos))]
        have hPow : ((n : ℝ) * (η / 2)) ^ (3 / 2 : ℝ) ≤
            ((n : ℝ) + 1 / 2 - (Real.sqrt (n : ℝ) * u) ^ 2 / 4) *
              Real.sqrt ((n : ℝ) + 1 / 2 - (Real.sqrt (n : ℝ) * u) ^ 2 / 4) := by
          have h1 := Real.rpow_le_rpow (by positivity) hFreq (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hEq : ((n : ℝ) + 1 / 2 - (Real.sqrt (n : ℝ) * u) ^ 2 / 4) ^ (3 / 2 : ℝ) =
              ((n : ℝ) + 1 / 2 - (Real.sqrt (n : ℝ) * u) ^ 2 / 4) *
                Real.sqrt ((n : ℝ) + 1 / 2 - (Real.sqrt (n : ℝ) * u) ^ 2 / 4) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hFreqPos, Real.rpow_one, ← Real.sqrt_eq_rpow]
          rwa [← hEq]
        rw [Real.mul_rpow hnPos.le (half_pos hηPos).le] at hPow
        have hN32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnPos, Real.rpow_one, ← Real.sqrt_eq_rpow]
        rw [hN32] at hPow
        have hSmall : 2 - η < (η / 2) ^ (3 / 2 : ℝ) * (n : ℝ) := (div_lt_one (by positivity)).mp hActSmall
        have hMul := mul_le_mul_of_nonneg_right (huLe.trans hSmall.le) hSqNPos.le
        have hProdNN : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * (η / 2) ^ (3 / 2 : ℝ) := by positivity
        nlinarith only [hPow, hMul, hProdNN, hu0, hSqNPos]
      have hLogEq (u : ℝ) (huLe : u ≤ 2 - η) :
          2 * Real.sqrt (n : ℝ) / (2 * Real.sqrt (n : ℝ) - Real.sqrt (n : ℝ) * u) ≤ 2 / η := by
        have hDen : Real.sqrt (n : ℝ) * η ≤ 2 * Real.sqrt (n : ℝ) - Real.sqrt (n : ℝ) * u := by
          nlinarith only [huLe, hSqNPos]
        have hDenPos : 0 < 2 * Real.sqrt (n : ℝ) - Real.sqrt (n : ℝ) * u :=
          (mul_pos hSqNPos hηPos).trans_le hDen
        rw [div_le_div_iff₀ hDenPos hηPos]
        nlinarith only [hDen, hSqNPos, hηPos]
      have hMeanPos (u : ℝ) (hu0 : 0 ≤ u) (huLe : u ≤ 2 - η) :
          |(gueCountGram n (Real.sqrt (n : ℝ) * u)).trace - (n : ℝ) * semicircleSurvival u| ≤ r_c * (n : ℝ) := by
        have hErr := gueCountGram_trace_semicircle_error hn (mul_nonneg hSqNPos.le hu0)
          (by nlinarith only [huLe, hSqNPos, hηPos]) (hActPos u hu0 huLe)
        rw [mul_div_cancel_left₀ _ hSqNPos.ne'] at hErr
        have hL1 : Real.log (2 * Real.sqrt (n : ℝ) / (2 * Real.sqrt (n : ℝ) - Real.sqrt (n : ℝ) * u)) ≤
            Real.log (2 / η) := Real.log_le_log (by
              have : 0 < 2 * Real.sqrt (n : ℝ) - Real.sqrt (n : ℝ) * u := by nlinarith only [huLe, hSqNPos, hηPos]
              positivity) (hLogEq u huLe)
        have hL2 : (26 / Real.pi) * Real.log (2 / η) ≤ r_c * (n : ℝ) :=
          ((div_lt_iff₀ hnPos).mp hMeanSmall).le
        exact hErr.trans ((mul_le_mul_of_nonneg_left hL1 (by positivity)).trans hL2)
      by_cases hNonneg : 0 ≤ g j
      · exact hMeanPos (g j) hNonneg ((abs_le.mp hAbsGj).2)
      · have hNeg : 0 ≤ -g j := by linarith only [hNonneg]
        have hNegLe : -g j ≤ 2 - η := by linarith only [(abs_le.mp hAbsGj).1]
        have hE := hMeanPos (-g j) hNeg hNegLe
        have hTr := gueCountGram_trace_neg n (Real.sqrt (n : ℝ) * (-g j))
        rw [show -(Real.sqrt (n : ℝ) * (-g j)) = s by dsimp only [s]; ring] at hTr
        have hS := semicircleSurvival_neg_eq (g j)
        rw [hTr, show (n : ℝ) - (gueCountGram n (Real.sqrt (n : ℝ) * (-g j))).trace - (n : ℝ) * semicircleSurvival (g j) =
            -((gueCountGram n (Real.sqrt (n : ℝ) * (-g j))).trace - (n : ℝ) * semicircleSurvival (-g j)) by
          rw [hS]; ring, abs_neg]
        exact hE
    -- Split `Bad j` into upper and lower signed Bernstein deviations at `r = r_c * n`!
    have hSub : Bad j ⊆
        {z | r_c * (n : ℝ) ≤ 1 * ((gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) - (gueCountGram n s).trace)} ∪
        {z | r_c * (n : ℝ) ≤ (-1) * ((gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) - (gueCountGram n s).trace)} := by
      intro z hz
      have hTri := abs_sub_le ((gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ))
        (gueCountGram n s).trace ((n : ℝ) * semicircleSurvival (g j))
      have hDev : r_c * (n : ℝ) ≤ |(gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) - (gueCountGram n s).trace| := by
        simp only [Bad, mem_setOf_eq, r_c, s] at hz hMeanErr hTri ⊢; linarith only [hz, hTri, hMeanErr]
      rcases le_abs.mp hDev with h1 | h2
      · exact Or.inl (by simpa only [Set.mem_setOf_eq, one_mul] using! h1)
      · exact Or.inr (by simpa only [Set.mem_setOf_eq, neg_one_mul] using! h2)
    have hBnd (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
        standardGaussianCoordinates (HermitianCoordinate n)
          {z | r_c * (n : ℝ) ≤ σ * ((gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) - (gueCountGram n s).trace)} ≤
          ENNReal.ofReal (Real.exp (-c_exp * (n : ℝ))) := by
      refine (standardGUE_countAbove_signed_deviation_bernstein n s (r_c * (n : ℝ)) σ (by positivity) hσ).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hV := gueCountVarianceProxy_le_card n s
      have hV0 := gueCountVarianceProxy_nonneg n s
      have hDen : 4 * (gueCountVarianceProxy n s + r_c * (n : ℝ)) ≤ 4 * (1 + r_c) * (n : ℝ) := by linarith only [hV]
      have hFrac : c_exp * (n : ℝ) ≤ (r_c * (n : ℝ)) ^ 2 / (4 * (gueCountVarianceProxy n s + r_c * (n : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        have hEq : c_exp * (n : ℝ) * (4 * (1 + r_c) * (n : ℝ)) = (r_c * (n : ℝ)) ^ 2 := by
          dsimp only [c_exp]; field_simp [(by positivity : 1 + r_c ≠ 0)]
        have h1 := mul_le_mul_of_nonneg_left hDen (by positivity : 0 ≤ c_exp * (n : ℝ))
        linarith only [h1, hEq]
      rw [neg_div, neg_mul]; exact neg_le_neg hFrac
    refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (hBnd 1 (Or.inl rfl)) (hBnd (-1) (Or.inr rfl))).trans_eq ?_
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
  -- If `z ∉ ⋃ j, Bad j`, then `TallTailApprox ε` holds for ALL `x ∈ ℝ`!
  have hGoodSub : {z | ¬ TallTailApprox ε
      (fun x => (gueCountAbove (Real.sqrt (n : ℝ) * x) (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) / (n : ℝ))
      semicircleSurvival} ⊆ ⋃ j : Fin (M + 1), Bad j := by
    intro z hz
    by_contra hNot
    rw [mem_iUnion, not_exists] at hNot
    apply hz
    intro x
    let T (u : ℝ) : ℝ := (gueCountAbove (Real.sqrt (n : ℝ) * u) (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) / (n : ℝ)
    have hTAnti : Antitone T := fun u v huv => by
      apply div_le_div_of_nonneg_right _ hnPos.le
      exact_mod_cast Finset.sum_le_sum fun i _ => by
        by_cases h : Real.sqrt (n : ℝ) * v < sortedEigenvalues (hermitianOfCoordinates z) i
        · have h' : Real.sqrt (n : ℝ) * u < sortedEigenvalues (hermitianOfCoordinates z) i :=
            (mul_le_mul_of_nonneg_left huv hSqNPos.le).trans_lt h
          simp [h, h']
        · simp [h]
    have hT01 (u : ℝ) : 0 ≤ T u ∧ T u ≤ 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hnPos.le, (div_le_one hnPos).mpr ?_⟩
      exact_mod_cast (gueCountAbove_le_card (Real.sqrt (n : ℝ) * u)
        (sortedEigenvalues (hermitianOfCoordinates z))).trans_eq (by simp)
    have hSAnti : Antitone semicircleSurvival := fun u v huv => by
      have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
      unfold semicircleSurvival
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hSplit := intervalIntegral.integral_add_adjacent_intervals
        (hC.intervalIntegrable (μ := volume) u v) (hC.intervalIntegrable (μ := volume) v 2)
      have hNN : 0 ≤ ∫ x in u..v, semicircleRoot x :=
        intervalIntegral.integral_nonneg huv fun _ _ => Real.sqrt_nonneg _
      linarith only [hSplit, hNN]
    have hGrid (j : Fin (M + 1)) : |T (g j) - semicircleSurvival (g j)| ≤ ε / 4 := by
      have h1 : |((gueCountAbove (Real.sqrt (n : ℝ) * g j)
          (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ)) - (n : ℝ) * semicircleSurvival (g j)| < (ε / 4) * (n : ℝ) :=
        not_le.mp (hNot j)
      have hEqT : T (g j) - semicircleSurvival (g j) =
          ((gueCountAbove (Real.sqrt (n : ℝ) * g j) (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) -
            (n : ℝ) * semicircleSurvival (g j)) / (n : ℝ) := by
        dsimp only [T]; field_simp [hnPos.ne']
      rw [hEqT, abs_div, abs_of_pos hnPos, div_le_iff₀ hnPos]
      exact h1.le
    -- For any `x ∈ ℝ`, find bracket from the mesh `g`!
    have hS01 (u : ℝ) : 0 ≤ semicircleSurvival u ∧ semicircleSurvival u ≤ 1 := by
      have hZeroOut (y : ℝ) (hy : 2 ≤ |y|) : semicircleRoot y = 0 := by
        unfold semicircleRoot; apply Real.sqrt_eq_zero_of_nonpos
        have hSq : 4 ≤ y ^ 2 := by nlinarith only [sq_abs y, hy]
        linarith only [hSq]
      have hHi : semicircleSurvival 2 = 0 := semicircleSurvival_two
      have hLo : semicircleSurvival (-2) = 1 := semicircleSurvival_neg_two
      have hGe2 (y : ℝ) (hy : 2 ≤ y) : semicircleSurvival y = 0 := by
        unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
        have h0 : (∫ w in (2 : ℝ)..y, semicircleRoot w) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => by
            rw [Set.uIcc_of_le hy] at hw; exact hZeroOut w (by rw [abs_of_nonneg (by linarith only [hw.1])]; exact hw.1),
            intervalIntegral.integral_zero]
        rw [h0, neg_zero, zero_div]
      have hLeNeg2 (y : ℝ) (hy : y ≤ -2) : semicircleSurvival y = 1 := by
        have h := semicircleSurvival_neg_eq (-y); rw [neg_neg, hGe2 (-y) (by linarith only [hy]), sub_zero] at h; exact h
      by_cases h1 : 2 ≤ u
      · rw [hGe2 u h1]; norm_num
      · by_cases h2 : u ≤ -2
        · rw [hLeNeg2 u h2]; norm_num
        · exact ⟨hHi ▸ hSAnti (le_of_not_ge h1), hLo ▸ hSAnti (le_of_not_ge h2)⟩
    have hUpper (y : ℝ) : T y ≤ semicircleSurvival (y - ε) + ε := by
      by_cases hGe : 2 - η ≤ y
      · have hgL : g (Fin.last M) = 2 - η := by
          dsimp only [g]; rw [Fin.val_last, mul_div_cancel₀ _ (by exact_mod_cast hMPos.ne')]; ring
        have hG := (abs_le.mp (hGrid (Fin.last M))).2
        rw [hgL] at hG
        have h1 : T y ≤ ε / 2 := by have := hTAnti hGe; linarith only [this, hG, hSurvEdge]
        linarith only [h1, (hS01 (y - ε)).1, hε]
      · by_cases hLe : y ≤ -(2 - η)
        · have hS1 : 1 - ε / 4 ≤ semicircleSurvival (y - ε) := by
            have h1 := hSAnti (show y - ε ≤ -(2 - η) by linarith only [hLe, hε])
            rw [semicircleSurvival_neg_eq] at h1; linarith only [h1, hSurvEdge]
          linarith only [(hT01 y).2, hS1, hε]
        · push_neg at hGe hLe
          let idx : ℕ := ⌊(y - (-(2 - η))) / ((4 - 2 * η) / (M : ℝ))⌋₊
          have hStepPos : 0 < (4 - 2 * η) / (M : ℝ) := div_pos (by linarith only [hηHalf]) (by exact_mod_cast hMPos)
          have hIdxLt : idx < M := by
            refine Nat.floor_lt (div_nonneg (by linarith only [hLe]) hStepPos.le) |>.mpr ?_
            rw [div_lt_iff₀ hStepPos, mul_div_cancel₀ _ (by exact_mod_cast hMPos.ne')]
            linarith only [hGe]
          let j : Fin (M + 1) := ⟨idx, by omega⟩
          have hgjLe : g j ≤ y := by
            change -(2 - η) + (idx : ℝ) * ((4 - 2 * η) / (M : ℝ)) ≤ y
            have h1 : (idx : ℝ) ≤ (y - (-(2 - η))) / ((4 - 2 * η) / (M : ℝ)) :=
              Nat.floor_le (div_nonneg (show 0 ≤ y - -(2 - η) by linarith only [hLe]) hStepPos.le)
            have h2 : (idx : ℝ) * ((4 - 2 * η) / (M : ℝ)) ≤ y - (-(2 - η)) := (le_div_iff₀ hStepPos).mp h1
            linarith only [h2]
          have hyLeGj : y - ε ≤ g j := by
            change y - ε ≤ -(2 - η) + (idx : ℝ) * ((4 - 2 * η) / (M : ℝ))
            have h1 : (y - (-(2 - η))) / ((4 - 2 * η) / (M : ℝ)) < (idx : ℝ) + 1 :=
              Nat.lt_floor_add_one ((y - (-(2 - η))) / ((4 - 2 * η) / (M : ℝ)))
            have h2 : y - (-(2 - η)) < ((idx : ℝ) + 1) * ((4 - 2 * η) / (M : ℝ)) := (div_lt_iff₀ hStepPos).mp h1
            linarith only [h2, hStep, hε]
          have hTle := hTAnti hgjLe
          have hSge := hSAnti hyLeGj
          have hG := (abs_le.mp (hGrid j)).2
          linarith only [hTle, hSge, hG, hε]
    have hLower (y : ℝ) : semicircleSurvival (y + ε) - ε ≤ T y := by
      by_cases hGe : 2 - η ≤ y + ε
      · have hS0 : semicircleSurvival (y + ε) ≤ ε / 4 := (hSAnti hGe).trans hSurvEdge
        linarith only [hS0, (hT01 y).1, hε]
      · by_cases hLe : y ≤ -(2 - η)
        · have hg0 : g 0 = -(2 - η) := by dsimp only [g]; simp
          have hG := (abs_le.mp (hGrid 0)).1
          rw [hg0, semicircleSurvival_neg_eq] at hG
          have hTge := hTAnti hLe
          linarith only [hTge, hG, hSurvEdge, (hS01 (y + ε)).2, hε]
        · push_neg at hGe hLe
          let idx : ℕ := ⌈(y - (-(2 - η))) / ((4 - 2 * η) / (M : ℝ))⌉₊
          have hStepPos : 0 < (4 - 2 * η) / (M : ℝ) := div_pos (by linarith only [hηHalf]) (by exact_mod_cast hMPos)
          have hIdxLe : idx ≤ M := by
            refine Nat.ceil_le.mpr ?_
            rw [div_le_iff₀ hStepPos, mul_div_cancel₀ _ (by exact_mod_cast hMPos.ne')]
            linarith only [hGe, hε]
          let j : Fin (M + 1) := ⟨idx, Nat.lt_succ_of_le hIdxLe⟩
          have hyLeGj : y ≤ g j := by
            change y ≤ -(2 - η) + (idx : ℝ) * ((4 - 2 * η) / (M : ℝ))
            have h1 : (y - (-(2 - η))) / ((4 - 2 * η) / (M : ℝ)) ≤ (idx : ℝ) :=
              Nat.le_ceil ((y - (-(2 - η))) / ((4 - 2 * η) / (M : ℝ)))
            have h2 : y - (-(2 - η)) ≤ (idx : ℝ) * ((4 - 2 * η) / (M : ℝ)) := (div_le_iff₀ hStepPos).mp h1
            linarith only [h2]
          have hgjLe : g j ≤ y + ε := by
            change -(2 - η) + (idx : ℝ) * ((4 - 2 * η) / (M : ℝ)) ≤ y + ε
            have h1 : (idx : ℝ) ≤ (y - (-(2 - η))) / ((4 - 2 * η) / (M : ℝ)) + 1 :=
              (Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ y - -(2 - η) by linarith only [hLe]) hStepPos.le)).le
            have h2 : (idx : ℝ) * ((4 - 2 * η) / (M : ℝ)) ≤ y - (-(2 - η)) + (4 - 2 * η) / (M : ℝ) := by
              have h' := mul_le_mul_of_nonneg_right h1 hStepPos.le
              rwa [add_mul, one_mul, div_mul_cancel₀ _ hStepPos.ne'] at h'
            linarith only [h2, hStep, hε]
          have hTge := hTAnti hyLeGj
          have hSle := hSAnti hgjLe
          have hG := (abs_le.mp (hGrid j)).1
          linarith only [hTge, hSle, hG, hε]
    exact ⟨hLower x, hUpper x⟩
  refine (measure_mono hGoodSub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => hBadEach j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hEq : ((M + 1 : ℕ) : ℝ) * (2 * Real.exp (-c_exp * (n : ℝ))) =
      ((2 * (M + 1) : ℕ) : ℝ) * Real.exp (-c_exp * (n : ℝ)) := by push_cast; ring
  rw [hEq]; exact hExpSmall.le

/-- Fixed-time empirical tail concentration of `closedWatermelonLaw (n - 1)` around the
semicircle survival function with scale `√(t(1-t) * n)`! -/
theorem eventually_closedWatermelon_fixedTime_tailApprox {t : UnitTime}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) {A : ℝ} (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → (n : ℝ) = A * (k : ℝ) →
      (closedWatermelonLaw (n - 1) : Measure (Block (n - 1)))
        {p | ¬ TallTailApprox ε
          (tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k))
          (fun z => A * semicircleSurvival (z / Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))))} ≤
        ENNReal.ofReal (ε / 8) := by
  let s_t : ℝ := bridgeSnapshotScale t
  have hstPos : 0 < s_t := bridgeSnapshotScale_pos ht0 ht1
  let δ : ℝ := min ε (min (ε / (2 * A)) (ε / (2 * Real.sqrt A * s_t)))
  have hδPos : 0 < δ := lt_min hε (lt_min (by positivity) (by positivity))
  have hGUE := eventually_standardGUE_semicircle_tailApprox hδPos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hGUE
  have hK : Tendsto (fun k : ℕ => A * (k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hA tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hK.eventually_ge_atTop (N₀ : ℝ)] with k hk hAK
  intro n hn hnEq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hnGe : N₀ ≤ m + 1 := by exact_mod_cast (hAK.trans_eq hnEq.symm)
  have hG := hN₀ (m + 1) hnGe
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnPos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hSqK : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hk
  let E_GUE : Set (HermitianCoordinate (m + 1) → ℝ) :=
    {z | ¬ TallTailApprox δ
      (fun u => (gueCountAbove (Real.sqrt ((m + 1 : ℕ) : ℝ) * u)
        (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) / ((m + 1 : ℕ) : ℝ))
      semicircleSurvival}
  let E_blk : Set (Block m) :=
    {p | ¬ TallTailApprox ε
      (tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k))
      (fun z => A * semicircleSurvival (z / Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))))}
  let ev : Block m → Fin (Fintype.card (Fin (m + 1))) → ℝ :=
    fun p i => p (i.cast (Fintype.card_fin (m + 1))) t
  have hEvM : Measurable ev := (continuous_pi fun i => (continuous_eval_const t).comp (continuous_apply _)).measurable
  have hMapEval : (closedWatermelonLaw m : Measure (Block m)).map ev =
      (standardGaussianCoordinates (HermitianCoordinate (m + 1))).map
        (fun z => s_t • sortedEigenvalues (hermitianOfCoordinates z)) := by
    have h1 : (closedWatermelonLaw m : Measure (Block m)).map ev =
        (hermitianBridgeEigenMeasure (m + 1)).map (fun p => p t) := by
      unfold closedWatermelonLaw
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hEvM (continuous_reverseBlock m).measurable,
        ← closedNonintersectingUnitBridgeLaw_zero_map_descending,
        Measure.map_map (continuous_eval_const t).measurable continuous_bridgeFamilyToDescendingEigenPath.measurable]
      congr 1; funext p i
      change p (i.cast (Fintype.card_fin (m + 1))).rev t = p ((finCongr (Fintype.card_fin (m + 1))) i.rev) t
      congr 2; apply Fin.ext; simp [Fin.val_rev]
    rw [h1, hermitianBridgeEigenMeasure_map_eval]
  -- Transfer via `Measure.map_apply` on the scaled evaluation!
  let F_set : Set (Fin (Fintype.card (Fin (m + 1))) → ℝ) :=
    {x | ¬ TallTailApprox ε
      (tallEmpiricalTail k (fun i : Fin (m + 1) => x (i.cast (Fintype.card_fin (m + 1)).symm) / tallBridgeHeightScale k))
      (fun z => A * semicircleSurvival (z / Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))))}
  let ν_sc : Measure ℝ :=
    volume.withDensity (fun x => ENNReal.ofReal
      (if x ∈ Icc (-2 * Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))) (2 * Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ)))))
        then A * semicircleRoot (x / Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))) /
          (2 * Real.pi * Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))) else 0))
  have hScScalePos : 0 < Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ)))) :=
    Real.sqrt_pos.mpr (mul_pos hA (mul_pos ht0 (sub_pos.mpr ht1)))
  have hScTail (z : ℝ) :
      ν_sc.real (Ici z) = A * semicircleSurvival (z / Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))) := by
    let R := Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))
    have hRPos : 0 < R := hScScalePos
    let f (x : ℝ) : ℝ := if x ∈ Icc (-2 * R) (2 * R) then A * semicircleRoot (x / R) / (2 * Real.pi * R) else 0
    have hfNN (x : ℝ) : 0 ≤ f x := by dsimp only [f]; split_ifs <;> [unfold semicircleRoot; skip] <;> positivity
    have hfInt : Integrable f volume := by
      haveI : IsFiniteMeasure (volume.restrict (Icc (-2 * R) (2 * R))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have hC : Continuous (fun x => A * semicircleRoot (x / R) / (2 * Real.pi * R)) := by
        unfold semicircleRoot; fun_prop
      have hOn : IntegrableOn (fun x => A * semicircleRoot (x / R) / (2 * Real.pi * R)) (Icc (-2 * R) (2 * R)) :=
        hC.continuousOn.integrableOn_compact isCompact_Icc
      exact ((integrable_indicator_iff measurableSet_Icc).mpr hOn).congr (Eventually.of_forall fun x => by
        by_cases hx : x ∈ Icc (-2 * R) (2 * R)
        · simp only [Set.indicator_of_mem hx, f, if_pos hx]
        · simp only [Set.indicator_of_notMem hx, f, if_neg hx])
    rw [measureReal_def, withDensity_apply _ measurableSet_Ici,
      ← ofReal_integral_eq_lintegral_ofReal hfInt.integrableOn (ae_of_all _ hfNN),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => hfNN x)]
    by_cases hzHi : 2 * R ≤ z
    · have h0 : (∫ x in Ici z, f x) = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        have hNeAE : ∀ᵐ x ∂volume, x ≠ 2 * R := by
          rw [ae_iff]; simp only [not_not]; exact measure_singleton (2 * R)
        filter_upwards [hNeAE] with x hne hx
        have hNot : x ∉ Icc (-2 * R) (2 * R) := fun h => hne (le_antisymm h.2 (hzHi.trans hx))
        simp only [f, if_neg hNot]
      rw [h0]
      have hS0 : semicircleSurvival (z / R) = 0 := by
        unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
        have hGe : 2 ≤ z / R := (le_div_iff₀ hRPos).mpr (by linarith only [hzHi])
        have hI0 : (∫ w in (2 : ℝ)..(z / R), semicircleRoot w) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => by
            rw [Set.uIcc_of_le hGe] at hw; unfold semicircleRoot; apply Real.sqrt_eq_zero_of_nonpos; nlinarith only [hw.1],
            intervalIntegral.integral_zero]
        rw [hI0, neg_zero, zero_div]
      rw [hS0, mul_zero]
    · push_neg at hzHi
      let a_lo := max z (-2 * R)
      have haLe : a_lo ≤ 2 * R := max_le hzHi.le (by linarith only [hRPos])
      have hCol : (∫ x in Ici z, f x) = ∫ x in Ioc a_lo (2 * R), A * semicircleRoot (x / R) / (2 * Real.pi * R) := by
        have h1 : (∫ x in Ici z, f x) = ∫ x in Icc a_lo (2 * R), f x := by
          refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ici
            (fun x hx => (le_max_left z (-2 * R)).trans hx.1) fun x hx => ?_
          have hNot : x ∉ Icc (-2 * R) (2 * R) := fun h => hx.2 ⟨max_le hx.1 h.1, h.2⟩
          simp only [f, if_neg hNot]
        rw [h1, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        have hIn : x ∈ Icc (-2 * R) (2 * R) := ⟨(le_max_right z (-2 * R)).trans hx.1.le, hx.2⟩
        simp only [f, if_pos hIn]
      rw [hCol, ← intervalIntegral.integral_of_le haLe]
      have hCh : (∫ x in a_lo..(2 * R), A * semicircleRoot (x / R) / (2 * Real.pi * R)) =
          A / (2 * Real.pi) * (∫ u in (a_lo / R)..(2 : ℝ), semicircleRoot u) := by
        have h1 := intervalIntegral.integral_comp_mul_left (f := semicircleRoot) (a := a_lo) (b := 2 * R) (inv_ne_zero hRPos.ne')
        simp only [inv_inv, smul_eq_mul, inv_mul_eq_div, mul_div_cancel_right₀ 2 hRPos.ne'] at h1
        have hEq : (fun x => A * semicircleRoot (x / R) / (2 * Real.pi * R)) =
            fun x => (A / (2 * Real.pi * R)) * semicircleRoot (x / R) := funext fun x => by ring
        rw [hEq, intervalIntegral.integral_const_mul, h1]
        field_simp [hRPos.ne', Real.pi_ne_zero]
      rw [hCh]
      have hSurvEq : semicircleSurvival (a_lo / R) = semicircleSurvival (z / R) := by
        by_cases hzLo : -2 * R ≤ z
        · have : a_lo = z := max_eq_left hzLo; rw [this]
        · push_neg at hzLo
          have : a_lo = -2 * R := max_eq_right hzLo.le
          rw [this, neg_mul, neg_div, mul_div_cancel_right₀ 2 hRPos.ne', semicircleSurvival_neg_two]
          have hLe : z / R ≤ -2 := (div_le_iff₀ hRPos).mpr (by linarith only [hzLo])
          have h := semicircleSurvival_neg_eq (-(z / R)); rw [neg_neg] at h
          have h0 : semicircleSurvival (-(z / R)) = 0 := by
            unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
            have hI0 : (∫ w in (2 : ℝ)..(-(z / R)), semicircleRoot w) = 0 := by
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => by
                rw [Set.uIcc_of_le (by linarith only [hLe])] at hw
                unfold semicircleRoot; apply Real.sqrt_eq_zero_of_nonpos; nlinarith only [hw.1],
                intervalIntegral.integral_zero]
            rw [hI0, neg_zero, zero_div]
          rw [h0, sub_zero] at h; exact h.symm
      rw [← hSurvEq]; unfold semicircleSurvival; ring
  have hνFin : ν_sc univ ≠ ∞ := by
    let R := Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))
    haveI : IsFiniteMeasure (volume.restrict (Icc (-2 * R) (2 * R))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have hC : Continuous (fun x => A * semicircleRoot (x / R) / (2 * Real.pi * R)) := by
      unfold semicircleRoot; fun_prop
    have hfInt : Integrable (fun x => if x ∈ Icc (-2 * R) (2 * R) then A * semicircleRoot (x / R) / (2 * Real.pi * R) else 0) volume :=
      ((integrable_indicator_iff (s := Icc (-2 * R) (2 * R)) measurableSet_Icc).mpr
        (hC.continuousOn.integrableOn_compact isCompact_Icc)).congr
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ Icc (-2 * R) (2 * R)
          · simp only [Set.indicator_of_mem hx, if_pos hx]
          · simp only [Set.indicator_of_notMem hx, if_neg hx])
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hfInt.2 |>.ne
  have hFMeas : MeasurableSet F_set := by
    have hEq : F_set = ((fun x : Fin (Fintype.card (Fin (m + 1))) → ℝ =>
        fun i : Fin (m + 1) => x (i.cast (Fintype.card_fin (m + 1)).symm) / tallBridgeHeightScale k) ⁻¹'
        {v : Fin (m + 1) → ℝ | TallTailApprox ε (tallEmpiricalTail k v) (fun z => ν_sc.real (Ici z))})ᶜ := by
      ext x; simp only [F_set, mem_compl_iff, mem_preimage, mem_setOf_eq, hScTail]
    rw [hEq]
    exact ((isClosed_tallEmpiricalTailApprox k ε ν_sc hνFin).preimage
      (continuous_pi fun i => (continuous_apply _).div_const _)).measurableSet.compl
  have hPre : ev ⁻¹' F_set = E_blk := by
    ext p
    have hFun : (fun i : Fin (m + 1) => ev p (i.cast (Fintype.card_fin (m + 1)).symm) / tallBridgeHeightScale k) =
        fun i : Fin (m + 1) => p i t / tallBridgeHeightScale k := funext fun i => by
      dsimp only [ev]; rw [Fin.cast_cast, Fin.cast_refl]; rfl
    change (¬ TallTailApprox ε (tallEmpiricalTail k _) _) ↔ (¬ TallTailApprox ε (tallEmpiricalTail k _) _)
    rw [hFun]
  change (closedWatermelonLaw m : Measure (Block m)) E_blk ≤ _
  let g_ev : (HermitianCoordinate (m + 1) → ℝ) → Fin (Fintype.card (Fin (m + 1))) → ℝ :=
    fun z => s_t • sortedEigenvalues (hermitianOfCoordinates z)
  have hgEvM : Measurable g_ev :=
    ((continuous_sortedEigenvalues.comp continuous_hermitianOfCoordinates).const_smul s_t).measurable
  rw [← hPre, ← Measure.map_apply hEvM hFMeas, hMapEval]
  change ((standardGaussianCoordinates (HermitianCoordinate (m + 1))).map g_ev) F_set ≤ _
  rw [Measure.map_apply hgEvM hFMeas]
  have hSub : g_ev ⁻¹' F_set ⊆ E_GUE := by
    intro z hz
    simp only [mem_preimage, g_ev, F_set, mem_setOf_eq] at hz
    intro hApp
    apply hz
    intro x
    let R := Real.sqrt (A * ((t : ℝ) * (1 - (t : ℝ))))
    have hRPos : 0 < R := hScScalePos
    have hScaleEq : Real.sqrt ((m + 1 : ℕ) : ℝ) * s_t = tallBridgeHeightScale k * R := by
      have hReq : R = Real.sqrt A * s_t := by
        dsimp only [R, s_t, bridgeSnapshotScale]
        rw [Real.sqrt_mul hA.le]
      rw [hSqK, hReq, ← mul_assoc, ← Real.sqrt_mul hkPos.le, mul_comm (k : ℝ) A, ← hnEq]
    have hEmpBnd (u : ℝ) :
        A * ((gueCountAbove (Real.sqrt ((m + 1 : ℕ) : ℝ) * (u / R)) (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
          tallEmpiricalTail k (fun i : Fin (m + 1) => (s_t • sortedEigenvalues (hermitianOfCoordinates z))
            (i.cast (Fintype.card_fin (m + 1)).symm) / tallBridgeHeightScale k) u ∧
        tallEmpiricalTail k (fun i : Fin (m + 1) => (s_t • sortedEigenvalues (hermitianOfCoordinates z))
            (i.cast (Fintype.card_fin (m + 1)).symm) / tallBridgeHeightScale k) u ≤
          A * ((gueCountAbove (Real.sqrt ((m + 1 : ℕ) : ℝ) * ((u - ε / 2) / R))
            (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      classical
      have hMulA : ∀ c : ℝ, A * (c / ((m + 1 : ℕ) : ℝ)) = c / (k : ℝ) := fun c => by
        rw [hnEq]; field_simp [hA.ne', hkPos.ne']
      rw [hMulA, hMulA]
      unfold tallEmpiricalTail
      rw [gueCountAbove_eq_card_filter, gueCountAbove_eq_card_filter]
      constructor
      · apply div_le_div_of_nonneg_right _ hkPos.le
        have hCard : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin (m + 1))) =>
            Real.sqrt ((m + 1 : ℕ) : ℝ) * (u / R) < sortedEigenvalues (hermitianOfCoordinates z) j)).card ≤
          (Finset.univ.filter (fun i : Fin (m + 1) => u ≤ s_t * sortedEigenvalues (hermitianOfCoordinates z)
            (i.cast (Fintype.card_fin (m + 1)).symm) / tallBridgeHeightScale k)).card := by
          refine Finset.card_le_card_of_injOn (fun j => j.cast (Fintype.card_fin (m + 1))) (fun j hj => ?_)
            (fun a _ b _ h => by simpa using congrArg Fin.val h |> Fin.ext)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [Fin.cast_cast, Fin.cast_refl, id_eq, le_div_iff₀ (tallBridgeHeightScale_pos hk)]
          have h1 := mul_lt_mul_of_pos_right hj hstPos
          rw [mul_comm (Real.sqrt ((m + 1 : ℕ) : ℝ) * (u / R)) s_t, ← mul_assoc, mul_comm s_t (Real.sqrt ((m + 1 : ℕ) : ℝ)),
            hScaleEq, mul_div_assoc', mul_right_comm (tallBridgeHeightScale k) R, mul_div_cancel_right₀ _ hRPos.ne'] at h1
          linarith only [h1]
        exact_mod_cast hCard
      · apply div_le_div_of_nonneg_right _ hkPos.le
        have hCard : (Finset.univ.filter (fun i : Fin (m + 1) => u ≤ s_t * sortedEigenvalues (hermitianOfCoordinates z)
            (i.cast (Fintype.card_fin (m + 1)).symm) / tallBridgeHeightScale k)).card ≤
          (Finset.univ.filter (fun j : Fin (Fintype.card (Fin (m + 1))) =>
            Real.sqrt ((m + 1 : ℕ) : ℝ) * ((u - ε / 2) / R) < sortedEigenvalues (hermitianOfCoordinates z) j)).card := by
          refine Finset.card_le_card_of_injOn (fun i => i.cast (Fintype.card_fin (m + 1)).symm) (fun i hi => ?_)
            (fun a _ b _ h => by simpa using congrArg Fin.val h |> Fin.ext)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [le_div_iff₀ (tallBridgeHeightScale_pos hk)] at hi
          have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * ((u - ε / 2) / R) * s_t < u * tallBridgeHeightScale k := by
            rw [mul_comm (Real.sqrt ((m + 1 : ℕ) : ℝ) * ((u - ε / 2) / R)) s_t, ← mul_assoc, mul_comm s_t (Real.sqrt ((m + 1 : ℕ) : ℝ)),
              hScaleEq, mul_div_assoc', mul_right_comm (tallBridgeHeightScale k) R, mul_div_cancel_right₀ _ hRPos.ne']
            nlinarith only [hε, tallBridgeHeightScale_pos hk]
          nlinarith only [h1, hi, hstPos]
        exact_mod_cast hCard
    have hδ1 : A * δ ≤ ε / 2 := by
      have hδLe : δ ≤ ε / (2 * A) := (min_le_right _ _).trans (min_le_left _ _)
      have := mul_le_mul_of_nonneg_left hδLe hA.le
      have hEqA : A * (ε / (2 * A)) = ε / 2 := by field_simp [hA.ne']
      linarith only [this, hEqA]
    have hδ2 : δ * R ≤ ε / 2 := by
      have hR : R = Real.sqrt A * s_t := by
        dsimp only [R, s_t, bridgeSnapshotScale]; rw [Real.sqrt_mul hA.le]
      rw [hR]
      have hδLe : δ ≤ ε / (2 * Real.sqrt A * s_t) := (min_le_right _ _).trans (min_le_right _ _)
      have := mul_le_mul_of_nonneg_right hδLe (by positivity : 0 ≤ Real.sqrt A * s_t)
      have hEq : ε / (2 * Real.sqrt A * s_t) * (Real.sqrt A * s_t) = ε / 2 := by
        field_simp [(Real.sqrt_pos.mpr hA).ne', hstPos.ne']
      linarith only [this, hEq]
    have hSAnti : Antitone semicircleSurvival := fun u v huv => by
      have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
      unfold semicircleSurvival
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hSplit := intervalIntegral.integral_add_adjacent_intervals
        (hC.intervalIntegrable (μ := volume) u v) (hC.intervalIntegrable (μ := volume) v 2)
      have hNN : 0 ≤ ∫ w in u..v, semicircleRoot w :=
        intervalIntegral.integral_nonneg huv fun _ _ => Real.sqrt_nonneg _
      linarith only [hSplit, hNN]
    constructor
    · have h1 := (hApp (x / R)).1
      have h2 := mul_le_mul_of_nonneg_left h1 hA.le
      have h3 := (hEmpBnd x).1
      have hArg : x / R + δ ≤ (x + ε) / R := by
        rw [le_div_iff₀ hRPos, add_mul, div_mul_cancel₀ _ hRPos.ne']; linarith only [hδ2, hε]
      have hS := mul_le_mul_of_nonneg_left (hSAnti hArg) hA.le
      linarith only [h2, h3, hS, hδ1, hε]
    · have h1 := (hApp ((x - ε / 2) / R)).2
      have h2 := mul_le_mul_of_nonneg_left h1 hA.le
      have h3 := (hEmpBnd x).2
      have hArg : (x - ε) / R ≤ (x - ε / 2) / R - δ := by
        rw [div_le_iff₀ hRPos, sub_mul, div_mul_cancel₀ _ hRPos.ne']; linarith only [hδ2, hε]
      have hS := mul_le_mul_of_nonneg_left (hSAnti hArg) hA.le
      linarith only [h2, h3, hS, hδ1, hε]
  exact (measure_mono hSub).trans (hG.trans (ENNReal.ofReal_le_ofReal (by linarith only [min_le_left ε (min (ε / (2 * A)) (ε / (2 * Real.sqrt A * s_t)))])))

/-! ### Part 3: Strict-Slope Endpoint Inheritance & Discrete-to-Continuum Helpers -/

/-- `strictSlopeProfile δ G` preserves `TallRectangleEndpointProfile` with doubled constant `2 * U`
for `0 < δ ≤ (2 / 3) * U / L^(1/2)` when `G 0 = 0`. -/
theorem strictSlopeProfile_tallRectangleEndpointProfile {L U δ : ℝ} {G : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 < U) (hδ : 0 < δ) (hδLe : δ ≤ (2 / 3) * U / L ^ (1 / 2 : ℝ))
    (hG : TallRectangleEndpointProfile L U G) (hG0 : G 0 = 0) :
    TallRectangleEndpointProfile L (2 * U) (strictSlopeProfile δ G) ∧ strictSlopeProfile δ G 0 = 0 := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hZero : strictSlopeProfile δ G 0 = 0 := by unfold strictSlopeProfile; rw [hG0]; ring
  have hδML : δ * M ≤ U * L := by
    have h1 := mul_le_mul_of_nonneg_right hδLe hM0.le
    have hPow : M / L ^ (1 / 2 : ℝ) = L := by
      dsimp only [M]; rw [← Real.rpow_sub hL0]; norm_num
    have hEq : (2 / 3) * U / L ^ (1 / 2 : ℝ) * M = (2 / 3) * U * L := by
      rw [div_mul_eq_mul_div, mul_div_assoc, hPow]
    nlinarith only [h1, hEq, hU, hL0]
  have hCont : ContinuousOn (strictSlopeProfile δ G) (Icc 0 M) :=
    hG.1.sub (continuousOn_const.mul continuousOn_id)
  have hAnti : AntitoneOn (strictSlopeProfile δ G) (Icc 0 M) := fun r hr s hs hrs => by
    unfold strictSlopeProfile; have := hG.2.1 hr hs hrs; nlinarith only [this, hδ, hrs]
  have hRange (r : ℝ) (hr : r ∈ Icc 0 M) : strictSlopeProfile δ G r ∈ Icc (-(2 * U) * L) (2 * U) := by
    have h1 := hG.2.2.1 r hr
    have h2 : strictSlopeProfile δ G r ≤ 0 := hZero ▸ hAnti ⟨le_rfl, hM0.le⟩ hr hr.1
    have h3 : δ * r ≤ U * L := (mul_le_mul_of_nonneg_left hr.2 hδ.le).trans hδML
    unfold strictSlopeProfile at h2 ⊢
    exact ⟨by linarith only [h1.1, h3], by linarith only [h2, hU]⟩
  have hGap (r : ℝ) (hr : r ∈ Icc 0 M) (s : ℝ) (hs : s ∈ Icc 0 M) (hrs : r ≤ s) :
      strictSlopeProfile δ G r - strictSlopeProfile δ G s ≤ 2 * U * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) := by
    have hGgap := hG.2.2.2.1 r hr s hs hrs
    -- Elementary cubic-to-quadratic inequality: `s - r ≤ (3 / 2) * s^(1/3) * (s^(2/3) - r^(2/3))`!
    let a := s ^ (1 / 3 : ℝ)
    let b := r ^ (1 / 3 : ℝ)
    have hb0 : 0 ≤ b := Real.rpow_nonneg hr.1 _
    have hba : b ≤ a := Real.rpow_le_rpow hr.1 hrs (by norm_num)
    have ha3 : a ^ 3 = s := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hr.1.trans hrs)]; norm_num
    have hb3 : b ^ 3 = r := by
      dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1]; norm_num
    have ha2 : a ^ 2 = s ^ (2 / 3 : ℝ) := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hr.1.trans hrs)]; norm_num
    have hb2 : b ^ 2 = r ^ (2 / 3 : ℝ) := by
      dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1]; norm_num
    have hAlg : s - r ≤ (3 / 2) * a * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) := by
      rw [← ha2, ← hb2, ← ha3, ← hb3]
      have hFactor : (3 / 2) * a * (a ^ 2 - b ^ 2) - (a ^ 3 - b ^ 3) =
          (1 / 2) * (a - b) * (a ^ 2 + a * b - 2 * b ^ 2) := by ring
      have hPos1 : 0 ≤ a - b := sub_nonneg.mpr hba
      have hPos2 : 0 ≤ a ^ 2 + a * b - 2 * b ^ 2 := by nlinarith only [hb0, hba]
      nlinarith only [hFactor, mul_nonneg hPos1 hPos2]
    have haLe : a ≤ L ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (hr.1.trans hrs) hs.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      dsimp only [a, M] at h1 ⊢
      rwa [← Real.rpow_mul hL0.le, show (3 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 2 by norm_num] at h1
    have hδsr : δ * (s - r) ≤ U * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hAlg hδ.le
      have h2 : δ * ((3 / 2) * a) ≤ U := by
        have h3 := mul_le_mul_of_nonneg_left haLe (by positivity : 0 ≤ (3 / 2 : ℝ) * δ)
        have h4 := mul_le_mul_of_nonneg_right hδLe (Real.rpow_nonneg hL0.le (1 / 2 : ℝ))
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL0 _).ne'] at h4
        linarith only [h3, h4]
      have h3 := mul_le_mul_of_nonneg_right h2
        (sub_nonneg.mpr (Real.rpow_le_rpow hr.1 hrs (by norm_num : (0 : ℝ) ≤ 2 / 3)))
      linarith only [h1, h3]
    unfold strictSlopeProfile; linarith only [hGgap, hδsr]
  have hMeasG := measurable_tallRankProfile_of_continuousOn hM0.le hCont
  have hTot : (tallRankProfileMeasure (strictSlopeProfile δ G) M).real univ = M :=
    tallRankProfileMeasure_total hM0.le hMeasG
  have hSupp : tallRankProfileMeasure (strictSlopeProfile δ G) M (Icc (-(2 * U) * L) (2 * U))ᶜ = 0 :=
    tallRankProfileMeasure_supported hMeasG hRange
  have hTail (x : ℝ) (hx : x ≤ -1) :
      (tallRankProfileMeasure (strictSlopeProfile δ G) M).real (Ici x) ≤ (2 * U) * |x| ^ (3 / 2 : ℝ) := by
    have hMeas0 := measurable_tallRankProfile_of_continuousOn hM0.le hG.1
    have hLe : (tallRankProfileMeasure (strictSlopeProfile δ G) M).real (Ici x) ≤
        (tallRankProfileMeasure G M).real (Ici x) := by
      rw [tallRankProfileMeasure_tail hMeasG, tallRankProfileMeasure_tail hMeas0]
      refine measureReal_mono (fun r hr => ⟨hr.1, ?_⟩)
        (ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono fun _ h => h.1))
      have : strictSlopeProfile δ G r ≤ G r := by unfold strictSlopeProfile; nlinarith only [hδ, hr.1.1]
      exact hr.2.trans this
    have hOrig := hG.2.2.2.2.2.2.1 x hx
    linarith only [hLe, hOrig, mul_nonneg hU.le (Real.rpow_nonneg (abs_nonneg x) (3 / 2 : ℝ))]
  refine ⟨⟨hCont, hAnti, hRange, hGap, hTot, hSupp, hTail, fun r s hr hrs hs => ?_⟩, hZero⟩
  rw [invertedHeight_tallRankProfileMeasure hM0 hCont hAnti ⟨hr, hrs.trans hs⟩,
    invertedHeight_tallRankProfileMeasure hM0 hCont hAnti ⟨hr.trans hrs, hs⟩, add_zero]
  exact hGap r ⟨hr, hrs.trans hs⟩ s ⟨hr.trans hrs, hs⟩ hrs

/-- Helper: if `TallTailApprox ε (tallEmpiricalTail k v) (fun z => μ.real (Ici z))` with `v`
antitone, `μ` supported in `Icc a_s b_s`, and every `i : Fin n` satisfies `v i ≤ f ((i+1)/k)`,
then `invertedHeight μ y ≤ f (y - 2 * ε) + ε` for `2 * ε < y ≤ M`. -/
theorem invertedHeight_le_of_empirical_upper {μ : Measure ℝ} {M a_s b_s ε : ℝ} {k n : ℕ}
    (hk : 0 < k) (hM : (n : ℝ) / (k : ℝ) = M) (hM0 : 0 < M) (hε : 0 < ε)
    (hTot : μ univ = ENNReal.ofReal M) (hSupp : μ (Icc a_s b_s)ᶜ = 0)
    {v : Fin n → ℝ}
    (hApp : TallTailApprox ε (tallEmpiricalTail k v) (fun z => μ.real (Ici z)))
    {f : ℝ → ℝ} (hfAnti : AntitoneOn f (Icc 0 M))
    (hBnd : ∀ i : Fin n, v i ≤ f (((i.val : ℝ) + 1) / (k : ℝ)))
    {y : ℝ} (hyLo : 2 * ε < y) (hyHi : y ≤ M) :
    invertedHeight μ y ≤ f (y - 2 * ε) + ε := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  haveI : IsFiniteMeasure μ := ⟨by rw [hTot]; exact ENNReal.ofReal_lt_top⟩
  have hyPos : 0 < y := by linarith only [hyLo, hε]
  have hAbove (z : ℝ) (hz : f (y - 2 * ε) + ε < z) : μ.real (Ici z) < y := by
    have h1 := (hApp (z - ε)).1
    rw [sub_add_cancel] at h1
    have hEmpLe : tallEmpiricalTail k v (z - ε) ≤ y - 2 * ε := by
      classical
      unfold tallEmpiricalTail
      rw [div_le_iff₀ hkPos]
      let S := Finset.univ.filter (fun i : Fin n => z - ε ≤ v i)
      change (S.card : ℝ) ≤ (y - 2 * ε) * (k : ℝ)
      have hCardLe : ∀ i ∈ S, ((i.val : ℝ) + 1) / (k : ℝ) < y - 2 * ε := fun i hi => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra! hGe
        have hMem1 : y - 2 * ε ∈ Icc 0 M := ⟨by linarith only [hyLo], by linarith only [hyHi, hε]⟩
        have hMem2 : ((i.val : ℝ) + 1) / (k : ℝ) ∈ Icc 0 M :=
          ⟨by positivity, hM ▸ div_le_div_of_nonneg_right (by exact_mod_cast i.isLt) hkPos.le⟩
        have hf := hfAnti hMem1 hMem2 hGe
        have hvi := hBnd i
        linarith only [hi, hvi, hf, hz]
      by_cases hEmp : S.Nonempty
      · obtain ⟨i_max, hiMaxMem, hiMax⟩ := S.exists_max_image (fun i : Fin n => i.val) hEmp
        have hSub : S ⊆ Finset.Iic i_max := fun i hi => Finset.mem_Iic.mpr (hiMax i hi)
        have hCard : S.card ≤ i_max.val + 1 := (Finset.card_le_card hSub).trans_eq (Fin.card_Iic i_max)
        have hLt := hCardLe i_max hiMaxMem
        rw [div_lt_iff₀ hkPos] at hLt
        exact (by exact_mod_cast hCard : (S.card : ℝ) ≤ (i_max.val : ℝ) + 1).trans hLt.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by linarith only [hyLo]) hkPos.le
    linarith only [h1, hEmpLe, hε]
  have hNE : {x : ℝ | y ≤ μ.real (Ici x)}.Nonempty :=
    (upperTailQuantile_levels_of_compact_support hSupp hyPos
      (by rw [measureReal_def, hTot, ENNReal.toReal_ofReal hM0.le]; exact hyHi)).1
  rw [invertedHeight_of_pos _ hyPos]
  refine csSup_le hNE fun z hz => ?_
  by_contra! hGt; exact not_le_of_gt (hAbove z hGt) hz

/-- Lower-bound dual of `invertedHeight_le_of_empirical_upper`. -/
theorem invertedHeight_ge_of_empirical_lower {μ : Measure ℝ} {M a_s b_s ε : ℝ} {k n : ℕ}
    (hk : 0 < k) (hM : (n : ℝ) / (k : ℝ) = M) (hM0 : 0 < M) (hε : 0 < ε)
    (hTot : μ univ = ENNReal.ofReal M) (hSupp : μ (Icc a_s b_s)ᶜ = 0)
    {v : Fin n → ℝ}
    (hApp : TallTailApprox ε (tallEmpiricalTail k v) (fun z => μ.real (Ici z)))
    {f : ℝ → ℝ} (hfAnti : AntitoneOn f (Icc 0 M))
    (hBnd : ∀ i : Fin n, f (((i.val : ℝ) + 1) / (k : ℝ)) ≤ v i)
    {y : ℝ} (hyLo : 0 < y) (hyHi : y + 2 * ε ≤ M) (hkSmall : 1 / (k : ℝ) ≤ ε) :
    f (y + 2 * ε) - ε ≤ invertedHeight μ y := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  haveI : IsFiniteMeasure μ := ⟨by rw [hTot]; exact ENNReal.ofReal_lt_top⟩
  let z₀ : ℝ := f (y + 2 * ε) - ε
  have hTailGe : y ≤ μ.real (Ici z₀) := by
    have h1 := (hApp (z₀ + ε)).2
    rw [add_sub_cancel_right] at h1
    have hEmpGe : y + ε ≤ tallEmpiricalTail k v (z₀ + ε) := by
      classical
      unfold tallEmpiricalTail
      rw [le_div_iff₀ hkPos]
      let r_idx : ℕ := ⌊(y + 2 * ε) * (k : ℝ)⌋₊
      have hrLeN : r_idx ≤ n := by
        refine Nat.floor_le_of_le ?_
        have := mul_le_mul_of_nonneg_right hyHi hkPos.le
        rwa [← hM, div_mul_cancel₀ _ hkPos.ne'] at this
      have hSub : Finset.univ.filter (fun i : Fin n => i.val < r_idx) ⊆
          Finset.univ.filter (fun i : Fin n => z₀ + ε ≤ v i) := fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hiLe : ((i.val : ℝ) + 1) / (k : ℝ) ≤ y + 2 * ε := by
          rw [div_le_iff₀ hkPos]
          have h1' : (i.val + 1 : ℕ) ≤ r_idx := hi
          exact (by exact_mod_cast h1' : (i.val : ℝ) + 1 ≤ (r_idx : ℝ)).trans
            (Nat.floor_le (mul_nonneg (by linarith only [hyLo, hε]) hkPos.le))
        have hMem1 : ((i.val : ℝ) + 1) / (k : ℝ) ∈ Icc 0 M :=
          ⟨by positivity, hM ▸ div_le_div_of_nonneg_right (by exact_mod_cast i.isLt) hkPos.le⟩
        have hMem2 : y + 2 * ε ∈ Icc 0 M := ⟨by linarith only [hyLo, hε], hyHi⟩
        have hf := hfAnti hMem1 hMem2 hiLe
        have hvi := hBnd i
        dsimp only [z₀]; linarith only [hf, hvi]
      have hCardEq : (Finset.univ.filter (fun i : Fin n => i.val < r_idx)).card = r_idx := by
        have hBij : (Finset.univ.filter (fun i : Fin n => i.val < r_idx)).card = (Finset.range r_idx).card := by
          refine Finset.card_bij (fun i _ => i.val) (fun i hi => by simpa using hi)
            (fun a _ b _ h => Fin.ext h) (fun j hj => ?_)
          have hjLt : j < r_idx := Finset.mem_range.mp hj
          exact ⟨⟨j, hjLt.trans_le hrLeN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjLt⟩, rfl⟩
        rw [hBij, Finset.card_range]
      have hCard : (r_idx : ℝ) ≤ ((Finset.univ.filter (fun i : Fin n => z₀ + ε ≤ v i)).card : ℝ) := by
        rw [← hCardEq]; exact_mod_cast Finset.card_le_card hSub
      have hFloor : (y + 2 * ε) * (k : ℝ) - 1 < (r_idx : ℝ) := by
        have := Nat.lt_floor_add_one ((y + 2 * ε) * (k : ℝ)); linarith only [this]
      have hK1 : 1 ≤ ε * (k : ℝ) := (div_le_iff₀ hkPos).mp hkSmall
      linarith only [hCard, hFloor, hK1]
    linarith only [h1, hEmpGe]
  have hBdd : BddAbove {x : ℝ | y ≤ μ.real (Ici x)} :=
    (upperTailQuantile_levels_of_compact_support hSupp hyLo
      (by rw [measureReal_def, hTot, ENNReal.toReal_ofReal hM0.le]; linarith only [hyHi, hε])).2
  rw [invertedHeight_of_pos _ hyLo]
  exact le_csSup hBdd hTailGe

/-- Right-continuity at `y = 0` (`invertedHeight μ 0 = sInf {x | μ.real (Ici x) = 0}`) for compactly supported `μ`
with `μ univ = ofReal M > 0`! -/
private lemma invertedHeight_zero_bounds {μ : Measure ℝ} {M a_s b_s : ℝ} (hM0 : 0 < M)
    (hTot : μ univ = ENNReal.ofReal M) (hSupp : μ (Icc a_s b_s)ᶜ = 0) :
    (∀ y ∈ Ioo 0 M, invertedHeight μ y ≤ invertedHeight μ 0) ∧
    (∀ B : ℝ, (∀ y ∈ Ioo 0 M, invertedHeight μ y ≤ B) → invertedHeight μ 0 ≤ B) ∧
    (∀ A : ℝ, (∀ y ∈ Ioo 0 M, A ≤ invertedHeight μ y) → A ≤ invertedHeight μ 0) := by
  haveI : IsFiniteMeasure μ := ⟨by rw [hTot]; exact ENNReal.ofReal_lt_top⟩
  have hRealUniv : μ.real univ = M := by rw [measureReal_def, hTot, ENNReal.toReal_ofReal hM0.le]
  have hS0NE : {x : ℝ | μ.real (Ici x) = 0}.Nonempty := by
    refine ⟨b_s + 1, ?_⟩
    have hSub : Ici (b_s + 1) ⊆ (Icc a_s b_s)ᶜ := fun x hx hIn => by
      have : b_s + 1 ≤ x := mem_Ici.mp hx; linarith only [this, hIn.2]
    change μ.real (Ici (b_s + 1)) = 0
    rw [measureReal_def, measure_mono_null hSub hSupp, ENNReal.toReal_zero]
  have hS0Bdd : BddBelow {x : ℝ | μ.real (Ici x) = 0} := by
    refine ⟨a_s, fun z hz => ?_⟩
    by_contra! hLt
    have hSub : (Ici z)ᶜ ⊆ (Icc a_s b_s)ᶜ := fun x hx hIn => hx (hLt.le.trans hIn.1)
    have hNull : μ (Ici z)ᶜ = 0 := measure_mono_null hSub hSupp
    have hEq : μ (Ici z) = μ univ := measure_of_measure_compl_eq_zero hNull
    have hR : μ.real (Ici z) = M := by rw [measureReal_def, hEq, ← measureReal_def, hRealUniv]
    change μ.real (Ici z) = 0 at hz; linarith only [hR, hz, hM0]
  have hAnti (y : ℝ) (hy : y ∈ Ioo 0 M) : invertedHeight μ y ≤ invertedHeight μ 0 := by
    rw [invertedHeight_of_pos _ hy.1, invertedHeight, if_pos rfl]
    refine le_csInf hS0NE fun z hz => ?_
    have hNEy := (upperTailQuantile_levels_of_compact_support hSupp hy.1 (hRealUniv ▸ hy.2.le)).1
    refine csSup_le hNEy fun w hw => ?_
    by_contra! hGt
    have hLe : μ.real (Ici w) ≤ μ.real (Ici z) := measureReal_mono (Ici_subset_Ici.mpr hGt.le) (measure_ne_top _ _)
    change μ.real (Ici z) = 0 at hz
    change y ≤ μ.real (Ici w) at hw
    linarith only [hLe, hz, hw, hy.1]
  refine ⟨hAnti, fun B hB => ?_, fun A hA =>
    (hA (M / 2) ⟨half_pos hM0, half_lt_self hM0⟩).trans (hAnti (M / 2) ⟨half_pos hM0, half_lt_self hM0⟩)⟩
  rw [invertedHeight, if_pos rfl]
  by_contra! hGt
  let z₀ := (B + sInf {x : ℝ | μ.real (Ici x) = 0}) / 2
  have hzGtB : B < z₀ := by dsimp only [z₀]; linarith only [hGt]
  have hzLtInf : z₀ < sInf {x : ℝ | μ.real (Ici x) = 0} := by dsimp only [z₀]; linarith only [hGt]
  have hzPos : 0 < μ.real (Ici z₀) := by
    by_contra! hLe
    have h0 : μ.real (Ici z₀) = 0 := le_antisymm hLe measureReal_nonneg
    exact not_le_of_gt hzLtInf (csInf_le hS0Bdd h0)
  let y := min (μ.real (Ici z₀)) (M / 2)
  have hyIn : y ∈ Ioo 0 M := ⟨lt_min hzPos (half_pos hM0), (min_le_right _ _).trans_lt (half_lt_self hM0)⟩
  have hBddY := (upperTailQuantile_levels_of_compact_support hSupp hyIn.1 (hRealUniv ▸ hyIn.2.le)).2
  have hZLe : z₀ ≤ invertedHeight μ y := by
    rw [invertedHeight_of_pos _ hyIn.1]
    exact le_csSup hBddY (show y ≤ μ.real (Ici z₀) from min_le_left _ _)
  linarith only [hZLe, hB y hyIn, hzGtB]

/-- Helper: extract endpoint profile upper bound `G r ≤ 1 - (r / U)^(2/3)` from `TallRectangleEndpointProfile L U G`
with `G 0 = 0` (`U ≥ 1`). -/
theorem tallEndpointProfile_upper_bound {L U : ℝ} {G : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 1 ≤ U) (hG : TallRectangleEndpointProfile L U G) (hG0 : G 0 = 0)
    {r : ℝ} (hr : r ∈ Icc 0 (L ^ (3 / 2 : ℝ))) :
    G r ≤ 1 - (r / U) ^ (2 / 3 : ℝ) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hM0 : 0 < L ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hLe0 : G r ≤ 0 := hG0 ▸ hG.2.1 ⟨le_rfl, hM0.le⟩ hr hr.1
  by_cases hrU : r ≤ U
  · have hDiv : r / U ≤ 1 := (div_le_one hU0).mpr hrU
    have hPow : (r / U) ^ (2 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hr.1 hU0.le) hDiv (by norm_num)
    linarith only [hLe0, hPow]
  · push_neg at hrU
    suffices hNeg : G r ≤ -(r / U) ^ (2 / 3 : ℝ) by linarith only [hNeg]
    by_contra! hGt
    have hPowGt1 : 1 < (r / U) ^ (2 / 3 : ℝ) := Real.one_lt_rpow ((one_lt_div hU0).mpr hrU) (by norm_num)
    let y_hi := min (G r) (-1)
    have hLt : -(r / U) ^ (2 / 3 : ℝ) < y_hi := lt_min hGt (by linarith only [hPowGt1])
    let x₁ := (-(r / U) ^ (2 / 3 : ℝ) + y_hi) / 2
    have hx1LeNeg1 : x₁ ≤ -1 := by
      have : y_hi ≤ -1 := min_le_right _ _
      dsimp only [x₁]; linarith only [this, hPowGt1]
    have hx1LtG : x₁ < G r := by
      have : y_hi ≤ G r := min_le_left _ _
      dsimp only [x₁]; linarith only [hLt, this]
    have hx1GtPow : -(r / U) ^ (2 / 3 : ℝ) < x₁ := by dsimp only [x₁]; linarith only [hLt]
    have hMeas := measurable_tallRankProfile_of_continuousOn hM0.le hG.1
    have hTailGe : r ≤ (tallRankProfileMeasure G (L ^ (3 / 2 : ℝ))).real (Ici x₁) := by
      rw [tallRankProfileMeasure_tail hMeas]
      have hSub : Ioc 0 r ⊆ {u | u ∈ Ioc 0 (L ^ (3 / 2 : ℝ)) ∧ x₁ ≤ G u} := fun u hu =>
        ⟨⟨hu.1, hu.2.trans hr.2⟩, hx1LtG.le.trans (hG.2.1 ⟨hu.1.le, hu.2.trans hr.2⟩ hr hu.2)⟩
      calc r = volume.real (Ioc 0 r) := by rw [Real.volume_real_Ioc_of_le hr.1, sub_zero]
        _ ≤ volume.real {u | u ∈ Ioc 0 (L ^ (3 / 2 : ℝ)) ∧ x₁ ≤ G u} :=
            measureReal_mono hSub (ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono fun _ h => h.1))
    have hTailLe := hG.2.2.2.2.2.2.1 x₁ hx1LeNeg1
    have hAbsLt : |x₁| < (r / U) ^ (2 / 3 : ℝ) := by
      rw [abs_of_nonpos (by linarith only [hx1LeNeg1])]; linarith only [hx1GtPow]
    have hPowLt : |x₁| ^ (3 / 2 : ℝ) < r / U := by
      have h1 := Real.rpow_lt_rpow (abs_nonneg x₁) hAbsLt (by norm_num : (0 : ℝ) < 3 / 2)
      rwa [← Real.rpow_mul (div_nonneg hr.1 hU0.le), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hMul : U * |x₁| ^ (3 / 2 : ℝ) < r := by
      have := mul_lt_mul_of_pos_left hPowLt hU0
      rwa [mul_div_cancel₀ _ hU0.ne'] at this
    linarith only [hTailGe, hTailLe, hMul]

/-! ### Part 4: Proposition 9.4 Part 1 & Proposition 9.5 Part 1 (Coarse Upper & Lower Bounds) -/

private lemma freeOrderedBridgeMeasure_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (a b : Fin n₂ → ℝ) (S : Set (BridgeFamily n₂)) :
    freeOrderedBridgeMeasure (a ∘ Fin.cast h) (b ∘ Fin.cast h)
      ((fun p : BridgeFamily n₁ => fun i : Fin n₂ => p (i.cast h.symm)) ⁻¹' S) =
      freeOrderedBridgeMeasure a b S := by
  cases h; rfl

private lemma freeOrderedBridgeMeasure_real_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (a b : Fin n₂ → ℝ) (S : Set (BridgeFamily n₂)) :
    (freeOrderedBridgeMeasure (a ∘ Fin.cast h) (b ∘ Fin.cast h)).real
      ((fun p : BridgeFamily n₁ => fun i : Fin n₂ => p (i.cast h.symm)) ⁻¹' S) =
      (freeOrderedBridgeMeasure a b).real S := by
  rw [measureReal_def, freeOrderedBridgeMeasure_cast h a b S, ← measureReal_def]

set_option maxHeartbeats 600000 in
/-- **Proposition 9.4 Part 1 (`tallLimit_coarse_upper_bound`)**:
For any `IsTallFixedBridgeLimit L G H ν` with `TallRectangleEndpointProfile L B G, H`, `G 0 = H 0 = 0`,
`L ≥ 1`, `B ≥ 10`, `L^(3/2) = m` (`1 ≤ m`), we have for EVERY `t : UnitTime`:
1. `invertedHeight (ν t) r ≤ 4 * B ^ 2 - (r / B) ^ (2 / 3)` for all `r ∈ [0, M]`,
2. `(ν t) (Icc (-(2 * B * L)) (4 * B ^ 2))ᶜ = 0` (exact support localization!). -/
theorem tallLimit_coarse_upper_bound {L B : ℝ} {m : ℕ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hB : 10 ≤ B) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hG : TallRectangleEndpointProfile L B G) (hH : TallRectangleEndpointProfile L B H)
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hLim : IsTallFixedBridgeLimit L G H ν) :
    let M := L ^ (3 / 2 : ℝ)
    (∀ t : UnitTime, ∀ r ∈ Icc 0 M, invertedHeight (ν t) r ≤ 4 * B ^ 2 - (r / B) ^ (2 / 3 : ℝ)) ∧
    (∀ t : UnitTime, (ν t) (Icc (-(2 * B * L)) (4 * B ^ 2))ᶜ = 0) := by
  intro M
  have hB0 : 0 < B := by linarith only [hB]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  -- First, get compact support of `ν t` from `freeBridge_coarse_bottom_lowerTail_with_noise` AND `exists_freeBridgeCoarseUpper_cutoff`!
  -- Actually prove BOTH upper and bottom bounds simultaneously along `k → ∞`!
  let B_ai : ℝ := B ^ (2 / 3 : ℝ)
  have hBaiPos : 0 < B_ai := Real.rpow_pos_of_pos hB0 _
  obtain ⟨K_u, _, C_u, c_u, hCu, hcu, hUpCut⟩ := exists_freeBridgeCoarseUpper_cutoff hBaiPos (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨K_b, _, C_b, hCb, hBotCut⟩ := freeBridge_coarse_bottom_lowerTail_with_noise
  -- First prove tail-support bounds: for every `t : UnitTime` and `ε > 0`,
  -- `(ν t).real (Ici (4 B² + 2 ε)) = 0` and `(ν t).real (Iic (-2 B L - 2 ε)) = 0` (actually `(-2BL - 2ε)`),
  -- wait: `freeBridge_coarse_bottom_lowerTail_with_noise` gives `p (last) t / √k ≥ -B L - 3 √(M) - o(1) ≥ -B L - 3 L^(3/4) - o(1)`!
  -- Wait: `-B L - 3 L^(3/4) ≥ -2 B L` since `3 L^(3/4) ≤ 3 L ≤ B L` (as `B ≥ 10` and `L ≥ 1`)!! EXACT!!
  have hBotSupp (t : UnitTime) : (ν t) (Iio (-(2 * B * L))) = 0 := by
    -- Show `(ν t).real (Ici (-2 B L - δ)) = M` for every `δ > 0`!
    have hTailFull (δ : ℝ) (hδ : 0 < δ) : (ν t).real (Ici (-(2 * B * L) - δ)) = M := by
      haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
      apply le_antisymm
      · calc (ν t).real (Ici (-(2 * B * L) - δ)) ≤ (ν t).real univ :=
              measureReal_mono (subset_univ _) (measure_ne_top _ _)
          _ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
      · -- Show `M - ε ≤ (ν t).real (Ici (-2 B L - δ))` for every `0 < ε < min (δ/2) 1`!
        suffices hAll : ∀ ε > (0 : ℝ), ε < δ / 2 → M - ε ≤ (ν t).real (Ici (-(2 * B * L) - δ)) by
          by_contra! hLt
          let ε := min ((M - (ν t).real (Ici (-(2 * B * L) - δ))) / 2) (δ / 4)
          have hεPos : 0 < ε := lt_min (half_pos (sub_pos.mpr hLt)) (by positivity)
          have h1 := hAll ε hεPos ((min_le_right _ _).trans_lt (by linarith only [hδ]))
          have h2 : ε ≤ (M - (ν t).real (Ici (-(2 * B * L) - δ))) / 2 := min_le_left _ _
          linarith only [h1, h2, hLt]
        intro ε hε hεδ
        have hConv := hLim.converges ε hε (1 / 4) (by norm_num)
        have hExp0 : Tendsto (fun k : ℕ => C_b * Real.exp (-(1 / 5 : ℝ) * ((m * k : ℕ) : ℝ))) atTop (𝓝 0) := by
          have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have h1 : Tendsto (fun k : ℕ => Real.exp (-(1 / 5 * (m : ℝ)) * (k : ℝ))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) tendsto_natCast_atTop_atTop)
          have h1' := h1.const_mul C_b; rw [mul_zero] at h1'
          exact h1'.congr fun k => by push_cast; ring_nf
        have hSmallK : Tendsto (fun k : ℕ => (M + 2) / (k : ℝ) + 2 / Real.sqrt (k : ℝ)) atTop (𝓝 0) := by
          have h1 := tendsto_const_div_atTop_nhds_zero_nat (M + 2)
          have h2 := tendsto_const_div_sqrt_nat 2
          simpa only [add_zero] using h1.add h2
        obtain ⟨k, hk0, hConvK, hkKb, hExpSmall, hKSmall⟩ :=
          ((eventually_gt_atTop (0 : ℕ)).and (hConv.and ((eventually_ge_atTop K_b).and
            ((hExp0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
              (hSmallK.eventually (gt_mem_nhds (half_pos hδ))))))).exists
        let n := m * k
        have hnPos : 0 < n := Nat.mul_pos hm hk0
        have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
        have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
        have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff (by exact_mod_cast hk0.ne')).mpr hnEq
        obtain ⟨E_c, hEcM, hEcP, hEcGood⟩ := hConvK n hkn hnEq
        let x := tallFixedBridgeEndpoint G k n
        let y := tallFixedBridgeEndpoint H k n
        have hxA : StrictAnti x := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hG.2.1 h) (tallBridgeHeightScale_pos hk0)
        have hyA : StrictAnti y := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hH.2.1 h) (tallBridgeHeightScale_pos hk0)
        have hSqK : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hk0
        have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
        -- Apply `hBotCut` with `T = 1`, `B = 0`, `M_b = (B * L + M / k) * √k`!
        let M_b : ℝ := (B * L + M / (k : ℝ)) * Real.sqrt (k : ℝ)
        have hEndBot (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L B J) (i : Fin n) :
            -0 * ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) - M_b ≤ Real.sqrt 1 * tallFixedBridgeEndpoint J k n i := by
          rw [Real.sqrt_one, one_mul, neg_zero, zero_mul, zero_sub]
          unfold tallFixedBridgeEndpoint tallRankReferenceSample
          rw [hSqK]
          have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
          have hLow := (hJ.2.2.1 _ hMem).1
          have hRkLe : tallRectangleRank k i.val / (k : ℝ) ≤ M / (k : ℝ) :=
            div_le_div_of_nonneg_right hMem.2 hkPos.le
          have h1 : -(B * L + M / (k : ℝ)) ≤ J (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ) := by
            linarith only [hLow, hRkLe]
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (k : ℝ))
          dsimp only [M_b]; linarith only [h2]
        have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hnPos
        let Q := freeOrderedBridgeMeasure x y
        haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability hxA hyA
        -- Cast `n = (n - 1) + 1` to invoke `hBotCut (n - 1)`!
        have hBotProb : Q {p | ∃ s : UnitTime, p ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ s <
            -M_b - (3 * Real.sqrt (n : ℝ) + 2)} ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
          have hCast := hBotCut (n - 1) (by rw [hnSub]; exact hkKb.trans hkn) 1 0 M_b zero_lt_one le_rfl
            (x := x ∘ Fin.cast hnSub) (y := y ∘ Fin.cast hnSub)
            (fun a b h => hxA (by simpa using h)) (fun a b h => hyA (by simpa using h))
            (fun i => hEndBot G hG (i.cast hnSub)) (fun i => hEndBot H hH (i.cast hnSub))
          have hEqQ : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub) (y ∘ Fin.cast hnSub)
              {p | ∃ s : UnitTime, Real.sqrt 1 * p (Fin.last (n - 1)) s <
                -M_b - 0 * ((n - 1 + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - Real.sqrt 1 * (3 * Real.sqrt ((n - 1 + 1 : ℕ) : ℝ) + 2)} =
              Q {p | ∃ s : UnitTime, p ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ s < -M_b - (3 * Real.sqrt (n : ℝ) + 2)} := by
            rw [← freeOrderedBridgeMeasure_cast hnSub x y]
            congr 1; ext p
            have hLast : (⟨n - 1, Nat.sub_lt hnPos one_pos⟩ : Fin n).cast hnSub.symm = Fin.last (n - 1) := Fin.ext rfl
            simp only [mem_preimage, mem_setOf_eq, Real.sqrt_one, one_mul, zero_mul, sub_zero, hnSub, hLast]
          rw [← hEqQ]
          refine hCast.trans (ENNReal.ofReal_le_ofReal ?_)
          rw [hnSub]; exact hExpSmall.le
        let E_bot : Set (BridgeFamily n) := {p | ∀ s : UnitTime,
            -M_b - (3 * Real.sqrt (n : ℝ) + 2) ≤ p ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ s}
        have hBotComp : Q.real E_botᶜ ≤ 1 / 4 := by
          have hEqC : E_botᶜ = {p | ∃ s : UnitTime, p ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ s <
              -M_b - (3 * Real.sqrt (n : ℝ) + 2)} := by
            ext p; simp only [E_bot, mem_compl_iff, mem_setOf_eq, not_forall, not_le]
          rw [measureReal_def, hEqC]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBotProb).trans (by rw [ENNReal.toReal_ofReal (by norm_num)])
        have hInterNE : (E_c ∩ E_bot).Nonempty := by
          by_contra hEmp
          have hP : Q.real (E_c ∩ E_bot)ᶜ ≤ 1 / 2 := by
            rw [compl_inter]; exact (measureReal_union_le _ _).trans (by linarith only [hEcP, hBotComp])
          rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP
          norm_num at hP
        obtain ⟨p, hpC, hpB⟩ := hInterNE
        have hpOrd := (hEcGood p hpC).1
        have hpApp := (hEcGood p hpC).2 t
        -- Every particle satisfies `p i t / √k ≥ -B L - 3 L^(3/4) - (M + 2)/k - 2/√k ≥ -2 B L - δ/2`!
        have hAllGe (i : Fin n) : -(2 * B * L) - δ / 2 ≤ p i t / tallBridgeHeightScale k := by
          rw [hSqK, le_div_iff₀ (Real.sqrt_pos.mpr hkPos)]
          have hOrdI : p ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ t ≤ p i t := by
            rcases eq_or_lt_of_le (Nat.le_pred_of_lt i.isLt) with hEq | hLt
            · have : i = ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ := Fin.ext hEq; rw [this]
            · exact (mem_freeBridgeOrdered.mp hpOrd t i ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ hLt).le
          have hBnd := (hpB t).trans hOrdI
          have hSqN : Real.sqrt (n : ℝ) = Real.sqrt M * Real.sqrt (k : ℝ) := by
            rw [hnEq, Real.sqrt_mul hM0.le]
          have h3M : 3 * Real.sqrt M ≤ B * L := by
            have hM34 : Real.sqrt M = L ^ (3 / 4 : ℝ) := by
              dsimp only [M]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]; norm_num
            have hL34 : L ^ (3 / 4 : ℝ) ≤ L := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 / 4 : ℝ) ≤ 1)
            nlinarith only [hM34, hL34, hB, hL0]
          have hSm : (M / (k : ℝ) + 2 / Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) ≤ (δ / 2) * Real.sqrt (k : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have h1 : M / (k : ℝ) ≤ (M + 2) / (k : ℝ) := div_le_div_of_nonneg_right (by linarith) hkPos.le
            linarith only [h1, hKSmall]
          have hMul2 : (2 / Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) = 2 := div_mul_cancel₀ 2 (Real.sqrt_pos.mpr hkPos).ne'
          dsimp only [M_b] at hBnd
          rw [hSqN] at hBnd
          nlinarith only [hBnd, h3M, hSm, hMul2, Real.sqrt_pos.mpr hkPos]
        have hEmpFull : tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k) (-(2 * B * L) - δ / 2) = M := by
          classical
          unfold tallEmpiricalTail
          rw [Finset.filter_true_of_mem fun i _ => hAllGe i, Finset.card_univ, Fintype.card_fin, hMass]
        have hTailLow := (hpApp (-(2 * B * L) - δ / 2)).2
        have hAnti : (ν t).real (Ici (-(2 * B * L) - δ / 2 - ε)) ≤ (ν t).real (Ici (-(2 * B * L) - δ)) :=
          measureReal_mono (Ici_subset_Ici.mpr (by linarith only [hεδ])) (measure_ne_top _ _)
        linarith only [hEmpFull, hTailLow, hAnti]
    -- Send `δ = 1 / (j + 1) → 0` to deduce `ν t (Iio (-2 B L)) = 0`!
    have hUnion : Iio (-(2 * B * L)) = ⋃ j : ℕ, Iio (-(2 * B * L) - 1 / ((j : ℝ) + 1)) := by
      ext x; simp only [mem_Iio, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := exists_nat_gt (1 / (-(2 * B * L) - x))
        refine ⟨j, ?_⟩
        have h1 : 1 < (j : ℝ) * (-(2 * B * L) - x) := (div_lt_iff₀ (sub_pos.mpr hx)).mp hj
        have h2 : 1 / ((j : ℝ) + 1) < -(2 * B * L) - x := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith only [h1, sub_pos.mpr hx]
        linarith only [h2]
      · rintro ⟨j, hj⟩; linarith only [hj, show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
    rw [hUnion]
    refine measure_iUnion_null fun j => ?_
    have h1 := hTailFull (1 / ((j : ℝ) + 1)) (by positivity)
    haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
    have hAdd := measureReal_add_measureReal_compl (μ := ν t) measurableSet_Ici (s := Ici (-(2 * B * L) - 1 / ((j : ℝ) + 1)))
    have hUnivM : (ν t).real univ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
    rw [compl_Ici, h1, hUnivM] at hAdd
    have hR0 : (ν t).real (Iio (-(2 * B * L) - 1 / ((j : ℝ) + 1))) = 0 := by linarith only [hAdd]
    rw [measureReal_def] at hR0
    exact (ENNReal.toReal_eq_zero_iff _).mp hR0 |>.resolve_right (measure_ne_top _ _)
  -- Second, apply `exists_freeBridgeCoarseUpper_cutoff` with `B_ai = B^(2/3)`, `T = k^(1/3)`, `M_u = k^(2/3)`!
  have hUpBound (t : UnitTime) :
      ∀ r ∈ Ioo 0 M, invertedHeight (ν t) r ≤ 4 * B ^ 2 - (r / B) ^ (2 / 3 : ℝ) := by
    intro r hr
    -- Show `invertedHeight (ν t) r ≤ 4 * B^2 - ((r - 2ε)/B)^(2/3) + 2ε` for all small `ε > 0`!
    suffices hEps : ∀ ε > (0 : ℝ), 2 * ε < r →
        invertedHeight (ν t) r ≤ 4 * B ^ 2 - ((r - 2 * ε) / B) ^ (2 / 3 : ℝ) + 2 * ε by
      let seq (j : ℕ) : ℝ := min (r / 4) (1 / ((j : ℝ) + 2))
      have hSeq0 : Tendsto seq atTop (𝓝 0) :=
        squeeze_zero (fun j => (lt_min (div_pos hr.1 (by norm_num)) (by positivity)).le) (fun j => min_le_right _ _)
          (tendsto_const_div_add 1 2)
      have hRHS : Tendsto (fun j => 4 * B ^ 2 - ((r - 2 * seq j) / B) ^ (2 / 3 : ℝ) + 2 * seq j)
          atTop (𝓝 (4 * B ^ 2 - (r / B) ^ (2 / 3 : ℝ))) := by
        have hArg : Tendsto (fun j => (r - 2 * seq j) / B) atTop (𝓝 (r / B)) := by
          simpa only [mul_zero, sub_zero] using (tendsto_const_nhds.sub (hSeq0.const_mul 2)).div_const B
        have hPow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hArg
        simpa only [mul_zero, add_zero, Function.comp_def] using! (tendsto_const_nhds.sub hPow).add (hSeq0.const_mul 2)
      exact ge_of_tendsto hRHS (Eventually.of_forall fun j =>
        hEps (seq j) (lt_min (div_pos hr.1 (by norm_num)) (by positivity))
          ((mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans_lt (by linarith only [hr.1])))
    intro ε hε h2εr
    have hConv := hLim.converges ε hε (1 / 4) (by norm_num)
    have hLog0 : Tendsto (fun k : ℕ => 2 * (Real.log ((m * k : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
      -- `log(m*k)² / k^(2/3) → 0`
      have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp_tendsto
        (Tendsto.const_mul_atTop (by exact_mod_cast hm : (0 : ℝ) < m) tendsto_natCast_atTop_atTop)
      have hSq : Tendsto (fun k : ℕ => (Real.log ((m : ℝ) * (k : ℝ)) / ((m : ℝ) * (k : ℝ)) ^ (1 / 3 : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), Function.comp_def] using! h1.tendsto_div_nhds_zero.pow 2
      have hRes := (hSq.const_mul (2 * (m : ℝ) ^ (2 / 3 : ℝ)))
      rw [mul_zero] at hRes
      refine hRes.congr' (Eventually.mono (eventually_gt_atTop (0 : ℕ)) fun k hk => ?_)
      dsimp only [Function.comp_apply]
      have hkP : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hmP : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [div_pow, ← Real.rpow_natCast (((m : ℝ) * (k : ℝ)) ^ (1 / 3 : ℝ)),
        ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num,
        Real.mul_rpow hmP.le hkP.le, show ((m * k : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) by exact Nat.cast_mul m k]
      field_simp [(Real.rpow_pos_of_pos hmP _).ne', (Real.rpow_pos_of_pos hkP _).ne']
    have hExp0 : Tendsto (fun k : ℕ => C_u * Real.exp (-c_u * (Real.log ((m * k : ℕ) : ℝ)) ^ 2)) atTop (𝓝 0) := by
      have hLogInf : Tendsto (fun k : ℕ => Real.log ((m * k : ℕ) : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp (by
          simpa only [Nat.cast_mul] using Tendsto.const_mul_atTop (by exact_mod_cast hm : (0 : ℝ) < m) tendsto_natCast_atTop_atTop)
      have hSqInf : Tendsto (fun k : ℕ => (Real.log ((m * k : ℕ) : ℝ)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hLogInf
      simpa only [mul_zero, Function.comp_def] using! (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcu) hSqInf)).const_mul C_u
    obtain ⟨k, hk1, hConvK, hkKu, hExpSmall, hLogSmall⟩ :=
      ((eventually_ge_atTop (1 : ℕ)).and (hConv.and ((eventually_ge_atTop K_u).and
        ((hExp0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
          (hLog0.eventually (gt_mem_nhds hε)))))).exists
    let n := m * k
    have hk0 : 0 < k := hk1
    have hnPos : 0 < n := Nat.mul_pos hm hk0
    have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
    have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
    have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff (by exact_mod_cast hk0.ne')).mpr hnEq
    obtain ⟨E_c, _, hEcP, hEcGood⟩ := hConvK n hkn hnEq
    let x := tallFixedBridgeEndpoint G k n
    let y := tallFixedBridgeEndpoint H k n
    have hxA : StrictAnti x := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hG.2.1 h) (tallBridgeHeightScale_pos hk0)
    have hyA : StrictAnti y := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hH.2.1 h) (tallBridgeHeightScale_pos hk0)
    have hSqK : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hk0
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    let T_u : ℝ := (k : ℝ) ^ (1 / 3 : ℝ)
    let M_u : ℝ := (k : ℝ) ^ (2 / 3 : ℝ)
    have hTu1 : 1 ≤ T_u := Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
    have hTuLe : T_u ≤ (n : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have h1 : T_u ≤ (k : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num : (1 / 3 : ℝ) ≤ 1)
      exact h1.trans (by exact_mod_cast hkn)
    have hScaleProd : Real.sqrt T_u * Real.sqrt (k : ℝ) = M_u := by
      dsimp only [T_u, M_u]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hkPos.le, ← Real.rpow_add hkPos]; norm_num
    have hEndUp (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L B J) (hJ0 : J 0 = 0) (i : Fin n) :
        Real.sqrt T_u * tallFixedBridgeEndpoint J k n i ≤ M_u - ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / B_ai := by
      unfold tallFixedBridgeEndpoint tallRankReferenceSample
      rw [hSqK, ← mul_assoc, hScaleProd]
      have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
      have hUp := tallEndpointProfile_upper_bound hL (by linarith only [hB]) hJ hJ0 hMem
      have hRkNN : 0 ≤ tallRectangleRank k i.val / (k : ℝ) := by unfold tallRectangleRank; positivity
      have h1 : J (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ) ≤
          1 - (tallRectangleRank k i.val / B) ^ (2 / 3 : ℝ) := by linarith only [hUp, hRkNN]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hkPos.le (2 / 3 : ℝ))
      have hEq : M_u * (1 - (tallRectangleRank k i.val / B) ^ (2 / 3 : ℝ)) =
          M_u - ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / B_ai := by
        unfold tallRectangleRank M_u B_ai
        rw [Real.div_rpow (by positivity) hB0.le, Real.div_rpow (by positivity) hkPos.le]
        field_simp [(Real.rpow_pos_of_pos hkPos _).ne', (Real.rpow_pos_of_pos hB0 _).ne']
      linarith only [h2, hEq]
    have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hnPos
    let Q := freeOrderedBridgeMeasure x y
    haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability hxA hyA
    let E_up : Set (BridgeFamily n) := {p | ∀ (i : Fin n) (s : UnitTime),
        Real.sqrt T_u * p i s ≤ M_u + 9 * Real.pi ^ 2 * B_ai ^ 3 * T_u ^ 2 / 64 -
          ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / B_ai + 2 * (Real.log (n : ℝ)) ^ 2}
    have hUpProb : Q E_upᶜ ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
      have hnCast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hnSub
      have hCast := hUpCut (n - 1) (by rw [hnSub]; exact hkKu.trans hkn) T_u hTu1 (by rw [hnSub]; exact hTuLe) M_u
        (x := x ∘ Fin.cast hnSub) (y := y ∘ Fin.cast hnSub)
        (fun a b h => hxA (by simpa using h)) (fun a b h => hyA (by simpa using h))
        (fun i => ⟨hEndUp G hG hG0 (i.cast hnSub), hEndUp H hH hH0 (i.cast hnSub)⟩)
      have hEqQ : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub) (y ∘ Fin.cast hnSub)
          (freeBridgeCoarseUpperBand B_ai T_u M_u (n - 1))ᶜ = Q E_upᶜ := by
        rw [← freeOrderedBridgeMeasure_cast hnSub x y]
        congr 1; ext p
        simp only [E_up, freeBridgeCoarseUpperBand, mem_preimage, mem_compl_iff, mem_setOf_eq]
        refine not_congr ⟨fun h i s => ?_, fun h i s => ?_⟩
        · have := h (i.cast hnSub.symm) s
          simpa only [Fin.coe_cast, Fin.cast_cast, Fin.cast_refl, hnCast, id_eq] using this
        · have := h (i.cast hnSub) s
          simpa only [Fin.coe_cast, Fin.cast_cast, Fin.cast_refl, hnCast, id_eq] using this
      rw [← hEqQ]
      refine hCast.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hnCast]; exact hExpSmall.le
    have hUpComp : Q.real E_upᶜ ≤ 1 / 4 := by
      rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpProb).trans (by rw [ENNReal.toReal_ofReal (by norm_num)])
    have hInterNE : (E_c ∩ E_up).Nonempty := by
      by_contra hEmp
      have hP : Q.real (E_c ∩ E_up)ᶜ ≤ 1 / 2 := by
        rw [compl_inter]; exact (measureReal_union_le _ _).trans (by linarith only [hEcP, hUpComp])
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP
      norm_num at hP
    obtain ⟨p, hpC, hpU⟩ := hInterNE
    have hpApp := (hEcGood p hpC).2 t
    -- Divide `hpU i t` by `M_u = √T_u * √k` to bound `p i t / √k`!
    have hMuPos : 0 < M_u := Real.rpow_pos_of_pos hkPos _
    have hBai3 : B_ai ^ 3 = B ^ 2 := by
      dsimp only [B_ai]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; norm_num
    have hTu2 : T_u ^ 2 = M_u := by
      dsimp only [T_u, M_u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hkPos.le]; norm_num
    have hPiBnd : 1 + 9 * Real.pi ^ 2 * B ^ 2 / 64 ≤ 4 * B ^ 2 := by
      have hPi2 : Real.pi ^ 2 < 16 := by have := Real.pi_lt_four; nlinarith only [this, Real.pi_pos]
      have hB2 : 1 ≤ B ^ 2 := by nlinarith only [hB]
      nlinarith only [hPi2, hB2]
    have hPUp (i : Fin n) : p i t / tallBridgeHeightScale k ≤
        (4 * B ^ 2 + ε) - ((((i.val : ℝ) + 1) / (k : ℝ)) / B) ^ (2 / 3 : ℝ) := by
      have h1 := hpU i t
      rw [hBai3, hTu2] at h1
      have hDiv := div_le_div_of_nonneg_right h1 hMuPos.le
      have hLHS : Real.sqrt T_u * p i t / M_u = p i t / tallBridgeHeightScale k := by
        rw [hSqK, ← hScaleProd]; field_simp [(Real.sqrt_pos.mpr (zero_lt_one.trans_le hTu1)).ne', (Real.sqrt_pos.mpr hkPos).ne']
      have hTerm1 : (M_u + 9 * Real.pi ^ 2 * B ^ 2 * M_u / 64) / M_u = 1 + 9 * Real.pi ^ 2 * B ^ 2 / 64 := by
        field_simp [hMuPos.ne']
      have hTerm2 : ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / B_ai / M_u = ((((i.val : ℝ) + 1) / (k : ℝ)) / B) ^ (2 / 3 : ℝ) := by
        dsimp only [B_ai, M_u]
        rw [Real.div_rpow (by positivity) hB0.le, Real.div_rpow (by positivity) hkPos.le]
        field_simp [(Real.rpow_pos_of_pos hkPos _).ne', (Real.rpow_pos_of_pos hB0 _).ne']
      rw [hLHS, add_div, sub_div, hTerm1, hTerm2] at hDiv
      linarith only [hDiv, hPiBnd, hLogSmall]
    haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
    have hNEr : {z : ℝ | r ≤ (ν t).real (Ici z)}.Nonempty := by
      refine ⟨-(2 * B * L) - 1, ?_⟩
      have h0 : (ν t) (Ici (-(2 * B * L) - 1))ᶜ = 0 := by
        rw [compl_Ici]; exact measure_mono_null (fun x hx => by change x < -(2 * B * L); linarith only [mem_Iio.mp hx]) (hBotSupp t)
      have hAdd := measureReal_add_measureReal_compl (μ := ν t) measurableSet_Ici (s := Ici (-(2 * B * L) - 1))
      have hC0 : (ν t).real (Ici (-(2 * B * L) - 1))ᶜ = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
      have hU : (ν t).real univ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
      rw [hC0, add_zero, hU] at hAdd
      change r ≤ (ν t).real (Ici (-(2 * B * L) - 1)); linarith only [hAdd, hr.2]
    rw [invertedHeight_of_pos _ hr.1]
    refine csSup_le hNEr fun z hz => ?_
    by_contra! hGt
    have h1 := (hpApp (z - ε)).1
    rw [sub_add_cancel] at h1
    have hEmpLe : tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k) (z - ε) ≤ r - 2 * ε := by
      classical
      unfold tallEmpiricalTail; rw [div_le_iff₀ hkPos]
      let S := Finset.univ.filter (fun i : Fin n => z - ε ≤ p i t / tallBridgeHeightScale k)
      change (S.card : ℝ) ≤ (r - 2 * ε) * (k : ℝ)
      by_cases hEmp : S.Nonempty
      · obtain ⟨i_max, hiMaxMem, hiMax⟩ := S.exists_max_image (fun i : Fin n => i.val) hEmp
        have hSub : S ⊆ Finset.Iic i_max := fun i hi => Finset.mem_Iic.mpr (hiMax i hi)
        have hCard : S.card ≤ i_max.val + 1 := (Finset.card_le_card hSub).trans_eq (Fin.card_Iic i_max)
        have hLt : ((i_max.val : ℝ) + 1) / (k : ℝ) < r - 2 * ε := by
          by_contra! hGe
          have hPow := Real.rpow_le_rpow (div_nonneg (by linarith only [h2εr]) hB0.le)
            (div_le_div_of_nonneg_right hGe hB0.le) (by norm_num : (0 : ℝ) ≤ 2 / 3)
          have hi := (Finset.mem_filter.mp hiMaxMem).2
          have hU := hPUp i_max
          linarith only [hi, hU, hPow, hGt]
        rw [div_lt_iff₀ hkPos] at hLt
        exact (by exact_mod_cast hCard : (S.card : ℝ) ≤ (i_max.val : ℝ) + 1).trans hLt.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by linarith only [h2εr]) hkPos.le
    change r ≤ (ν t).real (Ici z) at hz
    linarith only [h1, hEmpLe, hz, hε]
  -- Deduce `(ν t) (Ioi (4 B²)) = 0` from `hUpBound`!
  have hTopSupp (t : UnitTime) : (ν t) (Ioi (4 * B ^ 2)) = 0 := by
    haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
    have hUnion : Ioi (4 * B ^ 2) = ⋃ j : ℕ, Ici (4 * B ^ 2 + 1 / ((j : ℝ) + 1)) := by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_Ici]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := exists_nat_gt (1 / (x - 4 * B ^ 2))
        refine ⟨j, ?_⟩
        have h1 : 1 < (j : ℝ) * (x - 4 * B ^ 2) := (div_lt_iff₀ (sub_pos.mpr hx)).mp hj
        have h2 : 1 / ((j : ℝ) + 1) < x - 4 * B ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith only [h1, sub_pos.mpr hx]
        linarith only [h2]
      · rintro ⟨j, hj⟩; linarith only [hj, show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
    rw [hUnion]
    refine measure_iUnion_null fun j => ?_
    have hZero : (ν t).real (Ici (4 * B ^ 2 + 1 / ((j : ℝ) + 1))) = 0 := by
      by_contra! hNe
      have hPos : 0 < (ν t).real (Ici (4 * B ^ 2 + 1 / ((j : ℝ) + 1))) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hNe)
      let y := min ((ν t).real (Ici (4 * B ^ 2 + 1 / ((j : ℝ) + 1)))) (M / 2)
      have hyIn : y ∈ Ioo 0 M := ⟨lt_min hPos (half_pos hM0), (min_le_right _ _).trans_lt (half_lt_self hM0)⟩
      have hUp := hUpBound t y hyIn
      -- Also `4 B² + 1/(j+1) ≤ invertedHeight (ν t) y`? Wait: we need `BddAbove` of `{x | y ≤ (ν t).real (Ici x)}`!
      -- Use `TallBridgeRegularLimit`? Even simpler: `(ν t)` has compact support? Wait: prove `BddAbove` directly:
      -- Any `x` with `y ≤ (ν t).real (Ici x)` satisfies `x ≤ 4 B² + 1`!
      -- No: we can directly prove `(ν t).real (Ici (4 B² + δ)) ≤ 0` for any `δ > 0` by picking `ε < δ / 4`!
      -- Wait: `hUpBound` ALREADY proved `∀ z > 4 B² - ((y - 2ε)/B)^(2/3) + 2ε, (ν t).real (Ici z) < y`!
      -- Even simpler: if `(ν t).real (Ici (4 B² + δ)) > 0`, apply `hUpBound`'s exact `hPUp` step with `y := min (...) (M/2)`
      -- and `ε := min (y/4) (δ/4)`: then `z - ε > 4 B² + ε`, so `S = ∅` (`tallEmpiricalTail = 0`), giving `(ν t).real (Ici z) ≤ ε < y`! Contradiction!
      -- Let's prove `hBddAll` right here in 5 lines!
      have hGe (z : ℝ) (hz : 4 * B ^ 2 < z) : (ν t).real (Ici z) = 0 := by
        by_contra hNz
        have hP : 0 < (ν t).real (Ici z) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hNz)
        let ε := min ((z - 4 * B ^ 2) / 4) (min (hP.le.trans_lt (lt_add_one _) |> fun _ => (ν t).real (Ici z) / 4) 1)
        -- Cleaner: `ε := min ((z - 4 * B ^ 2) / 4) ((ν t).real (Ici z) / 2)`
        let ε' := min ((z - 4 * B ^ 2) / 4) ((ν t).real (Ici z) / 2)
        have hε' : 0 < ε' := lt_min (by linarith only [hz]) (half_pos hP)
        have hConv := hLim.converges ε' hε' (1 / 4) (by norm_num)
        have hLog0 : Tendsto (fun k : ℕ => 2 * (Real.log ((m * k : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
          have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp_tendsto
            (Tendsto.const_mul_atTop (by exact_mod_cast hm : (0 : ℝ) < m) tendsto_natCast_atTop_atTop)
          have hSq : Tendsto (fun k : ℕ => (Real.log ((m : ℝ) * (k : ℝ)) / ((m : ℝ) * (k : ℝ)) ^ (1 / 3 : ℝ)) ^ 2) atTop (𝓝 0) := by
            simpa only [zero_pow (by norm_num : 2 ≠ 0), Function.comp_def] using! h1.tendsto_div_nhds_zero.pow 2
          have hRes := hSq.const_mul (2 * (m : ℝ) ^ (2 / 3 : ℝ))
          rw [mul_zero] at hRes
          refine hRes.congr' (Eventually.mono (eventually_gt_atTop (0 : ℕ)) fun k hk => ?_)
          dsimp only [Function.comp_apply]
          have hkP : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hmP : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          rw [div_pow, ← Real.rpow_natCast (((m : ℝ) * (k : ℝ)) ^ (1 / 3 : ℝ)),
            ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num,
            Real.mul_rpow hmP.le hkP.le, show ((m * k : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) by exact Nat.cast_mul m k]
          field_simp [(Real.rpow_pos_of_pos hmP _).ne', (Real.rpow_pos_of_pos hkP _).ne']
        have hExp0 : Tendsto (fun k : ℕ => C_u * Real.exp (-c_u * (Real.log ((m * k : ℕ) : ℝ)) ^ 2)) atTop (𝓝 0) := by
          have hLogInf : Tendsto (fun k : ℕ => Real.log ((m * k : ℕ) : ℝ)) atTop atTop :=
            Real.tendsto_log_atTop.comp (by
              simpa only [Nat.cast_mul] using Tendsto.const_mul_atTop (by exact_mod_cast hm : (0 : ℝ) < m) tendsto_natCast_atTop_atTop)
          simpa only [mul_zero, Function.comp_def] using! (Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcu) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hLogInf))).const_mul C_u
        obtain ⟨k, hk1, hConvK, hkKu, hExpSmall, hLogSmall⟩ :=
          ((eventually_ge_atTop (1 : ℕ)).and (hConv.and ((eventually_ge_atTop K_u).and
            ((hExp0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
              (hLog0.eventually (gt_mem_nhds hε')))))).exists
        let n := m * k
        have hk0 : 0 < k := hk1
        have hnPos : 0 < n := Nat.mul_pos hm hk0
        have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
        have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
        have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff (by exact_mod_cast hk0.ne')).mpr hnEq
        obtain ⟨E_c, _, hEcP, hEcGood⟩ := hConvK n hkn hnEq
        let x := tallFixedBridgeEndpoint G k n
        let y_end := tallFixedBridgeEndpoint H k n
        have hxA : StrictAnti x := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hG.2.1 h) (tallBridgeHeightScale_pos hk0)
        have hyA : StrictAnti y_end := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hH.2.1 h) (tallBridgeHeightScale_pos hk0)
        have hSqK : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hk0
        have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
        let T_u : ℝ := (k : ℝ) ^ (1 / 3 : ℝ)
        let M_u : ℝ := (k : ℝ) ^ (2 / 3 : ℝ)
        have hTu1 : 1 ≤ T_u := Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
        have hTuLe : T_u ≤ (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          have h1 : T_u ≤ (k : ℝ) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num : (1 / 3 : ℝ) ≤ 1)
          exact h1.trans (by exact_mod_cast hkn)
        have hScaleProd : Real.sqrt T_u * Real.sqrt (k : ℝ) = M_u := by
          dsimp only [T_u, M_u]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hkPos.le, ← Real.rpow_add hkPos]; norm_num
        have hEndUp (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L B J) (hJ0 : J 0 = 0) (i : Fin n) :
            Real.sqrt T_u * tallFixedBridgeEndpoint J k n i ≤ M_u - ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / B_ai := by
          unfold tallFixedBridgeEndpoint tallRankReferenceSample
          rw [hSqK, ← mul_assoc, hScaleProd]
          have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
          have hUp := tallEndpointProfile_upper_bound hL (by linarith only [hB]) hJ hJ0 hMem
          have hRkNN : 0 ≤ tallRectangleRank k i.val / (k : ℝ) := by unfold tallRectangleRank; positivity
          have h2 := mul_le_mul_of_nonneg_left (show J (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ) ≤
            1 - (tallRectangleRank k i.val / B) ^ (2 / 3 : ℝ) by linarith only [hUp, hRkNN]) (Real.rpow_nonneg hkPos.le (2 / 3 : ℝ))
          have hEq : M_u * (1 - (tallRectangleRank k i.val / B) ^ (2 / 3 : ℝ)) =
              M_u - ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / B_ai := by
            unfold tallRectangleRank M_u B_ai
            rw [Real.div_rpow (by positivity) hB0.le, Real.div_rpow (by positivity) hkPos.le]
            field_simp [(Real.rpow_pos_of_pos hkPos _).ne', (Real.rpow_pos_of_pos hB0 _).ne']
          linarith only [h2, hEq]
        have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hnPos
        let Q := freeOrderedBridgeMeasure x y_end
        haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability hxA hyA
        let E_up : Set (BridgeFamily n) := {p | ∀ (i : Fin n) (s : UnitTime),
            Real.sqrt T_u * p i s ≤ M_u + 9 * Real.pi ^ 2 * B_ai ^ 3 * T_u ^ 2 / 64 -
              ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / B_ai + 2 * (Real.log (n : ℝ)) ^ 2}
        have hUpComp : Q.real E_upᶜ ≤ 1 / 4 := by
          have hnCast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hnSub
          have hCast := hUpCut (n - 1) (by rw [hnSub]; exact hkKu.trans hkn) T_u hTu1 (by rw [hnSub]; exact hTuLe) M_u
            (x := x ∘ Fin.cast hnSub) (y := y_end ∘ Fin.cast hnSub)
            (fun a b h => hxA (by simpa using h)) (fun a b h => hyA (by simpa using h))
            (fun i => ⟨hEndUp G hG hG0 (i.cast hnSub), hEndUp H hH hH0 (i.cast hnSub)⟩)
          have hEqQ : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub) (y_end ∘ Fin.cast hnSub)
              (freeBridgeCoarseUpperBand B_ai T_u M_u (n - 1))ᶜ = Q E_upᶜ := by
            rw [← freeOrderedBridgeMeasure_cast hnSub x y_end]
            congr 1; ext p
            simp only [E_up, freeBridgeCoarseUpperBand, mem_preimage, mem_compl_iff, mem_setOf_eq]
            refine not_congr ⟨fun h i s => ?_, fun h i s => ?_⟩
            · have := h (i.cast hnSub.symm) s
              simpa only [Fin.coe_cast, Fin.cast_cast, Fin.cast_refl, hnCast, id_eq] using this
            · have := h (i.cast hnSub) s
              simpa only [Fin.coe_cast, Fin.cast_cast, Fin.cast_refl, hnCast, id_eq] using this
          rw [measureReal_def, ← hEqQ]
          have hBound : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub) (y_end ∘ Fin.cast hnSub)
              (freeBridgeCoarseUpperBand B_ai T_u M_u (n - 1))ᶜ ≤ ENNReal.ofReal (1 / 4 : ℝ) :=
            hCast.trans (ENNReal.ofReal_le_ofReal (by rw [hnCast]; exact hExpSmall.le))
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans (by rw [ENNReal.toReal_ofReal (by norm_num)])
        have hInterNE : (E_c ∩ E_up).Nonempty := by
          by_contra hEmp
          have hP' : Q.real (E_c ∩ E_up)ᶜ ≤ 1 / 2 := by
            rw [compl_inter]; exact (measureReal_union_le _ _).trans (by linarith only [hEcP, hUpComp])
          rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP'
          norm_num at hP'
        obtain ⟨p, hpC, hpU⟩ := hInterNE
        have hpApp := (hEcGood p hpC).2 t
        have hMuPos : 0 < M_u := Real.rpow_pos_of_pos hkPos _
        have hBai3 : B_ai ^ 3 = B ^ 2 := by dsimp only [B_ai]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; norm_num
        have hTu2 : T_u ^ 2 = M_u := by dsimp only [T_u, M_u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hkPos.le]; norm_num
        have hPiBnd : 1 + 9 * Real.pi ^ 2 * B ^ 2 / 64 ≤ 4 * B ^ 2 := by
          have hPi2 : Real.pi ^ 2 < 16 := by have := Real.pi_lt_four; nlinarith only [this, Real.pi_pos]
          have hB2 : 1 ≤ B ^ 2 := by nlinarith only [hB]
          nlinarith only [hPi2, hB2]
        have hEmp0 : tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k) (z - ε') = 0 := by
          classical
          unfold tallEmpiricalTail
          have hFilt : Finset.univ.filter (fun i : Fin n => z - ε' ≤ p i t / tallBridgeHeightScale k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _; push_neg
            have h1 := hpU i t; rw [hBai3, hTu2] at h1
            have hDiv := div_le_div_of_nonneg_right h1 hMuPos.le
            have hLHS : Real.sqrt T_u * p i t / M_u = p i t / tallBridgeHeightScale k := by
              rw [hSqK, ← hScaleProd]; field_simp [(Real.sqrt_pos.mpr (zero_lt_one.trans_le hTu1)).ne', (Real.sqrt_pos.mpr hkPos).ne']
            have hTerm1 : (M_u + 9 * Real.pi ^ 2 * B ^ 2 * M_u / 64) / M_u = 1 + 9 * Real.pi ^ 2 * B ^ 2 / 64 := by
              field_simp [hMuPos.ne']
            have hNonneg : 0 ≤ ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / B_ai / M_u := by positivity
            rw [hLHS, add_div, sub_div, hTerm1] at hDiv
            have hε1 : ε' ≤ (z - 4 * B ^ 2) / 4 := min_le_left _ _
            linarith only [hDiv, hPiBnd, hLogSmall, hNonneg, hε1, hz]
          rw [hFilt, Finset.card_empty, Nat.cast_zero, zero_div]
        have hLow := (hpApp (z - ε')).1
        rw [sub_add_cancel, hEmp0] at hLow
        have hε2 : ε' ≤ (ν t).real (Ici z) / 2 := min_le_right _ _
        linarith only [hLow, hε2, hP]
      exact hNe (hGe _ (by linarith only [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]))
    rw [measureReal_def] at hZero
    exact (ENNReal.toReal_eq_zero_iff _).mp hZero |>.resolve_right (measure_ne_top _ _)
  have hSuppAll (t : UnitTime) : (ν t) (Icc (-(2 * B * L)) (4 * B ^ 2))ᶜ = 0 := by
    have hUn : (Icc (-(2 * B * L)) (4 * B ^ 2))ᶜ = Iio (-(2 * B * L)) ∪ Ioi (4 * B ^ 2) := by
      ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
    rw [hUn]; exact measure_union_null (hBotSupp t) (hTopSupp t)
  refine ⟨fun t r hr => ?_, hSuppAll⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hrPos
  · simp only [zero_div, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), sub_zero]
    exact (invertedHeight_zero_bounds hM0 (hLim.total t) (hSuppAll t)).2.1 (4 * B ^ 2) fun y hy =>
      (hUpBound t y hy).trans (by linarith only [Real.rpow_nonneg (div_nonneg hy.1.le hB0.le) (2 / 3 : ℝ)])
  · rcases eq_or_lt_of_le hr.2 with rfl | hrLt
    · -- At `r = M`, pass `y → M⁻` using `invertedHeight` antitonicity!
      haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
      have hAnti (y : ℝ) (hy : y ∈ Ioo 0 M) : invertedHeight (ν t) M ≤ invertedHeight (ν t) y := by
        rw [invertedHeight_of_pos _ hM0, invertedHeight_of_pos _ hy.1]
        have hRealUniv : (ν t).real univ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
        have hNE := (upperTailQuantile_levels_of_compact_support (hSuppAll t) hM0 hRealUniv.ge).1
        have hBdd := (upperTailQuantile_levels_of_compact_support (hSuppAll t) hy.1 (hRealUniv ▸ hy.2.le)).2
        exact csSup_le_csSup hBdd hNE fun z hz => hy.2.le.trans hz
      let seq (j : ℕ) : ℝ := M - M / ((j : ℝ) + 2)
      have hSeqLim : Tendsto seq atTop (𝓝 M) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_add M 2)
      have hRHS : Tendsto (fun j => 4 * B ^ 2 - (seq j / B) ^ (2 / 3 : ℝ)) atTop
          (𝓝 (4 * B ^ 2 - (M / B) ^ (2 / 3 : ℝ))) :=
        tendsto_const_nhds.sub ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp
          (hSeqLim.div_const B))
      refine ge_of_tendsto hRHS (Eventually.of_forall fun j => ?_)
      have hjIn : seq j ∈ Ioo 0 M := by
        have h1 : M / ((j : ℝ) + 2) < M := (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hM0, Nat.cast_nonneg (α := ℝ) j])
        exact ⟨by dsimp only [seq]; linarith only [h1], by dsimp only [seq]; linarith only [div_pos hM0 (by positivity : (0 : ℝ) < (j : ℝ) + 2)]⟩
      exact (hAnti (seq j) hjIn).trans (hUpBound t (seq j) hjIn)
    · exact hUpBound t r ⟨hrPos, hrLt⟩

set_option maxHeartbeats 600000 in
/-- **Proposition 9.4 Part 2 (`tallLimit_density_upper_bound`)**:
Using `exists_freeBridgeCorollary113_unconditional_at_paper_times`, for every `B ≥ 10`, there exists
`R = R(B) ≥ 2` such that for any `IsTallFixedBridgeLimit L G H ν` with `TallRectangleEndpointProfile L B G, H`,
`G 0 = H 0 = 0`, `L ≥ 1`, `L^(3/2) = m` (`1 ≤ m`), at every `τ ∈ [B⁻¹, 1 - B⁻¹]`:
1. `∀ a < b, (ν τ).real (Ici a) - (ν τ).real (Ici b) ≤ R * (max 1 (-a)) ^ (3 / 4) * (b - a)`,
2. `∀ x : ℝ, regularLimitDensity ν (τ : ℝ) x ≤ R * (max 1 (-x)) ^ (3 / 4)`! -/
theorem tallLimit_density_upper_bound {B : ℝ} (hB : 10 ≤ B) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ {L : ℝ} {m : ℕ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ},
      1 ≤ L → 1 ≤ m → L ^ (3 / 2 : ℝ) = (m : ℝ) →
      TallRectangleEndpointProfile L B G → TallRectangleEndpointProfile L B H →
      G 0 = 0 → H 0 = 0 → IsTallFixedBridgeLimit L G H ν →
      ∀ (τ : UnitTime), B⁻¹ ≤ (τ : ℝ) → (τ : ℝ) ≤ 1 - B⁻¹ →
        (∀ a b : ℝ, a ≤ b →
          (ν τ).real (Ici a) - (ν τ).real (Ici b) ≤ R * (max 1 (-a)) ^ (3 / 4 : ℝ) * (b - a)) ∧
        (∀ x : ℝ, regularLimitDensity ν (τ : ℝ) x ≤ R * (max 1 (-x)) ^ (3 / 4 : ℝ)) := by
  have hB0 : 0 < B := by linarith only [hB]
  obtain ⟨R, hR2, K₀, hK₀, hCor⟩ := exists_freeBridgeCorollary113_unconditional_at_paper_times
    (Dpoly := 2) (C := 20) (B := B) (by norm_num) (by norm_num) (by linarith only [hB])
  refine ⟨R, hR2, fun {L m G H ν} hL hm hLm hG hH hG0 hH0 hLim τ hτLo hτHi => ?_⟩
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hτ0 : 0 < (τ : ℝ) := (inv_pos.mpr hB0).trans_le hτLo
  have hτ1 : (τ : ℝ) < 1 := hτHi.trans_lt (by linarith only [inv_pos.mpr hB0])
  haveI : IsFiniteMeasure (ν τ) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
  have hLipschitz (a b : ℝ) (hab : a ≤ b) :
      (ν τ).real (Ici a) - (ν τ).real (Ici b) ≤ R * (max 1 (-a)) ^ (3 / 4 : ℝ) * (b - a) := by
    rcases eq_or_lt_of_le hab with rfl | hLt
    · simp
    -- Prove for any `0 < ε < (b - a) / 4`:
    -- `(ν τ).real (Ici (a + ε)) - (ν τ).real (Ici (b - ε)) ≤ R * max(1, -(a - ε))^(3/4) * (b - a) + 4 ε`
    -- Wait: we want `(ν τ).real (Ici a) - (ν τ).real (Ici b)`! Use `a' := a - δ`, `b' := b + δ`?
    -- YES! By `TallTailApprox ε` with `a' := a - ε`, `b' := b + ε`:
    -- `(ν τ).real (Ici a) ≤ emp (a - ε) + ε` and `emp (b + ε) - ε ≤ (ν τ).real (Ici b)`!
    -- So `(ν τ).real (Ici a) - (ν τ).real (Ici b) ≤ (emp (a - ε) - emp (b + ε)) + 2 ε`!
    -- Then send `ε → 0⁺`!! ZERO continuity assumption on `ν τ` needed!!
    suffices hEps : ∀ ε > (0 : ℝ),
        (ν τ).real (Ici a) - (ν τ).real (Ici b) ≤
          R * (max 1 (-(a - ε))) ^ (3 / 4 : ℝ) * ((b + ε) - (a - ε)) + 4 * ε by
      let seq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
      have hSeq0 : Tendsto seq atTop (𝓝 0) := tendsto_const_div_add 1 1
      have hRHS : Tendsto (fun j => R * (max 1 (-(a - seq j))) ^ (3 / 4 : ℝ) * ((b + seq j) - (a - seq j)) + 4 * seq j)
          atTop (𝓝 (R * (max 1 (-a)) ^ (3 / 4 : ℝ) * (b - a))) := by
        have hArg : Tendsto (fun j => max 1 (-(a - seq j))) atTop (𝓝 (max 1 (-a))) :=
          tendsto_const_nhds.max ((tendsto_const_nhds.sub hSeq0).neg |> fun h => by simpa only [sub_zero] using h)
        have hPow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).continuousAt.tendsto.comp hArg
        have hLen : Tendsto (fun j => (b + seq j) - (a - seq j)) atTop (𝓝 (b - a)) := by
          simpa only [add_zero, sub_zero] using (tendsto_const_nhds.add hSeq0).sub (tendsto_const_nhds.sub hSeq0)
        simpa only [mul_zero, add_zero, Function.comp_def] using! ((tendsto_const_nhds.mul hPow).mul hLen).add (hSeq0.const_mul 4)
      exact ge_of_tendsto hRHS (Eventually.of_forall fun j => hEps (seq j) (by positivity))
    intro ε hε
    have hConv := hLim.converges ε hε (1 / 4) (by norm_num)
    -- Choose large `k` so `n = m * k ≥ max K₀ 2`, `n ≤ k^2`, `L ≤ n`, `M / k ≤ 1`,
    -- `exp(-(20²/96) (log n)²) < 1/4`, AND `(2 * d_max + 2) / k < ε`!
    have hDlim : Tendsto (fun k : ℕ =>
        (2 * (20 * Real.log ((m * k : ℕ) : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ) + 1) + 2) / (k : ℝ)) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
        (Tendsto.const_mul_atTop (by exact_mod_cast hm : (0 : ℝ) < m) tendsto_natCast_atTop_atTop)
      have hLogSq : Tendsto (fun k : ℕ => Real.log ((m * k : ℕ) : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
        have h2 := h1.tendsto_div_nhds_zero.const_mul ((m : ℝ))
        rw [mul_zero] at h2
        refine h2.congr' (Eventually.mono (eventually_gt_atTop (0 : ℕ)) fun k hk => ?_)
        dsimp only [Function.comp_apply]
        have hkP : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hmP : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        rw [Nat.cast_mul, Real.sqrt_eq_rpow]
        have hMul : ((m : ℝ) * (k : ℝ)) ^ (1 / 2 : ℝ) * ((m : ℝ) * (k : ℝ)) ^ (1 / 2 : ℝ) = (m : ℝ) * (k : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        field_simp [(Real.rpow_pos_of_pos (mul_pos hmP hkP) _).ne', hkP.ne']
        rw [sq, hMul, mul_comm]
      have hConst := tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)
      have hComb := (hLogSq.const_mul 40).add hConst
      rw [mul_zero, add_zero] at hComb
      exact hComb.congr fun k => by ring
    have hExp0 : Tendsto (fun k : ℕ => Real.exp (-(20 ^ 2 / 96 : ℝ) * Real.log ((m * k : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hLogInf : Tendsto (fun k : ℕ => Real.log ((m * k : ℕ) : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp (by
          simpa only [Nat.cast_mul] using Tendsto.const_mul_atTop (by exact_mod_cast hm : (0 : ℝ) < m) tendsto_natCast_atTop_atTop)
      exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hLogInf))
    obtain ⟨k, hkK0, hkM, hConvK, hDsmall, hExpSmall⟩ :=
      ((eventually_ge_atTop (max K₀ (max m (max 2 ⌈L⌉₊)))).and
        ((eventually_ge_atTop (⌈M⌉₊ + 1)).and (hConv.and
          ((hDlim.eventually (gt_mem_nhds hε)).and
            (hExp0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))))).exists
    let n := m * k
    have hk2 : 2 ≤ k := ((le_max_left 2 _).trans (le_max_right m _)).trans ((le_max_right K₀ _).trans hkK0)
    have hk0 : 0 < k := by omega
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hnGe2 : 2 ≤ n := by
      have : 1 * 2 ≤ m * k := Nat.mul_le_mul hm hk2; omega
    have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
    have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
    have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkPos.ne').mpr hnEq
    obtain ⟨E_c, _, hEcP, hEcGood⟩ := hConvK n hkn hnEq
    let x := tallFixedBridgeEndpoint G k n
    let y := tallFixedBridgeEndpoint H k n
    have hxA : StrictAnti x := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hG.2.1 h) (tallBridgeHeightScale_pos hk0)
    have hyA : StrictAnti y := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hH.2.1 h) (tallBridgeHeightScale_pos hk0)
    have hSqK : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hk0
    have hScaleEq : (k : ℝ) ^ (-(1 / 2 : ℝ)) = (tallBridgeHeightScale k)⁻¹ := by
      rw [hSqK, Real.rpow_neg hkPos.le, ← Real.sqrt_eq_rpow]
    have hMkLe1 : M / (k : ℝ) ≤ 1 := by
      rw [div_le_one hkPos]
      exact (Nat.le_ceil M).trans (by exact_mod_cast (show ⌈M⌉₊ ≤ k by omega))
    have hEndCor (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L B J) (hJ0 : J 0 = 0) (i : Fin n) :
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * tallFixedBridgeEndpoint J k n i ∈
          Icc (-B - B * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ))
              (B - (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B) := by
      rw [hScaleEq, inv_mul_eq_div, congrFun (tallFixedBridgeEndpoint_normalized hk0) i]
      unfold tallRankReferenceSample
      have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
      have hGap := hJ.2.2.2.1 0 ⟨le_rfl, hM0.le⟩ _ hMem hMem.1
      rw [hJ0, zero_sub, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), sub_zero] at hGap
      have hUp := tallEndpointProfile_upper_bound hL (by linarith only [hB]) hJ hJ0 hMem
      have hRkLe1 : tallRectangleRank k i.val / (k : ℝ) ≤ 1 :=
        (div_le_div_of_nonneg_right hMem.2 hkPos.le).trans hMkLe1
      have hRkNN : 0 ≤ tallRectangleRank k i.val / (k : ℝ) := by unfold tallRectangleRank; positivity
      have hB23 : B ^ (2 / 3 : ℝ) ≤ B := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hB]) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      have hDivPow : (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B ≤
          ((((i.val : ℝ) + 1) / (k : ℝ)) / B) ^ (2 / 3 : ℝ) := by
        rw [Real.div_rpow (by positivity) hB0.le]
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hB0 _) hB23
      unfold tallRectangleRank at hGap hUp hRkLe1 hRkNN ⊢
      exact ⟨by linarith only [hGap, hRkLe1, hB], by linarith only [hUp, hRkNN, hDivPow, hB]⟩
    have hTop0 (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L B J) (hJ0 : J 0 = 0) :
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * tallFixedBridgeEndpoint J k n ⟨0, by omega⟩ ≤ 0 := by
      rw [hScaleEq, inv_mul_eq_div, congrFun (tallFixedBridgeEndpoint_normalized hk0) ⟨0, by omega⟩]
      unfold tallRankReferenceSample
      have hMem := tallRectangleRank_mem (k := k) (⟨0, by omega⟩ : Fin n); rw [hMass] at hMem
      have hLe0 : J (tallRectangleRank k 0) ≤ 0 := hJ0 ▸ hJ.2.1 ⟨le_rfl, hM0.le⟩ hMem hMem.1
      have hNN : 0 ≤ tallRectangleRank k 0 / (k : ℝ) := by unfold tallRectangleRank; positivity
      linarith only [hLe0, hNN]
    have hnSub2 : n - 2 + 2 = n := Nat.sub_add_cancel hnGe2
    have hPoly : (n : ℝ) ≤ (k : ℝ) ^ (2 : ℝ) := by
      have hmLeK : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast ((le_max_left m _).trans ((le_max_right K₀ _).trans hkK0))
      have hnMul : (n : ℝ) = (m : ℝ) * (k : ℝ) := by simp [n]
      rw [Real.rpow_two, sq, hnMul]
      exact mul_le_mul_of_nonneg_right hmLeK hkPos.le
    have hLLeN : L ≤ (n : ℝ) := by
      have h1 : (⌈L⌉₊ : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (((le_max_right 2 _).trans (le_max_right m _)).trans ((le_max_right K₀ _).trans hkK0))
      have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      exact ((Nat.le_ceil L).trans h1).trans hknR
    obtain ⟨ν_k, r_k, hrInt, hνkWD, hνkFin, hνkMass, hrBnd, _, _, _, _, hQuantProb⟩ :=
      hCor k ((le_max_left K₀ _).trans hkK0) (n - 2) (by rw [hnSub2]; exact hkn) (by rw [hnSub2]; exact hPoly)
        L hL (by rw [hnSub2]; exact hLLeN) (by rw [hnSub2]; exact hMass) 3 le_rfl
        (x := x ∘ Fin.cast hnSub2) (y := y ∘ Fin.cast hnSub2)
        (fun a b h => hxA (by simpa using h)) (fun a b h => hyA (by simpa using h))
        (fun i => ⟨hEndCor G hG hG0 (i.cast hnSub2), hEndCor H hH hH0 (i.cast hnSub2)⟩)
        ⟨hTop0 G hG hG0, hTop0 H hH hH0⟩ τ hτ0 hτ1 hτLo hτHi
    let d_k (j : ℕ) : ℕ := ⌈20 * Real.log (n : ℝ) * Real.sqrt (max ((j : ℝ) + 1) (k : ℝ))⌉₊
    let E_q : Set (BridgeFamily n) := {p | ∀ i : Fin n,
      finiteClassicalLocation ν_k n ((i.val : ℤ) + 1 + (d_k i.val : ℤ)) ≤ (((k : ℝ) ^ (-(1 / 2 : ℝ)) * p i τ : ℝ) : EReal) ∧
      (((k : ℝ) ^ (-(1 / 2 : ℝ)) * p i τ : ℝ) : EReal) ≤ finiteClassicalLocation ν_k n ((i.val : ℤ) + 1 - (d_k i.val : ℤ))}
    let Q := freeOrderedBridgeMeasure x y
    haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability hxA hyA
    have hQComp : Q.real E_qᶜ ≤ 1 / 4 := by
      have hEqQ : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub2) (y ∘ Fin.cast hnSub2)
          (finiteBridgeQuantileEvent (n - 2 + 1) (n - 2 + 2) τ ((k : ℝ) ^ (-(1 / 2 : ℝ)))
            (finiteClassicalLocation ν_k (n - 2 + 2))
            (fun j => ⌈20 * Real.log ((n - 2 + 2 : ℕ) : ℝ) * Real.sqrt (max ((j : ℝ) + 1) (k : ℝ))⌉₊) 0)ᶜ = Q E_qᶜ := by
        rw [← freeOrderedBridgeMeasure_cast hnSub2 x y]
        congr 1; ext p
        simp only [E_q, finiteBridgeQuantileEvent, finiteBridgeLowerQuantileEvent, finiteBridgeUpperQuantileEvent,
          mem_preimage, mem_compl_iff, mem_inter_iff, mem_setOf_eq, EReal.coe_zero, sub_zero, add_zero, hnSub2, d_k]
        refine not_congr ⟨fun ⟨h1, h2⟩ i => ?_, fun h => ⟨fun i _ => ?_, fun i _ => ?_⟩⟩
        · have hi1 := h1 (i.cast hnSub2.symm) (by simp)
          have hi2 := h2 (i.cast hnSub2.symm) (by simp)
          simpa only [Fin.coe_cast, id_eq] using! And.intro hi1 hi2
        · have := (h (i.cast hnSub2)).1; simpa only [Fin.coe_cast, Fin.cast_cast, Fin.cast_refl, id_eq] using! this
        · have := (h (i.cast hnSub2)).2; simpa only [Fin.coe_cast, Fin.cast_cast, Fin.cast_refl, id_eq] using! this
      rw [measureReal_def, ← hEqQ]
      have hBound : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub2) (y ∘ Fin.cast hnSub2)
          (finiteBridgeQuantileEvent (n - 2 + 1) (n - 2 + 2) τ ((k : ℝ) ^ (-(1 / 2 : ℝ)))
            (finiteClassicalLocation ν_k (n - 2 + 2))
            (fun j => ⌈20 * Real.log ((n - 2 + 2 : ℕ) : ℝ) * Real.sqrt (max ((j : ℝ) + 1) (k : ℝ))⌉₊) 0)ᶜ ≤
          ENNReal.ofReal (1 / 4 : ℝ) :=
        hQuantProb.trans (ENNReal.ofReal_le_ofReal (by rw [hnSub2]; exact hExpSmall.le))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans (by rw [ENNReal.toReal_ofReal (by norm_num)])
    have hInterNE : (E_c ∩ E_q).Nonempty := by
      by_contra hEmp
      have hP' : Q.real (E_c ∩ E_q)ᶜ ≤ 1 / 2 := by
        rw [compl_inter]; exact (measureReal_union_le _ _).trans (by linarith only [hEcP, hQComp])
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP'
      norm_num at hP'
    obtain ⟨p, hpC, hpQ⟩ := hInterNE
    have hpOrd := (hEcGood p hpC).1
    have hpApp := (hEcGood p hpC).2 τ
    -- Count how many `i : Fin n` lie in `[a - ε, b + ε)`!
    let v (i : Fin n) : ℝ := p i τ / tallBridgeHeightScale k
    have hvEq (i : Fin n) : (k : ℝ) ^ (-(1 / 2 : ℝ)) * p i τ = v i := by
      rw [hScaleEq, inv_mul_eq_div]
    have hvAnti : StrictAnti v := fun i j hij =>
      div_lt_div_of_pos_right (mem_freeBridgeOrdered.mp hpOrd τ i j hij) (tallBridgeHeightScale_pos hk0)
    -- `ν_k` has continuous right-tail `s ↦ ν_k.real (Ici s)` with `ν_k.real (Ici (a - ε)) - ν_k.real (Ici (b + ε)) = ∫_{a-ε}^{b+ε} r_k`!
    have hνkCont : Continuous (fun s => ν_k.real (Ici s)) := by
      have hEq : (fun s => ν_k.real (Ici s)) = fun s => ν_k.real univ - ∫ u in Iio s, r_k u := funext fun s => by
        have hAdd := measureReal_add_measureReal_compl (μ := ν_k) measurableSet_Ici (s := Ici s)
        rw [compl_Ici] at hAdd
        have hIio : ν_k.real (Iio s) = ∫ u in Iio s, r_k u := by
          rw [measureReal_def, hνkWD, withDensity_apply _ measurableSet_Iio,
            ← ofReal_integral_eq_lintegral_ofReal hrInt.integrableOn (ae_of_all _ fun q => (hrBnd q).1),
            ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iio fun q _ => (hrBnd q).1)]
        linarith only [hAdd, hIio]
      rw [hEq]
      refine continuous_const.sub ?_
      have h1 : Continuous (fun s => (∫ u in Iio (0 : ℝ), r_k u) + ∫ u in (0 : ℝ)..s, r_k u) :=
        continuous_const.add (intervalIntegral.continuous_primitive (fun u v => hrInt.intervalIntegrable) 0)
      refine h1.congr fun s => ?_
      change (∫ u in Iio (0 : ℝ), r_k u) + (∫ u in (0 : ℝ)..s, r_k u) =
        ∫ u in Iio s, r_k u
      have hIioEq (w : ℝ) : (∫ u in Iio w, r_k u) = ∫ u in Iic w, r_k u := setIntegral_congr_set Iio_ae_eq_Iic
      by_cases hs : 0 ≤ s
      · have hU := setIntegral_union (μ := volume) (s := Iic 0) (t := Ioc 0 s)
          (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1 h2.1) measurableSet_Ioc hrInt.integrableOn hrInt.integrableOn
        rw [Iic_union_Ioc_eq_Iic hs] at hU
        rw [intervalIntegral.integral_of_le hs, hIioEq 0, hIioEq s, ← hU]
      · push_neg at hs
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs.le]
        have hU := setIntegral_union (μ := volume) (s := Iic s) (t := Ioc s 0)
          (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1 h2.1) measurableSet_Ioc hrInt.integrableOn hrInt.integrableOn
        rw [Iic_union_Ioc_eq_Iic hs.le] at hU
        rw [hIioEq 0, hIioEq s]; linarith only [hU]
    have hνkDiff : ν_k.real (Ici (a - ε)) - ν_k.real (Ici (b + ε)) ≤
        R * (max 1 (-(a - ε))) ^ (3 / 4 : ℝ) * ((b + ε) - (a - ε)) := by
      have hSub : ν_k.real (Ici (a - ε)) - ν_k.real (Ici (b + ε)) = ∫ q in Ico (a - ε) (b + ε), r_k q := by
        have hDisj : Disjoint (Ico (a - ε) (b + ε)) (Ici (b + ε)) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
        have hAdd := measureReal_union (μ := ν_k) hDisj measurableSet_Ici
        rw [Ico_union_Ici_eq_Ici (by linarith only [hLt, hε])] at hAdd
        have hI : ν_k.real (Ico (a - ε) (b + ε)) = ∫ q in Ico (a - ε) (b + ε), r_k q := by
          rw [measureReal_def, hνkWD, withDensity_apply _ measurableSet_Ico,
            ← ofReal_integral_eq_lintegral_ofReal hrInt.integrableOn (ae_of_all _ fun q => (hrBnd q).1),
            ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun q _ => (hrBnd q).1)]
        linarith only [hAdd, hI]
      rw [hSub]
      have hMono := setIntegral_mono_on (s := Ico (a - ε) (b + ε)) hrInt.integrableOn
        (integrableOn_const (C := R * (max 1 (-(a - ε))) ^ (3 / 4 : ℝ)) (hs := measure_Ico_lt_top.ne))
        measurableSet_Ico fun q hq => by
          refine (hrBnd q).2.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (max_le_max_left 1 (neg_le_neg hq.1)) (by norm_num))
            (by linarith only [hR2]))
      rwa [setIntegral_const, Real.volume_real_Ico_of_le (by linarith only [hLt, hε]), smul_eq_mul, mul_comm] at hMono
    -- Link `upperTailQuantile` to `ν_k.real (Ici ·)`!
    have hQuantEval (q : ℝ) (hq0 : 0 < q) (hq1 : q < M) :
        ν_k.real (Ici (upperTailQuantile (fun s => ν_k.real (Ici s)) q)) = q := by
      have hνkM : ν_k.real univ = M := by rw [hνkMass, hnSub2, hMass]
      have hTotK : ν_k univ = ENNReal.ofReal M := by
        rw [← hνkM, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν_k univ)]
      have hAntiK : Antitone (fun s => ν_k.real (Ici s)) :=
        fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
      have hNE : {s : ℝ | q ≤ ν_k.real (Ici s)}.Nonempty := by
        have hLim : Tendsto (fun j : ℕ => ν_k (Ici (-(j : ℝ)))) atTop (𝓝 (ν_k univ)) := by
          have hUn : (⋃ j : ℕ, Ici (-(j : ℝ))) = univ := by
            ext x; simp only [mem_iUnion, mem_Ici, mem_univ, iff_true]
            obtain ⟨j, hj⟩ := exists_nat_gt (-x); exact ⟨j, by linarith only [hj]⟩
          rw [← hUn]
          exact tendsto_measure_iUnion_atTop fun a b hab => Ici_subset_Ici.mpr (by exact_mod_cast neg_le_neg (by exact_mod_cast hab))
        have hR : Tendsto (fun j : ℕ => ν_k.real (Ici (-(j : ℝ)))) atTop (𝓝 M) := by
          have := (ENNReal.tendsto_toReal (measure_ne_top ν_k univ)).comp hLim
          rwa [← measureReal_def, hνkM] at this
        obtain ⟨j, hj⟩ := (hR.eventually (lt_mem_nhds hq1)).exists
        exact ⟨-(j : ℝ), hj.le⟩
      have hBdd : BddAbove {s : ℝ | q ≤ ν_k.real (Ici s)} := by
        have hLim : Tendsto (fun j : ℕ => ν_k (Ici (j : ℝ))) atTop (𝓝 0) := by
          have hInt : (⋂ j : ℕ, Ici (j : ℝ)) = ∅ := by
            ext x; simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
            exact exists_nat_gt x
          rw [← measure_empty (μ := ν_k), ← hInt]
          exact tendsto_measure_iInter_atTop (fun j => measurableSet_Ici.nullMeasurableSet)
            (fun a b hab => Ici_subset_Ici.mpr (by exact_mod_cast hab))
            ⟨(0 : ℕ), measure_ne_top ν_k (Ici ((0 : ℕ) : ℝ))⟩
        have hR : Tendsto (fun j : ℕ => ν_k.real (Ici (j : ℝ))) atTop (𝓝 0) := by
          simpa only [ENNReal.toReal_zero, Function.comp_def] using! (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLim
        obtain ⟨j, hj⟩ := (hR.eventually (gt_mem_nhds hq0)).exists
        refine ⟨(j : ℝ), fun x hx => ?_⟩
        change q ≤ ν_k.real (Ici x) at hx
        by_contra! hGt
        linarith only [hx, hAntiK hGt.le, hj]
      let x₀ := upperTailQuantile (fun s => ν_k.real (Ici s)) q
      -- Since `s ↦ ν_k.real (Ici s)` is continuous, `x₀ ∈ {s | q ≤ ν_k.real (Ici s)}` AND `ν_k.real (Ici (x₀ + 1/j)) < q`!
      have hGe : q ≤ ν_k.real (Ici x₀) := by
        have hCl : IsClosed {s : ℝ | q ≤ ν_k.real (Ici s)} := isClosed_le continuous_const hνkCont
        exact hCl.csSup_mem hNE hBdd
      have hLe : ν_k.real (Ici x₀) ≤ q := by
        have hLim : Tendsto (fun j : ℕ => ν_k.real (Ici (x₀ + 1 / ((j : ℝ) + 1)))) atTop (𝓝 (ν_k.real (Ici x₀))) :=
          hνkCont.continuousAt.tendsto.comp (by
            simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_add 1 1))
        refine le_of_tendsto hLim (Eventually.of_forall fun j => ?_)
        by_contra! hGt
        have hMem : x₀ + 1 / ((j : ℝ) + 1) ≤ x₀ := le_csSup hBdd hGt.le
        linarith only [hMem, show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
      exact le_antisymm hLe hGe
    -- Now bound `tallEmpiricalTail k v (a - ε) - tallEmpiricalTail k v (b + ε)`!
    have hEmpDiff : tallEmpiricalTail k v (a - ε) - tallEmpiricalTail k v (b + ε) ≤
        ν_k.real (Ici (a - ε)) - ν_k.real (Ici (b + ε)) + ε := by
      classical
      let S_a := Finset.univ.filter (fun i : Fin n => a - ε ≤ v i)
      let S_b := Finset.univ.filter (fun i : Fin n => b + ε ≤ v i)
      have hSub : S_b ⊆ S_a := fun i hi => by
        simp only [S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        linarith only [hi, hLt, hε]
      let S_mid := S_a \ S_b
      have hCardDiff : (S_a.card : ℝ) - (S_b.card : ℝ) = (S_mid.card : ℝ) := by
        have h1 : S_mid.card = S_a.card - S_b.card := by
          dsimp only [S_mid]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub]
        have h2 : S_b.card ≤ S_a.card := Finset.card_le_card hSub
        rw [h1, Nat.cast_sub h2]
      change (S_a.card : ℝ) / (k : ℝ) - (S_b.card : ℝ) / (k : ℝ) ≤ _
      rw [← sub_div, hCardDiff]
      by_cases hEmpty : S_mid.Nonempty
      · obtain ⟨i_min, hiMinMem, hiMin⟩ := S_mid.exists_min_image (fun i : Fin n => i.val) hEmpty
        obtain ⟨i_max, hiMaxMem, hiMax⟩ := S_mid.exists_max_image (fun i : Fin n => i.val) hEmpty
        have hCardLe : S_mid.card ≤ i_max.val - i_min.val + 1 := by
          have hSubI : S_mid.image (fun i : Fin n => i.val) ⊆ Finset.Icc i_min.val i_max.val := fun r hr => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
            exact Finset.mem_Icc.mpr ⟨hiMin i hi, hiMax i hi⟩
          calc S_mid.card = (S_mid.image (fun i : Fin n => i.val)).card :=
                (Finset.card_image_of_injective _ fun _ _ h => Fin.ext h).symm
            _ ≤ (Finset.Icc i_min.val i_max.val).card := Finset.card_le_card hSubI
            _ = i_max.val + 1 - i_min.val := Nat.card_Icc _ _
            _ = i_max.val - i_min.val + 1 := by have := hiMin i_max hiMaxMem; omega
        have hMinLeMax : i_min.val ≤ i_max.val := hiMin i_max hiMaxMem
        have hMaxInA : a - ε ≤ v i_max := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiMaxMem).1).2
        have hMinNotB : v i_min < b + ε := by
          have h := (Finset.mem_sdiff.mp hiMinMem).2
          simp only [S_b, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h; exact h
        -- From `hpQ i_max`: `a - ε ≤ v i_max ≤ finiteClassicalLocation ν_k n (i_max + 1 - d_k i_max)`
        have hUpA : ((i_max.val : ℝ) + 1 - (d_k i_max.val : ℝ) - 1 / 2) / (k : ℝ) ≤ ν_k.real (Ici (a - ε)) := by
          let j_hi : ℤ := (i_max.val : ℤ) + 1 - (d_k i_max.val : ℤ)
          by_cases hj1 : j_hi < 1
          · have hNeg : (i_max.val : ℝ) + 1 - (d_k i_max.val : ℝ) - 1 / 2 ≤ 0 := by
              have : (j_hi : ℝ) ≤ 0 := by exact_mod_cast (show j_hi ≤ 0 by omega)
              dsimp only [j_hi] at this; push_cast at this; linarith only [this]
            exact (div_nonpos_of_nonpos_of_nonneg hNeg hkPos.le).trans measureReal_nonneg
          · push_neg at hj1
            have hjN : j_hi ≤ (n : ℤ) := by dsimp only [j_hi]; omega
            have hQ := (hpQ i_max).2
            rw [hvEq, finiteClassicalLocation, if_neg (not_lt.mpr hj1), if_neg (not_lt.mpr hjN),
              EReal.coe_le_coe_iff] at hQ
            have hArgEq : ν_k.real univ * (2 * (j_hi : ℝ) - 1) / (2 * (n : ℝ)) =
                ((i_max.val : ℝ) + 1 - (d_k i_max.val : ℝ) - 1 / 2) / (k : ℝ) := by
              rw [hνkMass, hnSub2]; dsimp only [j_hi]; push_cast
              field_simp [(by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0), hkPos.ne']
            have hArgPos : 0 < ν_k.real univ * (2 * (j_hi : ℝ) - 1) / (2 * (n : ℝ)) := by
              rw [hArgEq]; apply div_pos _ hkPos
              have : (1 : ℝ) ≤ (j_hi : ℝ) := by exact_mod_cast hj1
              dsimp only [j_hi] at this; push_cast at this; linarith only [this]
            have hArgLt : ν_k.real univ * (2 * (j_hi : ℝ) - 1) / (2 * (n : ℝ)) < M := by
              rw [hArgEq, ← hMass, div_lt_div_iff_of_pos_right hkPos]
              have : (j_hi : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjN
              dsimp only [j_hi] at this; push_cast at this; linarith only [this]
            have hEv := hQuantEval _ hArgPos hArgLt
            have hMono : ν_k.real (Ici (upperTailQuantile (fun s => ν_k.real (Ici s))
                (ν_k.real univ * (2 * (j_hi : ℝ) - 1) / (2 * (n : ℝ))))) ≤ ν_k.real (Ici (a - ε)) :=
              measureReal_mono (Ici_subset_Ici.mpr (hMaxInA.trans hQ)) (measure_ne_top _ _)
            linarith only [hArgEq, hEv, hMono]
        -- From `hpQ i_min`: `finiteClassicalLocation ν_k n (i_min + 1 + d_k i_min) ≤ v i_min < b + ε`
        have hLoB : ν_k.real (Ici (b + ε)) ≤ ((i_min.val : ℝ) + 1 + (d_k i_min.val : ℝ) - 1 / 2) / (k : ℝ) := by
          let j_lo : ℤ := (i_min.val : ℤ) + 1 + (d_k i_min.val : ℤ)
          by_cases hjN : (n : ℤ) < j_lo
          · have hGeM : M ≤ ((i_min.val : ℝ) + 1 + (d_k i_min.val : ℝ) - 1 / 2) / (k : ℝ) := by
              rw [← hMass, div_le_div_iff_of_pos_right hkPos]
              have : (n : ℝ) + 1 ≤ (j_lo : ℝ) := by exact_mod_cast (show (n : ℤ) + 1 ≤ j_lo by omega)
              dsimp only [j_lo] at this; push_cast at this; linarith only [this]
            calc ν_k.real (Ici (b + ε)) ≤ ν_k.real univ := measureReal_mono (subset_univ _) (measure_ne_top _ _)
              _ = M := by rw [hνkMass, hnSub2, hMass]
              _ ≤ _ := hGeM
          · push_neg at hjN
            have hj1 : (1 : ℤ) ≤ j_lo := by dsimp only [j_lo]; omega
            have hQ := (hpQ i_min).1
            rw [hvEq, finiteClassicalLocation, if_neg (not_lt.mpr hj1), if_neg (not_lt.mpr hjN),
              EReal.coe_le_coe_iff] at hQ
            have hArgEq : ν_k.real univ * (2 * (j_lo : ℝ) - 1) / (2 * (n : ℝ)) =
                ((i_min.val : ℝ) + 1 + (d_k i_min.val : ℝ) - 1 / 2) / (k : ℝ) := by
              rw [hνkMass, hnSub2]; dsimp only [j_lo]; push_cast
              field_simp [(by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0), hkPos.ne']
            have hArgPos : 0 < ν_k.real univ * (2 * (j_lo : ℝ) - 1) / (2 * (n : ℝ)) := by
              rw [hArgEq]; apply div_pos _ hkPos
              have : (1 : ℝ) ≤ (j_lo : ℝ) := by exact_mod_cast hj1
              dsimp only [j_lo] at this; push_cast at this; linarith only [this]
            have hArgLt : ν_k.real univ * (2 * (j_lo : ℝ) - 1) / (2 * (n : ℝ)) < M := by
              rw [hArgEq, ← hMass, div_lt_div_iff_of_pos_right hkPos]
              have : (j_lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjN
              dsimp only [j_lo] at this; push_cast at this; linarith only [this]
            have hEv := hQuantEval _ hArgPos hArgLt
            have hMono : ν_k.real (Ici (b + ε)) ≤ ν_k.real (Ici (upperTailQuantile (fun s => ν_k.real (Ici s))
                (ν_k.real univ * (2 * (j_lo : ℝ) - 1) / (2 * (n : ℝ))))) :=
              measureReal_mono (Ici_subset_Ici.mpr (hQ.trans hMinNotB.le)) (measure_ne_top _ _)
            linarith only [hArgEq, hEv, hMono]
        -- Bound `d_k i ≤ 20 * log n * √n + 1` for every `i : Fin n`!
        have hdLe (i : Fin n) : (d_k i.val : ℝ) ≤ 20 * Real.log (n : ℝ) * Real.sqrt (n : ℝ) + 1 := by
          dsimp only [d_k]
          have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          have h1 : (⌈20 * Real.log (n : ℝ) * Real.sqrt (max ((i.val : ℝ) + 1) (k : ℝ))⌉₊ : ℝ) ≤
              20 * Real.log (n : ℝ) * Real.sqrt (max ((i.val : ℝ) + 1) (k : ℝ)) + 1 :=
            (Nat.ceil_lt_add_one
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hLogNN) (Real.sqrt_nonneg _))).le
          have hMax : max ((i.val : ℝ) + 1) (k : ℝ) ≤ (n : ℝ) :=
            max_le (by exact_mod_cast i.isLt) (by exact_mod_cast hkn)
          have hSq := Real.sqrt_le_sqrt hMax
          have h2 : 20 * Real.log (n : ℝ) * Real.sqrt (max ((i.val : ℝ) + 1) (k : ℝ)) ≤
              20 * Real.log (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hSq (by positivity)
          linarith only [h1, h2]
        have hCardR : (S_mid.card : ℝ) ≤ (i_max.val : ℝ) - (i_min.val : ℝ) + 1 := by
          have := (by exact_mod_cast hCardLe : (S_mid.card : ℝ) ≤ ((i_max.val - i_min.val + 1 : ℕ) : ℝ))
          rw [Nat.cast_add, Nat.cast_sub hMinLeMax, Nat.cast_one] at this; exact this
        have hDivCard := div_le_div_of_nonneg_right hCardR hkPos.le
        have hAlg : ((i_max.val : ℝ) - (i_min.val : ℝ) + 1) / (k : ℝ) ≤
            ((i_max.val : ℝ) + 1 - (d_k i_max.val : ℝ) - 1 / 2) / (k : ℝ) -
            ((i_min.val : ℝ) + 1 + (d_k i_min.val : ℝ) - 1 / 2) / (k : ℝ) +
            (2 * (20 * Real.log (n : ℝ) * Real.sqrt (n : ℝ) + 1) + 2) / (k : ℝ) := by
          rw [← sub_div, ← add_div]
          apply div_le_div_of_nonneg_right _ hkPos.le
          linarith only [hdLe i_max, hdLe i_min]
        linarith only [hDivCard, hAlg, hUpA, hLoB, hDsmall]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.card_empty, Nat.cast_zero, zero_div]
        have hAnti : ν_k.real (Ici (b + ε)) ≤ ν_k.real (Ici (a - ε)) :=
          measureReal_mono (Ici_subset_Ici.mpr (by linarith only [hLt, hε])) (measure_ne_top _ _)
        linarith only [hAnti, hε]
    have hA1 := (hpApp (a - ε)).1; rw [sub_add_cancel] at hA1
    have hB2 := (hpApp (b + ε)).2; rw [add_sub_cancel_right] at hB2
    linarith only [hA1, hB2, hEmpDiff, hνkDiff, hε]
  refine ⟨hLipschitz, fun x => ?_⟩
  unfold regularLimitDensity
  rw [if_pos ⟨hτ0, hτ1⟩]
  have hClamp : clampUnitTime (τ : ℝ) = τ := Subtype.ext (clampUnitTime_eq τ.2)
  rw [hClamp]
  have hEv : ∀ᶠ j : ℕ in atTop,
      ENNReal.ofReal (((j : ℝ) + 1) * ((ν τ).real (Ici x) - (ν τ).real (Ici (x + 1 / ((j : ℝ) + 1))))) ≤
      ENNReal.ofReal (R * (max 1 (-x)) ^ (3 / 4 : ℝ)) := Eventually.of_forall fun j => by
    refine ENNReal.ofReal_le_ofReal ?_
    have hjPos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 := hLipschitz x (x + 1 / ((j : ℝ) + 1)) (by linarith only [div_pos one_pos hjPos])
    rw [add_sub_cancel_left] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hjPos.le
    have hEq : ((j : ℝ) + 1) * (R * (max 1 (-x)) ^ (3 / 4 : ℝ) * (1 / ((j : ℝ) + 1))) =
        R * (max 1 (-x)) ^ (3 / 4 : ℝ) := by field_simp [hjPos.ne']
    linarith only [h2, hEq]
  have hLimLe := limsup_le_of_le (isCoboundedUnder_le_of_le (atTop : Filter ℕ) (x := (0 : ℝ≥0∞)) fun _ => bot_le) hEv
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLimLe).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])

set_option maxHeartbeats 600000 in
/-- **Proposition 9.5 Part 1 (`tallLimit_coarse_lower_bound`)**:
Using `exists_freeBridgeCoarseLower_cutoff`, for any `IsTallFixedBridgeLimit L G H ν` with
`TallRectangleEndpointProfile L B G, H`, `G 0 = H 0 = 0`, `L ≥ 1`, `B ≥ 10`, `L^(3/2) = m` (`1 ≤ m`):
Setting `C_low := coarseLowerAiryConstant 1 B = B + 5`:
1. `0 ≤ invertedHeight (ν t) 0` for every `t : UnitTime`,
2. `-C_low * r ^ (2 / 3) ≤ invertedHeight (ν t) r` for every `t : UnitTime` and `r ∈ [0, M]`! -/
theorem tallLimit_coarse_lower_bound {L B : ℝ} {m : ℕ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hB : 10 ≤ B) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hG : TallRectangleEndpointProfile L B G) (hH : TallRectangleEndpointProfile L B H)
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hLim : IsTallFixedBridgeLimit L G H ν) :
    let M := L ^ (3 / 2 : ℝ)
    let C_low := coarseLowerAiryConstant 1 B
    (∀ t : UnitTime, 0 ≤ invertedHeight (ν t) 0) ∧
    (∀ t : UnitTime, ∀ r ∈ Icc 0 M, -C_low * r ^ (2 / 3 : ℝ) ≤ invertedHeight (ν t) r) := by
  intro M C_low
  have hB0 : 0 < B := by linarith only [hB]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hClowPos : 0 < C_low := coarseLowerAiryConstant_pos hB0.le
  have hSuppAll := (tallLimit_coarse_upper_bound hL hB hm hLm hG hH hG0 hH0 hLim).2
  obtain ⟨K_l, _, C_l, c_l, hCl, hcl, hLowCut⟩ := exists_freeBridgeCoarseLower_cutoff zero_le_one hB0.le
  have hInner (t : UnitTime) (r : ℝ) (hr : r ∈ Ioo 0 M) :
      (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) - C_low * r ^ (2 / 3 : ℝ) ≤
        invertedHeight (ν t) r := by
    suffices hEps : ∀ ε > (0 : ℝ), r + 2 * ε ≤ M →
        (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) -
          C_low * (r + 2 * ε) ^ (2 / 3 : ℝ) - 3 * ε ≤ invertedHeight (ν t) r by
      let seq (j : ℕ) : ℝ := min ((M - r) / 4) (1 / ((j : ℝ) + 2))
      have hSeq0 : Tendsto seq atTop (𝓝 0) :=
        squeeze_zero (fun j => (lt_min (by linarith only [hr.2]) (by positivity)).le) (fun j => min_le_right _ _)
          (tendsto_const_div_add 1 2)
      have hLHS : Tendsto (fun j => (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) -
            C_low * (r + 2 * seq j) ^ (2 / 3 : ℝ) - 3 * seq j) atTop
          (𝓝 ((9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) - C_low * r ^ (2 / 3 : ℝ))) := by
        have hArg : Tendsto (fun j => r + 2 * seq j) atTop (𝓝 r) := by
          simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hSeq0.const_mul 2)
        have hPow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hArg
        simpa only [mul_zero, sub_zero, Function.comp_def] using! (tendsto_const_nhds.sub (tendsto_const_nhds.mul hPow)).sub (hSeq0.const_mul 3)
      exact le_of_tendsto hLHS (Eventually.of_forall fun j =>
        hEps (seq j) (lt_min (by linarith only [hr.2]) (by positivity))
          (by have := min_le_left ((M - r) / 4) (1 / ((j : ℝ) + 2)); linarith only [this, hr.2]))
    intro ε hε hr2ε
    have hConv := hLim.converges ε hε (1 / 4) (by norm_num)
    have hLog0 : Tendsto (fun k : ℕ => 2 * (Real.log ((m * k : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ (2 / 3 : ℝ) + M / (k : ℝ))
        atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp_tendsto
        (Tendsto.const_mul_atTop (by exact_mod_cast hm : (0 : ℝ) < m) tendsto_natCast_atTop_atTop)
      have hSq : Tendsto (fun k : ℕ => (Real.log ((m : ℝ) * (k : ℝ)) / ((m : ℝ) * (k : ℝ)) ^ (1 / 3 : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), Function.comp_def] using! h1.tendsto_div_nhds_zero.pow 2
      have hA0 := hSq.const_mul (2 * (m : ℝ) ^ (2 / 3 : ℝ)); rw [mul_zero] at hA0
      have hA : Tendsto (fun k : ℕ => 2 * (Real.log ((m * k : ℕ) : ℝ)) ^ 2 / (k : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
        refine hA0.congr' (Eventually.mono (eventually_gt_atTop (0 : ℕ)) fun k hk => ?_)
        dsimp only [Function.comp_apply]
        have hkP : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hmP : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        rw [div_pow, ← Real.rpow_natCast (((m : ℝ) * (k : ℝ)) ^ (1 / 3 : ℝ)),
          ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num,
          Real.mul_rpow hmP.le hkP.le, show ((m * k : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) by exact Nat.cast_mul m k]
        field_simp [(Real.rpow_pos_of_pos hmP _).ne', (Real.rpow_pos_of_pos hkP _).ne']
      simpa only [add_zero] using hA.add (tendsto_const_div_atTop_nhds_zero_nat M)
    have hExp0 : Tendsto (fun k : ℕ => C_l * Real.exp (-c_l * (Real.log ((m * k : ℕ) : ℝ)) ^ 2)) atTop (𝓝 0) := by
      have hLogInf : Tendsto (fun k : ℕ => Real.log ((m * k : ℕ) : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp (by
          simpa only [Nat.cast_mul] using Tendsto.const_mul_atTop (by exact_mod_cast hm : (0 : ℝ) < m) tendsto_natCast_atTop_atTop)
      simpa only [mul_zero, Function.comp_def] using! (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcl) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hLogInf))).const_mul C_l
    obtain ⟨k, hkKl, hkInv, hConvK, hExpSmall, hLogSmall⟩ :=
      ((eventually_ge_atTop (max K_l 2)).and
        (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε)).and
          (hConv.and ((hExp0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
            (hLog0.eventually (gt_mem_nhds hε)))))).exists
    let n := m * k
    have hk2 : 2 ≤ k := (le_max_right K_l 2).trans hkKl
    have hk0 : 0 < k := by omega
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hnGe2 : 2 ≤ n := by have := Nat.mul_le_mul hm hk2; omega
    have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
    have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
    have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkPos.ne').mpr hnEq
    obtain ⟨E_c, _, hEcP, hEcGood⟩ := hConvK n hkn hnEq
    let x := tallFixedBridgeEndpoint G k n
    let y := tallFixedBridgeEndpoint H k n
    have hxA : StrictAnti x := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hG.2.1 h) (tallBridgeHeightScale_pos hk0)
    have hyA : StrictAnti y := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hH.2.1 h) (tallBridgeHeightScale_pos hk0)
    have hSqK : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hk0
    let T_l : ℝ := (k : ℝ) ^ (1 / 3 : ℝ)
    let M_l : ℝ := (M / (k : ℝ)) * (k : ℝ) ^ (2 / 3 : ℝ)
    have hTlPos : 0 < T_l := Real.rpow_pos_of_pos hkPos _
    have hTlLe : T_l ≤ 1 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [one_mul]; exact Real.rpow_le_rpow hkPos.le (by exact_mod_cast hkn) (by norm_num)
    have hScaleProd : Real.sqrt T_l * Real.sqrt (k : ℝ) = (k : ℝ) ^ (2 / 3 : ℝ) := by
      dsimp only [T_l]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hkPos.le, ← Real.rpow_add hkPos]; norm_num
    have hEndLo (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L B J) (hJ0 : J 0 = 0) (i : Fin n) :
        -B * ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) - M_l ≤ Real.sqrt T_l * tallFixedBridgeEndpoint J k n i := by
      unfold tallFixedBridgeEndpoint tallRankReferenceSample
      rw [hSqK, ← mul_assoc, hScaleProd]
      have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
      have hGap := hJ.2.2.2.1 0 ⟨le_rfl, hM0.le⟩ _ hMem hMem.1
      rw [hJ0, zero_sub, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), sub_zero] at hGap
      have hRkLe : tallRectangleRank k i.val / (k : ℝ) ≤ M / (k : ℝ) := div_le_div_of_nonneg_right hMem.2 hkPos.le
      have h1 : -B * (tallRectangleRank k i.val) ^ (2 / 3 : ℝ) - M / (k : ℝ) ≤
          J (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ) := by linarith only [hGap, hRkLe]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hkPos.le (2 / 3 : ℝ))
      have hEq : (k : ℝ) ^ (2 / 3 : ℝ) * (-B * (tallRectangleRank k i.val) ^ (2 / 3 : ℝ) - M / (k : ℝ)) =
          -B * ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) - M_l := by
        unfold tallRectangleRank M_l
        rw [Real.div_rpow (by positivity) hkPos.le]
        field_simp [(Real.rpow_pos_of_pos hkPos _).ne']
      linarith only [h2, hEq]
    have hnSub2 : n - 2 + 2 = n := Nat.sub_add_cancel hnGe2
    let Q := freeOrderedBridgeMeasure x y
    haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability hxA hyA
    let E_lo : Set (BridgeFamily n) := {p | ∀ (i : Fin n) (s : UnitTime),
        coarseLowerReferenceProfile 1 B T_l M_l n i.val (physicalTime 0 T_l s) ≤ Real.sqrt T_l * p i s}
    have hLoComp : Q.real E_loᶜ ≤ 1 / 4 := by
      have hCast := hLowCut (n - 2) (by rw [hnSub2]; exact ((le_max_left K_l 2).trans hkKl).trans hkn)
        T_l hTlPos (by rw [hnSub2]; exact hTlLe) M_l
        (x := x ∘ Fin.cast hnSub2) (y := y ∘ Fin.cast hnSub2)
        (fun a b h => hxA (by simpa using h)) (fun a b h => hyA (by simpa using h))
        (fun i => ⟨hEndLo G hG hG0 (i.cast hnSub2), hEndLo H hH hH0 (i.cast hnSub2)⟩)
      have hEqQ : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub2) (y ∘ Fin.cast hnSub2)
          (freeBridgeCoarseLowerBand 1 B T_l M_l (n - 2 + 1))ᶜ = Q E_loᶜ := by
        rw [← freeOrderedBridgeMeasure_cast hnSub2 x y]
        congr 1; ext p
        simp only [E_lo, freeBridgeCoarseLowerBand, mem_preimage, mem_compl_iff, mem_setOf_eq, hnSub2]
        refine not_congr ⟨fun h i s => ?_, fun h i s => ?_⟩
        · have := h (i.cast hnSub2.symm) s; simpa only [Fin.coe_cast, Fin.cast_cast, Fin.cast_refl, id_eq] using! this
        · have := h (i.cast hnSub2) s; simpa only [Fin.coe_cast, Fin.cast_cast, Fin.cast_refl, id_eq] using! this
      rw [measureReal_def, ← hEqQ]
      have hBound : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub2) (y ∘ Fin.cast hnSub2)
          (freeBridgeCoarseLowerBand 1 B T_l M_l (n - 2 + 1))ᶜ ≤ ENNReal.ofReal (1 / 4 : ℝ) :=
        hCast.trans (ENNReal.ofReal_le_ofReal (by
          have hnCast : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast hnSub2
          rw [hnCast]; exact hExpSmall.le))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans (by rw [ENNReal.toReal_ofReal (by norm_num)])
    have hInterNE : (E_c ∩ E_lo).Nonempty := by
      by_contra hEmp
      have hP' : Q.real (E_c ∩ E_lo)ᶜ ≤ 1 / 2 := by
        rw [compl_inter]; exact (measureReal_union_le _ _).trans (by linarith only [hEcP, hLoComp])
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP'
      norm_num at hP'
    obtain ⟨p, hpC, hpL⟩ := hInterNE
    have hpApp := (hEcGood p hpC).2 t
    -- Divide `hpL i t` by `k^(2/3) = √T_l * √k`!
    have hk23Pos : 0 < (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hkPos _
    have hPhysT : physicalTime 0 T_l t = T_l * (t : ℝ) := by simp [physicalTime_apply]
    have hTlSq : T_l ^ 2 = (k : ℝ) ^ (2 / 3 : ℝ) := by
      dsimp only [T_l]; rw [← Real.rpow_natCast, ← Real.rpow_mul hkPos.le]; norm_num
    have hPLo (i : Fin n) :
        (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) - ε -
          C_low * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) ≤ p i t / tallBridgeHeightScale k := by
      have h1 := hpL i t
      unfold coarseLowerReferenceProfile at h1
      rw [hPhysT] at h1
      have hDiv := div_le_div_of_nonneg_right h1 hk23Pos.le
      have hRHS : Real.sqrt T_l * p i t / (k : ℝ) ^ (2 / 3 : ℝ) = p i t / tallBridgeHeightScale k := by
        rw [hSqK, ← hScaleProd]; field_simp [(Real.sqrt_pos.mpr hTlPos).ne', (Real.sqrt_pos.mpr hkPos).ne']
      have hT1 : (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (T_l * (t : ℝ)) * (T_l - T_l * (t : ℝ)) / (k : ℝ) ^ (2 / 3 : ℝ) =
          (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) := by
        rw [show (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (T_l * (t : ℝ)) * (T_l - T_l * (t : ℝ)) =
            (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * T_l ^ 2 * (t : ℝ) * (1 - (t : ℝ)) by ring, hTlSq]
        field_simp [hk23Pos.ne']
      have hT2 : M_l / (k : ℝ) ^ (2 / 3 : ℝ) = M / (k : ℝ) := by dsimp only [M_l]; field_simp [hk23Pos.ne']
      have hT3 : C_low * ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) / (k : ℝ) ^ (2 / 3 : ℝ) =
          C_low * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [Real.div_rpow (by positivity) hkPos.le]; ring
      rw [hRHS, sub_div, sub_div, sub_div, hT1, hT2, hT3] at hDiv
      linarith only [hDiv, hLogSmall]
    let f_lo (u : ℝ) : ℝ := (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) - ε - C_low * u ^ (2 / 3 : ℝ)
    have hfAnti : AntitoneOn f_lo (Icc 0 M) := fun a ha b hb hab => by
      dsimp only [f_lo]
      have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.1 hab (by norm_num : (0 : ℝ) ≤ 2 / 3)) hClowPos.le
      linarith only [this]
    have hInv := invertedHeight_ge_of_empirical_lower hk0 hMass hM0 hε (hLim.total t)
      (hSuppAll t) hpApp hfAnti hPLo hr.1 hr2ε hkInv.le
    dsimp only [f_lo] at hInv; linarith only [hInv, hε]
  have hArchNN (t : UnitTime) : 0 ≤ (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) t.2.1) (sub_nonneg.mpr t.2.2)
  have hZeroGe (t : UnitTime) : 0 ≤ invertedHeight (ν t) 0 := by
    have hI (y : ℝ) (hy : y ∈ Ioo 0 M) :
        (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) - C_low * y ^ (2 / 3 : ℝ) ≤ invertedHeight (ν t) 0 :=
      (hInner t y hy).trans ((invertedHeight_zero_bounds hM0 (hLim.total t) (hSuppAll t)).1 y hy)
    let seq (j : ℕ) : ℝ := M / ((j : ℝ) + 2)
    have hSeq0 : Tendsto seq atTop (𝓝 0) := tendsto_const_div_add M 2
    have hLimL : Tendsto (fun j => (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) -
        C_low * (seq j) ^ (2 / 3 : ℝ)) atTop
        (𝓝 ((9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)))) := by
      have hP := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hSeq0
      rw [Real.zero_rpow (by norm_num)] at hP
      simpa only [mul_zero, sub_zero, Function.comp_def] using! tendsto_const_nhds.sub (hP.const_mul C_low)
    exact (hArchNN t).trans (le_of_tendsto hLimL (Eventually.of_forall fun j =>
      hI (seq j) ⟨div_pos hM0 (by positivity), (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hM0, Nat.cast_nonneg (α := ℝ) j])⟩))
  refine ⟨hZeroGe, fun t r hr => ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hrPos
  · simpa only [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero] using hZeroGe t
  · rcases eq_or_lt_of_le hr.2 with rfl | hrLt
    · -- At `r = M`: `invertedHeight (ν t) M ≥ -2 B L ≥ -C_low * M^(2/3)`?
      -- Wait: `M^(2/3) = L` and `C_low = B + 5`, while `-2 B L` has `2 B > B + 5`!
      -- Instead, use exact continuity/monotonicity? No: `invertedHeight (ν t) M` is the left edge of `ν t`,
      -- wait: `freeBridge_coarse_bottom_lowerTail_with_noise` with `B_b = B` gives `p (last) t / √k ≥ -B * M^(2/3) - 3 √M`!
      -- Even simpler: `-C_low * M^(2/3) = -(B + 5) * L`, and `freeBridge_coarse_bottom_lowerTail_with_noise`
      -- ALREADY proved `p (last) t / √k ≥ -B * L - 3 L^(3/4) - o(1) ≥ -(B + 3) L - o(1) ≥ -C_low * L`!!
      -- Wait: check! In `hBotSupp`, `3 L^(3/4) ≤ 3 L`, so `-(B + 3) L ≥ -(B + 5) L = -C_low * L`!
      -- Wait: `hInner` proved `invertedHeight (ν t) r ≥ -C_low * r^(2/3)` for all `r < M`, and at `r = M`
      -- `invertedHeight (ν t) M` is bounded below by the bottom particle `-(B + 3) L`!
      haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
      have hM23 : M ^ (2 / 3 : ℝ) = L := by dsimp only [M]; rw [← Real.rpow_mul hL0.le]; norm_num
      rw [hM23]
      -- Show `∀ x < -(B + 4) * L, (ν t).real (Ici x) = M`, hence `-(B + 4) * L ≤ invertedHeight (ν t) M`!
      suffices hBotTight : (ν t).real (Ici (-(B + 4) * L)) = M by
        rw [invertedHeight_of_pos _ hM0]
        have hBdd : BddAbove {x : ℝ | M ≤ (ν t).real (Ici x)} :=
          (upperTailQuantile_levels_of_compact_support (hSuppAll t) hM0
            (by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le])).2
        have hLe : -C_low * L ≤ -(B + 4) * L := by
          dsimp only [C_low, coarseLowerAiryConstant]; nlinarith only [hL0]
        exact hLe.trans (le_csSup hBdd (show M ≤ (ν t).real (Ici (-(B + 4) * L)) from hBotTight.ge))
      apply le_antisymm
      · calc (ν t).real (Ici (-(B + 4) * L)) ≤ (ν t).real univ := measureReal_mono (subset_univ _) (measure_ne_top _ _)
          _ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
      · -- Repeat the 15-line bottom bound with `-(B + 4) * L` (`B L + 3 L^(3/4) + ε ≤ (B + 4) L`)!
        obtain ⟨K_b, _, C_b, _, hBotCut⟩ := freeBridge_coarse_bottom_lowerTail_with_noise
        suffices hAll : ∀ ε > (0 : ℝ), ε < 1 / 4 → M - ε ≤ (ν t).real (Ici (-(B + 4) * L)) by
          by_contra! hLt
          let ε := min ((M - (ν t).real (Ici (-(B + 4) * L))) / 2) (1 / 8)
          have hεPos : 0 < ε := lt_min (half_pos (sub_pos.mpr hLt)) (by norm_num)
          linarith only [hAll ε hεPos ((min_le_right _ _).trans_lt (by norm_num)),
            min_le_left ((M - (ν t).real (Ici (-(B + 4) * L))) / 2) (1 / 8), hLt]
        intro ε hε hε4
        have hConv := hLim.converges ε hε (1 / 4) (by norm_num)
        have hExp0 : Tendsto (fun k : ℕ => C_b * Real.exp (-(1 / 5 : ℝ) * ((m * k : ℕ) : ℝ))) atTop (𝓝 0) := by
          have hmP : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have h1 := (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
            (neg_lt_zero.mpr (by positivity : (0 : ℝ) < 1 / 5 * (m : ℝ))) tendsto_natCast_atTop_atTop)).const_mul C_b
          rw [mul_zero] at h1; exact h1.congr fun k => by
            dsimp only [Function.comp_apply]; congr 2; push_cast; ring
        have hSm0 : Tendsto (fun k : ℕ => M / (k : ℝ) + 2 / Real.sqrt (k : ℝ)) atTop (𝓝 0) := by
          simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat M).add (tendsto_const_div_sqrt_nat 2)
        obtain ⟨k, hk0, hConvK, hkKb, hExpSmall, hSm⟩ :=
          ((eventually_gt_atTop (0 : ℕ)).and (hConv.and ((eventually_ge_atTop K_b).and
            ((hExp0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
              (hSm0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))))).exists
        let n := m * k
        have hnPos : 0 < n := Nat.mul_pos hm hk0
        have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
        have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
        have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff (by exact_mod_cast hk0.ne')).mpr hnEq
        obtain ⟨E_c, _, hEcP, hEcGood⟩ := hConvK n hkn hnEq
        let x := tallFixedBridgeEndpoint G k n
        let y := tallFixedBridgeEndpoint H k n
        have hxA : StrictAnti x := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hG.2.1 h) (tallBridgeHeightScale_pos hk0)
        have hyA : StrictAnti y := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hH.2.1 h) (tallBridgeHeightScale_pos hk0)
        have hSqK : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hk0
        have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
        let M_b : ℝ := (B * L + M / (k : ℝ)) * Real.sqrt (k : ℝ)
        have hEndBot (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L B J) (i : Fin n) :
            -0 * ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) - M_b ≤ Real.sqrt 1 * tallFixedBridgeEndpoint J k n i := by
          rw [Real.sqrt_one, one_mul, neg_zero, zero_mul, zero_sub]
          unfold tallFixedBridgeEndpoint tallRankReferenceSample; rw [hSqK]
          have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
          have h1 : -(B * L + M / (k : ℝ)) ≤ J (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ) := by
            linarith only [(hJ.2.2.1 _ hMem).1, div_le_div_of_nonneg_right hMem.2 hkPos.le]
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (k : ℝ))
          dsimp only [M_b]; linarith only [h2]
        have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hnPos
        let Q := freeOrderedBridgeMeasure x y
        haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability hxA hyA
        let E_bot : Set (BridgeFamily n) := {p | ∀ s : UnitTime,
            -M_b - (3 * Real.sqrt (n : ℝ) + 2) ≤ p ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ s}
        have hBotComp : Q.real E_botᶜ ≤ 1 / 4 := by
          have hCast := hBotCut (n - 1) (by rw [hnSub]; exact hkKb.trans hkn) 1 0 M_b zero_lt_one le_rfl
            (x := x ∘ Fin.cast hnSub) (y := y ∘ Fin.cast hnSub)
            (fun a b h => hxA (by simpa using h)) (fun a b h => hyA (by simpa using h))
            (fun i => hEndBot G hG (i.cast hnSub)) (fun i => hEndBot H hH (i.cast hnSub))
          have hEqC : E_botᶜ = {p | ∃ s : UnitTime, p ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ s <
              -M_b - (3 * Real.sqrt (n : ℝ) + 2)} := by
            ext p; simp only [E_bot, mem_compl_iff, mem_setOf_eq, not_forall, not_le]
          have hEqQ : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub) (y ∘ Fin.cast hnSub)
              {p | ∃ s : UnitTime, Real.sqrt 1 * p (Fin.last (n - 1)) s <
                -M_b - 0 * ((n - 1 + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - Real.sqrt 1 * (3 * Real.sqrt ((n - 1 + 1 : ℕ) : ℝ) + 2)} =
              Q E_botᶜ := by
            rw [hEqC, ← freeOrderedBridgeMeasure_cast hnSub x y]
            congr 1; ext p
            have hLast : (⟨n - 1, Nat.sub_lt hnPos one_pos⟩ : Fin n).cast hnSub.symm = Fin.last (n - 1) := Fin.ext rfl
            simp only [mem_preimage, mem_setOf_eq, Real.sqrt_one, one_mul, zero_mul, sub_zero, hnSub, hLast]
          rw [measureReal_def, ← hEqQ]
          have hBound : freeOrderedBridgeMeasure (x ∘ Fin.cast hnSub) (y ∘ Fin.cast hnSub)
              {p | ∃ s : UnitTime, Real.sqrt 1 * p (Fin.last (n - 1)) s <
                -M_b - 0 * ((n - 1 + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) - Real.sqrt 1 * (3 * Real.sqrt ((n - 1 + 1 : ℕ) : ℝ) + 2)} ≤
              ENNReal.ofReal (1 / 4 : ℝ) :=
            hCast.trans (ENNReal.ofReal_le_ofReal (by rw [hnSub]; exact hExpSmall.le))
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans (by rw [ENNReal.toReal_ofReal (by norm_num)])
        have hInterNE : (E_c ∩ E_bot).Nonempty := by
          by_contra hEmp
          have hP' : Q.real (E_c ∩ E_bot)ᶜ ≤ 1 / 2 := by
            rw [compl_inter]; exact (measureReal_union_le _ _).trans (by linarith only [hEcP, hBotComp])
          rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP'
          norm_num at hP'
        obtain ⟨p, hpC, hpB⟩ := hInterNE
        have hpOrd := (hEcGood p hpC).1
        have hpApp := (hEcGood p hpC).2 t
        have hAllGe (i : Fin n) : -(B + 4) * L + ε ≤ p i t / tallBridgeHeightScale k := by
          rw [hSqK, le_div_iff₀ (Real.sqrt_pos.mpr hkPos)]
          have hOrdI : p ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ t ≤ p i t := by
            rcases eq_or_lt_of_le (Nat.le_pred_of_lt i.isLt) with hEq | hLt
            · have : i = ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ := Fin.ext hEq; rw [this]
            · exact (mem_freeBridgeOrdered.mp hpOrd t i ⟨n - 1, Nat.sub_lt hnPos one_pos⟩ hLt).le
          have hBnd := (hpB t).trans hOrdI
          have hSqN : Real.sqrt (n : ℝ) = Real.sqrt M * Real.sqrt (k : ℝ) := by rw [hnEq, Real.sqrt_mul hM0.le]
          have h3M : 3 * Real.sqrt M ≤ 3 * L := by
            have hM34 : Real.sqrt M = L ^ (3 / 4 : ℝ) := by
              dsimp only [M]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]; norm_num
            have hL34 : L ^ (3 / 4 : ℝ) ≤ L := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 / 4 : ℝ) ≤ 1)
            linarith only [hM34, hL34]
          have hMul2 : (2 / Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) = 2 := div_mul_cancel₀ 2 (Real.sqrt_pos.mpr hkPos).ne'
          dsimp only [M_b] at hBnd; rw [hSqN] at hBnd
          nlinarith only [hBnd, h3M, hSm, hMul2, hL, hε4, Real.sqrt_pos.mpr hkPos]
        have hEmpFull : tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k) (-(B + 4) * L + ε) = M := by
          classical
          unfold tallEmpiricalTail
          rw [Finset.filter_true_of_mem fun i _ => hAllGe i, Finset.card_univ, Fintype.card_fin, hMass]
        have hTailLow := (hpApp (-(B + 4) * L + ε)).2
        rw [add_sub_cancel_right] at hTailLow
        linarith only [hEmpFull, hTailLow]
    · exact (by linarith only [hArchNN t] : -C_low * r ^ (2 / 3 : ℝ) ≤
        (9 * Real.pi ^ 2 / (16 * C_low ^ 3)) * (t : ℝ) * (1 - (t : ℝ)) - C_low * r ^ (2 / 3 : ℝ)).trans
        (hInner t r ⟨hrPos, hrLt⟩)

/-! ### Part 5: Continuum Semicircle Gap Comparison & Proposition 9.5 Part 2 -/

/-- Rescaling identity for a free ordered bridge segment (`l = ⊥`), parallel to `avoidingSegmentBridge_map_scale`. -/
theorem freeSegmentBridge_map_scale {n : ℕ} {d : ℝ} (hd : 0 < d) (o : ExteriorBridgeFamily n) :
    let c := Real.sqrt d
    normalizedRestriction (segmentIndependentBridgeMeasure d o)
      (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) =
      (freeOrderedBridgeMeasure (segmentEndpointNormalizer c o) (segmentRightEndpointNormalizer c o)).map
        (scaleBridgeFamily c) := by
  intro c
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  rw [freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance]
  have hS : Measurable (scaleBridgeFamily (n := n) c) := (continuous_scaleBridgeFamily c).measurable
  have hE : MeasurableSet (unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤)) :=
    measurableSet_unitBridgeAvoidanceEvent continuous_const continuous_const
  have hPre : scaleBridgeFamily c ⁻¹' unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤) =
      unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤) := by
    ext p
    simp only [mem_preimage, unitBridgeAvoidanceEvent, scaleBridgeFamily, mem_setOf_eq,
      ContinuousMap.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hc, EReal.bot_lt_coe, EReal.coe_lt_top, and_self]
  dsimp only [c] at hS hPre ⊢
  rw [segmentIndependentBridgeMeasure_map_scale hd o, ← normalizedRestriction_map hS _ hE, hPre]

set_option maxHeartbeats 1200000 in
/-- **Continuum Semicircle Gap Comparison (`continuum_semicircle_gap_comparison`, Main1.tex Lemma 8.6 Part 1 + Ex 8.2)**:
If `IsTallFixedBridgeLimit L G H ν` with `L^(3/2) = m` (`1 ≤ m`), `d > 0`, and
`G y - G y' ≤ √d * (γ_sc (y / M) - γ_sc (y' / M))` (and same for `H`) for all `0 ≤ y ≤ y' ≤ M`,
then with `κ := d / M - 1 / 2 + √(1 / 4 + (d / M)²)`:
for every `t : UnitTime` (`0 < t < 1`) and `0 < y ≤ y' < M`:
`invertedHeight (ν t) y - invertedHeight (ν t) y' ≤ √(d + M * t * (1 - t) / (1 + 2 * κ)) * (γ_sc (y / M) - γ_sc (y' / M))`! -/
theorem continuum_semicircle_gap_comparison {L d : ℝ} {m : ℕ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hd : 0 < d) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hGAnti : AntitoneOn G (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hHAnti : AntitoneOn H (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hGapG : ∀ y y', y ∈ Icc 0 (L ^ (3 / 2 : ℝ)) → y' ∈ Icc 0 (L ^ (3 / 2 : ℝ)) → y ≤ y' →
      G y - G y' ≤ Real.sqrt d * (semicircleLocation (y / L ^ (3 / 2 : ℝ)) - semicircleLocation (y' / L ^ (3 / 2 : ℝ))))
    (hGapH : ∀ y y', y ∈ Icc 0 (L ^ (3 / 2 : ℝ)) → y' ∈ Icc 0 (L ^ (3 / 2 : ℝ)) → y ≤ y' →
      H y - H y' ≤ Real.sqrt d * (semicircleLocation (y / L ^ (3 / 2 : ℝ)) - semicircleLocation (y' / L ^ (3 / 2 : ℝ))))
    (hLim : IsTallFixedBridgeLimit L G H ν)
    (hSupp : ∃ R > 0, ∀ t : UnitTime, (ν t) (Icc (-R) R)ᶜ = 0)
    (t : UnitTime) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    {y y' : ℝ} (hy0 : 0 < y) (hyy' : y ≤ y') (hy'M : y' < L ^ (3 / 2 : ℝ)) :
    let M := L ^ (3 / 2 : ℝ)
    let κ := d / M - 1 / 2 + Real.sqrt (1 / 4 + (d / M) ^ 2)
    invertedHeight (ν t) y - invertedHeight (ν t) y' ≤
      Real.sqrt (d + M * ((t : ℝ) * (1 - (t : ℝ))) / (1 + 2 * κ)) *
        (semicircleLocation (y / M) - semicircleLocation (y' / M)) := by
  intro M κ
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hκPos : 0 < κ := by
    dsimp only [κ]
    have h1 : |d / M - 1 / 2| < Real.sqrt (1 / 4 + (d / M) ^ 2) := by
      have hSq : (d / M - 1 / 2) ^ 2 < 1 / 4 + (d / M) ^ 2 := by
        have : 0 < d / M := div_pos hd hM0
        nlinarith only [this]
      calc |d / M - 1 / 2| = Real.sqrt ((d / M - 1 / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < Real.sqrt (1 / 4 + (d / M) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hSq
    linarith only [(abs_lt.mp h1).1]
  have hκId : κ * (1 + κ) / (1 + 2 * κ) = d / M := by
    have hSq : (κ + 1 / 2 - d / M) ^ 2 = 1 / 4 + (d / M) ^ 2 := by
      dsimp only [κ]
      rw [show d / M - 1 / 2 + Real.sqrt (1 / 4 + (d / M) ^ 2) + 1 / 2 - d / M =
        Real.sqrt (1 / 4 + (d / M) ^ 2) by ring, Real.sq_sqrt (by positivity)]
    have hEq : κ * (1 + κ) = (d / M) * (1 + 2 * κ) := by nlinarith only [hSq]
    rw [hEq, mul_div_cancel_right₀ _ (by positivity : 1 + 2 * κ ≠ 0)]
  let a_κ : UnitTime := ⟨κ / (1 + 2 * κ), div_nonneg hκPos.le (by positivity),
    (div_le_one (by positivity)).mpr (by linarith only [hκPos])⟩
  let b_κ : UnitTime := ⟨(1 + κ) / (1 + 2 * κ), by positivity,
    (div_le_one (by positivity)).mpr (by linarith only [hκPos])⟩
  have hab : a_κ < b_κ := by
    change (κ / (1 + 2 * κ) : ℝ) < (1 + κ) / (1 + 2 * κ)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hLen : (b_κ : ℝ) - (a_κ : ℝ) = (1 + 2 * κ)⁻¹ := by
    change (1 + κ) / (1 + 2 * κ) - κ / (1 + 2 * κ) = (1 + 2 * κ)⁻¹
    rw [← sub_div, add_sub_cancel_right, one_div]
  let u_t : UnitTime := bridgeCutTime a_κ b_κ hab.le t
  have huEq : (u_t : ℝ) = (κ + (t : ℝ)) / (1 + 2 * κ) := by
    dsimp only [u_t]; rw [bridgeCutTime_coe]
    change κ / (1 + 2 * κ) + ((1 + κ) / (1 + 2 * κ) - κ / (1 + 2 * κ)) * (t : ℝ) = (κ + (t : ℝ)) / (1 + 2 * κ)
    field_simp [(by positivity : 1 + 2 * κ ≠ 0)]; ring
  let σ_t : ℝ := d + M * ((t : ℝ) * (1 - (t : ℝ))) / (1 + 2 * κ)
  have hσtPos : 0 < σ_t := by dsimp only [σ_t]; have := mul_pos ht0 (sub_pos.mpr ht1); positivity
  have hVarAt (s : UnitTime) (hs : (s : ℝ) = (κ + (t : ℝ)) / (1 + 2 * κ)) :
      (1 + 2 * κ) * (M * ((s : ℝ) * (1 - (s : ℝ)))) = σ_t := by
    rw [hs]
    have h1 : 1 - (κ + (t : ℝ)) / (1 + 2 * κ) = (1 + κ - (t : ℝ)) / (1 + 2 * κ) := by
      field_simp [(by positivity : 1 + 2 * κ ≠ 0)]; ring
    rw [h1]
    have h2 : (1 + 2 * κ) * (M * ((κ + (t : ℝ)) / (1 + 2 * κ) * ((1 + κ - (t : ℝ)) / (1 + 2 * κ)))) =
        M * (κ * (1 + κ) / (1 + 2 * κ)) + M * ((t : ℝ) * (1 - (t : ℝ))) / (1 + 2 * κ) := by
      field_simp [(by positivity : 1 + 2 * κ ≠ 0)]; ring
    rw [h2, hκId, mul_div_cancel₀ _ hM0.ne']
  have hVarEnd : (1 + 2 * κ) * (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ)))) = d ∧
      (1 + 2 * κ) * (M * ((b_κ : ℝ) * (1 - (b_κ : ℝ)))) = d := by
    have ha : (a_κ : ℝ) * (1 - (a_κ : ℝ)) = κ * (1 + κ) / (1 + 2 * κ) ^ 2 := by
      change (κ / (1 + 2 * κ)) * (1 - κ / (1 + 2 * κ)) = _
      field_simp [(by positivity : 1 + 2 * κ ≠ 0)]; ring
    have hb : (b_κ : ℝ) * (1 - (b_κ : ℝ)) = κ * (1 + κ) / (1 + 2 * κ) ^ 2 := by
      change ((1 + κ) / (1 + 2 * κ)) * (1 - (1 + κ) / (1 + 2 * κ)) = _
      field_simp [(by positivity : 1 + 2 * κ ≠ 0)]; ring
    rw [ha, hb]
    have hEq : (1 + 2 * κ) * (M * (κ * (1 + κ) / (1 + 2 * κ) ^ 2)) = M * (κ * (1 + κ) / (1 + 2 * κ)) := by
      field_simp [(by positivity : 1 + 2 * κ ≠ 0)]
    rw [hEq, hκId, mul_div_cancel₀ _ hM0.ne']; exact ⟨rfl, rfl⟩
  -- Prove for every `0 < ε < min (y/4) ((M - y')/4)`:
  -- `invertedHeight (ν t) y - invertedHeight (ν t) y' ≤ √σ_t * (γ_sc((y - 2ε)/M) - γ_sc((y' + 2ε)/M)) + 6 ε`!
  obtain ⟨R_s, hRsPos, hSuppAll⟩ := hSupp
  haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
  suffices hEps : ∀ ε > (0 : ℝ), 4 * ε < min y (M - y') →
      invertedHeight (ν t) y - invertedHeight (ν t) y' ≤
        Real.sqrt σ_t * (semicircleLocation ((y - 4 * ε) / M) - semicircleLocation ((y' + 4 * ε) / M)) + 6 * ε by
    let seq (j : ℕ) : ℝ := min (min y (M - y') / 8) (1 / ((j : ℝ) + 2))
    have hSeq0 : Tendsto seq atTop (𝓝 0) :=
      squeeze_zero (fun j => (lt_min (div_pos (lt_min hy0 (sub_pos.mpr hy'M)) (by norm_num)) (by positivity)).le)
        (fun j => min_le_right _ _) (tendsto_const_div_add 1 2)
    have hRHS : Tendsto (fun j => Real.sqrt σ_t *
        (semicircleLocation ((y - 4 * seq j) / M) - semicircleLocation ((y' + 4 * seq j) / M)) + 6 * seq j)
        atTop (𝓝 (Real.sqrt σ_t * (semicircleLocation (y / M) - semicircleLocation (y' / M)))) := by
      have h1 : Tendsto (fun j => (y - 4 * seq j) / M) atTop (𝓝 (y / M)) := by
        simpa only [mul_zero, sub_zero] using (tendsto_const_nhds.sub (hSeq0.const_mul 4)).div_const M
      have h2 : Tendsto (fun j => (y' + 4 * seq j) / M) atTop (𝓝 (y' / M)) := by
        simpa only [mul_zero, add_zero] using (tendsto_const_nhds.add (hSeq0.const_mul 4)).div_const M
      have hC1 := (semicircleLocation_continuousOn.continuousAt
        (Icc_mem_nhds (div_pos hy0 hM0) ((div_lt_one hM0).mpr (hyy'.trans_lt hy'M)))).tendsto.comp h1
      have hC2 := (semicircleLocation_continuousOn.continuousAt
        (Icc_mem_nhds (div_pos (hy0.trans_le hyy') hM0) ((div_lt_one hM0).mpr hy'M))).tendsto.comp h2
      simpa only [mul_zero, add_zero, Function.comp_def] using! (tendsto_const_nhds.mul (hC1.sub hC2)).add (hSeq0.const_mul 6)
    exact ge_of_tendsto hRHS (Eventually.of_forall fun j =>
      hEps (seq j) (lt_min (div_pos (lt_min hy0 (sub_pos.mpr hy'M)) (by norm_num)) (by positivity))
        (by have := min_le_left (min y (M - y') / 8) (1 / ((j : ℝ) + 2))
            linarith only [this, lt_min hy0 (sub_pos.mpr hy'M)]))
  intro ε hε h4ε
  -- Let `G_sc(r) := √d * semicircleLocation (r / M)` and `tail_t(z) := M * semicircleSurvival (z / √σ_t)`!
  let G_sc (r : ℝ) : ℝ := Real.sqrt d * semicircleLocation (r / M)
  have hGscCont : ContinuousOn G_sc (Icc 0 M) :=
    continuousOn_const.mul (semicircleLocation_continuousOn.comp (continuousOn_id.div_const M)
      fun r hr => ⟨div_nonneg hr.1 hM0.le, (div_le_one hM0).mpr hr.2⟩)
  have hGscAnti : AntitoneOn G_sc (Icc 0 M) := fun r hr s hs hrs => by
    dsimp only [G_sc]
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (semicircleLocation_strictAntiOn
        ⟨div_nonneg hr.1 hM0.le, (div_le_one hM0).mpr hr.2⟩
        ⟨div_nonneg hs.1 hM0.le, (div_le_one hM0).mpr hs.2⟩
        (div_lt_div_of_pos_right hlt hM0)).le (Real.sqrt_nonneg d)
  let s_κ : ℝ := Real.sqrt (1 + 2 * κ)
  have hsκPos : 0 < s_κ := Real.sqrt_pos.mpr (by positivity)
  let η : ℝ := min (ε / (8 * s_κ)) (min (ε / 8) (1 / 2))
  have hηPos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  -- Collect all eventually-true events for large `k`:
  have hConv := hLim.converges ε hε (1 / 8) (by norm_num)
  have hSamp := eventually_tallRankReferenceSample_tailApprox hM0 (show 0 < ε / 8 by positivity) hGscAnti hGscCont
  have ha0 : 0 < (a_κ : ℝ) := div_pos hκPos (by positivity)
  have ha1 : (a_κ : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hκPos])
  have hb0 : 0 < (b_κ : ℝ) := div_pos (by linarith only [hκPos]) (by positivity)
  have hb1 : (b_κ : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hκPos])
  have hu0 : 0 < (u_t : ℝ) := by rw [huEq]; positivity
  have hu1 : (u_t : ℝ) < 1 := by rw [huEq]; rw [div_lt_one (by positivity)]; linarith only [ht1, hκPos]
  have hWa := eventually_closedWatermelon_fixedTime_tailApprox ha0 ha1 hM0 hηPos
  have hWb := eventually_closedWatermelon_fixedTime_tailApprox hb0 hb1 hM0 hηPos
  have hWu := eventually_closedWatermelon_fixedTime_tailApprox hu0 hu1 hM0 hηPos
  obtain ⟨k, hk0, hk1ε, hConvK, ⟨_, hSampK⟩, hWaK, hWbK, hWuK⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε)).and
        (hConv.and (hSamp.and (hWa.and (hWb.and hWu)))))).exists
  let n := m * k
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hnPos : 0 < n := Nat.mul_pos hm hk0
  have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
  have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
  have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkPos.ne').mpr hnEq
  obtain ⟨E_c, hEcM, hEcP, hEcGood⟩ := hConvK n hkn hnEq
  obtain ⟨hXscAnti, hXscApp⟩ := hSampK n hMass
  -- Step 1: Deterministic endpoints `x̃ = tallFixedBridgeEndpoint G_sc k n` satisfy `endpointGap x i ≤ endpointGap x̃ i`!
  let x := tallFixedBridgeEndpoint G k n
  let y_end := tallFixedBridgeEndpoint H k n
  let x_sc := tallFixedBridgeEndpoint G_sc k n
  have hxA : StrictAnti x := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hGAnti h) (tallBridgeHeightScale_pos hk0)
  have hyA : StrictAnti y_end := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hHAnti h) (tallBridgeHeightScale_pos hk0)
  have hxscA : StrictAnti x_sc := fun _ _ h => mul_lt_mul_of_pos_left (hXscAnti h) (tallBridgeHeightScale_pos hk0)
  have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hnPos
  -- Step 2: Show `freeOrderedBridgeMeasure x_sc x_sc` concentrates within `ε` of `M * semicircleSurvival (z / √σ_t)` at time `t`
  -- with probability `≥ 1/2` by conditioning a strict approximation of `closedWatermelonLaw (n - 1)` on `[a_κ, b_κ]`!
  let tail_sc (s : ℝ) (z : ℝ) : ℝ := M * semicircleSurvival (z / Real.sqrt s)
  have hTailScMass (s : ℝ) (z : ℝ) : tail_sc s z ∈ Icc 0 M := by
    have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
    have hS01 : semicircleSurvival (z / Real.sqrt s) ∈ Icc (0 : ℝ) 1 := by
      have hSAnti : Antitone semicircleSurvival := fun u v huv => by
        unfold semicircleSurvival; apply div_le_div_of_nonneg_right _ (by positivity)
        have hSp := intervalIntegral.integral_add_adjacent_intervals
          (hC.intervalIntegrable (μ := volume) u v) (hC.intervalIntegrable (μ := volume) v 2)
        have hNN : 0 ≤ ∫ w in u..v, semicircleRoot w :=
          intervalIntegral.integral_nonneg huv fun _ _ => Real.sqrt_nonneg _
        linarith only [hSp, hNN]
      have hGe2 (w : ℝ) (hw : 2 ≤ w) : semicircleSurvival w = 0 := by
        unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => by
          rw [Set.uIcc_of_le hw] at hr; unfold semicircleRoot; exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hr.1]),
          intervalIntegral.integral_zero, neg_zero, zero_div]
      have hLeN2 (w : ℝ) (hw : w ≤ -2) : semicircleSurvival w = 1 := by
        have h := semicircleSurvival_neg_eq (-w); rw [neg_neg, hGe2 (-w) (by linarith only [hw]), sub_zero] at h; exact h
      by_cases h1 : 2 ≤ z / Real.sqrt s
      · rw [hGe2 _ h1]; norm_num
      · by_cases h2 : z / Real.sqrt s ≤ -2
        · rw [hLeN2 _ h2]; norm_num
        · exact ⟨semicircleSurvival_two ▸ hSAnti (le_of_not_ge h1),
            semicircleSurvival_neg_two ▸ hSAnti (le_of_not_ge h2)⟩
    exact ⟨mul_nonneg hM0.le hS01.1, by nlinarith only [hM0, hS01.2]⟩
  -- For `W ~ closedWatermelonLaw (n - 1)`, define the OPEN good set where `W(a_κ), W(b_κ), W(u_t)` all satisfy `TallTailApprox (2 η)`!
  -- Wait: `TallTailApprox η` is CLOSED, so its strict enlargement `TallTailApprox (2 η)` contains an open neighborhood!
  -- Even cleaner: take `G_open` = interior of the `2η`-approx event — wait: if `p` satisfies `TallTailApprox η` and `‖q - p‖ < η * √k / 2`
  -- then `q` satisfies `TallTailApprox (2 η)`!! So the `η * √k / 2`-open neighborhood of the closed good set `G_cl` is OPEN and `⊆ G_2η`!
  let tail_w (s : UnitTime) (z : ℝ) : ℝ := M * semicircleSurvival (z / Real.sqrt (M * ((s : ℝ) * (1 - (s : ℝ)))))
  let G_cl : Set (Block (n - 1)) :=
    {p | TallTailApprox η (tallEmpiricalTail k (fun i => p i a_κ / tallBridgeHeightScale k)) (tail_w a_κ) ∧
         TallTailApprox η (tallEmpiricalTail k (fun i => p i b_κ / tallBridgeHeightScale k)) (tail_w b_κ) ∧
         TallTailApprox η (tallEmpiricalTail k (fun i => p i u_t / tallBridgeHeightScale k)) (tail_w u_t)}
  have hWaterOpen : ENNReal.ofReal (3 / 4 : ℝ) <
      (closedWatermelonLaw (n - 1) : Measure (Block (n - 1)))
        (Metric.thickening (η * tallBridgeHeightScale k / 2) G_cl) := by
    let G_op := Metric.thickening (η * tallBridgeHeightScale k / 2) G_cl
    have hOp : IsOpen G_op := Metric.isOpen_thickening
    have hSubC : G_opᶜ ⊆ G_clᶜ := compl_subset_compl.mpr
      (Metric.self_subset_thickening (by have := tallBridgeHeightScale_pos hk0; positivity) G_cl)
    have hCompSub : G_clᶜ ⊆
        {p | ¬ TallTailApprox η (tallEmpiricalTail k (fun i => p i a_κ / tallBridgeHeightScale k)) (tail_w a_κ)} ∪
        ({p | ¬ TallTailApprox η (tallEmpiricalTail k (fun i => p i b_κ / tallBridgeHeightScale k)) (tail_w b_κ)} ∪
         {p | ¬ TallTailApprox η (tallEmpiricalTail k (fun i => p i u_t / tallBridgeHeightScale k)) (tail_w u_t)}) := by
      intro p hp; simp only [G_cl, mem_compl_iff, mem_setOf_eq, not_and_or] at hp ⊢; exact hp
    have hCompLe : (closedWatermelonLaw (n - 1) : Measure (Block (n - 1))) G_opᶜ ≤ ENNReal.ofReal (3 * (η / 8)) := by
      refine (measure_mono (hSubC.trans hCompSub)).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add (hWaK n hnPos hnEq) ((measure_union_le _ _).trans
        (add_le_add (hWbK n hnPos hnEq) (hWuK n hnPos hnEq)))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hAdd := measure_add_measure_compl (μ := (closedWatermelonLaw (n - 1) : Measure (Block (n - 1)))) hOp.measurableSet
    rw [measure_univ] at hAdd
    have hSmall : (3 : ℝ) * (η / 8) < 1 / 4 := by
      have : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [this]
    have hCompLt : (closedWatermelonLaw (n - 1) : Measure (Block (n - 1))) G_opᶜ < ENNReal.ofReal (1 / 4) :=
      hCompLe.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hSmall)
    by_contra! hLe
    have hSum : (closedWatermelonLaw (n - 1) : Measure (Block (n - 1))) G_op +
        (closedWatermelonLaw (n - 1) : Measure (Block (n - 1))) G_opᶜ < ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) :=
      ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hLe hCompLt
    rw [hAdd, ← ENNReal.ofReal_add (by norm_num) (by norm_num), show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, ENNReal.ofReal_one] at hSum
    exact lt_irrefl 1 hSum
  -- Use `exists_smallPositiveReferenceEndpoints_of_closedWatermelonOpen` to get strict `z_w` with `freeBrownianBlockLaw z_w z_w G_op > 3/4`!
  obtain ⟨z_w, hzwA, _, hzwProb⟩ :=
    exists_smallPositiveReferenceEndpoints_of_closedWatermelonOpen zero_lt_one Metric.isOpen_thickening hWaterOpen
  -- Rescale `G_op` on `[a_κ, b_κ]` by `s_κ = √(1 + 2 κ)`:
  -- Every `p ∈ G_op` satisfies `TallTailApprox (2 * η)` for `s ∈ {a_κ, b_κ, u_t}` with `tail_w s`!
  have hGopTail (p : Block (n - 1)) (hp : p ∈ Metric.thickening (η * tallBridgeHeightScale k / 2) G_cl) :
      TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => p i a_κ / tallBridgeHeightScale k)) (tail_w a_κ) ∧
      TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => p i b_κ / tallBridgeHeightScale k)) (tail_w b_κ) ∧
      TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => p i u_t / tallBridgeHeightScale k)) (tail_w u_t) := by
    rw [Metric.mem_thickening_iff] at hp
    obtain ⟨q, hq, hDist⟩ := hp
    have hClose (i : Fin (n - 1 + 1)) (s : UnitTime) :
        |p i s / tallBridgeHeightScale k - q i s / tallBridgeHeightScale k| ≤ η / 2 := by
      rw [← sub_div, abs_div, abs_of_pos (tallBridgeHeightScale_pos hk0), div_le_iff₀ (tallBridgeHeightScale_pos hk0)]
      have h1 : |p i s - q i s| ≤ ‖p - q‖ :=
        (show |p i s - q i s| ≤ ‖p i - q i‖ from by
          simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (p i - q i) s).trans
          (norm_le_pi_norm (p - q) i)
      rw [dist_eq_norm] at hDist
      linarith only [h1, hDist]
    have hShift (s : UnitTime) (hqS : TallTailApprox η (tallEmpiricalTail k (fun i => q i s / tallBridgeHeightScale k)) (tail_w s)) :
        TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k)) (tail_w s) := by
      intro z
      have hEmp1 : tallEmpiricalTail k (fun i => q i s / tallBridgeHeightScale k) (z + η) ≤
          tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k) z := by
        classical
        unfold tallEmpiricalTail
        apply div_le_div_of_nonneg_right _ hkPos.le
        exact_mod_cast Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          linarith only [hi, (abs_le.mp (hClose i s)).1, hηPos]
      have hEmp2 : tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k) z ≤
          tallEmpiricalTail k (fun i => q i s / tallBridgeHeightScale k) (z - η) := by
        classical
        unfold tallEmpiricalTail
        apply div_le_div_of_nonneg_right _ hkPos.le
        exact_mod_cast Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          linarith only [hi, (abs_le.mp (hClose i s)).2, hηPos]
      have h1 := (hqS (z + η)).1
      have h2 := (hqS (z - η)).2
      rw [show z + η + η = z + 2 * η by ring] at h1
      rw [show z - η - η = z - 2 * η by ring] at h2
      exact ⟨by linarith only [h1, hEmp1, hηPos], by linarith only [h2, hEmp2, hηPos]⟩
    exact ⟨hShift a_κ hq.1, hShift b_κ hq.2.1, hShift u_t hq.2.2⟩
  -- Condition `freeBrownianBlockLaw z_w z_w hzwA hzwA` on `[a_κ, b_κ]` via `avoidingUnitBridge_interior_eq_mixture`!
  -- By averaging (`∫⁻ o, kernel(o)(G_u) ≥ 3/4`), there EXISTS an exterior `o` with:
  -- 1. `o` strictly ordered at `a_κ, b_κ` AND `s_κ * o_L / √k`, `s_κ * o_R / √k` within `TallTailApprox (ε/4)` of `x_sc / √k`!
  -- 2. The normalized bridge `freeOrderedBridgeMeasure (s_κ • o_L) (s_κ • o_R)` has probability `> 5/8` of satisfying
  --    `TallTailApprox (ε/4)` with `tail_sc σ_t` at time `t`!
  let Q_w : Measure (Block (n - 1)) := freeOrderedBridgeMeasure z_w z_w
  haveI : IsProbabilityMeasure Q_w := freeOrderedBridgeMeasure_isProbability hzwA hzwA
  have hQwProb : ENNReal.ofReal (3 / 4 : ℝ) < Q_w (Metric.thickening (η * tallBridgeHeightScale k / 2) G_cl) := by
    rwa [← freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hzwA hzwA] at hzwProb
  -- Express `Q_w` on `[a_κ, b_κ]` via `avoidingUnitBridge_interior_eq_mixture`:
  let O := bridgeFamilyExterior (n := n - 1 + 1) a_κ b_κ
  let I := bridgeFamilyInterior (n := n - 1 + 1) a_κ b_κ hab.le
  let K_cut := bridgeCutInteriorKernel (n := n - 1 + 1) hab.le (l := fun _ => ⊥) continuous_const
  -- Good exterior set `A_ext` (endpoints within `2 η` of `tail_w a_κ, tail_w b_κ`) and good interior set `B_int` (time `t` within `2 η` of `tail_w u_t`):
  let A_ext : Set (ExteriorBridgeFamily (n - 1 + 1)) :=
    {o | TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => exteriorLeftEndpoint o i / tallBridgeHeightScale k)) (tail_w a_κ) ∧
         TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => exteriorRightEndpoint o i / tallBridgeHeightScale k)) (tail_w b_κ)}
  let B_int : Set (Block (n - 1)) :=
    {p | TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k)) (tail_w u_t)}
  -- Note `p ∈ G_op → O p ∈ A_ext ∧ I p ∈ B_int`!
  have hSubCut : Metric.thickening (η * tallBridgeHeightScale k / 2) G_cl ⊆ (O ⁻¹' A_ext) ∩ (I ⁻¹' B_int) := fun p hp => by
    have hT := hGopTail p hp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hEnd : (fun i => exteriorLeftEndpoint (O p) i / tallBridgeHeightScale k) =
          fun i => p i a_κ / tallBridgeHeightScale k :=
        funext fun i => congrArg (fun v => p i v / tallBridgeHeightScale k)
          (bridgeCutTime_one unitTimeZero a_κ (show unitTimeZero ≤ a_κ from a_κ.property.1))
      change TallTailApprox (2 * η)
        (tallEmpiricalTail k (fun i => exteriorLeftEndpoint (O p) i / tallBridgeHeightScale k))
        (tail_w a_κ)
      rw [hEnd]
      exact hT.1
    · have hEnd : (fun i => exteriorRightEndpoint (O p) i / tallBridgeHeightScale k) =
          fun i => p i b_κ / tallBridgeHeightScale k :=
        funext fun i => congrArg (fun v => p i v / tallBridgeHeightScale k)
          (bridgeCutTime_zero b_κ unitTimeOne (show b_κ ≤ unitTimeOne from b_κ.property.2))
      change TallTailApprox (2 * η)
        (tallEmpiricalTail k (fun i => exteriorRightEndpoint (O p) i / tallBridgeHeightScale k))
        (tail_w b_κ)
      rw [hEnd]
      exact hT.2.1
    · exact hT.2.2
  -- By `avoidingUnitBridge_cut_law` / `avoidingUnitBridge_interior_eq_mixture`, there exists an exterior `o ∈ A_ext` with
  -- `K_cut o = (freeOrderedBridgeMeasure (s_κ • o_L) (s_κ • o_R)).map (scaleBridgeFamily s_κ⁻¹)` AND `K_cut o B_int > 5/8`!
  -- Check `B_int` measurable: `B_int` is CLOSED via `isClosed_tallEmpiricalTailApprox`!
  have hTailW_eq_meas (s : UnitTime) (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
      ∃ μ_s : Measure ℝ, μ_s univ ≠ ∞ ∧ ∀ z, μ_s.real (Ici z) = tail_w s z := by
    let R := Real.sqrt (M * ((s : ℝ) * (1 - (s : ℝ))))
    have hRPos : 0 < R := Real.sqrt_pos.mpr (mul_pos hM0 (mul_pos hs0 (sub_pos.mpr hs1)))
    let f (x : ℝ) : ℝ := if x ∈ Icc (-2 * R) (2 * R) then M * semicircleRoot (x / R) / (2 * Real.pi * R) else 0
    have hfNN (x : ℝ) : 0 ≤ f x := by dsimp only [f]; split_ifs <;> [unfold semicircleRoot; skip] <;> positivity
    have hfInt : Integrable f volume := by
      haveI : IsFiniteMeasure (volume.restrict (Icc (-2 * R) (2 * R))) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have hC : Continuous (fun x => M * semicircleRoot (x / R) / (2 * Real.pi * R)) := by unfold semicircleRoot; fun_prop
      exact ((integrable_indicator_iff (s := Icc (-2 * R) (2 * R)) measurableSet_Icc).mpr
        (hC.continuousOn.integrableOn_compact isCompact_Icc)).congr
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ Icc (-2 * R) (2 * R)
          · simp only [Set.indicator_of_mem hx, f, if_pos hx]
          · simp only [Set.indicator_of_notMem hx, f, if_neg hx])
    refine ⟨volume.withDensity (fun x => ENNReal.ofReal (f x)), ?_, fun z => ?_⟩
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hfInt.2 |>.ne
    · rw [measureReal_def, withDensity_apply _ measurableSet_Ici,
        ← ofReal_integral_eq_lintegral_ofReal hfInt.integrableOn (ae_of_all _ hfNN),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => hfNN x)]
      by_cases hzHi : 2 * R ≤ z
      · have h0 : (∫ x in Ici z, f x) = 0 := by
          refine setIntegral_eq_zero_of_ae_eq_zero ?_
          have hNeAE : ∀ᵐ x ∂volume, x ≠ 2 * R := by
            rw [ae_iff]; simp only [not_not]; exact measure_singleton (2 * R)
          filter_upwards [hNeAE] with x hne hx
          have hNot : x ∉ Icc (-2 * R) (2 * R) := fun h => hne (le_antisymm h.2 (hzHi.trans hx))
          simp only [f, if_neg hNot]
        rw [h0]
        have hGe : 2 ≤ z / R := (le_div_iff₀ hRPos).mpr (by linarith only [hzHi])
        have hS0 : semicircleSurvival (z / R) = 0 := by
          unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => by
            rw [Set.uIcc_of_le hGe] at hw; unfold semicircleRoot; exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hw.1]),
            intervalIntegral.integral_zero, neg_zero, zero_div]
        dsimp only [tail_w]; rw [show Real.sqrt (M * ((s : ℝ) * (1 - (s : ℝ)))) = R from rfl, hS0, mul_zero]
      · push_neg at hzHi
        let a_lo := max z (-2 * R)
        have haLe : a_lo ≤ 2 * R := max_le hzHi.le (by linarith only [hRPos])
        have hCol : (∫ x in Ici z, f x) = ∫ x in Ioc a_lo (2 * R), M * semicircleRoot (x / R) / (2 * Real.pi * R) := by
          have h1 : (∫ x in Ici z, f x) = ∫ x in Icc a_lo (2 * R), f x := by
            refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ici
              (fun x hx => (le_max_left z (-2 * R)).trans hx.1) fun x hx => ?_
            have hNot : x ∉ Icc (-2 * R) (2 * R) := fun h => hx.2 ⟨max_le hx.1 h.1, h.2⟩
            simp only [f, if_neg hNot]
          rw [h1, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
          have hIn : x ∈ Icc (-2 * R) (2 * R) := ⟨(le_max_right z (-2 * R)).trans hx.1.le, hx.2⟩
          simp only [f, if_pos hIn]
        rw [hCol, ← intervalIntegral.integral_of_le haLe]
        have hCh := intervalIntegral.integral_comp_mul_left (f := semicircleRoot) (a := a_lo) (b := 2 * R) (inv_ne_zero hRPos.ne')
        simp only [inv_inv, smul_eq_mul, inv_mul_eq_div, mul_div_cancel_right₀ 2 hRPos.ne'] at hCh
        have hEq1 : (∫ x in a_lo..(2 * R), M * semicircleRoot (x / R) / (2 * Real.pi * R)) =
            M * semicircleSurvival (a_lo / R) := by
          have hE : (fun x => M * semicircleRoot (x / R) / (2 * Real.pi * R)) =
              fun x => (M / (2 * Real.pi * R)) * semicircleRoot (x / R) := funext fun x => by ring
          rw [hE, intervalIntegral.integral_const_mul, hCh]; unfold semicircleSurvival
          field_simp [hRPos.ne', Real.pi_ne_zero]
        rw [hEq1]
        have hSurvEq : semicircleSurvival (a_lo / R) = semicircleSurvival (z / R) := by
          by_cases hzLo : -2 * R ≤ z
          · rw [show a_lo = z from max_eq_left hzLo]
          · push_neg at hzLo
            rw [show a_lo = -2 * R from max_eq_right hzLo.le, neg_mul, neg_div, mul_div_cancel_right₀ 2 hRPos.ne',
              semicircleSurvival_neg_two]
            have hLe : z / R ≤ -2 := (div_le_iff₀ hRPos).mpr (by linarith only [hzLo])
            have h := semicircleSurvival_neg_eq (-(z / R)); rw [neg_neg] at h
            have h0 : semicircleSurvival (-(z / R)) = 0 := by
              unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => by
                rw [Set.uIcc_of_le (by linarith only [hLe])] at hw
                unfold semicircleRoot; exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hw.1]),
                intervalIntegral.integral_zero, neg_zero, zero_div]
            rw [h0, sub_zero] at h; exact h.symm
        rw [hSurvEq]
  obtain ⟨μ_a, hμaFin, hμaTail⟩ := hTailW_eq_meas a_κ ha0 ha1
  obtain ⟨μ_b, hμbFin, hμbTail⟩ := hTailW_eq_meas b_κ hb0 hb1
  obtain ⟨μ_u, hμuFin, hμuTail⟩ := hTailW_eq_meas u_t hu0 hu1
  have hAextM : MeasurableSet A_ext := by
    have h1 : IsClosed {o : ExteriorBridgeFamily (n - 1 + 1) |
        TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => exteriorLeftEndpoint o i / tallBridgeHeightScale k)) (tail_w a_κ)} := by
      have hC : Continuous (fun o : ExteriorBridgeFamily (n - 1 + 1) => fun i => exteriorLeftEndpoint o i / tallBridgeHeightScale k) :=
        continuous_pi fun i => ((continuous_eval_const unitTimeOne).comp (continuous_fst.comp (continuous_apply i))).div_const _
      simpa only [hμaTail, Set.preimage_setOf_eq, Set.mem_setOf_eq] using! (isClosed_tallEmpiricalTailApprox k (2 * η) μ_a hμaFin).preimage hC
    have h2 : IsClosed {o : ExteriorBridgeFamily (n - 1 + 1) |
        TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => exteriorRightEndpoint o i / tallBridgeHeightScale k)) (tail_w b_κ)} := by
      have hC : Continuous (fun o : ExteriorBridgeFamily (n - 1 + 1) => fun i => exteriorRightEndpoint o i / tallBridgeHeightScale k) :=
        continuous_pi fun i => ((continuous_eval_const unitTimeZero).comp (continuous_snd.comp (continuous_apply i))).div_const _
      simpa only [hμbTail, Set.preimage_setOf_eq, Set.mem_setOf_eq] using! (isClosed_tallEmpiricalTailApprox k (2 * η) μ_b hμbFin).preimage hC
    exact (h1.inter h2).measurableSet
  have hBintM : MeasurableSet B_int := by
    have hC : Continuous (fun p : Block (n - 1) => fun i => p i t / tallBridgeHeightScale k) :=
      continuous_pi fun i => ((continuous_eval_const t).comp (continuous_apply i)).div_const _
    simpa only [hμuTail, Set.preimage_setOf_eq, Set.mem_setOf_eq] using! ((isClosed_tallEmpiricalTailApprox k (2 * η) μ_u hμuFin).preimage hC).measurableSet
  -- Extract a single good exterior `o` with `o ∈ A_ext`, `StrictAnti o_L`, `StrictAnti o_R`, AND `K_cut o B_int > 3/4`!
  -- Use `avoidingUnitBridge_interior_eq_mixture`? Better: use `avoidingUnitBridge_cut_event_le_of_ae`!
  -- Actually `Q_w (O ⁻¹' A_ext ∩ I ⁻¹' B_int) = ∫⁻ o in A_ext, K_cut o B_int ∂(Q_w.map O)`!
  -- Wait: if `∀ᵐ o ∂(Q_w.map O), o ∈ A_ext → K_cut o B_int ≤ 3/4`, then `∫⁻ o in A_ext, K_cut o B_int ≤ 3/4 * (Q_w.map O) A_ext ≤ 3/4`!
  -- CONTRADICTS `3/4 < Q_w G_op ≤ Q_w (O ⁻¹' A_ext ∩ I ⁻¹' B_int)`!!
  have hExistsO : ∃ o : ExteriorBridgeFamily (n - 1 + 1),
      o ∈ A_ext ∧ StrictAnti (exteriorLeftEndpoint o) ∧ StrictAnti (exteriorRightEndpoint o) ∧
      ENNReal.ofReal (3 / 4 : ℝ) <
        ((freeOrderedBridgeMeasure (segmentEndpointNormalizer (Real.sqrt ((b_κ : ℝ) - (a_κ : ℝ))) o)
          (segmentRightEndpointNormalizer (Real.sqrt ((b_κ : ℝ) - (a_κ : ℝ))) o)).map
          (scaleBridgeFamily (Real.sqrt ((b_κ : ℝ) - (a_κ : ℝ))))) B_int := by
    by_contra! hNone
    have hCutLe := avoidingUnitBridge_cut_event_le_of_ae z_w z_w hab (l := fun _ => ⊥) continuous_const
      (hAextM.prod hBintM) (q := ENNReal.ofReal (3 / 4 : ℝ)) (Eventually.of_forall fun o hoExt _ => by
        by_cases hoA : o ∈ A_ext
        · have hSec : {p | (o, p) ∈ A_ext ×ˢ B_int} = B_int := by ext p; simp [hoA]
          rw [hSec]
          have hOrdL : StrictAnti (exteriorLeftEndpoint o) := fun i j hij => (hoExt.1 unitTimeOne).1 i j hij
          have hOrdR : StrictAnti (exteriorRightEndpoint o) := fun i j hij => (hoExt.2 unitTimeZero).1 i j hij
          have hWallBot : bridgeCutWall a_κ b_κ hab.le (fun _ => ⊥) = fun _ => ⊥ := by ext s; rfl
          rw [hWallBot, freeSegmentBridge_map_scale (sub_pos.mpr hab) o]
          exact hNone o hoA hOrdL hOrdR
        · have hSec : {p | (o, p) ∈ A_ext ×ˢ B_int} = ∅ := by ext p; simp [hoA]
          rw [hSec, measure_empty]; exact bot_le)
    dsimp only at hCutLe
    rw [← freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance] at hCutLe
    have hPre : {p | (O p, I p) ∈ A_ext ×ˢ B_int} = (O ⁻¹' A_ext) ∩ (I ⁻¹' B_int) := by ext p; simp
    rw [hPre] at hCutLe
    exact not_le_of_gt (hQwProb.trans_le (measure_mono hSubCut)) hCutLe
  obtain ⟨o, hoA, hoLA, hoRA, hKoProb⟩ := hExistsO
  -- Rescale `o`'s endpoints by `s_κ = (Real.sqrt ((b_κ : ℝ) - (a_κ : ℝ)))⁻¹`:
  let c_d : ℝ := Real.sqrt ((b_κ : ℝ) - (a_κ : ℝ))
  have hcdPos : 0 < c_d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hcdInv : c_d⁻¹ = s_κ := by
    dsimp only [c_d, s_κ]; rw [hLen, Real.sqrt_inv, inv_inv]
  let a_o : Fin (n - 1 + 1) → ℝ := segmentEndpointNormalizer c_d o
  let b_o : Fin (n - 1 + 1) → ℝ := segmentRightEndpointNormalizer c_d o
  have haoA : StrictAnti a_o := fun i j hij => div_lt_div_of_pos_right (hoLA hij) hcdPos
  have hboA : StrictAnti b_o := fun i j hij => div_lt_div_of_pos_right (hoRA hij) hcdPos
  -- Rewrite `hKoProb` as a `freeOrderedBridgeMeasure a_o b_o` probability!
  let B_sc : Set (Block (n - 1)) :=
    {p | TallTailApprox (ε / 4) (tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k)) (tail_sc σ_t)}
  have hBscProb : ENNReal.ofReal (3 / 4 : ℝ) < freeOrderedBridgeMeasure a_o b_o B_sc := by
    rw [Measure.map_apply (continuous_scaleBridgeFamily c_d).measurable hBintM] at hKoProb
    refine hKoProb.trans_le (measure_mono fun p hp => ?_)
    intro z
    have h2η : 2 * η ≤ ε / 4 := by
      have : η ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this]
    have h2ηs : 2 * η * s_κ ≤ ε / 4 := by
      have hηLe : η ≤ ε / (8 * s_κ) := min_le_left _ _
      have h1 := mul_le_mul_of_nonneg_right hηLe hsκPos.le
      have h2 : ε / (8 * s_κ) * s_κ = ε / 8 := by field_simp [hsκPos.ne']
      linarith only [h1, h2]
    have hScaleU : s_κ * Real.sqrt (M * ((u_t : ℝ) * (1 - (u_t : ℝ)))) = Real.sqrt σ_t := by
      dsimp only [s_κ]; rw [← Real.sqrt_mul (by positivity), hVarAt u_t huEq]
    have hEmpEq (w : ℝ) :
        tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k) w =
          tallEmpiricalTail k (fun i => scaleBridgeFamily c_d p i t / tallBridgeHeightScale k) (c_d * w) := by
      classical
      unfold tallEmpiricalTail; congr 3; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul]
      rw [mul_div_assoc, mul_le_mul_iff_right₀ hcdPos]
    have hSAnti : Antitone semicircleSurvival := fun u v huv => by
      have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
      unfold semicircleSurvival; apply div_le_div_of_nonneg_right _ (by positivity)
      have hSp := intervalIntegral.integral_add_adjacent_intervals
        (hC.intervalIntegrable (μ := volume) u v) (hC.intervalIntegrable (μ := volume) v 2)
      have hNN : 0 ≤ ∫ w in u..v, semicircleRoot w :=
        intervalIntegral.integral_nonneg huv fun _ _ => Real.sqrt_nonneg _
      linarith only [hSp, hNN]
    have hT := hp (c_d * z)
    rw [← hEmpEq z] at hT
    have hArg1 : (c_d * z + 2 * η) / Real.sqrt (M * ((u_t : ℝ) * (1 - (u_t : ℝ)))) = (z + 2 * η * s_κ) / Real.sqrt σ_t := by
      have hRu : 0 < Real.sqrt (M * ((u_t : ℝ) * (1 - (u_t : ℝ)))) := Real.sqrt_pos.mpr (mul_pos hM0 (mul_pos hu0 (sub_pos.mpr hu1)))
      rw [← hScaleU, div_eq_div_iff hRu.ne' (mul_pos hsκPos hRu).ne']
      have h1 : c_d * s_κ = 1 := by rw [← hcdInv, mul_inv_cancel₀ hcdPos.ne']
      linear_combination (z * Real.sqrt (M * ((u_t : ℝ) * (1 - (u_t : ℝ))))) * h1
    have hArg2 : (c_d * z - 2 * η) / Real.sqrt (M * ((u_t : ℝ) * (1 - (u_t : ℝ)))) = (z - 2 * η * s_κ) / Real.sqrt σ_t := by
      have hRu : 0 < Real.sqrt (M * ((u_t : ℝ) * (1 - (u_t : ℝ)))) := Real.sqrt_pos.mpr (mul_pos hM0 (mul_pos hu0 (sub_pos.mpr hu1)))
      rw [← hScaleU, div_eq_div_iff hRu.ne' (mul_pos hsκPos hRu).ne']
      have h1 : c_d * s_κ = 1 := by rw [← hcdInv, mul_inv_cancel₀ hcdPos.ne']
      linear_combination (z * Real.sqrt (M * ((u_t : ℝ) * (1 - (u_t : ℝ))))) * h1
    dsimp only [tail_w] at hT
    rw [hArg1, hArg2] at hT
    dsimp only [tail_sc]
    have hS1 := mul_le_mul_of_nonneg_left (hSAnti (div_le_div_of_nonneg_right
      (show z + 2 * η * s_κ ≤ z + ε / 4 by linarith only [h2ηs]) (Real.sqrt_nonneg σ_t))) hM0.le
    have hS2 := mul_le_mul_of_nonneg_left (hSAnti (div_le_div_of_nonneg_right
      (show z - ε / 4 ≤ z - 2 * η * s_κ by linarith only [h2ηs]) (Real.sqrt_nonneg σ_t))) hM0.le
    exact ⟨by linarith only [hT.1, hS1, h2η], by linarith only [hT.2, hS2, h2η]⟩
  -- Step 3: Transfer `B_sc` from `freeOrderedBridgeMeasure a_o b_o` to `freeOrderedBridgeMeasure x_sc x_sc` via `freeBridge_uniform_tail_transfer`!
  -- First check `TallTailApprox (3 * ε / 8)` between `a_o / √k` (and `b_o / √k`) and `x_sc / √k`!
  have hEndTransfer (e_o : Fin (n - 1 + 1) → ℝ)
      (heApp : TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => c_d * e_o i / tallBridgeHeightScale k))
        (fun z => M * semicircleSurvival (z / Real.sqrt (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ))))))) :
      TallTailApprox (3 * ε / 8)
        (tallEmpiricalTail k (fun i => x_sc (i.cast hnSub) / tallBridgeHeightScale k))
        (tallEmpiricalTail k (fun i => e_o i / tallBridgeHeightScale k)) := by
    -- Show `tallEmpiricalTail k (e_o / √k)` satisfies `TallTailApprox (ε / 4)` with `tail_sc d`!
    have hEoSc : TallTailApprox (ε / 4) (tallEmpiricalTail k (fun i => e_o i / tallBridgeHeightScale k)) (tail_sc d) := by
      intro z
      have h2η : 2 * η ≤ ε / 4 := by
        have hηLe : η ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
        linarith only [hηLe]
      have h2ηs : 2 * η * s_κ ≤ ε / 4 := by
        have hηLe : η ≤ ε / (8 * s_κ) := min_le_left _ _
        have h1 := mul_le_mul_of_nonneg_right hηLe hsκPos.le
        have h2 : ε / (8 * s_κ) * s_κ = ε / 8 := by field_simp [hsκPos.ne']
        linarith only [h1, h2]
      have hScaleA : s_κ * Real.sqrt (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ)))) = Real.sqrt d := by
        dsimp only [s_κ]; rw [← Real.sqrt_mul (by positivity), hVarEnd.1]
      have hEmpEq (w : ℝ) :
          tallEmpiricalTail k (fun i => e_o i / tallBridgeHeightScale k) w =
            tallEmpiricalTail k (fun i => c_d * e_o i / tallBridgeHeightScale k) (c_d * w) := by
        classical
        unfold tallEmpiricalTail; congr 3; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mul_div_assoc, mul_le_mul_iff_right₀ hcdPos]
      have hSAnti : Antitone semicircleSurvival := fun u v huv => by
        have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
        unfold semicircleSurvival; apply div_le_div_of_nonneg_right _ (by positivity)
        have hSp := intervalIntegral.integral_add_adjacent_intervals
          (hC.intervalIntegrable (μ := volume) u v) (hC.intervalIntegrable (μ := volume) v 2)
        have hNN : 0 ≤ ∫ w in u..v, semicircleRoot w :=
          intervalIntegral.integral_nonneg huv fun _ _ => Real.sqrt_nonneg _
        linarith only [hSp, hNN]
      have hT := heApp (c_d * z); rw [← hEmpEq z] at hT
      have hArg1 : (c_d * z + 2 * η) / Real.sqrt (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ)))) = (z + 2 * η * s_κ) / Real.sqrt d := by
        have hRa : 0 < Real.sqrt (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ)))) := Real.sqrt_pos.mpr (mul_pos hM0 (mul_pos ha0 (sub_pos.mpr ha1)))
        rw [← hScaleA, div_eq_div_iff hRa.ne' (mul_pos hsκPos hRa).ne']
        have h1 : c_d * s_κ = 1 := by rw [← hcdInv, mul_inv_cancel₀ hcdPos.ne']
        linear_combination (z * Real.sqrt (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ))))) * h1
      have hArg2 : (c_d * z - 2 * η) / Real.sqrt (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ)))) = (z - 2 * η * s_κ) / Real.sqrt d := by
        have hRa : 0 < Real.sqrt (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ)))) := Real.sqrt_pos.mpr (mul_pos hM0 (mul_pos ha0 (sub_pos.mpr ha1)))
        rw [← hScaleA, div_eq_div_iff hRa.ne' (mul_pos hsκPos hRa).ne']
        have h1 : c_d * s_κ = 1 := by rw [← hcdInv, mul_inv_cancel₀ hcdPos.ne']
        linear_combination (z * Real.sqrt (M * ((a_κ : ℝ) * (1 - (a_κ : ℝ))))) * h1
      dsimp only at hT
      rw [hArg1, hArg2] at hT; dsimp only [tail_sc]
      have hS1 := mul_le_mul_of_nonneg_left (hSAnti (div_le_div_of_nonneg_right
        (show z + 2 * η * s_κ ≤ z + ε / 4 by linarith only [h2ηs]) (Real.sqrt_nonneg d))) hM0.le
      have hS2 := mul_le_mul_of_nonneg_left (hSAnti (div_le_div_of_nonneg_right
        (show z - ε / 4 ≤ z - 2 * η * s_κ by linarith only [h2ηs]) (Real.sqrt_nonneg d))) hM0.le
      exact ⟨by linarith only [hT.1, hS1, h2η], by linarith only [hT.2, hS2, h2η]⟩
    -- And `(tallRankProfileMeasure G_sc M).real (Ici z) = tail_sc d z`!
    have hProfileEq (z : ℝ) : (tallRankProfileMeasure G_sc M).real (Ici z) = tail_sc d z := by
      have hMeas := measurable_tallRankProfile_of_continuousOn hM0.le hGscCont
      rw [tallRankProfileMeasure_tail hMeas]
      by_cases hzHi : 2 * Real.sqrt d ≤ z
      · have hEmp : {r | r ∈ Ioc 0 M ∧ z ≤ G_sc r} = ∅ := by
          ext r; simp only [mem_setOf_eq, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
          intro hr hGe
          have hStrict := semicircleLocation_strictAntiOn (by norm_num : (0 : ℝ) ∈ Icc 0 1)
            ⟨div_nonneg hr.1.le hM0.le, (div_le_one hM0).mpr hr.2⟩ (div_pos hr.1 hM0)
          rw [semicircleLocation_zero] at hStrict
          have h1 := mul_lt_mul_of_pos_left hStrict (Real.sqrt_pos.mpr hd)
          dsimp only [G_sc] at hGe; linarith only [hGe, hzHi, h1]
        rw [hEmp, measureReal_empty]
        have hGe : 2 ≤ z / Real.sqrt d := (le_div_iff₀ (Real.sqrt_pos.mpr hd)).mpr (by linarith only [hzHi])
        have hS0 : semicircleSurvival (z / Real.sqrt d) = 0 := by
          unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => by
            rw [Set.uIcc_of_le hGe] at hw; unfold semicircleRoot; exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hw.1]),
            intervalIntegral.integral_zero, neg_zero, zero_div]
        dsimp only [tail_sc]; rw [hS0, mul_zero]
      · by_cases hzLo : z ≤ -2 * Real.sqrt d
        · have hFull : {r | r ∈ Ioc 0 M ∧ z ≤ G_sc r} = Ioc 0 M := by
            ext r; simp only [mem_setOf_eq, mem_Ioc, and_iff_left_iff_imp]
            intro hr; dsimp only [G_sc]
            have h1 := (semicircleLocation_spec ⟨div_nonneg hr.1.le hM0.le, (div_le_one hM0).mpr hr.2⟩).1.1
            nlinarith only [h1, hzLo, Real.sqrt_pos.mpr hd]
          rw [hFull, Real.volume_real_Ioc_of_le hM0.le, sub_zero]
          have hLe : z / Real.sqrt d ≤ -2 := (div_le_iff₀ (Real.sqrt_pos.mpr hd)).mpr (by linarith only [hzLo])
          have h := semicircleSurvival_neg_eq (-(z / Real.sqrt d)); rw [neg_neg] at h
          have h0 : semicircleSurvival (-(z / Real.sqrt d)) = 0 := by
            unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
            rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => by
              rw [Set.uIcc_of_le (by linarith only [hLe])] at hw
              unfold semicircleRoot; exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hw.1]),
              intervalIntegral.integral_zero, neg_zero, zero_div]
          rw [h0, sub_zero] at h; dsimp only [tail_sc]; rw [h, mul_one]
        · push_neg at hzHi hzLo
          let q := semicircleSurvival (z / Real.sqrt d)
          have hzIn : z / Real.sqrt d ∈ Icc (-2 : ℝ) 2 :=
            ⟨(le_div_iff₀ (Real.sqrt_pos.mpr hd)).mpr (by linarith only [hzLo]),
             (div_le_iff₀ (Real.sqrt_pos.mpr hd)).mpr (by linarith only [hzHi])⟩
          have hqIn : q ∈ Icc (0 : ℝ) 1 := by
            have h1 := semicircleSurvival_antitoneOn hzIn (by norm_num : (2 : ℝ) ∈ Icc (-2) 2) hzIn.2
            have h2 := semicircleSurvival_antitoneOn (by norm_num : (-2 : ℝ) ∈ Icc (-2) 2) hzIn hzIn.1
            rw [semicircleSurvival_two] at h1; rw [semicircleSurvival_neg_two] at h2; exact ⟨h1, h2⟩
          have hLoc : semicircleLocation q = z / Real.sqrt d :=
            semicircleSurvival_strictAnti.injOn (semicircleLocation_spec hqIn).1 hzIn (semicircleLocation_spec hqIn).2
          have hSet : {r | r ∈ Ioc 0 M ∧ z ≤ G_sc r} = Ioc 0 (M * q) := by
            ext r; simp only [mem_setOf_eq, mem_Ioc]
            constructor
            · rintro ⟨hr, hGe⟩
              dsimp only [G_sc] at hGe
              refine ⟨hr.1, ?_⟩
              rw [← div_le_iff₀' hM0]
              have hLeS := (div_le_iff₀' (Real.sqrt_pos.mpr hd)).mpr hGe
              rw [← hLoc] at hLeS
              by_contra! hGt
              exact not_lt_of_ge hLeS (semicircleLocation_strictAntiOn hqIn ⟨div_nonneg hr.1.le hM0.le, (div_le_one hM0).mpr hr.2⟩ hGt)
            · rintro ⟨hr0, hrLe⟩
              have hrM : r ≤ M := hrLe.trans (mul_le_of_le_one_right hM0.le hqIn.2)
              refine ⟨⟨hr0, hrM⟩, ?_⟩
              dsimp only [G_sc]
              have hqLe : r / M ≤ q := (div_le_iff₀' hM0).mpr hrLe
              have hL := (semicircleLocation_strictAntiOn.antitoneOn) ⟨div_nonneg hr0.le hM0.le, (div_le_one hM0).mpr hrM⟩ hqIn hqLe
              rw [hLoc] at hL
              exact (div_le_iff₀' (Real.sqrt_pos.mpr hd)).mp hL
          rw [hSet, Real.volume_real_Ioc_of_le (mul_nonneg hM0.le hqIn.1), sub_zero]
    have hXscEq : tallEmpiricalTail k (fun i : Fin (n - 1 + 1) => x_sc (i.cast hnSub) / tallBridgeHeightScale k) =
        tallEmpiricalTail k (tallRankReferenceSample G_sc k n) := by
      classical
      unfold tallEmpiricalTail; funext z; congr 2
      refine Finset.card_bij (fun i _ => i.cast hnSub) (fun i hi => ?_) (fun a _ b _ h => by simpa using congrArg Fin.val h |> Fin.ext)
        (fun j hj => ⟨j.cast hnSub.symm, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [x_sc, tallFixedBridgeEndpoint, mul_div_cancel_left₀ _ (tallBridgeHeightScale_pos hk0).ne'] using hj,
          by simp⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [x_sc, tallFixedBridgeEndpoint, mul_div_cancel_left₀ _ (tallBridgeHeightScale_pos hk0).ne'] using hi
    rw [hXscEq]
    have hTrans := (show TallTailApprox (ε / 8) (tallEmpiricalTail k (tallRankReferenceSample G_sc k n)) (tail_sc d) from by
      simpa only [hProfileEq] using hXscApp).trans hEoSc.swap
    rwa [show ε / 8 + ε / 4 = 3 * ε / 8 by ring] at hTrans
  have hAoApp : TallTailApprox (3 * ε / 8)
      (tallEmpiricalTail k (fun i => x_sc (i.cast hnSub) / tallBridgeHeightScale k))
      (tallEmpiricalTail k (fun i => a_o i / tallBridgeHeightScale k)) :=
    hEndTransfer a_o (by
      have hEq : (fun i => c_d * a_o i / tallBridgeHeightScale k) = fun i => exteriorLeftEndpoint o i / tallBridgeHeightScale k :=
        funext fun i => by dsimp only [a_o, segmentEndpointNormalizer]; rw [mul_div_cancel₀ _ hcdPos.ne']
      rw [hEq]; exact hoA.1)
  have hBoApp : TallTailApprox (3 * ε / 8)
      (tallEmpiricalTail k (fun i => x_sc (i.cast hnSub) / tallBridgeHeightScale k))
      (tallEmpiricalTail k (fun i => b_o i / tallBridgeHeightScale k)) :=
    hEndTransfer b_o (by
      have hEq : (fun i => c_d * b_o i / tallBridgeHeightScale k) = fun i => exteriorRightEndpoint o i / tallBridgeHeightScale k :=
        funext fun i => by dsimp only [b_o, segmentRightEndpointNormalizer]; rw [mul_div_cancel₀ _ hcdPos.ne']
      have hVarEq : M * ((b_κ : ℝ) * (1 - (b_κ : ℝ))) = M * ((a_κ : ℝ) * (1 - (a_κ : ℝ))) := by
        nlinarith only [hVarEnd.1, hVarEnd.2, show (0 : ℝ) < 1 + 2 * κ by positivity]
      rw [hEq]; simpa only [tail_w, hVarEq] using hoA.2)
  -- Step 3: Transfer `B_sc` at the single time `t` from `freeOrderedBridgeMeasure a_o b_o` to
  -- `freeOrderedBridgeMeasure x_sc x_sc` via `freeBridge_uniform_upperTail_transfer` & `freeBridge_uniform_lowerTail_transfer`!
  let x₁ : Fin (n - 1 + 1) → ℝ := x ∘ Fin.cast hnSub
  let y₁ : Fin (n - 1 + 1) → ℝ := y_end ∘ Fin.cast hnSub
  let x₂ : Fin (n - 1 + 1) → ℝ := x_sc ∘ Fin.cast hnSub
  have hx1A : StrictAnti x₁ := fun a b h => hxA (by simpa using h)
  have hy1A : StrictAnti y₁ := fun a b h => hyA (by simpa using h)
  have hx2A : StrictAnti x₂ := fun a b h => hxscA (by simpa using h)
  have hBscM : MeasurableSet B_sc := by
    let μ_σ : Measure ℝ := μ_u.map (fun z => s_κ * z)
    have hMulM : Measurable (fun z : ℝ => s_κ * z) := (continuous_const.mul continuous_id).measurable
    have hμσFin : μ_σ univ ≠ ∞ := by
      dsimp only [μ_σ]
      rw [Measure.map_apply hMulM MeasurableSet.univ, preimage_univ]
      exact hμuFin
    have hμσTail (z : ℝ) : μ_σ.real (Ici z) = tail_sc σ_t z := by
      dsimp only [μ_σ]
      rw [measureReal_def, Measure.map_apply hMulM measurableSet_Ici]
      have hPre : (fun w : ℝ => s_κ * w) ⁻¹' Ici z = Ici (z / s_κ) := by
        ext w; simp only [mem_preimage, mem_Ici, div_le_iff₀' hsκPos]
      rw [hPre, ← measureReal_def, hμuTail]
      dsimp only [tail_w, tail_sc]
      congr 2
      have hScaleU : s_κ * Real.sqrt (M * ((u_t : ℝ) * (1 - (u_t : ℝ)))) = Real.sqrt σ_t := by
        dsimp only [s_κ]; rw [← Real.sqrt_mul (by positivity), hVarAt u_t huEq]
      rw [div_div, hScaleU]
    have hC : Continuous (fun p : Block (n - 1) => fun i => p i t / tallBridgeHeightScale k) :=
      continuous_pi fun i => ((continuous_eval_const t).comp (continuous_apply i)).div_const _
    simpa only [B_sc, hμσTail, Set.preimage_setOf_eq, Set.mem_setOf_eq] using! ((isClosed_tallEmpiricalTailApprox k (ε / 4) μ_σ hμσFin).preimage hC).measurableSet
  have hRankLe (e : Fin (n - 1 + 1) → ℝ) (heA : StrictAnti e)
      (hApp : TallTailApprox (3 * ε / 8)
        (tallEmpiricalTail k (fun i => x₂ i / tallBridgeHeightScale k))
        (tallEmpiricalTail k (fun i => e i / tallBridgeHeightScale k))) :
      ∀ i : Fin (n - 1 + 1), ⌊(3 * ε / 8) * (k : ℝ)⌋₊ ≤ i.val →
        x₂ i ≤ e (shiftedBridgeRank ⌊(3 * ε / 8) * (k : ℝ)⌋₊ i) + tallBridgeHeightScale k * (3 * ε / 8) := by
    intro i hi
    have hS := tallBridgeHeightScale_pos hk0
    have he := tallEmpiricalRank_le_of_tail hk0 (x := fun i => x₂ i / tallBridgeHeightScale k)
      (y := fun i => e i / tallBridgeHeightScale k)
      (fun _ _ hij => div_le_div_of_nonneg_right (hx2A.antitone hij) hS.le)
      (fun _ _ hij => div_le_div_of_nonneg_right (heA.antitone hij) hS.le)
      (fun z => (hApp z).2) i hi
    apply (div_le_iff₀ hS).mp at he
    rw [add_mul, div_mul_cancel₀ _ hS.ne', mul_comm (3 * ε / 8) (tallBridgeHeightScale k)] at he
    exact he
  have hRankGe (e : Fin (n - 1 + 1) → ℝ) (heA : StrictAnti e)
      (hApp : TallTailApprox (3 * ε / 8)
        (tallEmpiricalTail k (fun i => x₂ i / tallBridgeHeightScale k))
        (tallEmpiricalTail k (fun i => e i / tallBridgeHeightScale k))) :
      ∀ i : Fin (n - 1 + 1), ∀ hi : i.val + ⌊(3 * ε / 8) * (k : ℝ)⌋₊ < n - 1 + 1,
        e ⟨i.val + ⌊(3 * ε / 8) * (k : ℝ)⌋₊, hi⟩ ≤ x₂ i + tallBridgeHeightScale k * (3 * ε / 8) := by
    intro i hi
    have hS := tallBridgeHeightScale_pos hk0
    let d_r := ⌊(3 * ε / 8) * (k : ℝ)⌋₊
    let j : Fin (n - 1 + 1) := ⟨i.val + d_r, hi⟩
    have he := tallEmpiricalRank_le_of_tail hk0 (x := fun i => e i / tallBridgeHeightScale k)
      (y := fun i => x₂ i / tallBridgeHeightScale k)
      (fun _ _ hij => div_le_div_of_nonneg_right (heA.antitone hij) hS.le)
      (fun _ _ hij => div_le_div_of_nonneg_right (hx2A.antitone hij) hS.le)
      (fun z => (hApp.swap z).2) j (by dsimp [j]; omega)
    apply (div_le_iff₀ hS).mp at he
    rw [add_mul, div_mul_cancel₀ _ hS.ne', mul_comm (3 * ε / 8) (tallBridgeHeightScale k)] at he
    have hEq : shiftedBridgeRank d_r j = i := Fin.ext (by simp [shiftedBridgeRank, j])
    rwa [hEq] at he
  have hSAntiSc : Antitone (tail_sc σ_t) := fun u v huv => by
    dsimp only [tail_sc]
    apply mul_le_mul_of_nonneg_left _ hM0.le
    have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
    unfold semicircleSurvival
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hSp := intervalIntegral.integral_add_adjacent_intervals
      (hC.intervalIntegrable (μ := volume) (u / Real.sqrt σ_t) (v / Real.sqrt σ_t))
      (hC.intervalIntegrable (μ := volume) (v / Real.sqrt σ_t) 2)
    have hNN : 0 ≤ ∫ w in (u / Real.sqrt σ_t)..(v / Real.sqrt σ_t), semicircleRoot w :=
      intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right huv (Real.sqrt_nonneg _))
        fun _ _ => Real.sqrt_nonneg _
    linarith only [hSp, hNN]
  have hMassCast : ((n - 1 + 1 : ℕ) : ℝ) / (k : ℝ) = M := by rw [hnSub, hMass]
  let E_sc0 : Set (Block (n - 1)) := B_sc ∩ freeBridgeOrdered (n - 1 + 1)
  have hEsc0M : MeasurableSet E_sc0 := hBscM.inter (measurableSet_freeBridgeOrdered _)
  let tail_up (s : UnitTime) (z : ℝ) : ℝ := if s = t then tail_sc σ_t z else M
  let tail_lo (s : UnitTime) (z : ℝ) : ℝ := if s = t then tail_sc σ_t z else 0
  have hTailUpOrd (s : UnitTime) : Antitone (tail_up s) := by
    dsimp only [tail_up]; split_ifs; exact hSAntiSc; exact fun _ _ _ => le_rfl
  have hTailLoOrd (s : UnitTime) : Antitone (tail_lo s) := by
    dsimp only [tail_lo]; split_ifs; exact hSAntiSc; exact fun _ _ _ => le_rfl
  have hEmpLeM (p : Block (n - 1)) (s : UnitTime) (z : ℝ) :
      tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k) z ≤ M := by
    classical
    unfold tallEmpiricalTail
    rw [← hMassCast]
    apply div_le_div_of_nonneg_right _ hkPos.le
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  obtain ⟨G₁, hG1M, hG1Pr, hG1Bnd⟩ := freeBridge_uniform_upperTail_transfer (n := n - 1 + 1)
    hk0 (tallBridgeHeightScale_pos hk0) (by positivity : (0 : ℝ) ≤ 3 * ε / 8) (by positivity : (0 : ℝ) ≤ ε / 4)
    (by linarith only [hε] : 3 * ε / 8 + ε / 4 < 3 * ε / 4)
    (hRankLe a_o haoA hAoApp) (hRankLe b_o hboA hBoApp)
    hTailUpOrd (fun s z => by dsimp only [tail_up]; split_ifs; exact (hTailScMass σ_t z).1; exact hM0.le)
    (E := E_sc0) (fun p hp => ⟨hp.2, fun s z => by
      dsimp only [tail_up]; split_ifs with hst
      · subst hst; exact (hp.1 z).2
      · linarith only [hEmpLeM p s z, hε]⟩)
  obtain ⟨G₂, hG2M, hG2Pr, hG2Bnd⟩ := freeBridge_uniform_lowerTail_transfer (n := n - 1 + 1)
    hk0 (tallBridgeHeightScale_pos hk0) (by positivity : (0 : ℝ) ≤ 3 * ε / 8) (by positivity : (0 : ℝ) ≤ ε / 4)
    (by linarith only [hε] : 3 * ε / 8 + ε / 4 < 3 * ε / 4)
    (hRankGe a_o haoA hAoApp) (hRankGe b_o hboA hBoApp)
    hTailLoOrd (fun s z => by rw [hMassCast]; dsimp only [tail_lo]; split_ifs; exact (hTailScMass σ_t z).2; exact hM0.le)
    hEsc0M (fun p hp => ⟨hp.2, fun s z => by
      dsimp only [tail_lo]; split_ifs with hst
      · subst hst; exact (hp.1 z).1
      · have h0 : 0 ≤ tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k) z := by
          unfold tallEmpiricalTail; positivity
        linarith only [h0, hε]⟩)
  let G_sc : Set (Block (n - 1)) := (G₁ ∩ G₂) ∩ freeBridgeOrdered (n - 1 + 1)
  have hGscM : MeasurableSet G_sc := (hG1M.inter hG2M).inter (measurableSet_freeBridgeOrdered _)
  have hGscComp : (freeOrderedBridgeMeasure x₂ x₂).real G_scᶜ < 1 / 2 := by
    let μ := (independentUnitBridges x₂ x₂).restrict (freeBridgeOrdered (n - 1 + 1))
    let ν_ab := (independentUnitBridges a_o b_o).restrict (freeBridgeOrdered (n - 1 + 1))
    have hMpos : 0 < μ.real univ := by
      rw [measureReal_restrict_apply_univ]
      exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hx2A hx2A).ne' (measure_ne_top _ _)
    have hNpos : 0 < ν_ab.real univ := by
      rw [measureReal_restrict_apply_univ]
      exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos haoA hboA).ne' (measure_ne_top _ _)
    have hBound : (freeOrderedBridgeMeasure x₂ x₂).real G_scᶜ ≤ 2 * (freeOrderedBridgeMeasure a_o b_o).real E_sc0ᶜ := by
      rw [freeOrderedBridgeMeasure_real_compl_ordered x₂ x₂ (hG1M.inter hG2M),
        freeOrderedBridgeMeasure_real_apply, freeOrderedBridgeMeasure_real_apply, compl_inter]
      change μ.real (G₁ᶜ ∪ G₂ᶜ) / μ.real univ ≤ 2 * (ν_ab.real E_sc0ᶜ / ν_ab.real univ)
      have hC1 : μ.real G₁ᶜ / μ.real univ ≤ ν_ab.real E_sc0ᶜ / ν_ab.real univ :=
        (div_le_div_iff₀ hMpos hNpos).mpr (by simpa only [mul_comm (ν_ab.real E_sc0ᶜ)] using hG1Pr)
      have hC2 : μ.real G₂ᶜ / μ.real univ ≤ ν_ab.real E_sc0ᶜ / ν_ab.real univ :=
        (div_le_div_iff₀ hMpos hNpos).mpr (by simpa only [mul_comm (ν_ab.real E_sc0ᶜ)] using hG2Pr)
      refine (div_le_div_of_nonneg_right (measureReal_union_le _ _) hMpos.le).trans ?_
      rw [add_div]; linarith only [hC1, hC2]
    have hEcomp : (freeOrderedBridgeMeasure a_o b_o).real E_sc0ᶜ < 1 / 4 := by
      rw [freeOrderedBridgeMeasure_real_compl_ordered a_o b_o hBscM]
      haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure a_o b_o) := freeOrderedBridgeMeasure_isProbability haoA hboA
      have hAdd := measureReal_add_measureReal_compl (μ := freeOrderedBridgeMeasure a_o b_o) hBscM
      rw [measureReal_univ_eq_one] at hAdd
      have hGt : (3 / 4 : ℝ) < (freeOrderedBridgeMeasure a_o b_o).real B_sc := by
        rw [measureReal_def]
        have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hBscProb
        rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
      linarith only [hAdd, hGt]
    linarith only [hBound, hEcomp]
  -- Step 4: Gap-couple `(x₁, y₁)` and `(x₂, x₂)` via `exists_freeBrownianBlock_gapCoupling`!
  have hEndGap (J : ℝ → ℝ)
      (hGapJ : ∀ a b, a ∈ Icc 0 M → b ∈ Icc 0 M → a ≤ b →
        J a - J b ≤ Real.sqrt d * (semicircleLocation (a / M) - semicircleLocation (b / M)))
      (j : Fin (n - 1)) :
      endpointGap (tallFixedBridgeEndpoint J k n ∘ Fin.cast hnSub) j ≤ endpointGap x₂ j := by
    unfold endpointGap x₂ x_sc tallFixedBridgeEndpoint tallRankReferenceSample
    simp only [Function.comp_apply, Fin.coe_cast, Fin.coe_castSucc, Fin.val_succ]
    rw [← mul_sub, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (tallBridgeHeightScale_pos hk0).le
    have hMem1 : tallRectangleRank k j.val ∈ Icc 0 M := by
      have := tallRectangleRank_mem (k := k) (j.castSucc.cast hnSub); simpa [hMass] using this
    have hMem2 : tallRectangleRank k (j.val + 1) ∈ Icc 0 M := by
      have := tallRectangleRank_mem (k := k) (j.succ.cast hnSub); simpa [hMass] using this
    have hLe : tallRectangleRank k j.val ≤ tallRectangleRank k (j.val + 1) := by
      unfold tallRectangleRank
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hkPos.le
    have hG := hGapJ _ _ hMem1 hMem2 hLe
    linarith only [hG]
  obtain ⟨π, hπ₁, hπ₂, hπGap⟩ := exists_freeBrownianBlock_gapCoupling hx1A hy1A hx2A hx2A
    (hEndGap G hGapG) (hEndGap H hGapH)
  -- Cast `E_c` across `hnSub` into `Block (n - 1)`!
  let castFam : Block (n - 1) ≃ᵐ BridgeFamily n :=
    MeasurableEquiv.piCongrLeft (fun _ => UnitPath) (finCongr hnSub)
  let E_c' : Set (Block (n - 1)) := (fun p : Block (n - 1) => fun i : Fin n => p (i.cast hnSub.symm)) ⁻¹' E_c
  have hEc'M : MeasurableSet E_c' :=
    hEcM.preimage (continuous_pi fun i => continuous_apply _).measurable
  have hEc'Comp : (freeOrderedBridgeMeasure x₁ y₁).real E_c'ᶜ ≤ 1 / 8 := by
    have hEq : (freeOrderedBridgeMeasure x₁ y₁).real E_c'ᶜ = (freeOrderedBridgeMeasure x y_end).real E_cᶜ :=
      freeOrderedBridgeMeasure_real_cast hnSub x y_end E_cᶜ
    rw [hEq]; exact hEcP
  have hFstEq : π.toMeasure.fst = freeOrderedBridgeMeasure x₁ y₁ := by
    rw [hπ₁, freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx1A hy1A]
  have hSndEq : π.toMeasure.snd = freeOrderedBridgeMeasure x₂ x₂ := by
    rw [hπ₂, freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx2A hx2A]
  -- Find `(p₁, p₂) ∈ (E_c' ×ˢ G_sc) ∩ {q | blockGapsLe q.1 q.2}`!
  have hPairExists : ∃ q : Block (n - 1) × Block (n - 1), q.1 ∈ E_c' ∧ q.2 ∈ G_sc ∧ blockGapsLe q.1 q.2 := by
    by_contra! hNone
    have hCov : (univ : Set (Block (n - 1) × Block (n - 1))) ⊆
        (Prod.fst ⁻¹' E_c'ᶜ ∪ Prod.snd ⁻¹' G_scᶜ) ∪ {q | ¬ blockGapsLe q.1 q.2} := by
      intro q _
      by_cases h1 : q.1 ∈ E_c'
      · by_cases h2 : q.2 ∈ G_sc
        · exact Or.inr (hNone q h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    have hZero : π.toMeasure {q | ¬ blockGapsLe q.1 q.2} = 0 := ae_iff.mp hπGap
    have h1 : π.toMeasure.real (Prod.fst ⁻¹' E_c'ᶜ) ≤ 1 / 8 := by
      rw [measureReal_def, ← Measure.map_apply measurable_fst hEc'M.compl, ← Measure.fst, hFstEq, ← measureReal_def]
      exact hEc'Comp
    have h2 : π.toMeasure.real (Prod.snd ⁻¹' G_scᶜ) < 1 / 2 := by
      rw [measureReal_def, ← Measure.map_apply measurable_snd hGscM.compl, ← Measure.snd, hSndEq, ← measureReal_def]
      exact hGscComp
    have h3 : π.toMeasure.real {q | ¬ blockGapsLe q.1 q.2} = 0 := by rw [measureReal_def, hZero, ENNReal.toReal_zero]
    have hTot : (1 : ℝ) ≤ π.toMeasure.real (Prod.fst ⁻¹' E_c'ᶜ) + π.toMeasure.real (Prod.snd ⁻¹' G_scᶜ) +
        π.toMeasure.real {q | ¬ blockGapsLe q.1 q.2} := by
      calc (1 : ℝ) = π.toMeasure.real univ := measureReal_univ_eq_one.symm
        _ ≤ π.toMeasure.real ((Prod.fst ⁻¹' E_c'ᶜ ∪ Prod.snd ⁻¹' G_scᶜ) ∪ {q | ¬ blockGapsLe q.1 q.2}) :=
            measureReal_mono hCov (measure_ne_top _ _)
        _ ≤ π.toMeasure.real (Prod.fst ⁻¹' E_c'ᶜ ∪ Prod.snd ⁻¹' G_scᶜ) + π.toMeasure.real {q | ¬ blockGapsLe q.1 q.2} :=
            measureReal_union_le _ _
        _ ≤ _ := add_le_add_left (measureReal_union_le _ _) _
    linarith only [hTot, h1, h2, h3]
  obtain ⟨⟨p₁, p₂⟩, hp1, hp2, hGap12⟩ := hPairExists
  -- Extract empirical properties of `p₁` and `p₂` at time `t`!
  have hp1Good : p₁ ∈ freeBridgeOrdered (n - 1 + 1) ∧
      TallTailApprox ε (tallEmpiricalTail k (fun i => p₁ i t / tallBridgeHeightScale k)) (fun z => (ν t).real (Ici z)) := by
    have hG := hEcGood (fun i => p₁ (i.cast hnSub.symm)) hp1
    refine ⟨?_, ?_⟩
    · rw [mem_freeBridgeOrdered] at hG ⊢
      intro s i j hij
      have := hG.1 s (i.cast hnSub) (j.cast hnSub) (by simpa using hij)
      simpa using this
    · have hEmpEq : tallEmpiricalTail k (fun i : Fin (n - 1 + 1) => p₁ i t / tallBridgeHeightScale k) =
          tallEmpiricalTail k (fun i : Fin n => p₁ (i.cast hnSub.symm) t / tallBridgeHeightScale k) := by
        classical
        unfold tallEmpiricalTail; funext z; congr 2
        refine Finset.card_bij (fun i _ => i.cast hnSub) (fun i hi => by simpa using hi)
          (fun a _ b _ h => by simpa using congrArg Fin.val h |> Fin.ext)
          (fun j hj => ⟨j.cast hnSub.symm, by simpa using hj, by simp⟩)
      rw [hEmpEq]; exact hG.2 t
  have hp2Good : p₂ ∈ freeBridgeOrdered (n - 1 + 1) ∧
      TallTailApprox (3 * ε / 4) (tallEmpiricalTail k (fun i => p₂ i t / tallBridgeHeightScale k)) (tail_sc σ_t) := by
    refine ⟨hp2.2, fun z => ⟨?_, ?_⟩⟩
    · simpa only [tail_lo, ↓reduceIte] using hG2Bnd p₂ ⟨hp2.1.2, hp2.2⟩ t z
    · simpa only [tail_up, ↓reduceIte] using hG1Bnd p₂ ⟨hp2.1.1, hp2.2⟩ t z
  -- Choose ranks `i_y < i_{y'}` in `Fin (n - 1 + 1)`!
  have hy2ε : 0 < y - 2 * ε := by have := lt_min_iff.mp h4ε; linarith only [this.1, hε]
  have hy'3ε : y' + 3 * ε < M := by have := lt_min_iff.mp h4ε; linarith only [this.2, hε]
  have h1k : 1 < ε * (k : ℝ) := (div_lt_iff₀ hkPos).mp hk1ε
  let idx_y : ℕ := ⌊(y - 2 * ε) * (k : ℝ)⌋₊
  let idx_y' : ℕ := ⌈(y' + 2 * ε) * (k : ℝ)⌉₊
  have hIdxLt : idx_y < idx_y' := by
    have h1 : (idx_y : ℝ) ≤ (y - 2 * ε) * (k : ℝ) := Nat.floor_le (mul_nonneg hy2ε.le hkPos.le)
    have h2 : (y' + 2 * ε) * (k : ℝ) ≤ (idx_y' : ℝ) := Nat.le_ceil _
    have h3 : (y - 2 * ε) * (k : ℝ) < (y' + 2 * ε) * (k : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith only [hyy', hε]) hkPos
    exact_mod_cast h1.trans_lt (h3.trans_le h2)
  have hIdx'Lt : idx_y' < n - 1 + 1 := by
    rw [hnSub]
    have h1 : (idx_y' : ℝ) < (y' + 2 * ε) * (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith only [hy0, hyy', hε]) hkPos.le)
    have h2 : (y' + 2 * ε) * (k : ℝ) + 1 < M * (k : ℝ) := by nlinarith only [h1k, hy'3ε, hkPos]
    exact_mod_cast (h1.trans h2).trans_eq hnEq.symm
  let i_y : Fin (n - 1 + 1) := ⟨idx_y, hIdxLt.trans hIdx'Lt⟩
  let i_y' : Fin (n - 1 + 1) := ⟨idx_y', hIdx'Lt⟩
  have hv1Anti : Antitone (fun i : Fin (n - 1 + 1) => p₁ i t / tallBridgeHeightScale k) := fun i j hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hp1Good.1 t i j hlt).le) (tallBridgeHeightScale_pos hk0).le
  have hv2Anti : Antitone (fun i : Fin (n - 1 + 1) => p₂ i t / tallBridgeHeightScale k) := fun i j hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hp2Good.1 t i j hlt).le) (tallBridgeHeightScale_pos hk0).le
  -- Bound 1: `invertedHeight (ν t) y - 2 * ε ≤ p₁ i_y t / √k`!
  have hBnd1 : invertedHeight (ν t) y - 2 * ε ≤ p₁ i_y t / tallBridgeHeightScale k := by
    let z₁ := invertedHeight (ν t) y - ε
    have hRealUniv : (ν t).real univ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
    have hTailGe : y ≤ (ν t).real (Ici z₁) := by
      have hNE := (upperTailQuantile_levels_of_compact_support (hSuppAll t) hy0
        (hRealUniv ▸ (hyy'.trans hy'M.le))).1
      have hLtSup : z₁ < sSup {x : ℝ | y ≤ (ν t).real (Ici x)} := by
        have hEq : invertedHeight (ν t) y = sSup {x : ℝ | y ≤ (ν t).real (Ici x)} := invertedHeight_of_pos _ hy0
        dsimp only [z₁]; linarith only [hEq, hε]
      obtain ⟨w, hw, hzw⟩ := exists_lt_of_lt_csSup hNE hLtSup
      exact hw.trans (measureReal_mono (Ici_subset_Ici.mpr hzw.le) (measure_ne_top _ _))
    have hEmpGe : y - ε ≤ tallEmpiricalTail k (fun i => p₁ i t / tallBridgeHeightScale k) (z₁ - ε) := by
      have h1 := (hp1Good.2 (z₁ - ε)).1
      rw [sub_add_cancel] at h1; linarith only [h1, hTailGe]
    by_contra! hLt
    have hUp := tallEmpiricalTail_upper (k := k) (z := z₁ - ε) hv1Anti i_y (by dsimp only [z₁]; linarith only [hLt])
    have hIdxLe : ((i_y.val : ℝ)) / (k : ℝ) ≤ y - 2 * ε :=
      (div_le_iff₀ hkPos).mpr (Nat.floor_le (mul_nonneg hy2ε.le hkPos.le))
    linarith only [hEmpGe, hUp, hIdxLe, hε]
  -- Bound 2: `p₁ i_y' t / √k ≤ invertedHeight (ν t) y' + 2 * ε`!
  have hBnd2 : p₁ i_y' t / tallBridgeHeightScale k ≤ invertedHeight (ν t) y' + 2 * ε := by
    let z₂ := invertedHeight (ν t) y' + 2 * ε
    have hRealUniv : (ν t).real univ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
    have hTailLt : (ν t).real (Ici (z₂ - ε)) < y' := by
      by_contra! hGe
      have hBdd := (upperTailQuantile_levels_of_compact_support (hSuppAll t) (hy0.trans_le hyy')
        (hRealUniv ▸ hy'M.le)).2
      have hLe : z₂ - ε ≤ invertedHeight (ν t) y' := by
        rw [invertedHeight_of_pos _ (hy0.trans_le hyy')]
        exact le_csSup hBdd hGe
      dsimp only [z₂] at hLe; linarith only [hLe, hε]
    have hEmpLt : tallEmpiricalTail k (fun i => p₁ i t / tallBridgeHeightScale k) z₂ < y' + ε := by
      have h1 := (hp1Good.2 z₂).2; linarith only [h1, hTailLt]
    by_contra! hGt
    have hLo := tallEmpiricalTail_lower (k := k) hv1Anti i_y' hGt.le
    have hIdxGe : y' + 2 * ε ≤ ((i_y'.val : ℝ) + 1) / (k : ℝ) := by
      rw [le_div_iff₀ hkPos]
      have h1 : (y' + 2 * ε) * (k : ℝ) ≤ (idx_y' : ℝ) := Nat.le_ceil _
      dsimp only [i_y']; linarith only [h1]
    linarith only [hEmpLt, hLo, hIdxGe, hε]
  -- Bound 3: `p₂ i_y t / √k ≤ √σ_t * γ_sc ((y - 4 * ε) / M) + 3 * ε / 4`!
  have hBnd3 : p₂ i_y t / tallBridgeHeightScale k ≤
      Real.sqrt σ_t * semicircleLocation ((y - 4 * ε) / M) + 3 * ε / 4 := by
    let v₂ := p₂ i_y t / tallBridgeHeightScale k
    have hLo := tallEmpiricalTail_lower (k := k) hv2Anti i_y le_rfl
    have hUp := (hp2Good.2 v₂).2
    have hIdxGt : y - 2 * ε < ((i_y.val : ℝ) + 1) / (k : ℝ) := by
      rw [lt_div_iff₀ hkPos]
      exact Nat.lt_floor_add_one ((y - 2 * ε) * (k : ℝ))
    have hTailGt : y - 4 * ε < tail_sc σ_t (v₂ - 3 * ε / 4) := by linarith only [hLo, hUp, hIdxGt, hε]
    have hqIn : (y - 4 * ε) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by have := lt_min_iff.mp h4ε; linarith only [this.1]) hM0.le,
       (div_le_one hM0).mpr (by linarith only [hyy', hy'M, hε])⟩
    have hSurvGt : semicircleSurvival (semicircleLocation ((y - 4 * ε) / M)) <
        semicircleSurvival ((v₂ - 3 * ε / 4) / Real.sqrt σ_t) := by
      rw [(semicircleLocation_spec hqIn).2]
      dsimp only [tail_sc] at hTailGt
      exact (div_lt_iff₀' hM0).mpr hTailGt
    have hLeArg : (v₂ - 3 * ε / 4) / Real.sqrt σ_t ≤ semicircleLocation ((y - 4 * ε) / M) := by
      by_contra! hGt
      have hS := hSAntiSc (show Real.sqrt σ_t * semicircleLocation ((y - 4 * ε) / M) ≤ v₂ - 3 * ε / 4 from
        (le_div_iff₀' (Real.sqrt_pos.mpr hσtPos)).mp hGt.le)
      dsimp only [tail_sc] at hS
      rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hσtPos).ne'] at hS
      have hS' := (mul_le_mul_iff_right₀ hM0).mp hS
      linarith only [hSurvGt, hS']
    have hMul := (div_le_iff₀' (Real.sqrt_pos.mpr hσtPos)).mp hLeArg
    dsimp only [v₂] at hMul; linarith only [hMul]
  -- Bound 4: `√σ_t * γ_sc ((y' + 4 * ε) / M) - 3 * ε / 4 ≤ p₂ i_y' t / √k`!
  have hBnd4 : Real.sqrt σ_t * semicircleLocation ((y' + 4 * ε) / M) - 3 * ε / 4 ≤
      p₂ i_y' t / tallBridgeHeightScale k := by
    let w₂ := Real.sqrt σ_t * semicircleLocation ((y' + 4 * ε) / M) - 3 * ε / 4
    have hq'In : (y' + 4 * ε) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith only [hy0, hyy', hε]) hM0.le,
       (div_le_one hM0).mpr (by have := lt_min_iff.mp h4ε; linarith only [this.2])⟩
    have hTailEq : tail_sc σ_t (w₂ + 3 * ε / 4) = y' + 4 * ε := by
      dsimp only [tail_sc, w₂]
      rw [sub_add_cancel, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hσtPos).ne',
        (semicircleLocation_spec hq'In).2, mul_div_cancel₀ _ hM0.ne']
    have hEmpGe : y' + 13 * ε / 4 ≤ tallEmpiricalTail k (fun i => p₂ i t / tallBridgeHeightScale k) w₂ := by
      have h1 := (hp2Good.2 w₂).1; rw [hTailEq] at h1; linarith only [h1]
    by_contra! hLt
    have hUp := tallEmpiricalTail_upper (k := k) hv2Anti i_y' hLt
    have hIdxLe : (i_y'.val : ℝ) / (k : ℝ) < y' + 3 * ε := by
      rw [div_lt_iff₀ hkPos]
      have h1 : (idx_y' : ℝ) < (y' + 2 * ε) * (k : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by linarith only [hy0, hyy', hε]) hkPos.le)
      dsimp only [i_y']; nlinarith only [h1, h1k]
    linarith only [hEmpGe, hUp, hIdxLe, hε]
  -- Combine via `hGap12 i_y i_y' hIdxLt t`!
  have hGapDiv : p₁ i_y t / tallBridgeHeightScale k - p₁ i_y' t / tallBridgeHeightScale k ≤
      p₂ i_y t / tallBridgeHeightScale k - p₂ i_y' t / tallBridgeHeightScale k := by
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (hGap12 i_y i_y' hIdxLt t) (tallBridgeHeightScale_pos hk0).le
  linarith only [hBnd1, hBnd2, hBnd3, hBnd4, hGapDiv, hε]

/-- **Proposition 9.5 Part 2 (`tallLimit_density_lower_bound`)**:
For any `IsTallFixedBridgeLimit L G H ν` with `TallRectangleEndpointProfile L B G, H`, `G 0 = H 0 = 0`,
`L ≥ 1`, `B ≥ 10`, `L^(3/2) = m` (`1 ≤ m`), at every interior time `t ∈ (0, 1)`:
1. For all `0 ≤ y ≤ y' ≤ M / 2`:
   `invertedHeight (ν t) y - invertedHeight (ν t) y' ≤ 10 * B * (y' ^ (2 / 3) - y ^ (2 / 3))`,
2. For all `0 < y ≤ y' ≤ M / 2` (vertical Lipschitz upper bound on `G_inv`):
   `invertedHeight (ν t) y - invertedHeight (ν t) y' ≤ (20 * B / 3) * y ^ (-(1 / 3)) * (y' - y)`,
3. For every `τ ∈ [B⁻¹, 1 - B⁻¹]` and `y₀ ∈ (0, M / 2]` and `x₁ ≤ x₂` in `[invertedHeight (ν τ) (M / 2), invertedHeight (ν τ) y₀]`:
   `(3 / (20 * B)) * y₀ ^ (1 / 3) * (x₂ - x₁) ≤ (ν τ).real (Ici x₁) - (ν τ).real (Ici x₂)`. -/
theorem tallLimit_density_lower_bound {L B : ℝ} {m : ℕ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hB : 10 ≤ B) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hG : TallRectangleEndpointProfile L B G) (hH : TallRectangleEndpointProfile L B H)
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hLim : IsTallFixedBridgeLimit L G H ν) :
    let M := L ^ (3 / 2 : ℝ)
    (∀ t : UnitTime, 0 < (t : ℝ) → (t : ℝ) < 1 →
      ∀ y y', 0 ≤ y → y ≤ y' → y' ≤ M / 2 →
        invertedHeight (ν t) y - invertedHeight (ν t) y' ≤ 10 * B * (y' ^ (2 / 3 : ℝ) - y ^ (2 / 3 : ℝ))) ∧
    (∀ t : UnitTime, 0 < (t : ℝ) → (t : ℝ) < 1 →
      ∀ y y', 0 < y → y ≤ y' → y' ≤ M / 2 →
        invertedHeight (ν t) y - invertedHeight (ν t) y' ≤ (20 * B / 3) * y ^ (-(1 / 3 : ℝ)) * (y' - y)) := by
  intro M
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hB0 : 0 < B := by linarith only [hB]
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hM23 : M ^ (2 / 3 : ℝ) = L := by
    dsimp only [M]; rw [← Real.rpow_mul hL0.le]; norm_num
  have hSuppAll := (tallLimit_coarse_upper_bound hL hB hm hLm hG hH hG0 hH0 hLim).2
  have hSupp : ∃ R > 0, ∀ t : UnitTime, (ν t) (Icc (-R) R)ᶜ = 0 := by
    refine ⟨max (2 * B * L) (4 * B ^ 2), by positivity, fun t => ?_⟩
    have hSub : (Icc (-max (2 * B * L) (4 * B ^ 2)) (max (2 * B * L) (4 * B ^ 2)))ᶜ ⊆
        (Icc (-(2 * B * L)) (4 * B ^ 2))ᶜ := fun x hx hIn =>
      hx ⟨by linarith only [le_max_left (2 * B * L) (4 * B ^ 2), hIn.1],
          by linarith only [le_max_right (2 * B * L) (4 * B ^ 2), hIn.2]⟩
    exact measure_mono_null hSub (hSuppAll t)
  -- Choose `d := (B * L) ^ 2` so `√d = B * L`!
  let d : ℝ := (B * L) ^ 2
  have hdPos : 0 < d := by positivity
  have hSqD : Real.sqrt d = B * L := Real.sqrt_sq (by positivity)
  have hPiConst : (1 : ℝ) ≤ 3 * Real.pi / (4 * Real.sqrt 2) := by
    rw [one_le_div (by positivity)]
    have hPi : 3 < Real.pi := Real.pi_gt_three
    have hSq2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith only [hPi, hSq2]
  have hGapEnd (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L B J)
      (a b : ℝ) (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) (hab : a ≤ b) :
      J a - J b ≤ Real.sqrt d * (semicircleLocation (a / M) - semicircleLocation (b / M)) := by
    have hJgap := hJ.2.2.2.1 a ha b hb hab
    have hScGe := semicircleLocation_diff_ge (div_nonneg ha.1 hM0.le)
      (div_le_div_of_nonneg_right hab hM0.le) ((div_le_one hM0).mpr hb.2)
    have hDiffPow : (b / M) ^ (2 / 3 : ℝ) - (a / M) ^ (2 / 3 : ℝ) = (b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) / L := by
      rw [Real.div_rpow hb.1 hM0.le, Real.div_rpow ha.1 hM0.le, hM23, sub_div]
    rw [hDiffPow] at hScGe
    have hScGe1 : (b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) / L ≤
        semicircleLocation (a / M) - semicircleLocation (b / M) := by
      have hNN : 0 ≤ (b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) / L :=
        div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha.1 hab (by norm_num))) hL0.le
      calc (b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) / L = 1 * ((b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) / L) := (one_mul _).symm
        _ ≤ (3 * Real.pi / (4 * Real.sqrt 2)) * ((b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) / L) :=
            mul_le_mul_of_nonneg_right hPiConst hNN
        _ ≤ _ := hScGe
    rw [hSqD]
    have hMul := mul_le_mul_of_nonneg_left hScGe1 (by positivity : 0 ≤ B * L)
    have hEq : B * L * ((b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) / L) = B * (b ^ (2 / 3 : ℝ) - a ^ (2 / 3 : ℝ)) := by
      field_simp [hL0.ne']
    linarith only [hJgap, hMul, hEq]
  have hMain (t : UnitTime) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
      (y y' : ℝ) (hy0 : 0 ≤ y) (hyy' : y ≤ y') (hy'Half : y' ≤ M / 2) :
      invertedHeight (ν t) y - invertedHeight (ν t) y' ≤ 10 * B * (y' ^ (2 / 3 : ℝ) - y ^ (2 / 3 : ℝ)) := by
    have hPosCase (u : ℝ) (hu0 : 0 < u) (huy' : u ≤ y') :
        invertedHeight (ν t) u - invertedHeight (ν t) y' ≤ 10 * B * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) := by
      have hCmp := continuum_semicircle_gap_comparison hL hdPos hm hLm hG.2.1 hH.2.1
        (hGapEnd G hG) (hGapEnd H hH) hLim hSupp t ht0 ht1 hu0 huy' (hy'Half.trans_lt (half_lt_self hM0))
      -- Bound `√(d + M * t * (1 - t) / (1 + 2 * κ)) ≤ √2 * B * L`!
      let κ := d / M - 1 / 2 + Real.sqrt (1 / 4 + (d / M) ^ 2)
      have hκGe : d / M ≤ κ := by
        dsimp only [κ]
        have h1 : d / M ≤ Real.sqrt (1 / 4 + (d / M) ^ 2) := by
          calc d / M = Real.sqrt ((d / M) ^ 2) := (Real.sqrt_sq (div_nonneg hdPos.le hM0.le)).symm
            _ ≤ Real.sqrt (1 / 4 + (d / M) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have hDM : 1 ≤ d / M := by
          rw [one_le_div hM0]; dsimp only [d, M]
          have hL32 : L ^ (3 / 2 : ℝ) ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
          rw [Real.rpow_two] at hL32
          have hB2 : 1 ≤ B ^ 2 := by nlinarith only [hB]
          rw [mul_pow]; nlinarith only [hL32, hB2, sq_nonneg L]
        linarith only [h1, hDM]
      have h12κ : 2 * (d / M) ≤ 1 + 2 * κ := by linarith only [hκGe]
      have hVarLe : d + M * ((t : ℝ) * (1 - (t : ℝ))) / (1 + 2 * κ) ≤ 2 * d := by
        have ht4 : (t : ℝ) * (1 - (t : ℝ)) ≤ 1 / 4 := by nlinarith only [sq_nonneg ((t : ℝ) - 1 / 2)]
        have hNum : M * ((t : ℝ) * (1 - (t : ℝ))) ≤ M / 4 := by nlinarith only [ht4, hM0]
        have hDiv : M * ((t : ℝ) * (1 - (t : ℝ))) / (1 + 2 * κ) ≤ (M / 4) / (2 * (d / M)) :=
          div_le_div₀ (by positivity) hNum (by positivity) h12κ
        have hSimp : (M / 4) / (2 * (d / M)) = M ^ 2 / (8 * d) := by field_simp [hM0.ne', hdPos.ne']; ring
        have hM2 : M ^ 2 = L ^ 3 := by
          dsimp only [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        have hLeD : M ^ 2 / (8 * d) ≤ d := by
          rw [div_le_iff₀ (by positivity), hM2]
          dsimp only [d]
          have hL3 : L ^ 3 ≤ L ^ 4 := by have := pow_pos hL0 3; nlinarith only [hL, this]
          have hB4 : 1 ≤ B ^ 4 := by
            have hB2 : 1 ≤ B ^ 2 := by nlinarith only [hB]
            nlinarith only [hB2]
          have hExpand : (B * L) ^ 2 * (8 * (B * L) ^ 2) = 8 * B ^ 4 * L ^ 4 := by ring
          rw [hExpand]; nlinarith only [hL3, hB4, pow_pos hL0 4]
        linarith only [hDiv, hSimp, hLeD]
      have hSqLe : Real.sqrt (d + M * ((t : ℝ) * (1 - (t : ℝ))) / (1 + 2 * κ)) ≤ Real.sqrt 2 * (B * L) := by
        calc Real.sqrt (d + M * ((t : ℝ) * (1 - (t : ℝ))) / (1 + 2 * κ))
            ≤ Real.sqrt (2 * d) := Real.sqrt_le_sqrt hVarLe
          _ = Real.sqrt 2 * Real.sqrt d := Real.sqrt_mul (by norm_num) d
          _ = Real.sqrt 2 * (B * L) := by rw [hSqD]
      have hScLe := semicircleLocation_diff_le_of_le_half (div_nonneg hu0.le hM0.le)
        (div_le_div_of_nonneg_right huy' hM0.le) (by rw [div_le_iff₀ hM0]; linarith only [hy'Half])
      have hDiffPow : (y' / M) ^ (2 / 3 : ℝ) - (u / M) ^ (2 / 3 : ℝ) = (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) / L := by
        rw [Real.div_rpow (hu0.le.trans huy') hM0.le, Real.div_rpow hu0.le hM0.le, hM23, sub_div]
      rw [hDiffPow] at hScLe
      have hScNN : 0 ≤ semicircleLocation (u / M) - semicircleLocation (y' / M) := by
        rcases eq_or_lt_of_le huy' with rfl | hlt
        · simp
        · exact sub_nonneg.mpr (semicircleLocation_strictAntiOn
            ⟨div_nonneg hu0.le hM0.le, (div_le_one hM0).mpr (huy'.trans (hy'Half.trans (by linarith only [hM0])))⟩
            ⟨div_nonneg (hu0.le.trans huy') hM0.le, (div_le_one hM0).mpr (hy'Half.trans (by linarith only [hM0]))⟩
            (div_lt_div_of_pos_right hlt hM0)).le
      have hConst10 : Real.sqrt 2 * (3 * Real.pi / 2) ≤ 10 := by
        have hSq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hPi : Real.pi < 4 := Real.pi_lt_four
        nlinarith only [hSq2, hPi, Real.sqrt_nonneg 2, Real.pi_pos]
      have hComb : Real.sqrt (d + M * ((t : ℝ) * (1 - (t : ℝ))) / (1 + 2 * κ)) *
          (semicircleLocation (u / M) - semicircleLocation (y' / M)) ≤
          10 * B * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) := by
        calc _ ≤ (Real.sqrt 2 * (B * L)) * ((3 * Real.pi / 2) * ((y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) / L)) :=
              mul_le_mul hSqLe hScLe hScNN (by positivity)
          _ = (Real.sqrt 2 * (3 * Real.pi / 2)) * B * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) := by
              field_simp [hL0.ne']
          _ ≤ 10 * B * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hConst10 hB0.le)
                (sub_nonneg.mpr (Real.rpow_le_rpow hu0.le huy' (by norm_num)))
      exact hCmp.trans hComb
    rcases eq_or_lt_of_le hy0 with rfl | hyPos
    · simp only [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), sub_zero]
      rcases eq_or_lt_of_le hyy' with rfl | hy'Pos
      · simp
      · obtain ⟨R_s, _, hSuppRs⟩ := hSupp
        have h0 := (invertedHeight_zero_bounds hM0 (hLim.total t) (hSuppRs t)).2.1
          (invertedHeight (ν t) y' + 10 * B * y' ^ (2 / 3 : ℝ)) fun u hu => by
          by_cases huy' : u ≤ y'
          · have h1 := hPosCase u hu.1 huy'
            linarith only [h1, mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B) (Real.rpow_nonneg hu.1.le (2 / 3 : ℝ))]
          · push_neg at huy'
            haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
            have hRealUniv : (ν t).real univ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
            have hAnti : invertedHeight (ν t) u ≤ invertedHeight (ν t) y' := by
              rw [invertedHeight_of_pos _ hu.1, invertedHeight_of_pos _ hy'Pos]
              have hNE := (upperTailQuantile_levels_of_compact_support (hSuppRs t) hu.1 (hRealUniv ▸ hu.2.le)).1
              have hBdd := (upperTailQuantile_levels_of_compact_support (hSuppRs t) hy'Pos
                (hRealUniv ▸ (hy'Half.trans (half_le_self hM0.le)))).2
              exact csSup_le_csSup hBdd hNE fun w hw => huy'.le.trans hw
            linarith only [hAnti, mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B) (Real.rpow_nonneg hy'Pos.le (2 / 3 : ℝ))]
        linarith only [h0]
    · exact hPosCase y hyPos hyy'
  refine ⟨hMain, fun t ht0 ht1 y y' hy0 hyy' hy'Half => ?_⟩
  have h1 := hMain t ht0 ht1 y y' hy0.le hyy' hy'Half
  -- Elementary concavity inequality: `y'^(2/3) - y^(2/3) ≤ (2 / 3) * y^(-1/3) * (y' - y)`!
  let u := y ^ (1 / 3 : ℝ)
  let v := y' ^ (1 / 3 : ℝ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hy0 _
  have huv : u ≤ v := Real.rpow_le_rpow hy0.le hyy' (by norm_num)
  have hu3 : u ^ 3 = y := by dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hv3 : v ^ 3 = y' := by dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hy0.le.trans hyy')]; norm_num
  have hu2 : u ^ 2 = y ^ (2 / 3 : ℝ) := by dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hv2 : v ^ 2 = y' ^ (2 / 3 : ℝ) := by dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hy0.le.trans hyy')]; norm_num
  have hAlg : 3 * u * (v ^ 2 - u ^ 2) ≤ 2 * (v ^ 3 - u ^ 3) := by
    have hId : 2 * (v ^ 3 - u ^ 3) - 3 * u * (v ^ 2 - u ^ 2) = (v - u) ^ 2 * (2 * v + u) := by ring
    nlinarith only [hId, mul_nonneg (sq_nonneg (v - u)) (by linarith only [hu0, huv] : 0 ≤ 2 * v + u)]
  have hConc : y' ^ (2 / 3 : ℝ) - y ^ (2 / 3 : ℝ) ≤ (2 / 3) * y ^ (-(1 / 3 : ℝ)) * (y' - y) := by
    rw [Real.rpow_neg hy0.le, show y ^ (1 / 3 : ℝ) = u from rfl, ← hu2, ← hv2, ← hu3, ← hv3]
    have hDiv := div_le_div_of_nonneg_right hAlg (by positivity : (0 : ℝ) ≤ 3 * u)
    have hLhs : 3 * u * (v ^ 2 - u ^ 2) / (3 * u) = v ^ 2 - u ^ 2 := by field_simp [hu0.ne']
    have hRhs : 2 * (v ^ 3 - u ^ 3) / (3 * u) = (2 / 3) * u⁻¹ * (v ^ 3 - u ^ 3) := by field_simp [hu0.ne']
    linarith only [hDiv, hLhs, hRhs]
  have hMul := mul_le_mul_of_nonneg_left hConc (by positivity : (0 : ℝ) ≤ 10 * B)
  linarith only [h1, hMul]

end

end AggarwalHuang

