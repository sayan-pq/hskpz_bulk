import AHPortCompat
import AggarwalHuang.BridgeSecondMoment
import AggarwalHuang.FreeBridgeProfileQuantileRegularity
import AggarwalHuang.FreeBridgeProposition112Unconditional
import AggarwalHuang.FiniteClassicalLocationBracketEquivalence
import AggarwalHuang.PolyBoundaryTallRectangle
import AggarwalHuang.SpatialFixedTimeQuantileAssembly
import AggarwalHuang.SpatialFixedTimeReduction
import AggarwalHuang.TallPreliminaryUniformCorollary1210
import AggarwalHuang.TallRectangleLimitShift
import AggarwalHuang.TallRectanglePolyIteration

/-!
# Unconditional Fixed-Time Spatial Quantile Estimates (Proposition 15.5)

Combines:
1. Constant-`B` polynomial-aspect `BTR ∩ GAP` on `spatialProfileTopControl` (`PolyBoundaryTallRectangle`),
2. Parabolic rescaling to `A = 4` and 6-step Hölder–density iteration at polynomial aspect
   (`TallRectanglePolyIteration`),
3. Approximate free-bridge coupling (`TallPreliminaryUniformCorollary1210`) + monotone wall coupling
   + L² moment transfer (`BridgeSecondMoment`, `SpatialFixedTimeQuantileAssembly`),
4. Unconditional Proposition 11.2 (`FreeBridgeProposition112Unconditional`) + Stieltjes quantile
   smoothness (`FreeBridgeProfileQuantileRegularity`),

to prove `HasFixedTimeSpatialQuantileEstimates μ` unconditionally for any Brownian Gibbs ensemble `μ`.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

/-! ### Part 1: Rescaling & monotonicity helpers -/

private theorem spatialProfileTopControl_mono_C {n : ℕ} {q c C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    spatialProfileTopControl n q c C₂ ⊆ spatialProfileTopControl n q c C₁ := by
  intro X hX
  rw [spatialProfileTopControl, mem_iInter] at hX ⊢
  intro j
  have h1 := hX j
  refine topEvent_mono le_rfl (fun t ht => ?_) h1
  have hPowNN : 0 ≤ (n : ℝ) ^ (((j.val : ℝ) + 1) * q / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hMul := mul_le_mul_of_nonneg_right hC hPowNN
  exact ⟨by linarith only [ht.1, hMul], ht.2.trans hMul⟩

private theorem parabolicRescale_inv_left_s {q : ℝ} (hq : q ≠ 0) (X : Ensemble) :
    parabolicRescale q⁻¹ (parabolicRescale q X) = X := by
  funext i; ext t
  simp only [parabolicRescale_apply, inv_inv, inv_pow, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
    mul_inv_cancel₀ (pow_ne_zero 2 hq)]

private theorem boundaryTallRectangle_parabolicRescale {N k : ℕ} {q B L : ℝ}
    (hq : 1 ≤ q) (hB : 1 ≤ B) (hL : 0 ≤ L) {X : Ensemble}
    (hX : X ∈ boundaryTallRectangleEvent N k (4 * q ^ 2) B L) :
    parabolicRescale q X ∈ boundaryTallRectangleEvent N k 4 (q * B) L := by
  have hqPos : 0 < q := zero_lt_one.trans_le hq
  have hqInv : 0 ≤ q⁻¹ := inv_nonneg.mpr hqPos.le
  have hqInvLe1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hLocMap {i : ℕ} {x : ℝ} (hx : x ∈ tallRectangleLocation k i B) :
      q⁻¹ * x ∈ tallRectangleLocation k i (q * B) := by
    have hRank : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
    have hT2 : 0 ≤ onScaleTime k ^ 2 := sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hx.1 hqInv
    have h2 := mul_le_mul_of_nonneg_left hx.2 hqInv
    have hBpos : 0 < B := zero_lt_one.trans_le hB
    have hqInvB : q⁻¹ * B ≤ q * B := mul_le_mul_of_nonneg_right (hqInvLe1.trans hq) hBpos.le
    rw [tallRectangleLocation, mem_Icc]
    constructor
    · have hEq : q⁻¹ * (-B * onScaleRankHeight i - B * onScaleTime k ^ 2) =
          -(q⁻¹ * B) * onScaleRankHeight i - (q⁻¹ * B) * onScaleTime k ^ 2 := by ring
      exact (show -(q * B) * onScaleRankHeight i - (q * B) * onScaleTime k ^ 2 ≤
          q⁻¹ * (-B * onScaleRankHeight i - B * onScaleTime k ^ 2) by
        rw [hEq]; linarith only [mul_le_mul_of_nonneg_right hqInvB hRank, mul_le_mul_of_nonneg_right hqInvB hT2]).trans h1
    · rw [mul_inv_rev, mul_comm B⁻¹ q⁻¹]
      have hEq : q⁻¹ * (B * onScaleTime k ^ 2 - B⁻¹ * onScaleRankHeight i) =
          (q⁻¹ * B) * onScaleTime k ^ 2 - (q⁻¹ * B⁻¹) * onScaleRankHeight i := by ring
      exact h2.trans (by rw [hEq]; linarith only [mul_le_mul_of_nonneg_right hqInvB hT2])
  refine ⟨fun i hi t ht => ?_, fun t ht => ?_, fun i hik hiN t ht => ?_⟩
  · have ht' : q ^ 2 * t ∈ onScaleEndpoints k (4 * q ^ 2) := by
      rcases (show t = -4 * onScaleTime k ∨ t = 4 * onScaleTime k by
        simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using ht) with rfl | rfl
      · left; ring
      · right; simp only [mem_singleton_iff]; ring
    exact hLocMap (hX.1 i hi _ ht')
  · have ht' : q ^ 2 * t ∈ onScaleInterval k (4 * q ^ 2) :=
      ⟨by nlinarith only [ht.1, sq_nonneg q], by nlinarith only [ht.2, sq_nonneg q]⟩
    exact hLocMap (hX.2.1 _ ht')
  · have ht' : q ^ 2 * t ∈ onScaleEndpoints (i + 1) (2 * (4 * q ^ 2)) := by
      rcases (show t = -(2 * 4) * onScaleTime (i + 1) ∨ t = (2 * 4) * onScaleTime (i + 1) by
        simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using ht) with rfl | rfl
      · left; ring
      · right; simp only [mem_singleton_iff]; ring
    have hD := mul_le_mul_of_nonneg_left (hX.2.2 i hik hiN _ ht') hqInv
    have hLchi : 0 ≤ L ^ (tallRectangleChi / 2) * onScaleRankHeight i :=
      mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg (by positivity) _)
    exact (by nlinarith only [hqInvLe1, hLchi] : -(L ^ (tallRectangleChi / 2)) * onScaleRankHeight i ≤
      q⁻¹ * (-(L ^ (tallRectangleChi / 2)) * onScaleRankHeight i)).trans hD

private theorem outerExterior_le_inner_two {k m N : ℕ} (hk : 0 < k) (hN : m + 1 ≤ N) :
    exteriorSigma 0 (N - 1) (-4 * onScaleTime k) (4 * onScaleTime k) ≤
      exteriorSigma 0 m (-2 * onScaleTime k) (2 * onScaleTime k) := by
  have hRank : m ≤ N - 1 := by omega
  have hT := onScaleTime_pos hk
  change (⨆ (i : ℕ) (t : ℝ) (_ : ¬ (i ∈ Icc 0 (0 + (N - 1)) ∧
      t ∈ Ioo (-4 * onScaleTime k) (4 * onScaleTime k))),
      MeasurableSpace.comap (fun X : Ensemble => X i t) (inferInstance : MeasurableSpace ℝ)) ≤ _
  refine iSup_le fun i => iSup_le fun t => iSup_le fun h => ?_
  refine (measurable_eval_exterior 0 m i (-2 * onScaleTime k) (2 * onScaleTime k) t ?_).comap_le
  intro hIn; apply h
  exact ⟨⟨hIn.1.1, by simpa only [zero_add] using (show i ≤ m from by simpa only [zero_add] using hIn.1.2).trans hRank⟩,
    ⟨by linarith only [hIn.2.1, hT], by linarith only [hIn.2.2, hT]⟩⟩

/-- Block-level gap event using the outer rank `N_outer` for the logarithmic error term. -/
private def polyBlockGapEvent {m N_b : ℕ} (hN : 5 * (m + 1) ≤ N_b + 1)
    (N_outer : ℕ) (R c_scale : ℝ) (τ : UnitTime) : Set (Block N_b) :=
  {Z : Block N_b | ∀ (i j : Fin (5 * (m + 1))), i < j →
    let n := m + 1
    let x := fun r : Fin (5 * n) => c_scale * Z ⟨r.val, by omega⟩ τ
    x i - x j ≤ R * ((((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) -
      (((i.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ)) +
      (Real.log (N_outer : ℝ)) ^ 25 / (n : ℝ) * ((((i.val : ℝ) + 1) / (n : ℝ)) ^ (-(1 / 3 : ℝ)))}

private theorem isClosed_polyBlockGapEvent {m N_b : ℕ} (hN : 5 * (m + 1) ≤ N_b + 1)
    (N_outer : ℕ) (R c_scale : ℝ) (τ : UnitTime) :
    IsClosed (polyBlockGapEvent hN N_outer R c_scale τ) := by
  have hEq : polyBlockGapEvent hN N_outer R c_scale τ =
      ⋂ (i : Fin (5 * (m + 1))), ⋂ (j : Fin (5 * (m + 1))), ⋂ (_ : i < j),
        {Z : Block N_b | c_scale * Z ⟨i.val, by omega⟩ τ - c_scale * Z ⟨j.val, by omega⟩ τ ≤
          R * ((((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) -
            (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) +
          (Real.log (N_outer : ℝ)) ^ 25 / ((m + 1 : ℕ) : ℝ) *
            ((((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) ^ (-(1 / 3 : ℝ)))} := by
    ext Z; simp only [polyBlockGapEvent, mem_setOf_eq, mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_le
    ((continuous_const.mul ((continuous_eval_const τ).comp (continuous_apply _))).sub
      (continuous_const.mul ((continuous_eval_const τ).comp (continuous_apply _))))
    continuous_const

/-! ### Part 2: Unconditional Proposition 15.5 (`HasFixedTimeSpatialQuantileEstimates`) -/

set_option linter.constructorNameAsVariable false in
/-- Unconditional Proposition 15.5: every Brownian Gibbs line ensemble satisfies
`HasFixedTimeSpatialQuantileEstimates`. -/
theorem hasFixedTimeSpatialQuantileEstimates_of_brownianGibbs
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) :
    HasFixedTimeSpatialQuantileEstimates μ := by
  intro A hA
  -- 1. Parabolic rescaling parameter `q_A = √(max A 2) ≥ √2 > 1` so `[-A T, A T]` maps into `[-T, T] ⊆ [-2 T, 2 T]`.
  let q_A : ℝ := Real.sqrt (max A 2)
  have hMaxGe2 : 2 ≤ max A 2 := le_max_right A 2
  have hqASq : q_A ^ 2 = max A 2 := Real.sq_sqrt (by linarith only [hMaxGe2])
  have hqA1 : 1 ≤ q_A := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith only [hMaxGe2] : (1 : ℝ) ≤ max A 2)
  have hqAPos : 0 < q_A := zero_lt_one.trans_le hqA1
  let A_btr : ℝ := 4 * q_A ^ 2
  have hAbtr3 : 3 ≤ A_btr := by dsimp only [A_btr]; rw [hqASq]; linarith only [hMaxGe2]
  -- 2. Constant-`B` polynomial-aspect `BTR ∩ GAP` on `spatialProfileTopControl` (Proposition 15.1).
  obtain ⟨c_top, C_top, B_btr, R_gap, M_btr, c_btr, hcTop, hCtop, hBbtr2, hRgap2, hMbtr, hcBtr, hBTR_all⟩ :=
    boundaryTallRectangle_poly_on_spatialProfileTopControl hG hAbtr3
  -- 3. Push forward `μ` by `parabolicRescale q_A` and run 6-step polynomial Hölder–density iteration!
  let μ_A := μ.map (parabolicRescale q_A)
  haveI : IsProbabilityMeasure μ_A := Measure.isProbabilityMeasure_map (measurable_parabolicRescale q_A).aemeasurable
  have hG_A : HasBrownianGibbs 1 μ_A := hG.parabolic_rescale hqAPos
  let B_A : ℝ := q_A * B_btr
  have hBA1 : 1 ≤ B_A := one_le_mul_of_one_le_of_one_le hqA1 (by linarith only [hBbtr2])
  obtain ⟨R_6, hR6, M_6, hM6, c_6, hc6, hIter6_all⟩ :=
    eventually_tallPolyImprovedHolder_and_completed hG_A hBA1
  -- 4. Parameters for boundary-removal coupling, Proposition 11.2, and quantile smoothness!
  let B₁ : ℝ := 192 * B_A ^ 3
  have hB₁ : 1 ≤ B₁ := by dsimp only [B₁]; linarith only [one_le_pow₀ (n := 3) hBA1]
  let B_fb : ℝ := max (2 * B₁) 16
  have hBfb5 : 5 ≤ B_fb := (by norm_num : (5 : ℝ) ≤ 16).trans (le_max_right _ _)
  have hBfb16 : 16 ≤ B_fb := le_max_right _ _
  have hBfb2B₁ : 2 * B₁ ≤ B_fb := le_max_left _ _
  have hDpolyPos : (0 : ℝ) < (polyD : ℝ) := by exact_mod_cast polyD_pos
  obtain ⟨C_cor, hCcor, M₀, C₀, hC₀, hCor1210_all⟩ :=
    exists_tallUnitBridge_free_comparison_uniform_cutoff_with_exponent_bound hB₁ hR6
  obtain ⟨ζ, hζ, hCor1210⟩ := hCor1210_all (3 / 8) le_rfl (by norm_num)
  have hζPos : 0 < ζ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(250 : ℤ))).trans_le hζ.1
  obtain ⟨R_fb, hRfb, K_fb, hKfb, F_fb, c_fb, hFfb, hcfb, hProp112⟩ :=
    exists_freeBridgeProposition112_unconditional (Dpoly := (polyD : ℝ)) (B := B_fb) hDpolyPos hBfb5
  obtain ⟨K_mom_free, hKmomF, hFreeL2⟩ := exists_freeOrderedBridge_secondMoment_bound
  obtain ⟨K_mom_wall, hKmomW, hWallL2⟩ := exists_wallBridge_secondMoment_bound
  -- Choose shift `H_shift`, height error `D_e`, coarse slope `W`, and Stieltjes smoothness `C_quant`!
  let H_shift : ℝ := (polyD : ℝ) + 2
  have hHshiftPos : 0 < H_shift := by dsimp only [H_shift]; positivity
  let D_e : ℝ := max (4 * q_A) 2
  have hDePos : 0 < D_e := by dsimp only [D_e]; positivity
  let D₀_slope : ℝ := 1 + D_e
  obtain ⟨W_slope, hWslope, hCoarseSlope_all⟩ :=
    eventually_coarse_quantile_slope_of_gaps_five (R := R_gap) (P := (polyD : ℝ)) (D₀ := D₀_slope)
      (by linarith only [hRgap2]) (by positivity) H_shift
  let D_depth : ℝ := 5 * R_fb + 2
  have hDdepth1 : 1 ≤ D_depth := by dsimp only [D_depth]; linarith only [hRfb]
  obtain ⟨ε_max, hεmax, C_quant, hCquant, hQuantReg⟩ :=
    exists_uniform_randomSource_quantile_regularity 50
      (β := 3 / 16) (T := 1 / 4) (D := D_depth) (R := R_fb) (W := W_slope)
      (by norm_num) (by norm_num) hDdepth1 (by linarith only [hRfb]) (zero_lt_one.trans hWslope)
  -- Final output parameters for `HasFixedTimeSpatialQuantileEstimates`!
  let C_out : ℝ := max C_top (max (4 * q_A * C_quant) 2)
  have hCout_gt1 : 1 < C_out := (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hCout_Ctop : C_top ≤ C_out := le_max_left _ _
  have hCout_quant : 4 * q_A * C_quant ≤ C_out := (le_max_left _ _).trans (le_max_right _ _)
  have hCout_2 : 2 ≤ C_out := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨polyTopQ, polyTopQ_ge_three, c_top, hcTop, C_out, hCout_gt1, H_shift, D_e, ?_⟩
  -- 5. Eventual thresholds on `m` (with `n = m + 1`).
  have hNtop : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hNtopR : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNtop
  have hLog50 := (isLittleO_log_rpow_rpow_atTop (s := 1) 50 zero_lt_one).bound
    (show 0 < min ε_max (1 / 2) by exact lt_min hεmax (by norm_num))
  have hLog6 := (isLittleO_log_rpow_rpow_atTop (s := 1) 6 zero_lt_one).bound
    (show 0 < (1 / (32 * H_shift ^ 6)) by positivity)
  let c_min : ℝ := min (min c_btr (c_6 / 4)) (min c_fb (1 / 4))
  have hcMinPos : 0 < c_min := lt_min (lt_min hcBtr (by positivity)) (lt_min hcfb (by norm_num))
  let K_tot_coeff : ℝ := 2 * (4 * q_A) ^ 2 * (K_mom_wall + K_mom_free) * (4 * B₁ + 10) ^ 2
  have hKtotPos : 0 < K_tot_coeff := by dsimp only [K_tot_coeff]; positivity
  let Λ : ℝ := (3 : ℝ) ^ (250 : ℕ) + 1
  have hΛPos : 0 < Λ := by dsimp only [Λ]; positivity
  let K_err_sum : ℝ := M_btr + M_6 + 1 + F_fb + (10 / D_e) * (Real.sqrt (Λ * M_6 + C_cor) * Real.sqrt K_tot_coeff)
  have hKerrPos : 0 < K_err_sum := by dsimp only [K_err_sum]; positivity
  have hErrAbs : ∀ᶠ n : ℕ in atTop,
      K_err_sum * (n : ℝ) ^ (polyD + 205) * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) ≤ 1 := by
    filter_upwards [eventually_poly_mul_exp_neg_log_sq_le hcMinPos K_err_sum (polyD + 205),
      eventually_ge_atTop 2] with n hn hn2
    exact hn.trans (Real.exp_le_one_iff.mpr (by nlinarith only [hcMinPos, sq_nonneg (Real.log (n : ℝ))]))
  filter_upwards [
    hNtop.eventually hBTR_all,
    hNtop.eventually hIter6_all,
    hCoarseSlope_all,
    hNtop.eventually (eventually_ge_atTop (max (max K_fb (M₀ + 100)) (max ⌈C₀⌉₊ (⌈10 * q_A / D_e⌉₊ + 100)))),
    hNtopR.eventually hLog50,
    hNtopR.eventually hLog6,
    hNtop.eventually hErrAbs,
    hNtop.eventually (eventually_rankExp_le_logSquare zero_lt_one)
  ] with m hBTR hIter6 hCoarseSlope hNbig hL50 hL6 hErrSmall hRankExp
  intro n T U w e t
  have hn100 : 100 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hNbig) |> fun h => by omega
  have hnKfb : K_fb ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hNbig)
  have hnM0 : M₀ + 100 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hNbig)
  have hnC0 : C₀ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hNbig))
  have hn10q : 10 * q_A / D_e ≤ (n : ℝ) := by
    have h1 : ⌈10 * q_A / D_e⌉₊ ≤ n := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hNbig); omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hnPos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnPos
  -- Scales at `r = 6` for `q = polyAspectBase n`:
  let q := polyAspectBase n
  let L := polyTallAspect n
  let N_out := polyTallRank n
  let n_6 := tallHolderRank q 6 n
  let L_6 := tallHolderAspect q 6
  have hq1 : 1 ≤ q := one_le_pow₀ hnPos
  have hL1 : 1 ≤ L := polyTallAspect_one_le hnPos
  have hn6_le_Nout : n_6 ≤ N_out := tallHolderRank_le_outer hq1 6 n
  have hNout_le_pow : (N_out : ℝ) ≤ (n : ℝ) ^ polyD := by exact_mod_cast polyTallRank_le_pow hnPos
  have hL6_eq_rpow : L_6 = L ^ ((2 : ℝ) ^ (-(1500 : ℤ))) := by
    simpa only [show (250 : ℤ) * (6 : ℕ) = 1500 by decide] using! tallHolderAspect_eq_rpow q (r := 6) le_rfl
  have hTwoCast (j : ℕ) : (((2 : ℕ) ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, zpow_natCast]
  have hTwoRatio (a b : ℕ) (h : b ≤ a) :
      (((2 : ℕ) ^ a : ℕ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) = (((2 : ℕ) ^ (a - b) : ℕ) : ℝ) := by
    rw [hTwoCast a, hTwoCast (a - b), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact congrArg (fun j : ℤ => (2 : ℝ) ^ j) (by omega)
  have hL6_eq_pow : L_6 = (n : ℝ) ^ ((2 : ℕ) ^ 3500) := by
    rw [hL6_eq_rpow]
    dsimp only [L]
    rw [polyTallAspect_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le, ← Real.rpow_natCast]
    have hExp := congrArg (fun j : ℕ => (j : ℝ)) polyAspectExp_def
    exact congrArg (fun e : ℝ => (n : ℝ) ^ e)
      ((congrArg (fun e : ℝ => e * (2 : ℝ) ^ (-(1500 : ℤ))) hExp).trans (hTwoRatio 5000 1500 (by decide)))
  have hL6_ge_n : (n : ℝ) ≤ L_6 := by
    rw [hL6_eq_pow]; exact le_self_pow₀ hn1 (pow_ne_zero 3500 (by decide))
  have hL6_ge_C0 : C₀ ≤ L_6 := hnC0.trans hL6_ge_n
  have hL6_ge1 : 1 ≤ L_6 := hC₀.trans hL6_ge_C0
  have hL6_le_L : L_6 ≤ L := by
    rw [hL6_eq_rpow]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1
      (zpow_le_one_of_nonpos₀ (by norm_num) (by decide : -(1500 : ℤ) ≤ 0))
  have hL6_le_kD : L_6 ≤ (n : ℝ) ^ (polyD : ℝ) := by
    rw [Real.rpow_natCast]
    refine hL6_le_L.trans ?_
    dsimp only [L]; rw [polyTallAspect_eq_pow]; exact pow_le_pow_right₀ hn1 (by unfold polyD; omega)
  have hn6_count : (n_6 : ℝ) = L_6 ^ (3 / 2 : ℝ) * (n : ℝ) := by
    dsimp only [n_6, L_6]; rw [tallHolderRank, Nat.cast_mul, Nat.cast_pow, tallHolderAspect_mass]
  have hn6_ge_5n : 5 * n ≤ n_6 := by
    have hL6_5 : (5 : ℝ) ≤ L_6 ^ (3 / 2 : ℝ) := by
      have h5 : (5 : ℝ) ≤ L_6 := (by exact_mod_cast (show 5 ≤ n by omega) : (5 : ℝ) ≤ (n : ℝ)).trans hL6_ge_n
      exact h5.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL6_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2))
    have hCast : ((5 * n : ℕ) : ℝ) ≤ (n_6 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hn6_count]; exact mul_le_mul_of_nonneg_right hL6_5 hnR.le
    exact_mod_cast hCast
  obtain ⟨m_fb, hmfb_eq⟩ : ∃ m_fb : ℕ, m_fb + 2 = n_6 := ⟨n_6 - 2, by omega⟩
  let N_b := m_fb + 1
  have hNb_eq : N_b + 1 = n_6 := by dsimp only [N_b]; omega
  have hNb_mfb : N_b = m_fb + 1 := rfl
  have hNb_5 : 5 * (m + 1) ≤ N_b + 1 := by omega
  have hNb_2 : 2 * (m + 1) ≤ N_b + 1 := by omega
  have hn6_ge_n : n ≤ n_6 := by omega
  have hn6_lt_Nout : n_6 < N_out := by
    have hL6_lt_L : L_6 < L := by
      dsimp only [L]
      rw [hL6_eq_pow, polyTallAspect_eq_pow, polyAspectExp_def]
      have hBase : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hExp : (2 : ℕ) ^ 3500 < (2 : ℕ) ^ 5000 :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 3500 < 5000)
      calc
        (n : ℝ) ^ ((2 : ℕ) ^ 3500) = (n : ℝ) ^ (((2 : ℕ) ^ 3500 : ℕ) : ℝ) :=
          (Real.rpow_natCast _ _).symm
        _ < (n : ℝ) ^ (((2 : ℕ) ^ 5000 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hBase (Nat.cast_lt.mpr hExp)
        _ = (n : ℝ) ^ ((2 : ℕ) ^ 5000) := Real.rpow_natCast _ _
    have hCast : (n_6 : ℝ) < (N_out : ℝ) := by
      rw [hn6_count]
      have hNout_eq : (N_out : ℝ) = L ^ (3 / 2 : ℝ) * (n : ℝ) := by
        dsimp only [N_out, L, polyTallRank, polyTallAspect]
        rw [Nat.cast_mul, Nat.cast_pow, tallExactAspect_mass]
      rw [hNout_eq]
      exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (zero_le_one.trans hL6_ge1) hL6_lt_L (by norm_num)) hnR
    exact_mod_cast hCast
  have hNb1_lt_Nout : N_b + 1 < N_out := by omega
  -- Check aspect inequality `L ^ (4 * tallHolderCutoff 6 * tallRectangleChi / ζ) ≤ L_6` and error `(L_6 ^ ζ)^(-1/8) ≤ n^(-300)`!
  have hL6_aspect : L ^ (4 * tallHolderCutoff 6 * tallRectangleChi / ζ) ≤ L_6 := by
    have hS6 : tallHolderCutoff 6 = (2 : ℝ) ^ (14 : ℤ) := by
      unfold tallHolderCutoff
      norm_num
    have hChi : tallRectangleChi = (2 : ℝ) ^ (-(5000 : ℤ)) := by
      with_unfolding_all rfl
    have hTwoNe : (2 : ℝ) ≠ 0 := by norm_num
    have hNum : 4 * tallHolderCutoff 6 * tallRectangleChi = (2 : ℝ) ^ (-(4984 : ℤ)) := by
      rw [hS6, hChi, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
        ← zpow_add₀ hTwoNe 2 14, ← zpow_add₀ hTwoNe (2 + 14) (-5000)]
      exact congrArg (fun e : ℤ => (2 : ℝ) ^ e) (by decide)
    have hRHS : (2 : ℝ) ^ (-(4984 : ℤ)) ≤ (2 : ℝ) ^ (-(1500 : ℤ)) * (2 : ℝ) ^ (-(250 : ℤ)) :=
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show -(4984 : ℤ) ≤ -1500 + -250 by decide)).trans_eq (zpow_add₀ hTwoNe (-1500) (-250))
    have hExp : 4 * tallHolderCutoff 6 * tallRectangleChi / ζ ≤ (2 : ℝ) ^ (-(1500 : ℤ)) := by
      apply (div_le_iff₀ hζPos).mpr
      exact hNum.le.trans (hRHS.trans (mul_le_mul_of_nonneg_left hζ.1 (by positivity)))
    exact (Real.rpow_le_rpow_of_exponent_le hL1 hExp).trans_eq hL6_eq_rpow.symm
  have hL6_zeta_ge : (n : ℝ) ^ ((2 : ℕ) ^ 3250) ≤ L_6 ^ ζ := by
    have h1 : L_6 ^ ((2 : ℝ) ^ (-(250 : ℤ))) ≤ L_6 ^ ζ := Real.rpow_le_rpow_of_exponent_le hL6_ge1 hζ.1
    refine (le_of_eq ?_).trans h1
    rw [hL6_eq_pow, ← Real.rpow_natCast (n : ℝ) ((2 : ℕ) ^ 3250),
      ← Real.rpow_natCast (n : ℝ) ((2 : ℕ) ^ 3500), ← Real.rpow_mul hnR.le]
    exact congrArg (fun e : ℝ => (n : ℝ) ^ e) (hTwoRatio 3500 250 (by decide)).symm
  have hRet_ge_5n : 5 * n ≤ ⌈(L_6 ^ ζ) ^ (3 / 2 : ℝ) * (n : ℝ)⌉₊ := by
    have hGe5 : (5 : ℝ) ≤ (L_6 ^ ζ) ^ (3 / 2 : ℝ) := by
      have h1 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
      have h2 : (n : ℝ) ≤ L_6 ^ ζ := (le_self_pow₀ hn1 (pow_ne_zero 3250 (by decide))).trans hL6_zeta_ge
      have h3 : 1 ≤ L_6 ^ ζ := hn1.trans h2
      exact (h1.trans h2).trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h3 (by norm_num : (1 : ℝ) ≤ 3 / 2))
    exact Nat.cast_le.mp ((by rw [Nat.cast_mul, Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_right hGe5 hnR.le :
      ((5 * n : ℕ) : ℝ) ≤ (L_6 ^ ζ) ^ (3 / 2 : ℝ) * (n : ℝ)).trans (Nat.le_ceil _))
  have hErrApprox_le : (L_6 ^ ζ) ^ (2 * (3 / 8 : ℝ) - 7 / 8) ≤ (n : ℝ) ^ (-(300 : ℝ)) := by
    rw [show 2 * (3 / 8 : ℝ) - 7 / 8 = -(1 / 8 : ℝ) by norm_num]
    have h1 := Real.rpow_le_rpow_of_nonpos (pow_pos hnR _) hL6_zeta_ge (by norm_num : -(1 / 8 : ℝ) ≤ 0)
    refine h1.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have hGe : (2400 : ℝ) ≤ ((2 ^ 3250 : ℕ) : ℝ) := by
      have hNat : 2400 ≤ 2 ^ 3250 := (show 2400 ≤ 2 ^ 12 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))
      exact_mod_cast hNat
    linarith only [hGe]
  -- 6. Unit time `τ` in `[-2 T_n, 2 T_n]` corresponding to `physicalTime (-T) T t` under `parabolicRescale q_A`!
  let T_n := onScaleTime n
  have hTn : 0 < T_n := onScaleTime_pos hnPos
  let a_w := -2 * T_n
  let b_w := 2 * T_n
  have hab : a_w < b_w := by dsimp only [a_w, b_w]; linarith only [hTn]
  let s_phys : ℝ := physicalTime (-T) T t
  have hsPhysAbs : |s_phys| ≤ A * T_n := by
    have h1 : s_phys ∈ Icc (-T) T := by
      have hTpos : 0 < T := mul_pos (zero_lt_one.trans hA) hTn
      rw [show s_phys = -T + (T - (-T)) * (t : ℝ) from physicalTime_apply _ _ _]
      constructor <;> nlinarith only [t.2.1, t.2.2, hTpos]
    exact abs_le.mpr ⟨by simpa only [T, neg_mul] using h1.1, h1.2⟩
  let s_Y : ℝ := s_phys / q_A ^ 2
  have hsYAbs : |s_Y| ≤ T_n := by
    dsimp only [s_Y]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hqAPos), div_le_iff₀ (sq_pos_of_pos hqAPos), hqASq, mul_comm T_n]
    exact hsPhysAbs.trans (mul_le_mul_of_nonneg_right (le_max_left A 2) hTn.le)
  have hsYIn : s_Y ∈ Icc a_w b_w := by
    have h := abs_le.mp hsYAbs
    exact ⟨by dsimp only [a_w]; linarith only [h.1, hTn], by dsimp only [b_w]; linarith only [h.2, hTn]⟩
  let τ : UnitTime := unitTimeOfInterval a_w b_w hab ⟨s_Y, hsYIn⟩
  have hτPhys : physicalTime a_w b_w τ = s_Y := physicalTime_unitTimeOfInterval hab ⟨s_Y, hsYIn⟩
  have hτVal : (τ : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    have h := abs_le.mp hsYAbs
    have hEq : (τ : ℝ) = (s_Y - (-2 * T_n)) / (4 * T_n) := by
      change (s_Y - a_w) / (b_w - a_w) = _; dsimp only [a_w, b_w]; ring_nf
    rw [hEq, mem_Icc, le_div_iff₀ (mul_pos (by norm_num) hTn), div_le_iff₀ (mul_pos (by norm_num) hTn)]
    constructor <;> linarith only [h.1, h.2, hTn]
  have hτPos : 0 < (τ : ℝ) := by linarith only [hτVal.1]
  have hτLt1 : (τ : ℝ) < 1 := by linarith only [hτVal.2]
  have hτProd : (τ : ℝ) * (1 - (τ : ℝ)) ∈ Icc (3 / 16 : ℝ) (1 / 4) := by
    constructor
    · nlinarith only [hτVal.1, hτVal.2]
    · nlinarith only [sq_nonneg ((τ : ℝ) - 1 / 2)]
  have hτLo : B_fb⁻¹ ≤ (τ : ℝ) * (1 - (τ : ℝ)) :=
    ((inv_le_inv₀ (by linarith only [hBfb16]) (by norm_num : (0 : ℝ) < 16)).mpr hBfb16).trans
      ((by norm_num : (16 : ℝ)⁻¹ ≤ 3 / 16).trans hτProd.1)
  have hτHi : (τ : ℝ) * (1 - (τ : ℝ)) ≤ B_fb := hτProd.2.trans (by linarith only [hBfb16])
  -- Scaling constants connecting `Block N_b` (unit normalized) ↔ `spatialProfileRow`!
  let d := tallBridgeUnitScale n
  have hdPos : 0 < d := tallBridgeUnitScale_pos hnPos
  let c_scale : ℝ := q_A * (d / T_n ^ 2)
  have hcScalePos : 0 < c_scale := mul_pos hqAPos (div_pos hdPos (sq_pos_of_pos hTn))
  let scale : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hScaleEq : scale = (tallBridgeHeightScale n)⁻¹ := by
    dsimp only [scale]
    rw [Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow, ← tallBridgeHeightScale_sq hnPos,
      Real.sqrt_sq (tallBridgeHeightScale_pos hnPos).le]
  have hScalePos : 0 < scale := by rw [hScaleEq]; exact inv_pos.mpr (tallBridgeHeightScale_pos hnPos)
  have hScale2 : 2 * scale = d / T_n ^ 2 := by
    rw [hScaleEq, tallBridgeHeightScale]; dsimp only [d, T_n]; field_simp [hdPos.ne', hTn.ne']
  have hCscaleEq : c_scale = (2 * q_A) * scale := by dsimp only [c_scale]; rw [← hScale2]; ring
  -- 7. Measurable block events on `Block N_b` (physical and unit-scaled)!
  let G_gap_u : Set (Block N_b) := polyBlockGapEvent hNb_5 N_out R_gap c_scale τ
  let H_approx_u : Set (Block N_b) := spatialQuantileApproxBall hNb_2 C_out w e c_scale τ
  have hGgap_meas : MeasurableSet G_gap_u := (isClosed_polyBlockGapEvent ..).measurableSet
  have hHapprox_meas : MeasurableSet H_approx_u := (isOpen_spatialQuantileApproxBall ..).measurableSet
  -- Physical-coordinate versions via `scaleBridgeFamily d⁻¹`!
  let BadBlock_phys : Set (Block N_b) := scaleBridgeFamily d⁻¹ ⁻¹' (G_gap_uᶜ ∪ H_approx_u)ᶜ
  have hBadBlock_meas : MeasurableSet BadBlock_phys :=
    (continuous_scaleBridgeFamily d⁻¹).measurable (hGgap_meas.compl.union hHapprox_meas).compl
  -- Exterior events in `Y = parabolicRescale q_A X` coordinates!
  let E_BTR_Y : Set Ensemble := boundaryTallRectangleEvent N_out n 4 B_A L
  let FloorUpper_Y : Set Ensemble := {Y | ∀ s ∈ onScaleInterval n 2, Y (N_b + 1) s ≤ B₁ * T_n ^ 2}
  let H_in_Y : Set Ensemble := tallInnerLocationEvent n N_b B₁ ∩ FloorUpper_Y
  let J_ice : Set (Block N_b) := tallInitialCouplingBlockEvent n N_b L (polyD : ℝ) B₁ (3 / 8) R_6 (tallHolderCutoff 6)
  have hJice_meas : MeasurableSet J_ice := measurableSet_tallInitialCouplingBlockEvent ..
  have hEBTR_Y_ext : MeasurableSet[exteriorSigma 0 N_b a_w b_w] E_BTR_Y := by
    have hNsub : (N_out - 1) + 1 = N_out := Nat.sub_add_cancel (polyTallRank_pos hnPos)
    have hOuter : MeasurableSet[exteriorSigma 0 (N_out - 1) (-4 * T_n) (4 * T_n)] E_BTR_Y := by
      simpa only [E_BTR_Y, hNsub] using measurableSet_boundaryTallRectangle_exterior (N_out - 1) n (A := 4) (B := B_A) (L := L) (by norm_num)
    exact outerExterior_le_inner_two hnPos (by omega) E_BTR_Y hOuter
  have hFloorUpper_ext : MeasurableSet[exteriorSigma 0 N_b a_w b_w] FloorUpper_Y := by
    have hEval (s : ℝ) : Measurable[exteriorSigma 0 N_b a_w b_w] (fun Y : Ensemble => Y (N_b + 1) s - B₁ * T_n ^ 2) :=
      (measurable_eval_exterior 0 N_b (N_b + 1) a_w b_w s (by
        intro h; simp only [zero_add, mem_Icc] at h; omega)).sub measurable_const
    simpa only [FloorUpper_Y, sub_nonpos] using
      @measurableSet_forall_continuous_nonpos_on Ensemble ℝ (exteriorSigma 0 N_b a_w b_w) _ _
        (onScaleInterval n 2) (fun Y s => Y (N_b + 1) s - B₁ * T_n ^ 2)
        (fun Y => (Y (N_b + 1)).continuous.sub continuous_const) hEval
  have hHin_Y_ext : MeasurableSet[exteriorSigma 0 N_b a_w b_w] H_in_Y :=
    (measurableSet_tallInnerLocationEvent n N_b B₁).inter hFloorUpper_ext
  have hExt_meas : MeasurableSet[exteriorSigma 0 N_b a_w b_w] (E_BTR_Y ∩ H_in_Y) := hEBTR_Y_ext.inter hHin_Y_ext
  -- Markov split of `E_BTR_Y ∩ H_in_Y` by conditional ICE failure probability `avoidanceBlockMeasure ... Y J_iceᶜ`!
  let q_markov : ℝ≥0∞ := ENNReal.ofReal (M_6 * Real.exp (-(c_6 / 2) * (Real.log (n : ℝ)) ^ 2))
  let E_good_cond : Set Ensemble := (E_BTR_Y ∩ H_in_Y) ∩ {Y | avoidanceBlockMeasure 1 a_w b_w 0 N_b Y J_iceᶜ ≤ q_markov}
  let E_bad_cond : Set Ensemble := (E_BTR_Y ∩ H_in_Y) ∩ {Y | q_markov < avoidanceBlockMeasure 1 a_w b_w 0 N_b Y J_iceᶜ}
  have hIceFn_ext : Measurable[exteriorSigma 0 N_b a_w b_w] (fun Y => avoidanceBlockMeasure 1 a_w b_w 0 N_b Y J_iceᶜ) :=
    ((hG_A.2.2 a_w b_w 0 N_b hab).2 J_iceᶜ hJice_meas.compl).1
  have hEgood_ext : MeasurableSet[exteriorSigma 0 N_b a_w b_w] E_good_cond :=
    hExt_meas.inter (hIceFn_ext measurableSet_Iic)
  -- Bound `μ_A E_bad_cond ≤ exp(-(c_6 / 2) * (log n)^2)` via Markov!
  have hBadCondProb : μ_A E_bad_cond ≤ ENNReal.ofReal (Real.exp (-(c_6 / 2) * (Real.log (n : ℝ)) ^ 2)) := by
    have hIceInt : ∫⁻ Y in E_BTR_Y ∩ H_in_Y, avoidanceBlockMeasure 1 a_w b_w 0 N_b Y J_iceᶜ ∂μ_A =
        μ_A ((E_BTR_Y ∩ H_in_Y) ∩ extractBlock a_w b_w 0 N_b ⁻¹' J_iceᶜ) :=
      (((hG_A.2.2 a_w b_w 0 N_b hab).2 J_iceᶜ hJice_meas.compl).2 (E_BTR_Y ∩ H_in_Y) hExt_meas).symm
    have hIceTotal : μ_A ((E_BTR_Y ∩ H_in_Y) ∩ extractBlock a_w b_w 0 N_b ⁻¹' J_iceᶜ) ≤
        ENNReal.ofReal (M_6 * Real.exp (-c_6 * (Real.log (n : ℝ)) ^ 2)) := by
      have hPreIce : extractBlock a_w b_w 0 N_b ⁻¹' J_ice =
          tallInitialCouplingEvent n (N_b + 1) L (polyD : ℝ) 2 B₁ (3 / 8) R_6 (tallHolderCutoff 6) :=
        (tallInitialCouplingEvent_eq_preimage hnPos L (polyD : ℝ) B₁ (3 / 8) R_6 (tallHolderCutoff 6)).symm
      refine (measure_mono ?_).trans hIter6
      rintro Y ⟨⟨hE, _⟩, hNotIce⟩
      refine ⟨hE, fun ⟨hComp, hH6⟩ => hNotIce ?_⟩
      change Y ∈ extractBlock a_w b_w 0 N_b ⁻¹' J_ice
      rw [hPreIce]
      refine ⟨?_, fun i hi s hs => hComp.2 i (hi.trans hNb1_lt_Nout) s ⟨by linarith only [hs.1, hTn], by linarith only [hs.2, hTn]⟩⟩
      unfold polyHolderIterationEvent at hH6
      rw [tallHolderTime_last, show tallHolderExponent 6 = (3 / 8 : ℝ) by norm_num [tallHolderExponent]] at hH6
      rw [hNb_eq]; exact hH6
    have hMulLe : q_markov * μ_A E_bad_cond ≤ ∫⁻ Y in E_BTR_Y ∩ H_in_Y, avoidanceBlockMeasure 1 a_w b_w 0 N_b Y J_iceᶜ ∂μ_A := by
      have h1 : q_markov * μ_A E_bad_cond = ∫⁻ _ in E_bad_cond, q_markov ∂μ_A := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      rw [h1]
      refine (setLIntegral_mono_ae (hIceFn_ext.mono (exteriorSigma_le 0 N_b a_w b_w) le_rfl).aemeasurable ?_).trans
        (lintegral_mono_set inter_subset_left)
      filter_upwards with Y hY
      exact hY.2.le
    have hqPos : 0 < q_markov := ENNReal.ofReal_pos.mpr (mul_pos hM6 (Real.exp_pos _))
    have hqTop : q_markov ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [hIceInt] at hMulLe
    have hDiv : μ_A E_bad_cond ≤ ENNReal.ofReal (M_6 * Real.exp (-c_6 * (Real.log (n : ℝ)) ^ 2)) / q_markov :=
      (ENNReal.le_div_iff_mul_le (Or.inl hqPos.ne') (Or.inl hqTop)).mpr
        (by rw [mul_comm]; exact hMulLe.trans hIceTotal)
    refine hDiv.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (mul_pos hM6 (Real.exp_pos _))]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_mul_left _ _ hM6.ne', ← Real.exp_sub]
    apply Real.exp_le_exp.mpr; ring_nf; exact le_rfl
  -- Shared scale helpers used in both `hCondBound` and the final union bound:
  have hePos : 0 < e := div_pos hDePos (sq_pos_of_pos hnR)
  have hLog1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    exact (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith only [h3]))).trans_eq' (Real.log_exp 1)
  have hLogNout : Real.log (N_out : ℝ) ≤ (polyD : ℝ) * Real.log (n : ℝ) :=
    (Real.log_le_log (by exact_mod_cast polyTallRank_pos hnPos) hNout_le_pow).trans_eq (Real.log_pow _ _)
  have hLogN6 : Real.log (n_6 : ℝ) ≤ (polyD : ℝ) * Real.log (n : ℝ) :=
    (Real.log_le_log (by exact_mod_cast (hnPos.trans_le hn6_ge_n))
      ((show (n_6 : ℝ) ≤ (N_out : ℝ) by exact_mod_cast hn6_le_Nout).trans hNout_le_pow)).trans_eq (Real.log_pow _ _)
  have hL6_bound : Real.log (n : ℝ) ^ 6 ≤ (1 / (32 * H_shift ^ 6)) * (n : ℝ) := by
    change ‖Real.log (n : ℝ) ^ (6 : ℝ)‖ ≤ (1 / (32 * H_shift ^ 6)) * ‖(n : ℝ) ^ (1 : ℝ)‖ at hL6
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
      Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn1) _), Real.norm_of_nonneg hnR.le] at hL6
    exact hL6
  have hWsmall32 : w ≤ 1 / 32 := by
    dsimp only [w]
    rw [div_le_iff₀ hnR, mul_pow]
    have hH6 : 0 < H_shift ^ 6 := pow_pos hHshiftPos 6
    exact (mul_le_mul_of_nonneg_left hL6_bound hH6.le).trans_eq (by field_simp [hH6.ne'])
  have hPadLe : (⌊Real.log (n_6 : ℝ) ^ 6⌋₊ : ℝ) ≤ (n : ℝ) / 32 := by
    have hH6 : 0 < H_shift ^ 6 := pow_pos hHshiftPos 6
    have hDleH : (polyD : ℝ) ^ 6 ≤ H_shift ^ 6 :=
      pow_le_pow_left₀ hDpolyPos.le (by dsimp only [H_shift]; linarith) 6
    refine (Nat.floor_le (pow_nonneg (Real.log_nonneg (by exact_mod_cast (hnPos.trans_le hn6_ge_n))) _)).trans ?_
    calc
      Real.log (n_6 : ℝ) ^ 6 ≤ ((polyD : ℝ) * Real.log (n : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (hnPos.trans_le hn6_ge_n))) hLogN6 6
      _ = (polyD : ℝ) ^ 6 * Real.log (n : ℝ) ^ 6 := mul_pow _ _ _
      _ ≤ H_shift ^ 6 * Real.log (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hDleH (pow_nonneg (Real.log_nonneg hn1) _)
      _ ≤ H_shift ^ 6 * ((1 / (32 * H_shift ^ 6)) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hL6_bound hH6.le
      _ = (n : ℝ) / 32 := by field_simp [hH6.ne']
  have hEpsLe : (Real.log (n : ℝ)) ^ 50 / (n : ℝ) ≤ min ε_max (1 / 2) := by
    change ‖Real.log (n : ℝ) ^ (50 : ℝ)‖ ≤ min ε_max (1 / 2) * ‖(n : ℝ) ^ (1 : ℝ)‖ at hL50
    rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
      Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn1) _), Real.norm_of_nonneg hnR.le] at hL50
    exact (div_le_iff₀ hnR).mpr hL50
  -- 8. Pointwise conditional bound on `E_good_cond` via `wallBridge_coupling_failure_bound`!
  have hCondBound : ∀ᵐ Y ∂μ_A.restrict E_good_cond,
      avoidanceBlockMeasure 1 a_w b_w 0 N_b Y BadBlock_phys ≤ ENNReal.ofReal ((n : ℝ) ^ (-(200 : ℝ))) := by
    filter_upwards [ae_restrict_of_ae hG_A.2.1,
      ae_restrict_mem (exteriorSigma_le 0 N_b a_w b_w _ hEgood_ext)] with Y hOrd hYgood
    let x_Y (j : Fin (N_b + 1)) := Y j.val a_w / d
    let y_Y (j : Fin (N_b + 1)) := Y j.val b_w / d
    let f_Y : UnitPath := d⁻¹ • (Y (N_b + 1)).comp (physicalTime a_w b_w)
    let κ_u := normalizedRestriction (independentUnitBridges x_Y y_Y)
      (unitBridgeAvoidanceEvent (fun u => (f_Y u : EReal)) (fun _ => ⊤))
    have hx_Y : StrictAnti x_Y := Fin.strictAnti_iff_succ_lt.mpr fun j => by
      simpa only [x_Y, Fin.val_succ, Fin.coe_castSucc, div_lt_div_iff_of_pos_right hdPos] using hOrd j.val a_w
    have hy_Y : StrictAnti y_Y := Fin.strictAnti_iff_succ_lt.mpr fun j => by
      simpa only [y_Y, Fin.val_succ, Fin.coe_castSucc, div_lt_div_iff_of_pos_right hdPos] using hOrd j.val b_w
    have hP_pos : 0 < independentUnitBridges x_Y y_Y (unitBridgeAvoidanceEvent (fun u => (f_Y u : EReal)) (fun _ => ⊤)) := by
      have h := normalizedTopBridge_pos hab 0 N_b Y (blockBridgeMeasure_acceptance_pos zero_lt_one hab 0 N_b Y hOrd)
      have hD : Real.sqrt (b_w - a_w) = d :=
        congrArg Real.sqrt (show b_w - a_w = 4 * T_n from by dsimp only [a_w, b_w]; ring)
      have hEnd (s : ℝ) : normalizedEndpoint a_w b_w 0 s N_b Y = fun j => Y j.val s / d := by
        funext j; simp only [normalizedEndpoint, sub_zero, hD]
      have hFl : normalizedFloor a_w b_w 0 N_b Y = fun u => (f_Y u : EReal) := by
        funext u; simp only [normalizedFloor, sub_zero, hD, f_Y, ContinuousMap.smul_apply,
          smul_eq_mul, ContinuousMap.comp_apply, div_eq_inv_mul]
      simpa only [hEnd a_w, hEnd b_w, hFl] using h
    have hLawY : κ_u.map (scaleBridgeFamily d) = avoidanceBlockMeasure 1 a_w b_w 0 N_b Y :=
      tallAvoidanceBlockMeasure_eq_scaled_unitLaw hnPos N_b Y
    have hPhysToUnit : avoidanceBlockMeasure 1 a_w b_w 0 N_b Y BadBlock_phys = κ_u (G_gap_uᶜ ∪ H_approx_u)ᶜ := by
      rw [← hLawY, Measure.map_apply (continuous_scaleBridgeFamily d).measurable hBadBlock_meas]
      apply congrArg (fun S : Set (Block N_b) => κ_u S)
      ext p
      simp only [BadBlock_phys, mem_preimage]
      have hInv : scaleBridgeFamily d⁻¹ (scaleBridgeFamily d p) = p := by
        funext j; ext u; simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hdPos.ne', one_mul]
      rw [hInv]
    rw [hPhysToUnit]
    -- (a) Approximate free-bridge coupling `ν_c` from Corollary 12.10!
    obtain ⟨ν_c, hνL, hνR, hνFail⟩ := hCor1210 L_6 hL6_ge_C0 n N_b hnPos (by omega)
      (by rw [hNb_eq]; exact hn6_count) L (polyD : ℝ) (tallHolderCutoff 6) hL1 hDpolyPos.le hL6_le_kD
      hL6_aspect (by unfold tallHolderCutoff; norm_num) hx_Y hy_Y f_Y hP_pos
    have hUnitIce : κ_u (tallUnitInitialCouplingEvent n N_b L (polyD : ℝ) B₁ (3 / 8) R_6 (tallHolderCutoff 6) d)ᶜ ≤ q_markov := by
      rw [tallInitialCouplingBlockEvent_unit_failure hnPos N_b Y L (polyD : ℝ) B₁ (3 / 8) R_6 (tallHolderCutoff 6)]
      exact hYgood.2
    -- (b) Polynomial L² bounds for wall and free bridges from `BridgeSecondMoment`!
    have hd1 : 1 ≤ d := Real.one_le_sqrt.mpr (by linarith only [one_le_onScaleTime hnPos])
    have hT2_le_pow : T_n ^ 2 ≤ (n : ℝ) ^ polyD :=
      (by rw [onScaleTime_sq]; simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2 / 3 : ℝ) ≤ 1) : T_n ^ 2 ≤ (n : ℝ)).trans
        (le_self_pow₀ hn1 polyD_pos.ne')
    have hRank_le_pow (j : ℕ) (hj : j ≤ N_out) : onScaleRankHeight j ≤ (n : ℝ) ^ polyD := by
      unfold onScaleRankHeight
      have h1 : (j : ℝ) + 1 ≤ 2 * (n : ℝ) ^ polyD := by
        have := (show (j : ℝ) ≤ (N_out : ℝ) by exact_mod_cast hj).trans hNout_le_pow
        linarith only [this, one_le_pow₀ hn1 (n := polyD)]
      have hRpow := Real.rpow_le_rpow (add_nonneg (Nat.cast_nonneg _) zero_le_one) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hnR.le _), ← Real.rpow_natCast, ← Real.rpow_mul hnR.le] at hRpow
      have h2_23 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ ((polyD : ℝ) * (1 / 3 : ℝ)) := by
        have hExp : (1 : ℝ) ≤ (polyD : ℝ) * (1 / 3 : ℝ) := by
          have hD16 : (16 : ℝ) ≤ (polyD : ℝ) := by exact_mod_cast polyD_ge_16
          linarith only [hD16]
        have h2le1 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 3 : ℝ) ≤ 1)
        exact h2le1.trans ((by norm_num : (2 : ℝ) ≤ 100).trans ((by exact_mod_cast hn100 : (100 : ℝ) ≤ (n : ℝ)).trans
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hExp)))
      calc
        ((j : ℝ) + 1) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ ((polyD : ℝ) * (2 / 3 : ℝ)) := hRpow
        _ ≤ (n : ℝ) ^ ((polyD : ℝ) * (1 / 3 : ℝ)) * (n : ℝ) ^ ((polyD : ℝ) * (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_23 (Real.rpow_nonneg hnR.le _)
        _ = (n : ℝ) ^ polyD := by
          rw [← Real.rpow_add hnR, ← Real.rpow_natCast]
          exact congrArg (fun e : ℝ => (n : ℝ) ^ e)
            (show (polyD : ℝ) * (1 / 3) + (polyD : ℝ) * (2 / 3) = (polyD : ℝ) by
              rw [← mul_add, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, mul_one])
    have hEndFloorBound :
        max (max |x_Y 0| |x_Y (Fin.last N_b)|) (max |y_Y 0| |y_Y (Fin.last N_b)|) + ‖f_Y‖ + (N_b : ℝ) + 1 ≤
          (4 * B₁ + 10) * (n : ℝ) ^ polyD := by
      have hAbsEnd (j : Fin (N_b + 1)) (s : ℝ) (hs : s ∈ onScaleEndpoints n 2) :
          |Y j.val s / d| ≤ 2 * B₁ * (n : ℝ) ^ polyD := by
        have hLoc := hYgood.1.2.1 j.val j.isLt s hs
        have hRank := hRank_le_pow j.val (by omega)
        have hAbsY : |Y j.val s| ≤ 2 * B₁ * (n : ℝ) ^ polyD := by
          rw [abs_le]
          have hB1inv : 0 ≤ B₁⁻¹ * onScaleRankHeight j.val :=
            mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hB₁)) (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
          exact ⟨by nlinarith only [hLoc.1, hRank, hT2_le_pow, hB₁], by nlinarith only [hLoc.2, hT2_le_pow, hB1inv, hB₁]⟩
        rw [abs_div, abs_of_pos hdPos]
        exact (div_le_self (abs_nonneg _) hd1).trans hAbsY
      have hM_end_le : max (max |x_Y 0| |x_Y (Fin.last N_b)|) (max |y_Y 0| |y_Y (Fin.last N_b)|) ≤ 2 * B₁ * (n : ℝ) ^ polyD :=
        max_le (max_le (hAbsEnd 0 a_w (mem_insert _ _)) (hAbsEnd (Fin.last N_b) a_w (mem_insert _ _)))
          (max_le (hAbsEnd 0 b_w (mem_insert_of_mem _ (mem_singleton _))) (hAbsEnd (Fin.last N_b) b_w (mem_insert_of_mem _ (mem_singleton _))))
      have hNormF : ‖f_Y‖ ≤ 2 * B₁ * (n : ℝ) ^ polyD := by
        rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg two_pos.le (zero_le_one.trans hB₁)) (pow_nonneg hnR.le _))]
        intro u
        let s := physicalTime a_w b_w u
        have hs2 : s ∈ onScaleInterval n 2 := by
          dsimp only [s, onScaleInterval]; rw [physicalTime_apply]; dsimp only [a_w, b_w]
          constructor <;> nlinarith only [u.2.1, u.2.2, hTn]
        have hs4 : s ∈ onScaleInterval n 4 := ⟨by linarith only [hs2.1, hTn], by linarith only [hs2.2, hTn]⟩
        have hUp : Y (N_b + 1) s ≤ 2 * B₁ * (n : ℝ) ^ polyD := by
          have h1 := hYgood.1.2.2 s hs2
          nlinarith only [h1, hT2_le_pow, hB₁, pow_nonneg hnR.le polyD]
        have hLo : -(2 * B₁ * (n : ℝ) ^ polyD) ≤ Y (N_b + 1) s := by
          have hAnti : Antitone (fun j : ℕ => Y j s) := antitone_nat_of_succ_le fun j => (hOrd j s).le
          have hMon : Y N_out s ≤ Y (N_b + 1) s := hAnti hNb1_lt_Nout.le
          have hBot := (hYgood.1.1.2.1 s hs4).1
          have hBAleB1 : B_A ≤ B₁ := (le_self_pow₀ hBA1 (by decide : 3 ≠ 0)).trans (by dsimp only [B₁]; linarith only [one_le_pow₀ (n := 3) hBA1])
          have hRN := hRank_le_pow N_out le_rfl
          nlinarith only [hMon, hBot, hBAleB1, hRN, hT2_le_pow, hBA1, pow_nonneg hnR.le polyD]
        have hAbsF : |Y (N_b + 1) s| ≤ 2 * B₁ * (n : ℝ) ^ polyD := abs_le.mpr ⟨hLo, hUp⟩
        change |d⁻¹ * Y (N_b + 1) s| ≤ _
        rw [← div_eq_inv_mul, abs_div, abs_of_pos hdPos]
        exact (div_le_self (abs_nonneg _) hd1).trans hAbsF
      have hNb_le_pow : (N_b : ℝ) ≤ (n : ℝ) ^ polyD :=
        (show (N_b : ℝ) ≤ (N_out : ℝ) by exact_mod_cast (by omega : N_b ≤ N_out)).trans hNout_le_pow
      have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ polyD := one_le_pow₀ hn1
      linarith only [hM_end_le, hNormF, hNb_le_pow, h1_le_pow]
    let S_mom : ℝ := (4 * B₁ + 10) * (n : ℝ) ^ polyD
    let K_wall : ℝ := K_mom_wall * S_mom ^ 2
    let K_free : ℝ := K_mom_free * S_mom ^ 2
    have hL2_wall : ∀ i : Fin (5 * (m + 1)),
        MemLp (fun p : Block N_b => p ⟨i.val, by omega⟩ τ) 2 κ_u ∧
        (∫ p : Block N_b, (p ⟨i.val, by omega⟩ τ) ^ 2 ∂κ_u) ≤ K_wall := by
      intro i
      obtain ⟨hMem, hInt⟩ := hWallL2 hx_Y hy_Y f_Y hP_pos ⟨i.val, by omega⟩ τ
      refine ⟨hMem, hInt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hEndFloorBound 2) hKmomW.le)⟩
      have hMnn : 0 ≤ max (max |x_Y 0| |x_Y (Fin.last N_b)|) (max |y_Y 0| |y_Y (Fin.last N_b)|) :=
        (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
      linarith only [hMnn, norm_nonneg f_Y, Nat.cast_nonneg (α := ℝ) N_b]
    have hL2_free : ∀ i : Fin (5 * (m + 1)),
        MemLp (fun p : Block N_b => p ⟨i.val, by omega⟩ τ) 2 (freeOrderedBridgeMeasure x_Y y_Y) ∧
        (∫ p : Block N_b, (p ⟨i.val, by omega⟩ τ) ^ 2 ∂freeOrderedBridgeMeasure x_Y y_Y) ≤ K_free := by
      intro i
      obtain ⟨hMem, hInt⟩ := hFreeL2 hx_Y hy_Y ⟨i.val, by omega⟩ τ
      refine ⟨hMem, hInt.trans (mul_le_mul_of_nonneg_left ?_ hKmomF.le)⟩
      let M_end := max (max |x_Y 0| |x_Y (Fin.last N_b)|) (max |y_Y 0| |y_Y (Fin.last N_b)|)
      have hMnn : 0 ≤ M_end := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
      have hSq1 : M_end ^ 2 + (N_b : ℝ) + 1 ≤ (M_end + ‖f_Y‖ + (N_b : ℝ) + 1) ^ 2 := by
        nlinarith only [hMnn, norm_nonneg f_Y, Nat.cast_nonneg (α := ℝ) N_b]
      exact hSq1.trans (pow_le_pow_left₀ (by linarith only [hMnn, norm_nonneg f_Y, Nat.cast_nonneg (α := ℝ) N_b]) hEndFloorBound 2)
    -- (c) Shifted Proposition 11.2 (`x'_Y = x_Y - δ_shift`, `y'_Y = y_Y - δ_shift`)!
    let δ_shift : ℝ := (B₁ / 2) / scale
    have hδScale : scale * δ_shift = B₁ / 2 := mul_div_cancel₀ _ hScalePos.ne'
    let x'_Y (j : Fin (m_fb + 2)) := x_Y j + (-δ_shift)
    let y'_Y (j : Fin (m_fb + 2)) := y_Y j + (-δ_shift)
    have hx'_Y : StrictAnti x'_Y := fun _ _ h => add_lt_add_left (hx_Y h) _
    have hy'_Y : StrictAnti y'_Y := fun _ _ h => add_lt_add_left (hy_Y h) _
    have hEndShift (s : ℝ) (hs : s ∈ onScaleEndpoints n 2) (j : Fin (m_fb + 2)) :
        scale * (Y j.val s / d + (-δ_shift)) ∈
          Icc (-B_fb - B_fb * (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ))
            (B_fb - (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) / B_fb) ∧
        scale * (Y j.val s / d + (-δ_shift)) ∈ Icc (-4 * B_fb * L_6) 0 := by
      have hLoc := hYgood.1.2.1 j.val j.isLt s hs
      have hVal : scale * (Y j.val s / d) = Y j.val s / (2 * T_n ^ 2) := by
        rw [hScaleEq, ← div_eq_inv_mul]; exact tallBridge_normalized_endpoint hnPos (Y j.val s)
      have hR_eq : onScaleRankHeight j.val / T_n ^ 2 = (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [onScaleRankHeight, onScaleTime_sq, Real.div_rpow (add_nonneg (Nat.cast_nonneg _) zero_le_one) hnR.le]
      have h2T2 : 0 < 2 * T_n ^ 2 := mul_pos two_pos (sq_pos_of_pos hTn)
      have hLo := (div_le_div_iff_of_pos_right h2T2).mpr hLoc.1
      have hHi := (div_le_div_iff_of_pos_right h2T2).mpr hLoc.2
      have hTnNe : onScaleTime n ≠ 0 := hTn.ne'
      have hLo' : -B₁ / 2 * (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) - B₁ / 2 ≤ Y j.val s / (2 * T_n ^ 2) :=
        (le_of_eq (by rw [← hR_eq]; dsimp only [T_n]; field_simp [hTnNe])).trans hLo
      have hHi' : Y j.val s / (2 * T_n ^ 2) ≤ B₁ / 2 - (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) / (2 * B₁) :=
        hHi.trans (le_of_eq (by rw [← hR_eq]; dsimp only [T_n]; field_simp [hTnNe, (zero_lt_one.trans_le hB₁).ne']))
      rw [show scale * (Y j.val s / d + (-δ_shift)) = Y j.val s / (2 * T_n ^ 2) - B₁ / 2 by
        rw [mul_add, hVal, mul_neg, hδScale]; ring]
      have hRnn : 0 ≤ (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hnR.le) _
      have hRleL6 : (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) ≤ L_6 := by
        have h1 : ((j.val : ℝ) + 1) / (n : ℝ) ≤ L_6 ^ (3 / 2 : ℝ) := by
          rw [div_le_iff₀ hnR, ← hn6_count, ← Nat.cast_add_one]
          exact_mod_cast (show j.val + 1 ≤ n_6 by omega)
        refine (Real.rpow_le_rpow (div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hnR.le) h1 (by norm_num)).trans_eq ?_
        rw [← Real.rpow_mul (zero_le_one.trans hL6_ge1)]; norm_num
      have hDivMono : (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) / B_fb ≤
          (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) / (2 * B₁) :=
        div_le_div_of_nonneg_left hRnn (mul_pos two_pos (zero_lt_one.trans_le hB₁)) hBfb2B₁
      have hDivNN : 0 ≤ (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) / (2 * B₁) :=
        div_nonneg hRnn (mul_pos two_pos (zero_lt_one.trans_le hB₁)).le
      exact ⟨⟨by nlinarith only [hLo', hBfb2B₁, hB₁, hRnn], by nlinarith only [hHi', hDivMono, hBfb5]⟩,
        ⟨by nlinarith only [hLo', hRleL6, hL6_ge1, hBfb2B₁, hB₁], by linarith only [hHi', hDivNN]⟩⟩
    have hmfb_le_kD : ((m_fb + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (polyD : ℝ) := by
      rw [Real.rpow_natCast, hmfb_eq]; exact (show (n_6 : ℝ) ≤ (N_out : ℝ) by exact_mod_cast hn6_le_Nout).trans hNout_le_pow
    have hL6_le_m2 : L_6 ≤ ((m_fb + 2 : ℕ) : ℝ) := by
      rw [hmfb_eq, hn6_count]
      exact (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL6_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2) :
        L_6 ≤ L_6 ^ (3 / 2 : ℝ)).trans (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hL6_ge1) _) hn1)
    have hL6_asp : ((m_fb + 2 : ℕ) : ℝ) / (n : ℝ) = L_6 ^ (3 / 2 : ℝ) := by
      rw [hmfb_eq, hn6_count, mul_div_cancel_right₀ _ hnR.ne']
    obtain ⟨A_src, G_fb_sh, _hAmeas, hGfb_sh_meas, _hAmono, _hνmeas, _hρmeas, hνProps, _hAsupp, hBrack_sh, hReg_sh, hGfb_sh_fail⟩ :=
      hProp112 n hnKfb m_fb (by omega) hmfb_le_kD L_6 hL6_ge1 hL6_le_m2 hL6_asp 3 le_rfl
        hx'_Y hy'_Y
        (fun j => ⟨(hEndShift a_w (mem_insert _ _) j).1, (hEndShift b_w (mem_insert_of_mem _ (mem_singleton _)) j).1⟩)
        (fun j => ⟨(hEndShift a_w (mem_insert _ _) j).2, (hEndShift b_w (mem_insert_of_mem _ (mem_singleton _)) j).2⟩)
        τ hτPos hτLt1 hτLo hτHi
    let S_sh : Block N_b → Block N_b := unitBlockChordShift (n := m_fb + 2) (unitChord (-δ_shift) (-δ_shift))
    let G_fb : Set (Block N_b) := S_sh ⁻¹' G_fb_sh
    have hGfb_meas : MeasurableSet G_fb := (continuous_unitBlockChordShift _).measurable hGfb_sh_meas
    have hGfb_fail : freeOrderedBridgeMeasure x_Y y_Y G_fbᶜ ≤
        ENNReal.ofReal (F_fb * Real.exp (-c_fb * Real.log (n : ℝ) ^ 2)) := by
      have hPre : freeOrderedBridgeMeasure x_Y y_Y G_fbᶜ = freeOrderedBridgeMeasure x'_Y y'_Y G_fb_shᶜ := by
        rw [← freeOrderedBridgeMeasure_map_chordShift x_Y y_Y (-δ_shift) (-δ_shift),
          Measure.map_apply (continuous_unitBlockChordShift _).measurable hGfb_sh_meas.compl]; rfl
      rw [hPre]
      refine hGfb_sh_fail.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hFfb.le))
      have hSqLe := pow_le_pow_left₀ (Real.log_nonneg hn1)
        (Real.log_le_log hnR (show (n : ℝ) ≤ ((m_fb + 2 : ℕ) : ℝ) by exact_mod_cast (by omega : n ≤ m_fb + 2))) 2
      nlinarith only [hSqLe, hcfb]
    -- (d) Pointwise deterministic implication `G_gap_u × G_fb + (e / 2)-closeness ⟹ H_approx_u`!
    have hImply : ∀ p_wall p_free : Block N_b,
        p_wall ∈ G_gap_u → p_free ∈ G_fb →
        (∀ i : Fin (5 * (m + 1)),
          |c_scale * p_wall ⟨i.val, by omega⟩ τ - c_scale * p_free ⟨i.val, by omega⟩ τ| ≤ e / 2) →
        p_wall ∈ H_approx_u := by
      intro p_wall p_free hpGap hpFree hClose
      let p' : Block N_b := S_sh p_free
      have hp' : p' ∈ G_fb_sh := hpFree
      have hShiftVal (j : Fin (N_b + 1)) : c_scale * p_free j τ = q_A * (2 * (scale * p' j τ) + B₁) := by
        have hp'eq : p' j τ = p_free j τ - δ_shift := by
          simp only [p', S_sh, unitBlockChordShift, ContinuousMap.add_apply, unitChord_apply]
          ring
        rw [hp'eq, hCscaleEq]
        have hAlg : q_A * (2 * (scale * (p_free j τ - δ_shift)) + B₁) =
            2 * q_A * scale * p_free j τ + q_A * (B₁ - 2 * (scale * δ_shift)) := by ring
        rw [hAlg, hδScale]; ring
      let hMass_fb : 0 < ((m_fb + 2 : ℕ) : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hnR
      let hTime_fb : 0 < (τ : ℝ) * (1 - (τ : ℝ)) := mul_pos hτPos (sub_pos.mpr hτLt1)
      let ν_p := semicircleFreeConvolutionMeasure
        ((((m_fb + 2 : ℕ) : ℝ) / (n : ℝ)).toNNReal • (dysonEmpiricalLaw (A_src p') : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A_src p') hMass_fb) hTime_fb
      let ρ_p := randomEmpiricalConvolutionProfile A_src hMass_fb hTime_fb p'
      let γ₀ : ℝ → ℝ := upperTailQuantile (fun s => ν_p.real (Ici s))
      let pad_p := ⌊Real.log ((m_fb + 2 : ℕ) : ℝ) ^ 6⌋₊
      let δ_p : ℝ := ((m_fb + 2 : ℕ) : ℝ) ^ (-(3 : ℝ))
      obtain ⟨_hInt_p, hDens_p, hFin_p, hMass_p, _hρnn_p⟩ := hνProps p'
      letI : IsFiniteMeasure ν_p := hFin_p
      obtain ⟨hLoc_p, _hρUp_p, hSupp_p, hNeg_p, _hRight_p⟩ := hReg_sh p' hp'
      have hSuppMeas : ν_p (Icc (-R_fb * L_6) (R_fb * L_6 ^ (3 / 4 : ℝ)))ᶜ = 0 :=
        density_support_zero hDens_p hSupp_p
      have hMassPos : 0 < ν_p.real univ := by rw [hMass_p]; exact hMass_fb
      have hMassGe5 : (5 : ℝ) ≤ ν_p.real univ := by
        rw [hMass_p, hmfb_eq, le_div_iff₀ hnR]
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (show ((5 * n : ℕ) : ℝ) ≤ (n_6 : ℝ) by exact_mod_cast hn6_ge_5n)
      have hAntiIcc : AntitoneOn γ₀ (Icc (1 / 8 : ℝ) 5) :=
        (upperTailQuantile_antitoneOn_Ioo hSuppMeas hMassPos).mono fun z hz =>
          ⟨by linarith only [hz.1], hz.2.trans_lt (by
            have h5lt : (5 : ℝ) < (n_6 : ℝ) / (n : ℝ) := by
              rw [lt_div_iff₀ hnR, hn6_count]
              have hL10 : (10 : ℝ) ≤ L_6 ^ (3 / 2 : ℝ) :=
                (by exact_mod_cast (show 10 ≤ n by omega) : (10 : ℝ) ≤ (n : ℝ)).trans (hL6_ge_n.trans
                  (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL6_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)))
              nlinarith only [hL10, hnR]
            rwa [hMass_p, hmfb_eq])⟩
      -- Real midrank brackets from `hBrack_sh`:
      have hMid := (finiteClassicalLocation_brackets_iff_real_midrank (Nat.succ_pos _) hnPos hMass_p
        (fun j : Fin (m_fb + 2) => scale * p' j τ) δ_p).mp (hBrack_sh p' hp')
      have hPadLe_p : (pad_p : ℝ) ≤ (n : ℝ) / 32 := by
        dsimp only [pad_p]; rw [hmfb_eq]; exact hPadLe
      have hPadPlusW : ((pad_p : ℝ) + 1) / (n : ℝ) ≤ w := by
        dsimp only [w]
        apply div_le_div_of_nonneg_right _ hnR.le
        have h1 : (pad_p : ℝ) ≤ ((polyD : ℝ) * Real.log (n : ℝ)) ^ 6 := by
          dsimp only [pad_p]; rw [hmfb_eq]
          exact (Nat.floor_le (pow_nonneg (Real.log_nonneg (by exact_mod_cast (hnPos.trans_le hn6_ge_n))) _)).trans
            (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (hnPos.trans_le hn6_ge_n))) hLogN6 6)
        have h2 : (polyD : ℝ) ^ 6 + 1 ≤ H_shift ^ 6 := by
          have hStep : (polyD : ℝ) + 1 ≤ H_shift := by dsimp only [H_shift]; linarith
          have hBin : (polyD : ℝ) ^ 6 + 1 ≤ ((polyD : ℝ) + 1) ^ 6 := by
            have hD0 : (0 : ℝ) ≤ (polyD : ℝ) := hDpolyPos.le
            nlinarith only [hD0, pow_nonneg hD0 2, pow_nonneg hD0 3, pow_nonneg hD0 4, pow_nonneg hD0 5]
          exact hBin.trans (pow_le_pow_left₀ (by linarith only [hDpolyPos]) hStep 6)
        rw [mul_pow] at h1 ⊢
        have hL6_1 : 1 ≤ Real.log (n : ℝ) ^ 6 := one_le_pow₀ hLog1
        nlinarith only [h1, h2, hL6_1]
      have hδp_le : δ_p ≤ 1 / (n : ℝ) ^ 2 := by
        dsimp only [δ_p]; rw [hmfb_eq]
        have h1 : (n_6 : ℝ) ^ (-(3 : ℝ)) ≤ (n : ℝ) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hnR (by exact_mod_cast hn6_ge_n) (by norm_num)
        have h2 : (n : ℝ) ^ (-(3 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        refine (h1.trans h2).trans_eq ?_
        rw [Real.rpow_neg hnR.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      have h2qδ_le : 2 * q_A * δ_p ≤ e / 2 := by
        have h1 : δ_p ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
          dsimp only [δ_p]; rw [hmfb_eq]
          exact Real.rpow_le_rpow_of_nonpos hnR (by exact_mod_cast hn6_ge_n) (by norm_num)
        have h2 : (n : ℝ) ^ (-(3 : ℝ)) = 1 / ((n : ℝ) * (n : ℝ) ^ 2) := by
          rw [Real.rpow_neg hnR.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]; ring
        have hDe4q : 4 * q_A ≤ D_e := le_max_left _ _
        have h2q : 2 * q_A ≤ D_e / 2 := by linarith only [hDe4q]
        calc
          2 * q_A * δ_p ≤ (D_e / 2) * (1 / ((n : ℝ) * (n : ℝ) ^ 2)) :=
            mul_le_mul h2q (h1.trans_eq h2) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith only [hDePos])
          _ ≤ (D_e / 2) * (1 / (n : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith only [hDePos])
            apply one_div_le_one_div_of_le (sq_pos_of_pos hnR)
            nlinarith only [hn1, sq_nonneg (n : ℝ)]
          _ = e / 2 := by dsimp only [e]; ring
      have hw0 : 0 ≤ w := div_nonneg (pow_nonneg (mul_nonneg hHshiftPos.le (Real.log_nonneg hn1)) 6) hnR.le
      -- Depth bound `γ₀ y ∈ Ioo (-D_depth) D_depth` for `y ∈ Icc (1/4) 4`:
      have hDepth : ∀ y ∈ Icc (1 / 4 : ℝ) 4, γ₀ y ∈ Ioo (-D_depth) D_depth := by
        have hLoIdx : pad_p + 1 ≤ ⌈(1 / 8 : ℝ) * (n : ℝ)⌉₊ := by
          have h1 : (pad_p : ℝ) + 1 ≤ (1 / 8 : ℝ) * (n : ℝ) := by
            have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
            linarith only [hPadLe_p, h100]
          exact Nat.cast_le.mp ((by push_cast; exact h1 : ((pad_p + 1 : ℕ) : ℝ) ≤ _).trans (Nat.le_ceil _))
        let j_lo := ⌈(1 / 8 : ℝ) * (n : ℝ)⌉₊
        have hjloPos : 0 < j_lo := by omega
        have hjloLt : j_lo - 1 < m_fb + 2 := by
          have h1 : (j_lo : ℝ) < (1 / 8 : ℝ) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hnR.le)
          have h2 : (j_lo : ℝ) < (n : ℝ) := by
            have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
            linarith only [h1, h100]
          have h3 : j_lo < n := by exact_mod_cast h2
          omega
        have hMidLo : (((j_lo - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ hnR, Nat.cast_sub hjloPos, Nat.cast_one]
          have h1 := (Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hnR.le)).le
          have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
          dsimp only [j_lo]; linarith only [h1, h100]
        have hγTop : γ₀ (1 / 4 : ℝ) < D_depth := by
          have hA1 := upperTailQuantile_antitoneOn_Ioo hSuppMeas hMassPos
            (show (((j_lo - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ) ∈ Ioo 0 (ν_p.real univ) from
              ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) hnR, hMidLo.trans_lt (by linarith only [hMassGe5])⟩)
            (show (1 / 4 : ℝ) ∈ Ioo 0 (ν_p.real univ) from ⟨by norm_num, by linarith only [hMassGe5]⟩)
            hMidLo
          have hEq : finiteClassicalLocation ν_p (m_fb + 2) (j_lo : ℤ) =
              ((γ₀ ((((j_lo - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) : ℝ) : EReal) := by
            have hNat := finiteClassicalLocation_nat_midrank (Nat.succ_pos _) hnPos hMass_p (j_lo - 1) hjloLt
            rwa [show ((j_lo - 1 : ℕ) : ℤ) + 1 = (j_lo : ℤ) by omega] at hNat
          have hUp := (hLoc_p (j_lo : ℤ) (by exact_mod_cast hLoIdx) (by omega)).2
          rw [hEq, EReal.coe_le_coe_iff] at hUp
          have hRnn : 0 ≤ R_fb⁻¹ * ((j_lo : ℝ) / (n : ℝ)) ^ (2 / 3 : ℝ) :=
            mul_nonneg (inv_nonneg.mpr (by linarith only [hRfb])) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hnR.le) _)
          have hUp' : γ₀ ((((j_lo - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) ≤ R_fb := by
            simp only [Int.cast_natCast] at hUp; linarith only [hUp, hRnn]
          exact (hA1.trans hUp').trans_lt (by dsimp only [D_depth]; linarith only [hRfb])
        have hγBot : -D_depth < γ₀ 4 := by
          let j_hi := 4 * n + 1
          have hPadLeN : pad_p ≤ n := (Nat.cast_le (α := ℝ)).mp (by linarith only [hPadLe_p, hnR])
          have hjhiLo : pad_p + 1 ≤ j_hi := by dsimp only [j_hi]; omega
          have hjhiLt : j_hi - 1 < m_fb + 2 := by dsimp only [j_hi]; omega
          have hMidHi : (4 : ℝ) ≤ (((j_hi - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ) := by
            rw [le_div_iff₀ hnR, show j_hi - 1 = 4 * n by dsimp only [j_hi]; omega]
            push_cast; linarith
          have hMidHiLt : (((j_hi - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ) < ν_p.real univ := by
            rw [div_lt_iff₀ hnR, show j_hi - 1 = 4 * n by dsimp only [j_hi]; omega]
            push_cast
            have h1 : (4 * (n : ℝ) + 1 / 2) < 5 * (n : ℝ) := by
              have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
              linarith only [h100]
            exact h1.trans_le (mul_le_mul_of_nonneg_right hMassGe5 hnR.le)
          have hA2 := upperTailQuantile_antitoneOn_Ioo hSuppMeas hMassPos
            (show (4 : ℝ) ∈ Ioo 0 (ν_p.real univ) from ⟨by norm_num, by linarith only [hMassGe5]⟩)
            (show (((j_hi - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ) ∈ Ioo 0 (ν_p.real univ) from ⟨by linarith only [hMidHi], hMidHiLt⟩)
            hMidHi
          have hEq : finiteClassicalLocation ν_p (m_fb + 2) (j_hi : ℤ) =
              ((γ₀ ((((j_hi - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) : ℝ) : EReal) := by
            have hNat := finiteClassicalLocation_nat_midrank (Nat.succ_pos _) hnPos hMass_p (j_hi - 1) hjhiLt
            rwa [show ((j_hi - 1 : ℕ) : ℤ) + 1 = (j_hi : ℤ) by omega] at hNat
          have hDn := (hLoc_p (j_hi : ℤ) (by exact_mod_cast hjhiLo) (by omega)).1
          rw [hEq, EReal.coe_le_coe_iff] at hDn
          simp only [Int.cast_natCast] at hDn
          have hRatioLe : (j_hi : ℝ) / (n : ℝ) ≤ 5 := by
            rw [div_le_iff₀ hnR]; dsimp only [j_hi]; push_cast; linarith only [hn1]
          have h5Pow : ((j_hi : ℝ) / (n : ℝ)) ^ (2 / 3 : ℝ) ≤ 4 := by
            refine (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hnR.le) hRatioLe (by norm_num)).trans ?_
            have h3 : ((5 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (4 : ℝ) ^ 3 := by
              rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num) h3
          have hLowB : -5 * R_fb ≤ γ₀ ((((j_hi - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) := by
            nlinarith only [hDn, h5Pow, hRfb]
          exact (by dsimp only [D_depth]; linarith only [hRfb] : -D_depth < -5 * R_fb).trans_le (hLowB.trans hA2)
        intro y hy
        exact ⟨hγBot.trans_le (hAntiIcc ⟨by linarith only [hy.1], by linarith only [hy.2]⟩ ⟨by norm_num, by norm_num⟩ hy.2),
          (hAntiIcc ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hy.1], by linarith only [hy.2]⟩ hy.1).trans_lt hγTop⟩
      -- Coarse slope bound on `γ₀` via `hCoarseSlope`!
      let x_scaled (r : Fin (5 * (m + 1))) : ℝ := (c_scale * p_wall ⟨r.val, by omega⟩ τ / q_A - B₁) / 2
      have hCoarse : ∀ u ∈ Icc (1 / 4 : ℝ) 4, ∀ v ∈ Icc (1 / 4 : ℝ) 4,
          (Real.log (n : ℝ)) ^ 50 / (n : ℝ) ≤ |v - u| → |γ₀ v - γ₀ u| ≤ W_slope * |v - u| := by
        have hGapX : ∀ (i j : Fin (5 * (m + 1))), i < j →
            x_scaled i - x_scaled j ≤
              R_gap * ((((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) - (((i.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ)) +
              (Real.log (N_out : ℝ)) ^ 25 / (n : ℝ) * ((((i.val : ℝ) + 1) / (n : ℝ)) ^ (-(1 / 3 : ℝ))) := by
          intro i j hij
          have hG := hpGap i j hij
          have hDiffEq : x_scaled i - x_scaled j =
              (c_scale * p_wall ⟨i.val, by omega⟩ τ - c_scale * p_wall ⟨j.val, by omega⟩ τ) / (2 * q_A) := by
            dsimp only [x_scaled]; field_simp [hqAPos.ne']; ring
          rw [hDiffEq]
          have h2q1 : 1 ≤ 2 * q_A := by linarith only [hqA1]
          have hRHSnn : 0 ≤ R_gap * ((((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) - (((i.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ)) +
              (Real.log (N_out : ℝ)) ^ 25 / (n : ℝ) * ((((i.val : ℝ) + 1) / (n : ℝ)) ^ (-(1 / 3 : ℝ))) := by
            have hMono : (((i.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) ≤ (((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hnR.le)
                (div_le_div_of_nonneg_right (by linarith only [show (i.val : ℝ) < (j.val : ℝ) by exact_mod_cast hij]) hnR.le) (by norm_num)
            exact add_nonneg (mul_nonneg (by linarith only [hRgap2]) (sub_nonneg.mpr hMono))
              (mul_nonneg (div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (polyTallRank_pos hnPos))) _) hnR.le)
                (Real.rpow_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hnR.le) _))
          exact ((div_le_div_iff_of_pos_right (mul_pos two_pos hqAPos)).mpr hG).trans (div_le_self hRHSnn h2q1)
        have hRankX : ∀ j : Fin (5 * (m + 1)), 1 / 8 ≤ ((j.val : ℝ) + 1) / (n : ℝ) →
            γ₀ (((j.val : ℝ) + 1) / (n : ℝ) + w) - D₀_slope / (n : ℝ) ^ 2 ≤ x_scaled j ∧
            x_scaled j ≤ γ₀ (((j.val : ℝ) + 1) / (n : ℝ) - w) + D₀_slope / (n : ℝ) ^ 2 := by
          intro j hj
          have hNearJ : |x_scaled j - scale * p' ⟨j.val, by omega⟩ τ| ≤ e / 2 := by
            have hEq : x_scaled j - scale * p' ⟨j.val, by omega⟩ τ =
                (c_scale * p_wall ⟨j.val, by omega⟩ τ - c_scale * p_free ⟨j.val, by omega⟩ τ) / (2 * q_A) := by
              rw [hShiftVal ⟨j.val, by omega⟩]; dsimp only [x_scaled]; field_simp [hqAPos.ne']; ring
            rw [hEq, abs_div, abs_of_pos (mul_pos two_pos hqAPos)]
            exact ((div_le_div_iff_of_pos_right (mul_pos two_pos hqAPos)).mpr (hClose j)).trans
              (div_le_self (half_pos hePos).le (by linarith only [hqA1]))
          have hPadLt : j.val + pad_p < m_fb + 2 := by
            have h1 : ((j.val + pad_p : ℕ) : ℝ) < 5 * (n : ℝ) + (n : ℝ) / 32 := by
              have hjLt : (j.val : ℝ) < 5 * (n : ℝ) := by exact_mod_cast j.isLt
              push_cast; linarith only [hjLt, hPadLe_p]
            have h2 : 5 * (n : ℝ) + (n : ℝ) / 32 < (n_6 : ℝ) := by
              rw [hn6_count]
              have hL10 : (10 : ℝ) ≤ L_6 ^ (3 / 2 : ℝ) :=
                (by exact_mod_cast (show 10 ≤ n by omega) : (10 : ℝ) ≤ (n : ℝ)).trans (hL6_ge_n.trans
                  (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL6_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)))
              nlinarith only [hL10, hnR]
            have h3 : j.val + pad_p < n_6 := by exact_mod_cast (h1.trans h2)
            omega
          have hPadLeJ : pad_p ≤ j.val := by
            have h1 : (1 / 8 : ℝ) * (n : ℝ) ≤ (j.val : ℝ) + 1 := (le_div_iff₀ hnR).mp hj
            have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
            have h2 : (pad_p : ℝ) ≤ (j.val : ℝ) := by linarith only [hPadLe_p, h1, h100]
            exact_mod_cast h2
          have hM := hMid ⟨j.val, by omega⟩
          have hM1 := hM.1 hPadLt
          have hM2 := hM.2 hPadLeJ
          have hUpArg : (((j.val + pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ) ≤ ((j.val : ℝ) + 1) / (n : ℝ) + w := by
            have hEq : (((j.val + pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ) = ((j.val : ℝ) + 1) / (n : ℝ) + ((pad_p : ℝ) - 1 / 2) / (n : ℝ) := by
              push_cast; field_simp [hnR.ne']; ring
            rw [hEq]; linarith only [hPadPlusW, div_le_div_of_nonneg_right (by linarith : (pad_p : ℝ) - 1 / 2 ≤ (pad_p : ℝ) + 1) hnR.le]
          have hLoArg : ((j.val : ℝ) + 1) / (n : ℝ) - w ≤ (((j.val - pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ) := by
            have hEq : (((j.val - pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ) = ((j.val : ℝ) + 1) / (n : ℝ) - ((pad_p : ℝ) + 1 / 2) / (n : ℝ) := by
              rw [Nat.cast_sub hPadLeJ]; field_simp [hnR.ne']; ring
            rw [hEq]; linarith only [hPadPlusW, div_le_div_of_nonneg_right (by linarith : (pad_p : ℝ) + 1 / 2 ≤ (pad_p : ℝ) + 1) hnR.le]
          have hWsmall : w ≤ 1 / 16 := hWsmall32.trans (by norm_num)
          have hArgLoPos : 0 < ((j.val : ℝ) + 1) / (n : ℝ) - w := by linarith only [hj, hWsmall]
          have hArgHiLt : ((j.val : ℝ) + 1) / (n : ℝ) + w < ν_p.real univ := by
            have h1 : ((j.val : ℝ) + 1) / (n : ℝ) ≤ 5 := by
              rw [div_le_iff₀ hnR, ← Nat.cast_add_one]
              exact_mod_cast (show j.val + 1 ≤ 5 * n by omega)
            have h5lt : (5 : ℝ) + 1 / 16 < ν_p.real univ := by
              rw [hMass_p, hmfb_eq, lt_div_iff₀ hnR, hn6_count]
              have hL10 : (10 : ℝ) ≤ L_6 ^ (3 / 2 : ℝ) :=
                (by exact_mod_cast (show 10 ≤ n by omega) : (10 : ℝ) ≤ (n : ℝ)).trans (hL6_ge_n.trans
                  (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL6_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)))
              nlinarith only [hL10, hnR]
            linarith only [h1, hWsmall, h5lt]
          have hQ1 : γ₀ (((j.val : ℝ) + 1) / (n : ℝ) + w) ≤ γ₀ ((((j.val + pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) :=
            upperTailQuantile_antitoneOn_Ioo hSuppMeas hMassPos
              ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) hnR, hUpArg.trans_lt hArgHiLt⟩
              ⟨by linarith only [hj, hw0], hArgHiLt⟩ hUpArg
          have hQ2 : γ₀ ((((j.val - pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) ≤ γ₀ (((j.val : ℝ) + 1) / (n : ℝ) - w) :=
            upperTailQuantile_antitoneOn_Ioo hSuppMeas hMassPos
              ⟨hArgLoPos, by linarith only [hw0, hArgHiLt]⟩
              ⟨hArgLoPos.trans_le hLoArg, (div_lt_iff₀ hnR).mpr (by
                have h1 : (((j.val - pad_p : ℕ) : ℝ) + 1 / 2) ≤ 5 * (n : ℝ) := by
                  rw [Nat.cast_sub hPadLeJ]
                  have hjLt : (j.val : ℝ) + 1 ≤ 5 * (n : ℝ) := by rw [← Nat.cast_add_one]; exact_mod_cast (show j.val + 1 ≤ 5 * n by omega)
                  linarith only [hjLt, Nat.cast_nonneg (α := ℝ) pad_p]
                have h5lt : (5 : ℝ) * (n : ℝ) < ν_p.real univ * (n : ℝ) := by
                  rw [hMass_p, hmfb_eq, div_mul_cancel₀ _ hnR.ne', hn6_count]
                  have hL10 : (10 : ℝ) ≤ L_6 ^ (3 / 2 : ℝ) :=
                    (by exact_mod_cast (show 10 ≤ n by omega) : (10 : ℝ) ≤ (n : ℝ)).trans (hL6_ge_n.trans
                      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL6_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)))
                  nlinarith only [hL10, hnR]
                exact h1.trans_lt h5lt)⟩ hLoArg
          have hErrSum : δ_p + e / 2 ≤ D₀_slope / (n : ℝ) ^ 2 := by
            have : D₀_slope / (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2 + e := by dsimp only [D₀_slope, e]; ring
            linarith only [hδp_le, hePos, this]
          have hN := abs_le.mp hNearJ
          exact ⟨by linarith only [hQ1, hM1, hN.1, hErrSum], by linarith only [hQ2, hM2, hN.2, hErrSum]⟩
        intro u hu v hv hSep
        rcases le_total u v with huv | hvu
        · rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hSep
          rw [abs_sub_comm (γ₀ v) (γ₀ u)]
          exact hCoarseSlope N_out (by omega) hLogNout x_scaled γ₀ hAntiIcc hGapX hRankX u v hu.1 hv.2 hSep
        · rw [abs_of_nonpos (sub_nonpos.mpr hvu), neg_sub] at hSep
          rw [abs_sub_comm v u]
          exact hCoarseSlope N_out (by omega) hLogNout x_scaled γ₀ hAntiIcc hGapX hRankX v u hv.1 hu.2 hSep
      -- Apply Stieltjes quantile smoothness `hQuantReg`!
      have hEpsPos : 0 < (Real.log (n : ℝ)) ^ 50 / (n : ℝ) := div_pos (pow_pos (zero_lt_one.trans_le hLog1) 50) hnR
      obtain ⟨hSm, hDer⟩ := hQuantReg A_src hMass_fb hTime_fb hτProd.1 hτProd.2 p' hNeg_p
        (lo := 1 / 4) (hi := 4) (ε := (Real.log (n : ℝ)) ^ 50 / (n : ℝ))
        (by norm_num) (by linarith only [hMassGe5]) hEpsPos (hEpsLe.trans (min_le_left _ _)) hDepth hCoarse
      have hSubIoo : Ioo (1 / 4 : ℝ) (7 / 2 : ℝ) ⊆ Ioo (1 / 4 : ℝ) (4 - (Real.log (n : ℝ)) ^ 50 / (n : ℝ)) :=
        fun z hz => ⟨hz.1, by linarith only [hz.2, hEpsLe.trans (min_le_right _ _)]⟩
      have hSm' : ContDiffOn ℝ ((50 : ℕ) + 1 : WithTop ℕ∞) γ₀ (Ioo (1 / 4 : ℝ) (7 / 2 : ℝ)) :=
        hSm.mono hSubIoo
      have hDer' : ∀ j ≤ 50, ∀ y ∈ Ioo (1 / 4 : ℝ) (7 / 2 : ℝ), |iteratedDeriv (j + 1) γ₀ y| ≤ C_quant :=
        fun j hj y hy => hDer j hj y (hSubIoo hy)
      have hBrackFree : ∀ i : Fin (m + 1),
          let j : Fin (5 * (m + 1)) := ⟨(m + 1) + i.val, by omega⟩
          let γ : ℝ → ℝ := fun z => q_A * (2 * γ₀ z + B₁)
          γ (1 + ((i.val : ℝ) + 1) / ((m : ℝ) + 1) + w) - e / 2 ≤ c_scale * p_free ⟨j.val, by omega⟩ τ ∧
          c_scale * p_free ⟨j.val, by omega⟩ τ ≤ γ (1 + ((i.val : ℝ) + 1) / ((m : ℝ) + 1) - w) + e / 2 := by
        intro i
        dsimp only
        let j : Fin (5 * (m + 1)) := ⟨(m + 1) + i.val, by omega⟩
        have hIdxEq : ((j.val : ℝ) + 1) / (n : ℝ) = 1 + ((i.val : ℝ) + 1) / ((m : ℝ) + 1) := by
          dsimp only [j, n]; push_cast; field_simp [hnR.ne']; ring
        have hjGe : (1 / 8 : ℝ) ≤ ((j.val : ℝ) + 1) / (n : ℝ) := by
          rw [hIdxEq]
          have hDivNN : 0 ≤ ((i.val : ℝ) + 1) / ((m : ℝ) + 1) :=
            div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          linarith only [hDivNN]
        have hPadLt : j.val + pad_p < m_fb + 2 := by
          have h1 : ((j.val + pad_p : ℕ) : ℝ) < 5 * (n : ℝ) + (n : ℝ) / 32 := by
            have hjLt : (j.val : ℝ) < 5 * (n : ℝ) := by exact_mod_cast j.isLt
            push_cast; linarith only [hjLt, hPadLe_p]
          have h2 : 5 * (n : ℝ) + (n : ℝ) / 32 < (n_6 : ℝ) := by
            rw [hn6_count]
            have hL10 : (10 : ℝ) ≤ L_6 ^ (3 / 2 : ℝ) :=
              (by exact_mod_cast (show 10 ≤ n by omega) : (10 : ℝ) ≤ (n : ℝ)).trans (hL6_ge_n.trans
                (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL6_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)))
            nlinarith only [hL10, hnR]
          have h3 : j.val + pad_p < n_6 := by exact_mod_cast (h1.trans h2)
          omega
        have hPadLeJ : pad_p ≤ j.val := by
          have h1 : (n : ℝ) ≤ (j.val : ℝ) := by dsimp only [j, n]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) i.val]
          have h2 : (pad_p : ℝ) ≤ (j.val : ℝ) := by linarith only [hPadLe_p, h1, hnR]
          exact_mod_cast h2
        have hM := hMid ⟨j.val, by omega⟩
        have hUpArg : (((j.val + pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ) ≤ ((j.val : ℝ) + 1) / (n : ℝ) + w := by
          have hEq : (((j.val + pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ) = ((j.val : ℝ) + 1) / (n : ℝ) + ((pad_p : ℝ) - 1 / 2) / (n : ℝ) := by
            push_cast; field_simp [hnR.ne']; ring
          rw [hEq]; linarith only [hPadPlusW, div_le_div_of_nonneg_right (by linarith : (pad_p : ℝ) - 1 / 2 ≤ (pad_p : ℝ) + 1) hnR.le]
        have hLoArg : ((j.val : ℝ) + 1) / (n : ℝ) - w ≤ (((j.val - pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ) := by
          have hEq : (((j.val - pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ) = ((j.val : ℝ) + 1) / (n : ℝ) - ((pad_p : ℝ) + 1 / 2) / (n : ℝ) := by
            rw [Nat.cast_sub hPadLeJ]; field_simp [hnR.ne']; ring
          rw [hEq]; linarith only [hPadPlusW, div_le_div_of_nonneg_right (by linarith : (pad_p : ℝ) + 1 / 2 ≤ (pad_p : ℝ) + 1) hnR.le]
        have hJle2 : ((j.val : ℝ) + 1) / (n : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hnR, ← Nat.cast_add_one]; dsimp only [j, n]; exact_mod_cast (show (m + 1) + i.val + 1 ≤ 2 * (m + 1) by omega)
        have hJge1 : (1 : ℝ) ≤ ((j.val : ℝ) + 1) / (n : ℝ) := by
          rw [le_div_iff₀ hnR, one_mul, ← Nat.cast_add_one]; dsimp only [j, n]; exact_mod_cast (show m + 1 ≤ (m + 1) + i.val + 1 by omega)
        have hWle : w ≤ 1 / 2 := hWsmall32.trans (by norm_num)
        have hQ1 : γ₀ (((j.val : ℝ) + 1) / (n : ℝ) + w) ≤ γ₀ ((((j.val + pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) :=
          upperTailQuantile_antitoneOn_Ioo hSuppMeas hMassPos
            ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) hnR, hUpArg.trans_lt (by linarith only [hJle2, hWle, hMassGe5])⟩
            ⟨by linarith only [hJge1, hw0], by linarith only [hJle2, hWle, hMassGe5]⟩ hUpArg
        have hQ2 : γ₀ ((((j.val - pad_p : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) ≤ γ₀ (((j.val : ℝ) + 1) / (n : ℝ) - w) :=
          upperTailQuantile_antitoneOn_Ioo hSuppMeas hMassPos
            ⟨by linarith only [hJge1, hWle], by linarith only [hJle2, hw0, hMassGe5]⟩
            ⟨(by linarith only [hJge1, hWle] : 0 < ((j.val : ℝ) + 1) / (n : ℝ) - w).trans_le hLoArg, (div_lt_iff₀ hnR).mpr (by
              rw [Nat.cast_sub hPadLeJ]
              have : (j.val : ℝ) + 1 ≤ 2 * (n : ℝ) := (div_le_iff₀ hnR).mp hJle2
              nlinarith only [this, Nat.cast_nonneg (α := ℝ) pad_p, hMassGe5, hnR])⟩ hLoArg
        rw [hShiftVal ⟨j.val, by omega⟩, ← hIdxEq]
        exact ⟨by nlinarith only [hQ1, hM.1 hPadLt, h2qδ_le, hqAPos],
          by nlinarith only [hQ2, hM.2 hPadLeJ, h2qδ_le, hqAPos]⟩
      have hApprox := hasSpatialQuantileApproximation_of_quantile_regularity hqA1 hCquant hePos hSm' hDer' hClose hBrackFree
      -- Upgrade constant `4 * q_A * C_quant ≤ C_out`!
      have hApproxOut : HasSpatialQuantileApproximation C_out w (e / 2) (e / 2)
          (fun i : Fin (m + 1) => c_scale * p_wall ⟨(m + 1) + i.val, by omega⟩ τ) := by
        rcases hApprox with ⟨y_r, γ_r, hS50, hDC, hF1, hCl, hL, hR⟩
        exact ⟨y_r, γ_r, hS50, fun k hk z hz => (hDC k hk z hz).trans hCout_quant,
          fun z hz => (hF1 z hz).trans hCout_quant, hCl, hL, hR⟩
      exact mem_spatialQuantileApproxBall_of_half hNb_2 hePos τ hApproxOut
    -- (e) Apply `wallBridge_coupling_failure_bound`!
    let S_near := finiteBridgeNearOrder (N_b + 1) ⌈(L_6 ^ ζ) ^ (3 / 2 : ℝ) * (n : ℝ)⌉₊
      ((T_n ^ 2 / d) * (L_6 ^ ζ) ^ (2 * (3 / 8 : ℝ) - 7 / 8))
    let e_approx : ℝ := q_A * (L_6 ^ ζ) ^ (2 * (3 / 8 : ℝ) - 7 / 8)
    have hSnear_meas : MeasurableSet S_near := (isClosed_finiteBridgeNearOrder ..).measurableSet
    have heApprox_nn : 0 ≤ e_approx := mul_nonneg hqAPos.le (Real.rpow_nonneg (Real.rpow_nonneg (zero_le_one.trans hL6_ge1) _) _)
    have hSmall : ∀ p ∈ S_near, ∀ i : Fin (5 * (m + 1)),
        c_scale * p.1 ⟨i.val, by omega⟩ τ - c_scale * p.2 ⟨i.val, by omega⟩ τ ≤ e_approx := by
      intro p hp i
      have h1 := hp ⟨i.val, by omega⟩ (lt_of_lt_of_le i.isLt hRet_ge_5n) τ
      have hMul := mul_le_mul_of_nonneg_left (show p.1 ⟨i.val, by omega⟩ τ - p.2 ⟨i.val, by omega⟩ τ ≤
        (T_n ^ 2 / d) * (L_6 ^ ζ) ^ (2 * (3 / 8 : ℝ) - 7 / 8) by linarith only [h1]) hcScalePos.le
      rw [← mul_sub]
      refine hMul.trans_eq ?_
      dsimp only [c_scale, e_approx]; field_simp [hdPos.ne', hTn.ne']
    have hFailBound := wallBridge_coupling_failure_bound hNb_5 hx_Y hy_Y f_Y hP_pos hcScalePos hePos heApprox_nn τ
      hL2_wall hL2_free ν_c hνL hνR hSnear_meas hSmall hHapprox_meas hGgap_meas hGfb_meas hImply
    -- Bound the right-hand side of `hFailBound` by `ENNReal.ofReal ((n : ℝ) ^ (-(200 : ℝ)))`!
    have hSfail_real : ν_c.toMeasure.real S_nearᶜ ≤
        (Λ * M_6 + C_cor) * Real.exp (-2 * c_min * (Real.log (n : ℝ)) ^ 2) := by
      have h1 : ν_c.toMeasure S_nearᶜ ≤
          ENNReal.ofReal ((Λ * M_6 + C_cor) * Real.exp (-2 * c_min * (Real.log (n : ℝ)) ^ 2)) := by
        have hΛCast : (3 : ℝ≥0∞) ^ (250 : ℕ) + 1 = ENNReal.ofReal Λ := by norm_num [Λ]
        have hExp1 : Real.exp (-(c_6 / 2) * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (-2 * c_min * (Real.log (n : ℝ)) ^ 2) :=
          Real.exp_le_exp.mpr (by have : c_min ≤ c_6 / 4 := (min_le_left _ _).trans (min_le_right _ _); nlinarith only [this, sq_nonneg (Real.log (n : ℝ))])
        have hExp2 : Real.exp (-(1 / 5) * ((N_b + 1 : ℕ) : ℝ)) ≤ Real.exp (-2 * c_min * (Real.log (n : ℝ)) ^ 2) := by
          rw [hNb_eq]
          refine (hRankExp n_6 hn6_ge_n).trans (Real.exp_le_exp.mpr ?_)
          have : c_min ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
          nlinarith only [this, sq_nonneg (Real.log (n : ℝ))]
        refine hνFail.trans ((add_le_add (mul_le_mul_right hUnitIce _) le_rfl).trans ?_)
        rw [hΛCast, ← ENNReal.ofReal_mul hΛPos.le,
          ← ENNReal.ofReal_add (mul_nonneg hΛPos.le (mul_nonneg hM6.le (Real.exp_nonneg _)))
            (mul_nonneg hCcor.le (Real.exp_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        have hA1 := mul_le_mul_of_nonneg_left hExp1 (mul_nonneg hΛPos.le hM6.le)
        have hA2 := mul_le_mul_of_nonneg_left hExp2 hCcor.le
        nlinarith only [hA1, hA2]
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (ENNReal.toReal_ofReal
        (mul_nonneg (add_nonneg (mul_nonneg hΛPos.le hM6.le) hCcor.le) (Real.exp_nonneg _))).le
    have hSqrtS : Real.sqrt (ν_c.toMeasure.real S_nearᶜ) ≤
        Real.sqrt (Λ * M_6 + C_cor) * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) := by
      refine (Real.sqrt_le_sqrt hSfail_real).trans_eq ?_
      rw [Real.sqrt_mul (add_nonneg (mul_nonneg hΛPos.le hM6.le) hCcor.le),
        show -2 * c_min * (Real.log (n : ℝ)) ^ 2 = (-c_min * (Real.log (n : ℝ)) ^ 2) + (-c_min * (Real.log (n : ℝ)) ^ 2) by ring,
        Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]
    have hcScale_le : c_scale ≤ 4 * q_A := by
      rw [hCscaleEq]
      have hSc1 : scale ≤ 1 := by
        dsimp only [scale]; simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      nlinarith only [hSc1, hqAPos]
    have hSqrtK : Real.sqrt (2 * c_scale ^ 2 * (K_wall + K_free)) ≤ Real.sqrt K_tot_coeff * (n : ℝ) ^ polyD := by
      have hK_le : 2 * c_scale ^ 2 * (K_wall + K_free) ≤ K_tot_coeff * ((n : ℝ) ^ polyD) ^ 2 := by
        have hcSq : c_scale ^ 2 ≤ (4 * q_A) ^ 2 := pow_le_pow_left₀ hcScalePos.le hcScale_le 2
        have hSumEq : K_wall + K_free = (K_mom_wall + K_mom_free) * (4 * B₁ + 10) ^ 2 * ((n : ℝ) ^ polyD) ^ 2 := by
          dsimp only [K_wall, K_free, S_mom]; ring
        rw [hSumEq]
        have hProd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcSq two_pos.le)
          (mul_nonneg (mul_nonneg (add_nonneg hKmomW.le hKmomF.le) (sq_nonneg (4 * B₁ + 10))) (sq_nonneg ((n : ℝ) ^ polyD)))
        dsimp only [K_tot_coeff]; linarith only [hProd]
      exact (Real.sqrt_le_sqrt hK_le).trans_eq (by
        rw [Real.sqrt_mul hKtotPos.le, Real.sqrt_sq (pow_nonneg hnR.le polyD)])
    have hTermApprox : ((5 * (m + 1) : ℕ) : ℝ) * (e_approx / (e / 2)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(200 : ℝ)) := by
      have hEq : ((5 * (m + 1) : ℕ) : ℝ) * (e_approx / (e / 2)) =
          (10 * q_A / D_e) * (n : ℝ) ^ 3 * (L_6 ^ ζ) ^ (2 * (3 / 8 : ℝ) - 7 / 8) := by
        dsimp only [n, e_approx, e]; push_cast; field_simp [hDePos.ne', hnR.ne']; ring
      rw [hEq]
      have h1 : (10 * q_A / D_e) * (n : ℝ) ^ 3 * (L_6 ^ ζ) ^ (2 * (3 / 8 : ℝ) - 7 / 8) ≤
          (n : ℝ) * (n : ℝ) ^ 3 * (n : ℝ) ^ (-(300 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hn10q (pow_nonneg hnR.le 3)) hErrApprox_le
          (Real.rpow_nonneg (Real.rpow_nonneg (zero_le_one.trans hL6_ge1) _) _) (mul_nonneg hnR.le (pow_nonneg hnR.le 3))
      refine h1.trans ?_
      have hEq2 : (n : ℝ) * (n : ℝ) ^ 3 * (n : ℝ) ^ (-(300 : ℝ)) = (n : ℝ) ^ (-(96 : ℝ)) * (n : ℝ) ^ (-(200 : ℝ)) := by
        rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_add hnR, ← Real.rpow_add hnR]
        exact congrArg (fun e : ℝ => (n : ℝ) ^ e) (by norm_num)
      rw [hEq2]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnR.le _)
      have hLe : (n : ℝ) ^ (-(96 : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      refine hLe.trans ?_
      rw [Real.rpow_neg_one]; exact (inv_le_comm₀ hnR (by norm_num)).mpr (by norm_num; exact_mod_cast (show 2 ≤ n by omega))
    have hExpPart : F_fb * Real.exp (-c_fb * (Real.log (n : ℝ)) ^ 2) +
        ((5 * (m + 1) : ℕ) : ℝ) * (Real.sqrt (ν_c.toMeasure.real S_nearᶜ) *
          Real.sqrt (2 * c_scale ^ 2 * (K_wall + K_free)) / (e / 2)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(200 : ℝ)) := by
      have hF1 : F_fb * Real.exp (-c_fb * (Real.log (n : ℝ)) ^ 2) ≤ F_fb * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have : c_min ≤ c_fb := (min_le_right _ _).trans (min_le_left _ _)
          nlinarith only [this, sq_nonneg (Real.log (n : ℝ))])) hFfb.le
      have hS2 : ((5 * (m + 1) : ℕ) : ℝ) * (Real.sqrt (ν_c.toMeasure.real S_nearᶜ) *
          Real.sqrt (2 * c_scale ^ 2 * (K_wall + K_free)) / (e / 2)) ≤
          ((10 / D_e) * (Real.sqrt (Λ * M_6 + C_cor) * Real.sqrt K_tot_coeff)) *
            (n : ℝ) ^ (polyD + 3) * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) := by
        have hEq : ((5 * (m + 1) : ℕ) : ℝ) * (Real.sqrt (ν_c.toMeasure.real S_nearᶜ) *
            Real.sqrt (2 * c_scale ^ 2 * (K_wall + K_free)) / (e / 2)) =
            (10 / D_e) * (n : ℝ) ^ 3 * (Real.sqrt (ν_c.toMeasure.real S_nearᶜ) *
              Real.sqrt (2 * c_scale ^ 2 * (K_wall + K_free))) := by
          dsimp only [n, e]; push_cast; field_simp [hDePos.ne', hnR.ne']; ring
        rw [hEq]
        have hProd := mul_le_mul hSqrtS hSqrtK (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
        have h3 := mul_le_mul_of_nonneg_left hProd
          (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 10) hDePos.le) (pow_nonneg hnR.le 3))
        refine h3.trans_eq ?_
        rw [pow_add]; ring
      have hF1' : F_fb * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) ≤
          F_fb * (n : ℝ) ^ (polyD + 3) * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) := by
        have := mul_le_mul_of_nonneg_left (one_le_pow₀ hn1 (n := polyD + 3)) hFfb.le
        nlinarith only [this, Real.exp_nonneg (-c_min * (Real.log (n : ℝ)) ^ 2)]
      have hComb : F_fb * Real.exp (-c_fb * (Real.log (n : ℝ)) ^ 2) +
          ((5 * (m + 1) : ℕ) : ℝ) * (Real.sqrt (ν_c.toMeasure.real S_nearᶜ) *
            Real.sqrt (2 * c_scale ^ 2 * (K_wall + K_free)) / (e / 2)) ≤
          K_err_sum * (n : ℝ) ^ (polyD + 3) * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) := by
        have hSumC : F_fb + (10 / D_e) * (Real.sqrt (Λ * M_6 + C_cor) * Real.sqrt K_tot_coeff) ≤ K_err_sum := by
          dsimp only [K_err_sum]; linarith only [hMbtr, hM6]
        have := mul_le_mul_of_nonneg_right hSumC (mul_nonneg (pow_nonneg hnR.le (polyD + 3)) (Real.exp_nonneg (-c_min * (Real.log (n : ℝ)) ^ 2)))
        linarith only [hF1, hF1', hS2, this]
      refine hComb.trans ?_
      have hSplit : (n : ℝ) ^ (polyD + 3) = (n : ℝ) ^ (polyD + 205) * (n : ℝ) ^ (-(202 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hnR]
        refine congr_arg ((n : ℝ) ^ ·) ?_; push_cast; ring
      rw [hSplit]
      have hRearr : K_err_sum * ((n : ℝ) ^ (polyD + 205) * (n : ℝ) ^ (-(202 : ℝ))) * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) =
          (K_err_sum * (n : ℝ) ^ (polyD + 205) * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2)) * (n : ℝ) ^ (-(202 : ℝ)) := by ring
      rw [hRearr]
      have hStep := mul_le_mul_of_nonneg_right hErrSmall (Real.rpow_nonneg hnR.le (-(202 : ℝ)))
      rw [one_mul] at hStep
      refine hStep.trans ?_
      have hEq2 : (n : ℝ) ^ (-(202 : ℝ)) = (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(200 : ℝ)) := by
        rw [← Real.rpow_add hnR]
        exact congrArg (fun e : ℝ => (n : ℝ) ^ e) (by norm_num)
      rw [hEq2]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnR.le _)
      have hLe : (n : ℝ) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      refine hLe.trans ?_
      rw [Real.rpow_neg_one]; exact (inv_le_comm₀ hnR (by norm_num)).mpr (by norm_num; exact_mod_cast (show 2 ≤ n by omega))
    refine hFailBound.trans ((add_le_add hGfb_fail le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hFfb.le (Real.exp_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (add_nonneg heApprox_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (half_pos hePos).le))]
    apply ENNReal.ofReal_le_ofReal
    have hDist : ((5 * (m + 1) : ℕ) : ℝ) *
        ((e_approx + Real.sqrt (ν_c.toMeasure.real S_nearᶜ) * Real.sqrt (2 * c_scale ^ 2 * (K_wall + K_free))) / (e / 2)) =
        ((5 * (m + 1) : ℕ) : ℝ) * (e_approx / (e / 2)) +
        ((5 * (m + 1) : ℕ) : ℝ) * (Real.sqrt (ν_c.toMeasure.real S_nearᶜ) * Real.sqrt (2 * c_scale ^ 2 * (K_wall + K_free)) / (e / 2)) := by
      ring
    linarith only [hDist, hTermApprox, hExpPart]
  -- 9. Integrate `hCondBound` over `E_good_cond`, pull back from `μ_A` to `μ`, and sum the 4 failures!
  have hGoodBlockProb : μ_A (E_good_cond ∩ extractBlock a_w b_w 0 N_b ⁻¹' BadBlock_phys) ≤
      ENNReal.ofReal ((n : ℝ) ^ (-(200 : ℝ))) := by
    rw [((hG_A.2.2 a_w b_w 0 N_b hab).2 BadBlock_phys hBadBlock_meas).2 E_good_cond hEgood_ext]
    refine (lintegral_mono_ae hCondBound).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one
  have hBTR_minus_Hin : μ_A (E_BTR_Y \ H_in_Y) ≤ ENNReal.ofReal (M_6 * Real.exp (-c_6 * (Real.log (n : ℝ)) ^ 2)) := by
    refine (measure_mono ?_).trans hIter6
    rintro Y ⟨hE, hNotH⟩
    refine ⟨hE, fun ⟨hComp, _⟩ => hNotH ?_⟩
    refine ⟨?_, ?_⟩
    · intro j hj s hs
      have hs4 : s ∈ onScaleInterval n 4 := by
        rcases (show s = -2 * T_n ∨ s = 2 * T_n by simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using hs)
          with rfl | rfl
        · exact ⟨by linarith only [hTn], by linarith only [hTn]⟩
        · exact ⟨by linarith only [hTn], by linarith only [hTn]⟩
      exact hComp.2 j (hj.trans hNb1_lt_Nout) s hs4
    · intro s hs
      have hs4 : s ∈ onScaleInterval n 4 := ⟨by linarith only [hs.1, hTn], by linarith only [hs.2, hTn]⟩
      have hLoc := (hComp.2 (N_b + 1) hNb1_lt_Nout s hs4).2
      have hInv : 0 ≤ B₁⁻¹ * onScaleRankHeight (N_b + 1) :=
        mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hB₁)) (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
      linarith only [hLoc, hInv]
  -- Deterministic cover in physical `X` coordinates!
  let BTR_X : Set Ensemble := boundaryTallRectangleEvent N_out n A_btr B_btr L
  let GAP_X : Set Ensemble := onScaleGapEvent N_out (onScaleInterval n A_btr) R_gap
  let Bad_X : Set Ensemble := U ∩ {X : Ensemble |
    ¬ HasSpatialQuantileApproximation C_out w e e (spatialProfileRow (extractBlock (-T) T n m X) t)}
  have hCover : Bad_X ⊆
      (U ∩ (BTR_X ∩ GAP_X)ᶜ) ∪
      (parabolicRescale q_A ⁻¹' (E_BTR_Y \ H_in_Y)) ∪
      (parabolicRescale q_A ⁻¹' E_bad_cond) ∪
      (parabolicRescale q_A ⁻¹' (E_good_cond ∩ extractBlock a_w b_w 0 N_b ⁻¹' BadBlock_phys)) := by
    intro X ⟨hU, hNotApprox⟩
    by_cases hBG : X ∈ BTR_X ∩ GAP_X
    · let Y := parabolicRescale q_A X
      have hEY : Y ∈ E_BTR_Y :=
        boundaryTallRectangle_parabolicRescale hqA1 (by linarith only [hBbtr2]) (zero_le_one.trans hL1) hBG.1
      by_cases hHY : Y ∈ H_in_Y
      · by_cases hGoodC : Y ∈ E_good_cond
        · refine Or.inr ⟨hGoodC, ?_⟩
          -- Show `scaleBridgeFamily d⁻¹ (extractBlock a_w b_w 0 N_b Y) ∈ (G_gap_uᶜ ∪ H_approx_u)ᶜ`!
          let Z_u : Block N_b := scaleBridgeFamily d⁻¹ (extractBlock a_w b_w 0 N_b Y)
          have hZu_eval (j : Fin (N_b + 1)) : c_scale * Z_u j τ = X j.val s_phys / T_n ^ 2 := by
            simp only [Z_u, scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, extractBlock, zero_add,
              ContinuousMap.comp_apply, hτPhys, Y, parabolicRescale_apply, s_Y,
              mul_div_cancel₀ _ (sq_pos_of_pos hqAPos).ne', c_scale]
            field_simp [hqAPos.ne', hdPos.ne', hTn.ne']
          have hZu_gap : Z_u ∈ G_gap_u := by
            intro i j hij
            have h1 := hZu_eval ⟨i.val, by omega⟩
            have h2 := hZu_eval ⟨j.val, by omega⟩
            have hsPhysIn : s_phys ∈ onScaleInterval n A_btr := by
              have h := abs_le.mp hsPhysAbs
              have hAle : A ≤ A_btr := by dsimp only [A_btr]; rw [hqASq]; linarith only [le_max_left A 2, hMaxGe2]
              exact ⟨by nlinarith only [h.1, hAle, hTn], by nlinarith only [h.2, hAle, hTn]⟩
            have hGapX := hBG.2 i.val j.val hij (by omega) s_phys hsPhysIn
            change c_scale * Z_u ⟨i.val, by omega⟩ τ - c_scale * Z_u ⟨j.val, by omega⟩ τ ≤ _
            rw [h1, h2, ← sub_div]
            refine ((div_le_div_iff_of_pos_right (sq_pos_of_pos hTn)).mpr hGapX).trans_eq ?_
            unfold gapAllowance onScaleRankHeight onScaleInverseRank
            have hT2 : T_n ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := onScaleTime_sq n
            rw [hT2, add_div, mul_div_assoc, sub_div,
              Real.div_rpow (add_nonneg (Nat.cast_nonneg _) zero_le_one) hnR.le,
              Real.div_rpow (add_nonneg (Nat.cast_nonneg _) zero_le_one) hnR.le]
            refine congrArg (fun w : ℝ => R_gap *
              ((((j.val : ℝ) + 1) ^ (2 / 3 : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ) -
               (((i.val : ℝ) + 1) ^ (2 / 3 : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ)) + w) ?_
            rw [Real.div_rpow (add_nonneg (Nat.cast_nonneg _) zero_le_one) hnR.le]
            have hPow : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
              conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hnR]
              exact congrArg (fun e : ℝ => (n : ℝ) ^ e) (by norm_num)
            rw [hPow]; field_simp [hnR.ne', (Real.rpow_pos_of_pos hnR (-(1 / 3 : ℝ))).ne'] <;> rfl
          have hZu_notH : Z_u ∉ H_approx_u := by
            intro hIn
            apply hNotApprox
            have hRowEq : spatialProfileRow (extractBlock (-T) T n m X) t =
                fun i : Fin (m + 1) => c_scale * Z_u ⟨(m + 1) + i.val, by omega⟩ τ := by
              funext i
              rw [hZu_eval ⟨(m + 1) + i.val, by omega⟩]
              simp only [spatialProfileRow, extractBlock, ContinuousMap.comp_apply]
              rw [show s_phys = physicalTime (-T) T t from rfl,
                show ((m : ℝ) + 1) = (n : ℝ) from by dsimp only [n]; push_cast; ring,
                Real.rpow_neg hnR.le, ← onScaleTime_sq, div_eq_inv_mul]
            rw [hRowEq]
            exact hasSpatialQuantileApproximation_of_mem_ball hNb_2 hePos τ hIn
          intro hUn; rcases hUn with hNotG | hInH
          · exact hNotG hZu_gap
          · exact hZu_notH hInH
        · refine Or.inl (Or.inr ⟨⟨hEY, hHY⟩, ?_⟩)
          exact lt_of_not_ge fun (hLe : avoidanceBlockMeasure 1 a_w b_w 0 N_b Y J_iceᶜ ≤ q_markov) =>
            hGoodC ⟨⟨hEY, hHY⟩, hLe⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hEY, hHY⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hU, hBG⟩))
  -- Sum the 4 bounds!
  have hU_sub : U ⊆ spatialProfileTopControl n (polyTopQ : ℝ)⁻¹ c_top C_top :=
    spatialProfileTopControl_mono_C hCout_Ctop
  have hFail1 : μ (U ∩ (BTR_X ∩ GAP_X)ᶜ) ≤ ENNReal.ofReal (M_btr * Real.exp (-c_btr * (Real.log (n : ℝ)) ^ 2)) :=
    (measure_mono (inter_subset_inter_left _ hU_sub)).trans hBTR
  have hMap_pre (S : Set Ensemble) (hS : MeasurableSet S) : μ (parabolicRescale q_A ⁻¹' S) = μ_A S :=
    (Measure.map_apply (measurable_parabolicRescale q_A) hS).symm
  have hFail2 : μ (parabolicRescale q_A ⁻¹' (E_BTR_Y \ H_in_Y)) ≤
      ENNReal.ofReal (M_6 * Real.exp (-c_6 * (Real.log (n : ℝ)) ^ 2)) := by
    rw [hMap_pre _ ((exteriorSigma_le 0 N_b a_w b_w _ hEBTR_Y_ext).diff (exteriorSigma_le 0 N_b a_w b_w _ hHin_Y_ext))]
    exact hBTR_minus_Hin
  have hFail3 : μ (parabolicRescale q_A ⁻¹' E_bad_cond) ≤
      ENNReal.ofReal (Real.exp (-(c_6 / 2) * (Real.log (n : ℝ)) ^ 2)) := by
    have hEbad_meas : MeasurableSet E_bad_cond :=
      (exteriorSigma_le 0 N_b a_w b_w _ hExt_meas).inter ((hIceFn_ext.mono (exteriorSigma_le 0 N_b a_w b_w) le_rfl) measurableSet_Ioi)
    rw [hMap_pre _ hEbad_meas]
    exact hBadCondProb
  have hFail4 : μ (parabolicRescale q_A ⁻¹' (E_good_cond ∩ extractBlock a_w b_w 0 N_b ⁻¹' BadBlock_phys)) ≤
      ENNReal.ofReal ((n : ℝ) ^ (-(200 : ℝ))) := by
    have hM4 : MeasurableSet (E_good_cond ∩ extractBlock a_w b_w 0 N_b ⁻¹' BadBlock_phys) :=
      (exteriorSigma_le 0 N_b a_w b_w _ hEgood_ext).inter ((continuous_extractBlock a_w b_w 0 N_b).measurable hBadBlock_meas)
    rw [hMap_pre _ hM4]
    exact hGoodBlockProb
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add hFail1 hFail2) hFail3) hFail4).trans ?_
  have hNN1 : 0 ≤ M_btr * Real.exp (-c_btr * (Real.log (n : ℝ)) ^ 2) := mul_nonneg hMbtr.le (Real.exp_nonneg _)
  have hNN2 : 0 ≤ M_6 * Real.exp (-c_6 * (Real.log (n : ℝ)) ^ 2) := mul_nonneg hM6.le (Real.exp_nonneg _)
  have hNN3 : 0 ≤ Real.exp (-(c_6 / 2) * (Real.log (n : ℝ)) ^ 2) := Real.exp_nonneg _
  have hNN4 : 0 ≤ (n : ℝ) ^ (-(200 : ℝ)) := Real.rpow_nonneg hnR.le _
  rw [← ENNReal.ofReal_add hNN1 hNN2, ← ENNReal.ofReal_add (add_nonneg hNN1 hNN2) hNN3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hNN1 hNN2) hNN3) hNN4]
  apply ENNReal.ofReal_le_ofReal
  have hE1 : Real.exp (-c_btr * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (by have : c_min ≤ c_btr := (min_le_left _ _).trans (min_le_left _ _); nlinarith only [this, sq_nonneg (Real.log (n : ℝ))])
  have hE2 : Real.exp (-c_6 * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (by have : c_min ≤ c_6 / 4 := (min_le_left _ _).trans (min_le_right _ _); nlinarith only [this, hc6, sq_nonneg (Real.log (n : ℝ))])
  have hE3 : Real.exp (-(c_6 / 2) * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (by have : c_min ≤ c_6 / 4 := (min_le_left _ _).trans (min_le_right _ _); nlinarith only [this, hc6, sq_nonneg (Real.log (n : ℝ))])
  have hSum3 : M_btr * Real.exp (-c_btr * (Real.log (n : ℝ)) ^ 2) +
      M_6 * Real.exp (-c_6 * (Real.log (n : ℝ)) ^ 2) +
      Real.exp (-(c_6 / 2) * (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) ^ (-(200 : ℝ)) := by
    have hK : M_btr + M_6 + 1 ≤ K_err_sum := by
      dsimp only [K_err_sum]
      linarith only [hFfb, mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 10) hDePos.le)
        (mul_nonneg (Real.sqrt_nonneg (Λ * M_6 + C_cor)) (Real.sqrt_nonneg K_tot_coeff))]
    have hA : M_btr * Real.exp (-c_btr * (Real.log (n : ℝ)) ^ 2) +
        M_6 * Real.exp (-c_6 * (Real.log (n : ℝ)) ^ 2) +
        Real.exp (-(c_6 / 2) * (Real.log (n : ℝ)) ^ 2) ≤
        K_err_sum * Real.exp (-c_min * (Real.log (n : ℝ)) ^ 2) := by
      have hM1 := mul_le_mul_of_nonneg_left hE1 hMbtr.le
      have hM2 := mul_le_mul_of_nonneg_left hE2 hM6.le
      have hMK := mul_le_mul_of_nonneg_right hK (Real.exp_nonneg (-c_min * (Real.log (n : ℝ)) ^ 2))
      linarith only [hM1, hM2, hE3, hMK]
    refine hA.trans ?_
    have hOne : (1 : ℝ) ≤ (n : ℝ) ^ (polyD + 5) := one_le_pow₀ hn1
    have hSplit : (n : ℝ) ^ (polyD + 205) * (n : ℝ) ^ (-(200 : ℝ)) = (n : ℝ) ^ (polyD + 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hnR, ← Real.rpow_natCast]
      refine congr_arg ((n : ℝ) ^ ·) ?_; push_cast; ring
    have hStep := mul_le_mul_of_nonneg_right hErrSmall (Real.rpow_nonneg hnR.le (-(200 : ℝ)))
    rw [one_mul, mul_assoc, mul_comm (Real.exp _), ← mul_assoc, mul_assoc K_err_sum, hSplit] at hStep
    have hMul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOne (Real.exp_nonneg (-c_min * (Real.log (n : ℝ)) ^ 2))) hKerrPos.le
    linarith only [hMul, hStep]
  nlinarith only [hSum3, hCout_2, hNN4]

end

end AggarwalHuang
