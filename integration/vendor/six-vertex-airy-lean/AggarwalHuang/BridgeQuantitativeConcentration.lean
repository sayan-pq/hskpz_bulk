import AggarwalHuang.DysonBridgeMarkovGibbs
import AggarwalHuang.BridgeTileSupersolution
import AggarwalHuang.StieltjesQuantileDiscretization
import AggarwalHuang.ClosedDysonParameterizedRankBand
import AggarwalHuang.ClosedDysonGeneralCountMean
import AggarwalHuang.ClosedDysonLogEightVariance
import AggarwalHuang.BridgeSharpTail
import AggarwalHuang.FreeBridgeReflection
import AggarwalHuang.BridgeUnitTransforms

/-!
# Pillar 2 Export: Quantitative Bulk Concentration for Avoiding Bridges (`N^{-9/10}`)

This module completes **Pillar 2** (`avoidingBridge_quantitative_upper_of_smoothPDE`,
`avoidingBridge_quantitative_lower_of_smoothPDE`, and
`avoidingBridge_quantitative_concentration_of_smoothPDE`):

Given a `C^{36}` classical solution `F` of the inverse-height PDE `F_{tt} + π² F_y⁻⁴ F_{yy} = 0`
on an open set `Ω ⊇ [0, L⁻¹] × [a, a + 1]` with `-F_y ∈ [B⁻¹, B]` and
`‖D^k F‖ ≤ B L^{k-1}` (`1 ≤ k ≤ 36`), and a diffusion-1 two-walled avoiding bridge of `N = m + 1`
curves (`B⁻¹ ≤ L ≤ N^{1/4000}`, `N ≥ N₀(B)`) rescaled by `s_sc = √(L⁻¹ / N)` whose endpoints and
walls match `F` within tolerance `ε_bd ≥ 0`, every curve `i : Fin N` stays within
`ε_bd + N^{-9/10}` of `F(r * L⁻¹, a + (i + 1/2) / N)` uniformly over `r ∈ [0, 1]`, with failure
probability at most `N^{-22}` (`N^{-23}` one-sided).

## Proof Architecture
1. **Translation & Reflection Symmetries**: Constant shifts (`shiftERealWall` + `unitBlockChordShift`)
   and vertical reflection (`negERealWall` + `reflectBridgeGroup`) preserve two-walled avoiding bridges.
2. **Global Constant-Shift Supersolution & Level-Stepping**: Normalize `F₀(0, a) = 0`; define
   `H(t, y) = F₀(t, y) + δ t (L⁻¹ - t) + (1/2) δ τ_tile²` (`δ = N^{-91/100} L²`,
   `τ_tile = N^{-3/100} L⁻¹`, `δ τ_tile² = N^{-97/100}`), level step `h = (1/32) N^{-97/100}`, and
   level events `E_k = {∀ i r, s_sc * p i r ≤ H(r * L⁻¹, y_i) + k * h}`.
   Because `s_sc * u r ≤ F₀(r * L⁻¹, a) ≤ F₀(r * L⁻¹, y_i) + B ≤ H(r * L⁻¹, y_i) + B`, the top
   level `E_{K_lvl}` (`K_lvl = ⌈32 B N^{97/100}⌉ + 1`) holds **deterministically** on
   `unitBridgeAvoidanceEvent l u`!
3. **Single-Tile DBM Domination**: On each tile `(t₀, y₀)` and level `k ∈ [1, K_lvl]`, match the
   shifted tile supersolution `W_k` to a subordinated free-convolution PDE `S` (`BridgeTileSupersolution`),
   discretize to an `N`-particle closed-chamber DBM `x_dbm` with `O(1/N)` quantile error
   (`StieltjesQuantileDiscretization`), prove uniform-in-time DBM rigidity on `[s₁, s₂]` via
   `M = N^3` mesh cuts (`dysonProcessBridgeLaw_uniform_rigidity` + `closedDyson_rank_band_tail_of_count_control_parameter`
   with `padding = ⌊(log N)^{12}⌋`, `θ = (log N)^{-9}`), and compare the sub-block on `[u_L, u_R]`
   via `avoidingUnitBridge_twoWall_cut_event_le_of_ae` + `twoWall_subblock_upperCrossing_le_of_dyson`.
4. **Union Bound & Vertical Reflection**: Summing over `O(B³ L N^{1.06}) ≤ N²` `(tile, level)` pairs
   gives upper failure `≤ N^{-23}`; vertical reflection (`F_refl(t, y) = -F(t, 2a + 1 - y)`) gives
   two-sided failure `≤ 2 N^{-23} ≤ N^{-22}`.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Finset
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BigOperators Topology Real ENNReal

noncomputable section

/-! ### Part 1: Constant-Shift and Vertical-Reflection Symmetries for Two-Walled Bridges -/

/-- Vertical constant shift of an `EReal`-valued wall function. -/
def shiftERealWall (c : ℝ) (w : UnitTime → EReal) (t : UnitTime) : EReal :=
  w t + (c : EReal)

/-- Vertical negation of an `EReal`-valued wall function. -/
def negERealWall (w : UnitTime → EReal) (t : UnitTime) : EReal :=
  -(w t)

lemma continuous_shiftERealWall (c : ℝ) {w : UnitTime → EReal} (hw : Continuous w) :
    Continuous (shiftERealWall c w) := by
  let e : EReal ≃o EReal :=
    { toFun := fun x => x + (c : EReal)
      invFun := fun x => x + ((-c : ℝ) : EReal)
      left_inv := fun x => by
        dsimp only
        cases x using EReal.rec
        · simp
        · rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
        · simp
      right_inv := fun x => by
        dsimp only
        cases x using EReal.rec
        · simp
        · rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
        · simp
      map_rel_iff' := fun {x y} => by
        cases x using EReal.rec <;> cases y using EReal.rec <;> simp [← EReal.coe_add] }
  exact e.continuous.comp hw

lemma continuous_negERealWall {w : UnitTime → EReal} (hw : Continuous w) :
    Continuous (negERealWall w) := by
  let e : EReal ≃o ERealᵒᵈ :=
    { toFun := fun x => OrderDual.toDual (-x)
      invFun := fun x => -(OrderDual.ofDual x)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_rel_iff' := fun {x y} => by
        change -y ≤ -x ↔ x ≤ y
        exact EReal.neg_le_neg_iff }
  have hOfDual : Continuous (OrderDual.ofDual : ERealᵒᵈ → EReal) := continuous_id
  exact hOfDual.comp (e.continuous.comp hw)

lemma scaleERealWall_shiftERealWall {s : ℝ} (hs : 0 < s) (c : ℝ) (w : UnitTime → EReal) (t : UnitTime) :
    scaleERealWall s (shiftERealWall c w) t = shiftERealWall (s * c) (scaleERealWall s w) t := by
  dsimp only [scaleERealWall, shiftERealWall]
  cases w t using EReal.rec
  · simp [EReal.coe_mul_bot_of_pos hs]
  · rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; ring
  · simp [EReal.coe_mul_top_of_pos hs, ← EReal.coe_mul]

lemma scaleERealWall_negERealWall {s : ℝ} (hs : 0 < s) (w : UnitTime → EReal) (t : UnitTime) :
    scaleERealWall s (negERealWall w) t = negERealWall (scaleERealWall s w) t := by
  dsimp only [scaleERealWall, negERealWall]
  cases w t using EReal.rec
  · simp [EReal.coe_mul_top_of_pos hs, EReal.coe_mul_bot_of_pos hs]
  · rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_neg]
    congr 1; ring
  · simp [EReal.coe_mul_top_of_pos hs, EReal.coe_mul_bot_of_pos hs]

lemma unitChord_const_apply (c : ℝ) (t : UnitTime) : unitChord c c t = c := by
  rw [unitChord_apply]; ring

/-- Two-walled avoiding bridges commute with a uniform constant vertical shift `c`. -/
lemma twoWall_avoidingUnitBridge_map_constShift {n : ℕ} (x y : Fin n → ℝ)
    {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u) (c : ℝ) :
    let S := unitBlockChordShift (n := n) (unitChord c c)
    (normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)).map S =
      normalizedRestriction (independentUnitBridges (fun i => x i + c) (fun i => y i + c))
        (unitBridgeAvoidanceEvent (shiftERealWall c l) (shiftERealWall c u)) := by
  intro S
  have hS : Measurable S := (continuous_unitBlockChordShift (n := n) (unitChord c c)).measurable
  have hE : MeasurableSet (unitBridgeAvoidanceEvent (n := n) (shiftERealWall c l) (shiftERealWall c u)) :=
    measurableSet_unitBridgeAvoidanceEvent (continuous_shiftERealWall c hl) (continuous_shiftERealWall c hu)
  have hPre : S ⁻¹' unitBridgeAvoidanceEvent (n := n) (shiftERealWall c l) (shiftERealWall c u) =
      unitBridgeAvoidanceEvent (n := n) l u := by
    ext p
    simp only [S, Set.mem_preimage, unitBridgeAvoidanceEvent, unitBlockChordShift, mem_setOf_eq,
      ContinuousMap.add_apply, unitChord_const_apply, shiftERealWall]
    refine forall_congr' fun t => and_congr ?_ ?_
    · refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
      exact add_lt_add_iff_right c
    · refine forall_congr' fun i => and_congr ?_ ?_
      · cases l t using EReal.rec <;> simp [← EReal.coe_add]
      · cases u t using EReal.rec <;> simp [← EReal.coe_add]
  rw [← hPre, normalizedRestriction_map hS _ hE, independentUnitBridges_map_chordShift]

/-- Two-walled avoiding bridges commute with vertical reflection `reflectBridgeGroup`. -/
lemma twoWall_avoidingUnitBridge_map_reflect {n : ℕ} (x y : Fin n → ℝ)
    {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u) :
    (normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)).map
        reflectBridgeGroup =
      normalizedRestriction (independentUnitBridges (fun i => -x i.rev) (fun i => -y i.rev))
        (unitBridgeAvoidanceEvent (negERealWall u) (negERealWall l)) := by
  have hR : Measurable (reflectBridgeGroup (n := n)) := (continuous_reflectBridgeGroup n).measurable
  have hE : MeasurableSet (unitBridgeAvoidanceEvent (n := n) (negERealWall u) (negERealWall l)) :=
    measurableSet_unitBridgeAvoidanceEvent (continuous_negERealWall hu) (continuous_negERealWall hl)
  have hPre : reflectBridgeGroup (n := n) ⁻¹'
      unitBridgeAvoidanceEvent (n := n) (negERealWall u) (negERealWall l) =
      unitBridgeAvoidanceEvent (n := n) l u := by
    ext p
    simp only [Set.mem_preimage, unitBridgeAvoidanceEvent, reflectBridgeGroup_apply, negERealWall,
      mem_setOf_eq]
    refine forall_congr' fun t => ?_
    constructor
    · intro ⟨hOrd, hWall⟩
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · have h1 := hOrd j.rev i.rev (Fin.rev_lt_rev.mpr hij)
        simpa only [Fin.rev_rev, neg_lt_neg_iff] using h1
      · have ⟨hL, hU⟩ := hWall i.rev
        rw [Fin.rev_rev] at hL hU
        constructor
        · rw [EReal.coe_neg, EReal.neg_lt_neg_iff] at hU; exact hU
        · rw [EReal.coe_neg, EReal.neg_lt_neg_iff] at hL; exact hL
    · intro ⟨hOrd, hWall⟩
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · have h1 := hOrd j.rev i.rev (Fin.rev_lt_rev.mpr hij)
        exact neg_lt_neg h1
      · have ⟨hL, hU⟩ := hWall i.rev
        exact ⟨by rw [EReal.coe_neg, EReal.neg_lt_neg_iff]; exact hU,
               by rw [EReal.coe_neg, EReal.neg_lt_neg_iff]; exact hL⟩
  rw [← hPre, normalizedRestriction_map hR _ hE, independentUnitBridges_reflect]

/-! ### Part 2: Elementary Asymptotic Threshold `N₀(B)` -/

set_option maxHeartbeats 800000 in
/-- All large-`N` inequalities needed for quantitative bulk concentration, bundled into one
self-contained lemma so the geometric and probabilistic proofs stay clean and fast. -/
private lemma exists_quantitative_concentration_threshold
    {B c₀ r_t r_y C_S r_t_d r_y_d C_disc C_N C_tail : ℝ} {N₀_tile : ℕ}
    (hB : 2 ≤ B) (hc₀ : 0 < c₀) (hrt : 0 < r_t) (hry : 0 < r_y) (hCS : 0 < C_S)
    (hrtd : 0 < r_t_d) (hryd : 0 < r_y_d) (hCdisc : 0 < C_disc) (hCN : 0 < C_N)
    (hCtail : 0 < C_tail) :
    ∃ N₀ : ℕ, max 2 N₀_tile ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ {L : ℝ}, B⁻¹ ≤ L → L ≤ (N : ℝ) ^ ((1 : ℝ) / 4000) →
        let τ_tile : ℝ := (N : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹
        let ε_tile : ℝ := (N : ℝ) ^ (-(97 / 100 : ℝ))
        let M : ℕ := N ^ 3
        let padding : ℕ := ⌊(Real.log (N : ℝ)) ^ (12 : ℕ)⌋₊
        let θ : ℝ := ((Real.log (N : ℝ)) ^ (9 : ℕ))⁻¹
        let η_osc : ℝ := (1 / 100 : ℝ) * ε_tile
        10 ≤ Real.log (N : ℝ) ∧
        θ ∈ Icc (0 : ℝ) 1 ∧
        C_N * L ≤ (N : ℝ) ∧
        τ_tile ≤ r_t_d * L⁻¹ ∧
        τ_tile ≤ (1 / 4 : ℝ) * L⁻¹ ∧
        (Real.pi * B ^ 2) * τ_tile ≤ (r_y_d / 2) * L⁻¹ ∧
        16 / (N : ℝ) ≤ (Real.pi / B ^ 2) * τ_tile ∧
        ((padding + 5 : ℕ) : ℝ) / (N : ℝ) ≤ (r_y_d / 2) * L⁻¹ ∧
        C_disc / (N : ℝ) ≤ (1 / 200 : ℝ) * ε_tile ∧
        (4 * B) * (((padding + 3 : ℕ) : ℝ) / (N : ℝ)) ≤ (1 / 200 : ℝ) * ε_tile ∧
        (2 * B) * (2 * τ_tile / (M : ℝ)) ≤ (1 / 200 : ℝ) * ε_tile ∧
        4 * B ^ 2 + 4 * B + 4 ≤ (N : ℝ) ^ (2 : ℝ) ∧
        (c₀ + r_t_d) * L⁻¹ / (N : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) ∧
        2 * (N : ℝ) * L / c₀ ≤ (N : ℝ) ^ (2 : ℝ) ∧
        ((M + 1 : ℕ) : ℝ) * (2 * (N : ℝ) *
          Real.exp (θ ^ 2 * ((2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8) -
            θ * ((padding : ℝ) + 1 / 2 - 4096 * 2 * Real.log (N : ℝ)))) ≤
          (1 / 4 : ℝ) * (N : ℝ) ^ (-(30 : ℝ)) ∧
        ((2 * M * N : ℕ) : ℝ) * (2 * C_tail *
          Real.exp (-(η_osc / Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ)))) ^ 2 / 2)) ≤
          (1 / 4 : ℝ) * (N : ℝ) ^ (-(30 : ℝ)) ∧
        (N : ℝ) * C_tail *
          Real.exp (-((1 / (6 * B * (N : ℝ))) /
            (4 * Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ))))) ^ 2 / 2) ≤ 1 / 2 ∧
        (1 / 2 : ℝ) * (N : ℝ) ^ (-(30 : ℝ)) ≤ 1 / 2 ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(91 / 100 : ℝ)) + (1 / 2 : ℝ) * ε_tile ≤
          (N : ℝ) ^ (-(9 / 10 : ℝ)) ∧
        ((⌈2 * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) *
          ((⌈(2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) *
          ((⌈32 * B * (N : ℝ) ^ ((97 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) *
          ((N : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) ≤ (N : ℝ) ^ (-(23 : ℝ)) ∧
        2 * (N : ℝ) ^ (-(23 : ℝ)) ≤ (N : ℝ) ^ (-(22 : ℝ)) := by
  have hBPos : 0 < B := by linarith
  have hLogT : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hRpowNeg (a : ℝ) (ha : 0 < a) :
      Tendsto (fun N : ℕ => (N : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hLogPowDiv (k : ℕ) (a : ℝ) (ha : 0 < a) :
      Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ a) atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (s := a) k ha).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast] using h1
  -- Collect `∀ᶠ N in atTop` for each individual scale condition:
  have hEv1 : ∀ᶠ N : ℕ in atTop,
      max 2 N₀_tile ≤ N ∧ 10 ≤ Real.log (N : ℝ) ∧
      C_N * (N : ℝ) ^ ((1 : ℝ) / 4000) ≤ (N : ℝ) ∧
      (N : ℝ) ^ (-(3 / 100 : ℝ)) ≤ min r_t_d (min (1 / 4) (r_y_d / (2 * Real.pi * B ^ 2))) ∧
      16 * B ^ 2 / Real.pi * (N : ℝ) ^ (-(96975 / 100000 : ℝ)) ≤ 1 := by
    have hA1 : ∀ᶠ N : ℕ in atTop, C_N * (N : ℝ) ^ (-(3999 / 4000 : ℝ)) ≤ 1 := by
      have hT : Tendsto (fun N : ℕ => C_N * (N : ℝ) ^ (-(3999 / 4000 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg (3999 / 4000) (by norm_num)).const_mul C_N
      exact (hT.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    have hA2 : ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (-(3 / 100 : ℝ)) ≤ min r_t_d (min (1 / 4) (r_y_d / (2 * Real.pi * B ^ 2))) := by
      have hPos : 0 < min r_t_d (min (1 / 4) (r_y_d / (2 * Real.pi * B ^ 2))) :=
        lt_min hrtd (lt_min (by norm_num) (by positivity))
      exact ((hRpowNeg (3 / 100) (by norm_num)).eventually (gt_mem_nhds hPos)).mono fun _ h => h.le
    have hA3 : ∀ᶠ N : ℕ in atTop, 16 * B ^ 2 / Real.pi * (N : ℝ) ^ (-(96975 / 100000 : ℝ)) ≤ 1 := by
      have hT : Tendsto (fun N : ℕ => 16 * B ^ 2 / Real.pi * (N : ℝ) ^ (-(96975 / 100000 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg (96975 / 100000) (by norm_num)).const_mul (16 * B ^ 2 / Real.pi)
      exact (hT.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    filter_upwards [eventually_ge_atTop (max 2 N₀_tile), hLogT.eventually_ge_atTop 10, hA1, hA2, hA3]
      with N hN0 hLog h1 h2 h3
    have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hN0)
    refine ⟨hN0, hLog, ?_, h2, h3⟩
    have hMul := mul_le_mul_of_nonneg_right h1 hNPos.le
    rw [one_mul, mul_assoc, ← Real.rpow_add_one hNPos.ne'] at hMul
    simpa only [show -(3999 / 4000 : ℝ) + 1 = 1 / 4000 by norm_num] using hMul
  have hEv2 : ∀ᶠ N : ℕ in atTop,
      ((Real.log (N : ℝ)) ^ (12 : ℕ) + 5) / (N : ℝ) ^ ((3999 / 4000 : ℝ)) ≤ r_y_d / 2 ∧
      C_disc * (N : ℝ) ^ (-(3 / 100 : ℝ)) ≤ 1 / 200 ∧
      4 * B * (((Real.log (N : ℝ)) ^ (12 : ℕ) + 3) / (N : ℝ) ^ ((3 / 100 : ℝ))) ≤ 1 / 200 ∧
      4 * B ^ 2 * (N : ℝ) ^ (-(206 / 100 : ℝ)) ≤ 1 / 200 := by
    have hB1 : ∀ᶠ N : ℕ in atTop,
        ((Real.log (N : ℝ)) ^ (12 : ℕ) + 5) / (N : ℝ) ^ ((3999 / 4000 : ℝ)) ≤ r_y_d / 2 := by
      have hT1 := hLogPowDiv 12 (3999 / 4000) (by norm_num)
      have hT2 : Tendsto (fun N : ℕ => 5 / (N : ℝ) ^ ((3999 / 4000 : ℝ))) atTop (𝓝 0) := by
        have hEq : (fun N : ℕ => 5 / (N : ℝ) ^ ((3999 / 4000 : ℝ))) =
            fun N : ℕ => 5 * (N : ℝ) ^ (-(3999 / 4000 : ℝ)) := by
          funext N; rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg N)]
        rw [hEq]; simpa only [mul_zero] using (hRpowNeg (3999 / 4000) (by norm_num)).const_mul 5
      have hSum : Tendsto (fun N : ℕ => ((Real.log (N : ℝ)) ^ (12 : ℕ) + 5) / (N : ℝ) ^ ((3999 / 4000 : ℝ)))
          atTop (𝓝 0) := by
        simpa only [add_div, add_zero] using hT1.add hT2
      exact (hSum.eventually (gt_mem_nhds (half_pos hryd))).mono fun _ h => h.le
    have hB2 : ∀ᶠ N : ℕ in atTop, C_disc * (N : ℝ) ^ (-(3 / 100 : ℝ)) ≤ 1 / 200 := by
      have hT : Tendsto (fun N : ℕ => C_disc * (N : ℝ) ^ (-(3 / 100 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg (3 / 100) (by norm_num)).const_mul C_disc
      exact (hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200))).mono fun _ h => h.le
    have hB3 : ∀ᶠ N : ℕ in atTop,
        4 * B * (((Real.log (N : ℝ)) ^ (12 : ℕ) + 3) / (N : ℝ) ^ ((3 / 100 : ℝ))) ≤ 1 / 200 := by
      have hT1 := hLogPowDiv 12 (3 / 100) (by norm_num)
      have hT2 : Tendsto (fun N : ℕ => 3 / (N : ℝ) ^ ((3 / 100 : ℝ))) atTop (𝓝 0) := by
        have hEq : (fun N : ℕ => 3 / (N : ℝ) ^ ((3 / 100 : ℝ))) =
            fun N : ℕ => 3 * (N : ℝ) ^ (-(3 / 100 : ℝ)) := by
          funext N; rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg N)]
        rw [hEq]; simpa only [mul_zero] using (hRpowNeg (3 / 100) (by norm_num)).const_mul 3
      have hSum : Tendsto (fun N : ℕ => 4 * B * (((Real.log (N : ℝ)) ^ (12 : ℕ) + 3) / (N : ℝ) ^ ((3 / 100 : ℝ))))
          atTop (𝓝 0) := by
        simpa only [add_div, add_zero, mul_zero] using (hT1.add hT2).const_mul (4 * B)
      exact (hSum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200))).mono fun _ h => h.le
    have hB4 : ∀ᶠ N : ℕ in atTop, 4 * B ^ 2 * (N : ℝ) ^ (-(206 / 100 : ℝ)) ≤ 1 / 200 := by
      have hT : Tendsto (fun N : ℕ => 4 * B ^ 2 * (N : ℝ) ^ (-(206 / 100 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg (206 / 100) (by norm_num)).const_mul (4 * B ^ 2)
      exact (hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200))).mono fun _ h => h.le
    filter_upwards [hB1, hB2, hB3, hB4] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hEv3 : ∀ᶠ N : ℕ in atTop,
      4 * B ^ 2 + 4 * B + 4 ≤ (N : ℝ) ^ (2 : ℝ) ∧
      (c₀ + r_t_d) * B ≤ (N : ℝ) ^ (3 : ℝ) ∧
      2 / c₀ * (N : ℝ) ^ (-(3999 / 4000 : ℝ)) ≤ 1 ∧
      (512 * 10 ^ 54 : ℝ) ≤ (Real.log (N : ℝ)) ^ (10 : ℕ) ∧
      8192 * Real.log (N : ℝ) + 1 ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (12 : ℕ) ∧
      80 * Real.log (N : ℝ) + 2 ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) ∧
      4 * (N : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 4 ∧
      4 * C_tail * (N : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 4 ∧
      (N : ℝ) * C_tail * (N : ℝ) ^ (-(40 : ℝ)) ≤ 1 / 2 ∧
      (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1 / 2 ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 100 : ℝ)) + (1 / 2 : ℝ) * (N : ℝ) ^ (-(7 / 100 : ℝ)) ≤ 1 := by
    have hC1 : ∀ᶠ N : ℕ in atTop, 4 * B ^ 2 + 4 * B + 4 ≤ (N : ℝ) ^ (2 : ℝ) := by
      have hT : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      exact hT.eventually_ge_atTop _
    have hC2 : ∀ᶠ N : ℕ in atTop, (c₀ + r_t_d) * B ≤ (N : ℝ) ^ (3 : ℝ) := by
      have hT : Tendsto (fun N : ℕ => (N : ℝ) ^ (3 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      exact hT.eventually_ge_atTop _
    have hC3 : ∀ᶠ N : ℕ in atTop, 2 / c₀ * (N : ℝ) ^ (-(3999 / 4000 : ℝ)) ≤ 1 := by
      have hT : Tendsto (fun N : ℕ => 2 / c₀ * (N : ℝ) ^ (-(3999 / 4000 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg (3999 / 4000) (by norm_num)).const_mul (2 / c₀)
      exact (hT.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    have hC4 : ∀ᶠ N : ℕ in atTop, (512 * 10 ^ 54 : ℝ) ≤ (Real.log (N : ℝ)) ^ (10 : ℕ) :=
      (hLogT.eventually_ge_atTop (10 ^ 6 : ℝ)).mono fun N h => by
        calc (512 * 10 ^ 54 : ℝ) ≤ ((10 ^ 6 : ℝ)) ^ (10 : ℕ) := by norm_num
          _ ≤ (Real.log (N : ℝ)) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h 10
    have hC5 : ∀ᶠ N : ℕ in atTop, 8192 * Real.log (N : ℝ) + 1 ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (12 : ℕ) :=
      (hLogT.eventually_ge_atTop 20).mono fun N h => by
        have h11 : (20 : ℝ) ^ (11 : ℕ) ≤ (Real.log (N : ℝ)) ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) h 11
        have hPow : (Real.log (N : ℝ)) ^ (12 : ℕ) = (Real.log (N : ℝ)) ^ (11 : ℕ) * Real.log (N : ℝ) := by ring
        rw [hPow]; nlinarith
    have hC6 : ∀ᶠ N : ℕ in atTop, 80 * Real.log (N : ℝ) + 2 ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) :=
      (hLogT.eventually_ge_atTop 20).mono fun N h => by
        have h2 : (20 : ℝ) ^ (2 : ℕ) ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h 2
        have hPow : (Real.log (N : ℝ)) ^ (3 : ℕ) = (Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (N : ℝ) := by ring
        rw [hPow]; nlinarith
    have hC7 : ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 4 := by
      have hT : Tendsto (fun N : ℕ => 4 * (N : ℝ) ^ (-(6 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg 6 (by norm_num)).const_mul 4
      exact (hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h => h.le
    have hC8 : ∀ᶠ N : ℕ in atTop, 4 * C_tail * (N : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 4 := by
      have hT : Tendsto (fun N : ℕ => 4 * C_tail * (N : ℝ) ^ (-(6 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg 6 (by norm_num)).const_mul (4 * C_tail)
      exact (hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h => h.le
    have hC9 : ∀ᶠ N : ℕ in atTop, (N : ℝ) * C_tail * (N : ℝ) ^ (-(40 : ℝ)) ≤ 1 / 2 := by
      have hT : Tendsto (fun N : ℕ => C_tail * (N : ℝ) ^ (-(39 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg 39 (by norm_num)).const_mul C_tail
      filter_upwards [eventually_ge_atTop 1, hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with N hN1 h
      have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hEq : (N : ℝ) * C_tail * (N : ℝ) ^ (-(40 : ℝ)) = C_tail * (N : ℝ) ^ (-(39 : ℝ)) := by
        rw [mul_comm (N : ℝ) C_tail, mul_assoc, ← Real.rpow_one_add' hNPos.le (by norm_num)]; norm_num
      rw [hEq]; exact h.le
    have hC10 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1 / 2 :=
      ((hRpowNeg (1 / 100) (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun _ h => h.le
    have hC11 : ∀ᶠ N : ℕ in atTop,
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 100 : ℝ)) + (1 / 2 : ℝ) * (N : ℝ) ^ (-(7 / 100 : ℝ)) ≤ 1 := by
      have hT := ((hRpowNeg (1 / 100) (by norm_num)).const_mul (1 / 4 : ℝ)).add
        ((hRpowNeg (7 / 100) (by norm_num)).const_mul (1 / 2 : ℝ))
      simp only [mul_zero, add_zero] at hT
      exact (hT.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    filter_upwards [hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11]
      with N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hEv4 : ∀ᶠ N : ℕ in atTop,
      80 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) / (20000 * B) ∧
      80 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) / (1152 * B ^ 3) ∧
      (4 * (N : ℝ) ^ ((3 / 100 : ℝ))) *
        ((2 * B ^ 2 / Real.pi + 2) * (N : ℝ) ^ ((121 / 4000 : ℝ))) *
        ((32 * B + 2) * (N : ℝ) ^ ((97 / 100 : ℝ))) * (N : ℝ) ^ (-(29 : ℝ)) ≤
        (N : ℝ) ^ (-(23 : ℝ)) ∧
      (2 : ℝ) ≤ (N : ℝ) := by
    have hD1 : ∀ᶠ N : ℕ in atTop, 80 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) / (20000 * B) := by
      have hT := (hLogPowDiv 1 2 (by norm_num)).const_mul (80 * (20000 * B))
      simp only [pow_one, mul_zero] at hT
      filter_upwards [eventually_ge_atTop 1, hT.eventually (gt_mem_nhds zero_lt_one)] with N hN1 h
      have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hPowPos : 0 < (N : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hNPos 2
      rw [le_div_iff₀ (by positivity)]
      have hMul := mul_le_mul_of_nonneg_right h.le hPowPos.le
      rw [one_mul, mul_div_assoc', div_mul_cancel₀ _ hPowPos.ne'] at hMul
      linarith
    have hD2 : ∀ᶠ N : ℕ in atTop, 80 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) / (1152 * B ^ 3) := by
      have hT := (hLogPowDiv 1 2 (by norm_num)).const_mul (80 * (1152 * B ^ 3))
      simp only [pow_one, mul_zero] at hT
      filter_upwards [eventually_ge_atTop 1, hT.eventually (gt_mem_nhds zero_lt_one)] with N hN1 h
      have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hPowPos : 0 < (N : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hNPos 2
      rw [le_div_iff₀ (by positivity)]
      have hMul := mul_le_mul_of_nonneg_right h.le hPowPos.le
      rw [one_mul, mul_div_assoc', div_mul_cancel₀ _ hPowPos.ne'] at hMul
      linarith
    have hD3 : ∀ᶠ N : ℕ in atTop,
        4 * (2 * B ^ 2 / Real.pi + 2) * (32 * B + 2) * (N : ℝ) ^ (-(19879 / 4000 : ℝ)) ≤ 1 := by
      have hT : Tendsto (fun N : ℕ => 4 * (2 * B ^ 2 / Real.pi + 2) * (32 * B + 2) *
          (N : ℝ) ^ (-(19879 / 4000 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hRpowNeg (19879 / 4000) (by norm_num)).const_mul _
      exact (hT.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    filter_upwards [eventually_ge_atTop 2, hD1, hD2, hD3] with N hN2 h1 h2 h3
    have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    refine ⟨h1, h2, ?_, by exact_mod_cast hN2⟩
    have hMul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hNPos.le (-(23 : ℝ)))
    rw [one_mul] at hMul
    have hEq : (4 * (N : ℝ) ^ ((3 / 100 : ℝ))) *
        ((2 * B ^ 2 / Real.pi + 2) * (N : ℝ) ^ ((121 / 4000 : ℝ))) *
        ((32 * B + 2) * (N : ℝ) ^ ((97 / 100 : ℝ))) * (N : ℝ) ^ (-(29 : ℝ)) =
        4 * (2 * B ^ 2 / Real.pi + 2) * (32 * B + 2) * (N : ℝ) ^ (-(19879 / 4000 : ℝ)) *
          (N : ℝ) ^ (-(23 : ℝ)) := by
      have hP : (N : ℝ) ^ ((3 / 100 : ℝ)) * (N : ℝ) ^ ((121 / 4000 : ℝ)) *
          (N : ℝ) ^ ((97 / 100 : ℝ)) * (N : ℝ) ^ (-(29 : ℝ)) =
          (N : ℝ) ^ (-(19879 / 4000 : ℝ)) * (N : ℝ) ^ (-(23 : ℝ)) := by
        rw [← Real.rpow_add hNPos, ← Real.rpow_add hNPos, ← Real.rpow_add hNPos, ← Real.rpow_add hNPos]
        congr 1; norm_num
      calc _ = 4 * (2 * B ^ 2 / Real.pi + 2) * (32 * B + 2) *
              ((N : ℝ) ^ ((3 / 100 : ℝ)) * (N : ℝ) ^ ((121 / 4000 : ℝ)) *
               (N : ℝ) ^ ((97 / 100 : ℝ)) * (N : ℝ) ^ (-(29 : ℝ))) := by ring
        _ = 4 * (2 * B ^ 2 / Real.pi + 2) * (32 * B + 2) *
              ((N : ℝ) ^ (-(19879 / 4000 : ℝ)) * (N : ℝ) ^ (-(23 : ℝ))) := by rw [hP]
        _ = _ := by ring
    rw [hEq]; exact hMul
  obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.mp (hEv1.and (hEv2.and (hEv3.and hEv4))))
  refine ⟨N₀, (hN₀ N₀ le_rfl).1.1, fun N hN L hLLo hLHi => ?_⟩
  obtain ⟨⟨hNGe, hLog10, hCNL, hτSmall, h16N⟩, ⟨hPadY, hDiscE, hPadE, hMeshE⟩,
      ⟨hPolyX, hPolyT1, hPolyT2, hLog10Pow, hLog12, hLog3, h4N6, h4CtN6, hNCt40, hN01, hSupE⟩,
      ⟨hOscExp, hSepExp, hUnion, hN2⟩⟩ := hN₀ N hN
  have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNGe1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hLLo
  have hInvLLe : L⁻¹ ≤ B := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hBPos) hLLo
  have hLogPos : 0 < Real.log (N : ℝ) := by linarith
  intro τ_tile ε_tile M padding θ η_osc
  have hMReal : (M : ℝ) = (N : ℝ) ^ (3 : ℕ) := by dsimp only [M]; push_cast; rfl
  have hMPos : (0 : ℝ) < (M : ℝ) := by rw [hMReal]; positivity
  have hPadLe : (padding : ℝ) ≤ (Real.log (N : ℝ)) ^ (12 : ℕ) := Nat.floor_le (by positivity)
  have hPadGe : (Real.log (N : ℝ)) ^ (12 : ℕ) - 1 < (padding : ℝ) := Nat.sub_one_lt_floor _
  have hτUB : τ_tile ≤ B * (N : ℝ) ^ (-(3 / 100 : ℝ)) := by
    dsimp only [τ_tile]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hInvLLe (by positivity)
  have hτDen : Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ))) ^ 2 = 2 * τ_tile / ((N : ℝ) * (M : ℝ)) :=
    Real.sq_sqrt (by dsimp only [τ_tile]; positivity)
  have hτDenLe : 2 * τ_tile / ((N : ℝ) * (M : ℝ)) ≤ 2 * B * (N : ℝ) ^ (-(403 / 100 : ℝ)) := by
    have h1 : 2 * τ_tile / ((N : ℝ) * (M : ℝ)) ≤ 2 * (B * (N : ℝ) ^ (-(3 / 100 : ℝ))) / ((N : ℝ) * (N : ℝ) ^ (3 : ℕ)) := by
      rw [hMReal]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτUB zero_le_two) (by positivity)
    refine h1.trans_eq ?_
    have hP : (N : ℝ) ^ (-(3 / 100 : ℝ)) / ((N : ℝ) * (N : ℝ) ^ (3 : ℕ)) = (N : ℝ) ^ (-(403 / 100 : ℝ)) := by
      rw [show (N : ℝ) * (N : ℝ) ^ (3 : ℕ) = (N : ℝ) ^ (4 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_one_add' hNPos.le (by norm_num)]; norm_num]
      rw [div_eq_mul_inv, ← Real.rpow_neg hNPos.le, ← Real.rpow_add hNPos]; congr 1; norm_num
    calc 2 * (B * (N : ℝ) ^ (-(3 / 100 : ℝ))) / ((N : ℝ) * (N : ℝ) ^ (3 : ℕ))
        = 2 * B * ((N : ℝ) ^ (-(3 / 100 : ℝ)) / ((N : ℝ) * (N : ℝ) ^ (3 : ℕ))) := by ring
      _ = 2 * B * (N : ℝ) ^ (-(403 / 100 : ℝ)) := by rw [hP]
  refine ⟨hLog10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPolyX, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `θ ∈ Icc 0 1`
    exact ⟨by dsimp only [θ]; positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩
  · -- `C_N * L ≤ N`
    exact (mul_le_mul_of_nonneg_left hLHi hCN.le).trans hCNL
  · -- `τ_tile ≤ r_t_d * L⁻¹`
    exact mul_le_mul_of_nonneg_right (hτSmall.trans (min_le_left _ _)) (inv_nonneg.mpr hLPos.le)
  · -- `τ_tile ≤ (1 / 4) * L⁻¹`
    exact mul_le_mul_of_nonneg_right (hτSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (inv_nonneg.mpr hLPos.le)
  · -- `(π B^2) * τ_tile ≤ (r_y_d / 2) * L⁻¹`
    dsimp only [τ_tile]
    have h1 := hτSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : Real.pi * B ^ 2 * (N : ℝ) ^ (-(3 / 100 : ℝ)) ≤ r_y_d / 2 := by
      have hM := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi * B ^ 2)
      refine hM.trans_eq ?_; field_simp [Real.pi_pos.ne', hBPos.ne']
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hLPos.le)
  · -- `16 / N ≤ (π / B^2) * τ_tile`
    dsimp only [τ_tile]
    have h1 : (16 * B ^ 2 / Real.pi) * ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ ((3 / 100 : ℝ)) *
        (N : ℝ) ^ ((1 : ℝ) / 4000)) ≤ 1 := by
      rw [← Real.rpow_add hNPos, ← Real.rpow_add hNPos]
      simpa only [show -(1 : ℝ) + 3 / 100 + 1 / 4000 = -(96975 / 100000 : ℝ) by norm_num] using h16N
    have hLInv : (N : ℝ) ^ (-(1 / 4000 : ℝ)) ≤ L⁻¹ := by
      rw [Real.rpow_neg hNPos.le]; exact inv_anti₀ hLPos hLHi
    have hStep : 16 / (N : ℝ) ≤ (Real.pi / B ^ 2) * ((N : ℝ) ^ (-(3 / 100 : ℝ)) * (N : ℝ) ^ (-(1 / 4000 : ℝ))) := by
      have hM := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi / B ^ 2)
      have hM2 := mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(3 / 100 : ℝ)) * (N : ℝ) ^ (-(1 / 4000 : ℝ)))
      rw [mul_one] at hM2
      refine le_trans ?_ hM2
      have hCancel : (Real.pi / B ^ 2) * (16 * B ^ 2 / Real.pi * ((N : ℝ) ^ (-(1 : ℝ)) *
          (N : ℝ) ^ ((3 / 100 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4000))) *
          ((N : ℝ) ^ (-(3 / 100 : ℝ)) * (N : ℝ) ^ (-(1 / 4000 : ℝ))) = 16 / (N : ℝ) := by
        have hP1 : (N : ℝ) ^ ((3 / 100 : ℝ)) * (N : ℝ) ^ (-(3 / 100 : ℝ)) = 1 := by
          rw [← Real.rpow_add hNPos]; norm_num
        have hP2 : (N : ℝ) ^ ((1 : ℝ) / 4000) * (N : ℝ) ^ (-(1 / 4000 : ℝ)) = 1 := by
          rw [← Real.rpow_add hNPos]; norm_num
        rw [Real.rpow_neg_one]
        calc _ = (Real.pi / B ^ 2 * (16 * B ^ 2 / Real.pi)) * (N : ℝ)⁻¹ *
                ((N : ℝ) ^ ((3 / 100 : ℝ)) * (N : ℝ) ^ (-(3 / 100 : ℝ))) *
                ((N : ℝ) ^ ((1 : ℝ) / 4000) * (N : ℝ) ^ (-(1 / 4000 : ℝ))) := by ring
          _ = (Real.pi / B ^ 2 * (16 * B ^ 2 / Real.pi)) * (N : ℝ)⁻¹ * 1 * 1 := by rw [hP1, hP2]
          _ = 16 / (N : ℝ) := by field_simp [Real.pi_pos.ne', hBPos.ne']
      exact hCancel.ge
    exact hStep.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLInv (by positivity)) (by positivity))
  · -- `(padding + 5) / N ≤ (r_y_d / 2) * L⁻¹`
    have hLInv : (N : ℝ) ^ (-(1 / 4000 : ℝ)) ≤ L⁻¹ := by
      rw [Real.rpow_neg hNPos.le]; exact inv_anti₀ hLPos hLHi
    have hCast : ((padding + 5 : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ (12 : ℕ) + 5 := by push_cast; linarith
    have hDiv : ((padding + 5 : ℕ) : ℝ) / (N : ℝ) ≤
        (((Real.log (N : ℝ)) ^ (12 : ℕ) + 5) / (N : ℝ) ^ ((3999 / 4000 : ℝ))) * (N : ℝ) ^ (-(1 / 4000 : ℝ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
      have hPow : (N : ℝ) ^ ((3999 / 4000 : ℝ)) * (N : ℝ) ^ ((1 / 4000 : ℝ)) = (N : ℝ) := by
        rw [← Real.rpow_add hNPos]; norm_num
      have hP : ((N : ℝ) ^ ((3999 / 4000 : ℝ)))⁻¹ * (N : ℝ) ^ (-(1 / 4000 : ℝ)) = (N : ℝ)⁻¹ := by
        rw [Real.rpow_neg hNPos.le, ← mul_inv, hPow]
      rw [hP]
      exact mul_le_mul_of_nonneg_right hCast (inv_nonneg.mpr hNPos.le)
    exact hDiv.trans (mul_le_mul hPadY hLInv (by positivity) (by positivity))
  · -- `C_disc / N ≤ (1 / 200) * ε_tile`
    dsimp only [ε_tile]
    have hEq : C_disc / (N : ℝ) = (C_disc * (N : ℝ) ^ (-(3 / 100 : ℝ))) * (N : ℝ) ^ (-(97 / 100 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hNPos, show -(3 / 100 : ℝ) + -(97 / 100 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, div_eq_mul_inv]
    rw [hEq]; exact mul_le_mul_of_nonneg_right hDiscE (by positivity)
  · -- `(4 B) * ((padding + 3) / N) ≤ (1 / 200) * ε_tile`
    dsimp only [ε_tile]
    have hCast : ((padding + 3 : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ (12 : ℕ) + 3 := by push_cast; linarith
    have hEq : (4 * B) * (((padding + 3 : ℕ) : ℝ) / (N : ℝ)) ≤
        (4 * B * (((Real.log (N : ℝ)) ^ (12 : ℕ) + 3) / (N : ℝ) ^ ((3 / 100 : ℝ)))) *
          (N : ℝ) ^ (-(97 / 100 : ℝ)) := by
      have hP : ((N : ℝ) ^ ((3 / 100 : ℝ)))⁻¹ * (N : ℝ) ^ (-(97 / 100 : ℝ)) = (N : ℝ)⁻¹ := by
        rw [← Real.rpow_neg hNPos.le, ← Real.rpow_add hNPos,
          show -(3 / 100 : ℝ) + -(97 / 100 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc (4 * B) * (((padding + 3 : ℕ) : ℝ) * (N : ℝ)⁻¹)
          ≤ (4 * B) * (((Real.log (N : ℝ)) ^ (12 : ℕ) + 3) * (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCast (inv_nonneg.mpr hNPos.le)) (by positivity)
        _ = (4 * B * (((Real.log (N : ℝ)) ^ (12 : ℕ) + 3) * ((N : ℝ) ^ ((3 / 100 : ℝ)))⁻¹)) *
              (N : ℝ) ^ (-(97 / 100 : ℝ)) := by rw [← hP]; ring
    exact hEq.trans (mul_le_mul_of_nonneg_right hPadE (by positivity))
  · -- `(2 * B) * (2 * τ_tile / M) ≤ (1 / 200) * ε_tile`
    dsimp only [ε_tile]
    have h1 : (2 * B) * (2 * τ_tile / (M : ℝ)) ≤ (2 * B) * (2 * (B * (N : ℝ) ^ (-(3 / 100 : ℝ))) / (N : ℝ) ^ (3 : ℕ)) := by
      rw [hMReal]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτUB zero_le_two) (by positivity)) (by positivity)
    have hEq : (2 * B) * (2 * (B * (N : ℝ) ^ (-(3 / 100 : ℝ))) / (N : ℝ) ^ (3 : ℕ)) =
        (4 * B ^ 2 * (N : ℝ) ^ (-(206 / 100 : ℝ))) * (N : ℝ) ^ (-(97 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast (N : ℝ) 3, div_eq_mul_inv, ← Real.rpow_neg hNPos.le]
      have hP : (N : ℝ) ^ (-(3 / 100 : ℝ)) * (N : ℝ) ^ (-((3 : ℕ) : ℝ)) =
          (N : ℝ) ^ (-(206 / 100 : ℝ)) * (N : ℝ) ^ (-(97 / 100 : ℝ)) := by
        rw [← Real.rpow_add hNPos, ← Real.rpow_add hNPos]; congr 1; norm_num
      calc _ = 4 * B ^ 2 * ((N : ℝ) ^ (-(3 / 100 : ℝ)) * (N : ℝ) ^ (-((3 : ℕ) : ℝ))) := by ring
        _ = 4 * B ^ 2 * ((N : ℝ) ^ (-(206 / 100 : ℝ)) * (N : ℝ) ^ (-(97 / 100 : ℝ))) := by rw [hP]
        _ = _ := by ring
    exact h1.trans (hEq ▸ mul_le_mul_of_nonneg_right hMeshE (by positivity))
  · -- `(c₀ + r_t_d) * L⁻¹ / N ≤ N ^ 2`
    rw [div_le_iff₀ hNPos]
    have hP3 : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) = (N : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_add_one hNPos.ne']; norm_num
    rw [hP3]
    exact (mul_le_mul_of_nonneg_left hInvLLe (by positivity)).trans hPolyT1
  · -- `2 * N * L / c₀ ≤ N ^ 2`
    have h1 : 2 * (N : ℝ) * L / c₀ ≤ (2 / c₀) * (N : ℝ) ^ (-(3999 / 4000 : ℝ)) * (N : ℝ) ^ (2 : ℝ) := by
      have hP : (N : ℝ) ^ (-(3999 / 4000 : ℝ)) * (N : ℝ) ^ (2 : ℝ) = (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4000) := by
        rw [← Real.rpow_add hNPos, ← Real.rpow_one_add' hNPos.le (by norm_num)]; congr 1; norm_num
      rw [show (2 / c₀) * (N : ℝ) ^ (-(3999 / 4000 : ℝ)) * (N : ℝ) ^ (2 : ℝ) =
          (2 / c₀) * ((N : ℝ) ^ (-(3999 / 4000 : ℝ)) * (N : ℝ) ^ (2 : ℝ)) by ring, hP,
        show 2 * (N : ℝ) * L / c₀ = (2 / c₀) * ((N : ℝ) * L) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLHi hNPos.le) (by positivity)
    exact h1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPolyT2 (Real.rpow_nonneg hNPos.le 2))
  · -- DBM mesh rank-band tail `≤ (1 / 4) * N^(-30)`
    have hExpLe : θ ^ 2 * ((2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8) -
        θ * ((padding : ℝ) + 1 / 2 - 4096 * 2 * Real.log (N : ℝ)) ≤ -(40 : ℝ) * Real.log (N : ℝ) := by
      have hT1 : θ ^ 2 * ((2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8) ≤ 1 := by
        dsimp only [θ]
        have hEq : (((Real.log (N : ℝ)) ^ (9 : ℕ))⁻¹) ^ 2 *
            ((2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8) =
            (512 * 10 ^ 54 : ℝ) / (Real.log (N : ℝ)) ^ (10 : ℕ) := by
          field_simp [hLogPos.ne']; ring
        rw [hEq, div_le_one (pow_pos hLogPos 10)]; exact hLog10Pow
      have hT2 : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (3 : ℕ) ≤
          θ * ((padding : ℝ) + 1 / 2 - 4096 * 2 * Real.log (N : ℝ)) := by
        have hIn : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (12 : ℕ) ≤
            (padding : ℝ) + 1 / 2 - 4096 * 2 * Real.log (N : ℝ) := by linarith only [hPadGe, hLog12]
        have hMul := mul_le_mul_of_nonneg_left hIn (by dsimp only [θ]; positivity : 0 ≤ θ)
        refine le_trans ?_ hMul
        dsimp only [θ]
        have hEq : ((Real.log (N : ℝ)) ^ (9 : ℕ))⁻¹ * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (12 : ℕ)) =
            (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (3 : ℕ) := by
          field_simp [hLogPos.ne']
        exact hEq.ge
      linarith only [hT1, hT2, hLog3]
    have hExpBound : Real.exp (θ ^ 2 * ((2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8) -
        θ * ((padding : ℝ) + 1 / 2 - 4096 * 2 * Real.log (N : ℝ))) ≤ (N : ℝ) ^ (-(40 : ℝ)) := by
      refine (Real.exp_le_exp.mpr hExpLe).trans_eq ?_
      rw [Real.rpow_def_of_pos hNPos]; ring_nf
    have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (3 : ℝ) := by
      push_cast [M]
      have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) := one_le_pow₀ hNGe1
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith
    calc ((M + 1 : ℕ) : ℝ) * (2 * (N : ℝ) * Real.exp _)
        ≤ (2 * (N : ℝ) ^ (3 : ℝ)) * (2 * (N : ℝ) * (N : ℝ) ^ (-(40 : ℝ))) :=
          mul_le_mul hM1 (mul_le_mul_of_nonneg_left hExpBound (by positivity)) (by positivity) (by positivity)
      _ = (4 * (N : ℝ) ^ (-(6 : ℝ))) * (N : ℝ) ^ (-(30 : ℝ)) := by
          have hP : (N : ℝ) ^ (3 : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(40 : ℝ)) =
              (N : ℝ) ^ (-(6 : ℝ)) * (N : ℝ) ^ (-(30 : ℝ)) := by
            rw [← Real.rpow_add_one hNPos.ne', ← Real.rpow_add hNPos, ← Real.rpow_add hNPos]; congr 1; norm_num
          calc _ = 4 * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(40 : ℝ))) := by ring
            _ = 4 * ((N : ℝ) ^ (-(6 : ℝ)) * (N : ℝ) ^ (-(30 : ℝ))) := by rw [hP]
            _ = _ := by ring
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-(30 : ℝ)) := mul_le_mul_of_nonneg_right h4N6 (by positivity)
  · -- DBM oscillation tail `≤ (1 / 4) * N^(-30)`
    have hDenPos : 0 < 2 * τ_tile / ((N : ℝ) * (M : ℝ)) := by dsimp only [τ_tile]; positivity
    have hArg : (N : ℝ) ^ (2 : ℝ) / (20000 * B) ≤
        (η_osc / Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ)))) ^ 2 := by
      rw [div_pow, hτDen]
      have hNum : η_osc ^ 2 = (1 / 10000 : ℝ) * (N : ℝ) ^ (-(194 / 100 : ℝ)) := by
        dsimp only [η_osc, ε_tile]
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNPos.le]; norm_num
      rw [hNum]
      calc (N : ℝ) ^ (2 : ℝ) / (20000 * B)
          ≤ (1 / 10000 : ℝ) * (N : ℝ) ^ (-(194 / 100 : ℝ)) / (2 * B * (N : ℝ) ^ (-(403 / 100 : ℝ))) := by
            have hP : (N : ℝ) ^ (-(194 / 100 : ℝ)) / (N : ℝ) ^ (-(403 / 100 : ℝ)) = (N : ℝ) ^ ((209 / 100 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hNPos.le, ← Real.rpow_add hNPos]; congr 1; norm_num
            have hGe : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ ((209 / 100 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hNGe1 (by norm_num)
            have hEq : (1 / 10000 : ℝ) * (N : ℝ) ^ (-(194 / 100 : ℝ)) / (2 * B * (N : ℝ) ^ (-(403 / 100 : ℝ))) =
                (N : ℝ) ^ ((209 / 100 : ℝ)) / (20000 * B) := by
              rw [← hP]; field_simp [hBPos.ne']; ring
            rw [hEq]; exact div_le_div_of_nonneg_right hGe (by positivity)
        _ ≤ (1 / 10000 : ℝ) * (N : ℝ) ^ (-(194 / 100 : ℝ)) / (2 * τ_tile / ((N : ℝ) * (M : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) hDenPos hτDenLe
    have hExpBound : Real.exp (-(η_osc / Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ)))) ^ 2 / 2) ≤
        (N : ℝ) ^ (-(40 : ℝ)) := by
      calc Real.exp (-(η_osc / Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ)))) ^ 2 / 2)
          ≤ Real.exp (-(40 : ℝ) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hArg, hOscExp])
        _ = (N : ℝ) ^ (-(40 : ℝ)) := by rw [Real.rpow_def_of_pos hNPos]; ring_nf
    have hCast : ((2 * M * N : ℕ) : ℝ) = 2 * (N : ℝ) ^ (4 : ℝ) := by
      push_cast [M]
      rw [← Real.rpow_natCast (N : ℝ) 3, mul_assoc, ← Real.rpow_add_one hNPos.ne']; norm_num
    rw [hCast]
    calc (2 * (N : ℝ) ^ (4 : ℝ)) * (2 * C_tail * Real.exp _)
        ≤ (2 * (N : ℝ) ^ (4 : ℝ)) * (2 * C_tail * (N : ℝ) ^ (-(40 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExpBound (by positivity)) (by positivity)
      _ = (4 * C_tail * (N : ℝ) ^ (-(6 : ℝ))) * (N : ℝ) ^ (-(30 : ℝ)) := by
          have hP : (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(40 : ℝ)) =
              (N : ℝ) ^ (-(6 : ℝ)) * (N : ℝ) ^ (-(30 : ℝ)) := by
            rw [← Real.rpow_add hNPos, ← Real.rpow_add hNPos]; congr 1; norm_num
          calc _ = 4 * C_tail * ((N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(40 : ℝ))) := by ring
            _ = 4 * C_tail * ((N : ℝ) ^ (-(6 : ℝ)) * (N : ℝ) ^ (-(30 : ℝ))) := by rw [hP]
            _ = _ := by ring
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-(30 : ℝ)) := mul_le_mul_of_nonneg_right h4CtN6 (by positivity)
  · -- Separation half-mass bound `≤ 1 / 2`
    have hDenPos : 0 < 2 * τ_tile / ((N : ℝ) * (M : ℝ)) := by dsimp only [τ_tile]; positivity
    have hArg : (N : ℝ) ^ (2 : ℝ) / (1152 * B ^ 3) ≤
        ((1 / (6 * B * (N : ℝ))) / (4 * Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ))))) ^ 2 := by
      rw [div_pow, mul_pow, hτDen]
      have hNum : (1 / (6 * B * (N : ℝ))) ^ 2 = (1 / (36 * B ^ 2)) * (N : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hNPos.le, Real.rpow_two]; field_simp [hBPos.ne', hNPos.ne']; ring
      rw [hNum]
      calc (N : ℝ) ^ (2 : ℝ) / (1152 * B ^ 3)
          ≤ (1 / (36 * B ^ 2)) * (N : ℝ) ^ (-(2 : ℝ)) / (16 * (2 * B * (N : ℝ) ^ (-(403 / 100 : ℝ)))) := by
            have hP : (N : ℝ) ^ (-(2 : ℝ)) / (N : ℝ) ^ (-(403 / 100 : ℝ)) = (N : ℝ) ^ ((203 / 100 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hNPos.le, ← Real.rpow_add hNPos]; congr 1; norm_num
            have hGe : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ ((203 / 100 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hNGe1 (by norm_num)
            have hEq : (1 / (36 * B ^ 2)) * (N : ℝ) ^ (-(2 : ℝ)) / (16 * (2 * B * (N : ℝ) ^ (-(403 / 100 : ℝ)))) =
                (N : ℝ) ^ ((203 / 100 : ℝ)) / (1152 * B ^ 3) := by
              rw [← hP]; field_simp [hBPos.ne']; ring
            rw [hEq]; exact div_le_div_of_nonneg_right hGe (by positivity)
        _ ≤ (1 / (36 * B ^ 2)) * (N : ℝ) ^ (-(2 : ℝ)) / (4 ^ 2 * (2 * τ_tile / ((N : ℝ) * (M : ℝ)))) := by
            norm_num
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hτDenLe (by norm_num))
    have hExpBound : Real.exp (-((1 / (6 * B * (N : ℝ))) /
        (4 * Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ))))) ^ 2 / 2) ≤ (N : ℝ) ^ (-(40 : ℝ)) := by
      calc Real.exp (-((1 / (6 * B * (N : ℝ))) /
              (4 * Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ))))) ^ 2 / 2)
          ≤ Real.exp (-(40 : ℝ) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hArg, hSepExp])
        _ = (N : ℝ) ^ (-(40 : ℝ)) := by rw [Real.rpow_def_of_pos hNPos]; ring_nf
    exact (mul_le_mul_of_nonneg_left hExpBound (by positivity)).trans hNCt40
  · -- `(1 / 2) * N^(-30) ≤ 1 / 2`
    have h1 : (N : ℝ) ^ (-(30 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNGe1 (by norm_num)
    linarith
  · -- `(1 / 4) * N^(-91/100) + (1 / 2) * ε_tile ≤ N^(-9/10)`
    dsimp only [ε_tile]
    have hEq : (1 / 4 : ℝ) * (N : ℝ) ^ (-(91 / 100 : ℝ)) + (1 / 2 : ℝ) * (N : ℝ) ^ (-(97 / 100 : ℝ)) =
        ((1 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 100 : ℝ)) + (1 / 2 : ℝ) * (N : ℝ) ^ (-(7 / 100 : ℝ))) *
          (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
      rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hNPos, ← Real.rpow_add hNPos]; norm_num
    rw [hEq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hSupE (by positivity)
  · -- Total union bound `≤ N^(-23)`
    have hF1 : ((⌈2 * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ ((3 / 100 : ℝ)) := by
      have hCeil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ ((3 / 100 : ℝ)))
      have hOne : (1 : ℝ) ≤ (N : ℝ) ^ ((3 / 100 : ℝ)) := Real.one_le_rpow hNGe1 (by norm_num)
      push_cast; linarith
    have hF2 : ((⌈(2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤
        (2 * B ^ 2 / Real.pi + 2) * (N : ℝ) ^ ((121 / 4000 : ℝ)) := by
      have hCeil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ)))
      have hLN : L * (N : ℝ) ^ ((3 / 100 : ℝ)) ≤ (N : ℝ) ^ ((121 / 4000 : ℝ)) := by
        calc L * (N : ℝ) ^ ((3 / 100 : ℝ)) ≤ (N : ℝ) ^ ((1 : ℝ) / 4000) * (N : ℝ) ^ ((3 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_right hLHi (by positivity)
          _ = (N : ℝ) ^ ((121 / 4000 : ℝ)) := by rw [← Real.rpow_add hNPos]; congr 1; norm_num
      have hOne : (1 : ℝ) ≤ (N : ℝ) ^ ((121 / 4000 : ℝ)) := Real.one_le_rpow hNGe1 (by norm_num)
      push_cast
      have hM := mul_le_mul_of_nonneg_left hLN (by positivity : (0 : ℝ) ≤ 2 * B ^ 2 / Real.pi)
      linarith
    have hF3 : ((⌈32 * B * (N : ℝ) ^ ((97 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤
        (32 * B + 2) * (N : ℝ) ^ ((97 / 100 : ℝ)) := by
      have hCeil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 32 * B * (N : ℝ) ^ ((97 / 100 : ℝ)))
      have hOne : (1 : ℝ) ≤ (N : ℝ) ^ ((97 / 100 : ℝ)) := Real.one_le_rpow hNGe1 (by norm_num)
      push_cast; linarith
    have hF4 : (N : ℝ) * (N : ℝ) ^ (-(30 : ℝ)) = (N : ℝ) ^ (-(29 : ℝ)) := by
      rw [← Real.rpow_one_add' hNPos.le (by norm_num)]; norm_num
    rw [hF4]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hF1 hF2 (by positivity) (by positivity)) hF3 (by positivity) (by positivity))
      (by positivity)).trans hUnion
  · -- `2 * N^(-23) ≤ N^(-22)`
    have hEq : (N : ℝ) ^ (-(22 : ℝ)) = (N : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) := by
      rw [← Real.rpow_one_add' hNPos.le (by norm_num)]; norm_num
    rw [hEq]; exact mul_le_mul_of_nonneg_right hN2 (by positivity)

/-! ### Part 3: Auxiliary Smoothness / Lipschitz Helpers on `[0, L⁻¹] × [a, a + 1]` -/

/-- Bounds `|F p - F (0, a)| ≤ 2 * B * (B + 1)` on `[0, L⁻¹] × [a, a + 1]` from `‖D¹ F‖ ≤ B`
and `B⁻¹ ≤ L`. -/
private lemma abs_sub_corner_le_of_fderiv_le {B L a : ℝ} (hB : 0 < B) (hL : B⁻¹ ≤ L)
    {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω)
    (hSub : Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1) ⊆ Ω)
    (hFCD : ContDiffOn ℝ 1 F Ω)
    (hFD1 : ∀ p ∈ Ω, ‖iteratedFDeriv ℝ 1 F p‖ ≤ B)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1)) :
    |F p - F (0, a)| ≤ 2 * B * (B + 1) := by
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hB) hL
  have hInvLLe : L⁻¹ ≤ B := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hB) hL
  have hConv : Convex ℝ (Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1)) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hDiff : ∀ q ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1), DifferentiableAt ℝ F q := fun q hq =>
    (hFCD.contDiffAt (hΩ.mem_nhds (hSub hq))).differentiableAt one_ne_zero
  have hNorm : ∀ q ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1), ‖fderiv ℝ F q‖ ≤ B := fun q hq => by
    refine ContinuousLinearMap.opNorm_le_bound _ hB.le fun v => ?_
    have h1 : ‖(fderiv ℝ F q) v‖ = ‖(iteratedFDeriv ℝ 1 F q) (fun _ : Fin 1 => v)‖ := by
      rw [iteratedFDeriv_one_apply]
    rw [h1]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Fin.prod_univ_one]
    exact mul_le_mul_of_nonneg_right (hFD1 q (hSub hq)) (norm_nonneg v)
  have hLip := hConv.norm_image_sub_le_of_norm_fderiv_le hDiff hNorm
    (⟨⟨le_rfl, (inv_pos.mpr hLPos).le⟩, ⟨le_rfl, by linarith⟩⟩ : ((0 : ℝ), a) ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1))
    hp
  rw [Real.norm_eq_abs] at hLip
  have hDist : ‖p - (0, a)‖ ≤ B + 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    exact max_le
      (by rw [abs_of_nonneg hp.1.1]; linarith only [hp.1.2, hInvLLe])
      (by rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)]; linarith only [hp.2.2, hB])
  calc |F p - F (0, a)| ≤ B * ‖p - (0, a)‖ := hLip
    _ ≤ B * (B + 1) := mul_le_mul_of_nonneg_left hDist hB.le
    _ ≤ 2 * B * (B + 1) := by nlinarith

/-- Bounds `F (t, a) - F (t, y) ≤ B` for `y ∈ [a, a + 1]` from `-F_y ≤ B`. -/
private lemma vertical_drop_le_of_slope_le {B L a t y : ℝ} (hB : 0 < B)
    {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω)
    (hSub : Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1) ⊆ Ω)
    (hFCD : ContDiffOn ℝ 1 F Ω)
    (hFSlope : ∀ p ∈ Ω, B⁻¹ ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ B)
    (ht : t ∈ Icc (0 : ℝ) L⁻¹) (hy : y ∈ Icc a (a + 1)) :
    F (t, a) - F (t, y) ≤ B := by
  have hDiff : ∀ z ∈ Icc a y, HasDerivAt (fun w : ℝ => F (t, w)) (inverseHeightPartialY F (t, z)) z := fun z hz => by
    have hzIn : (t, z) ∈ Ω := hSub ⟨ht, ⟨hz.1, hz.2.trans hy.2⟩⟩
    have hC : ContDiffAt ℝ 1 (F ∘ fun w : ℝ => (t, w)) z :=
      (hFCD.contDiffAt (hΩ.mem_nhds hzIn)).comp z (contDiffAt_const.prodMk contDiffAt_id)
    exact (hC.differentiableAt one_ne_zero).hasDerivAt
  have hLip := (convex_Icc a y).norm_image_sub_le_of_norm_deriv_le
    (f := fun w : ℝ => -F (t, w))
    (fun z hz => (hDiff z hz).neg.differentiableAt)
    (fun z hz => by
      have hzIn : (t, z) ∈ Ω := hSub ⟨ht, ⟨hz.1, hz.2.trans hy.2⟩⟩
      have hNegD : HasDerivAt (fun w : ℝ => -F (t, w)) (-inverseHeightPartialY F (t, z)) z := (hDiff z hz).neg
      rw [hNegD.deriv, Real.norm_eq_abs,
        abs_of_nonneg (le_trans (inv_nonneg.mpr hB.le) (hFSlope (t, z) hzIn).1)]
      exact (hFSlope (t, z) hzIn).2)
    (⟨le_rfl, hy.1⟩ : a ∈ Icc a y) (⟨hy.1, le_rfl⟩ : y ∈ Icc a y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
  have hEq : -F (t, y) - -F (t, a) = F (t, a) - F (t, y) := by ring
  rw [hEq] at hLip
  calc F (t, a) - F (t, y) ≤ |F (t, a) - F (t, y)| := le_abs_self _
    _ ≤ B * |y - a| := hLip
    _ = B * (y - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (by linarith only [hy.2]) hB.le
    _ = B := mul_one B

/-! ### Part 4: Single-`(Tile, Level)` Crossing Bound via DBM Sub-Block Domination -/

set_option maxHeartbeats 4000000 in
/-- **Single-Tile Level-Stepping Bound:**
For any tile center `(t₀, y₀) ∈ [0, L⁻¹] × [a, a + 1]` and level `k ∈ [1, K_lvl]`, on the event
`E_k = {∀ i r, s_sc * p i r ≤ H(r * L⁻¹, y_i) + k * h_lvl}` the probability that ANY curve
inside the tile core (`|y_i - y₀| ≤ σ_tile / 2`, `|r * L⁻¹ - t₀| ≤ τ_tile / 2`) crosses above
`H(r * L⁻¹, y_i) + (k - 1) * h_lvl` is at most `N * N^(-30)`. -/
private theorem tile_level_upperCrossing_le
    {B c₀ r_t r_y C_S r_t_d r_y_d C_disc C_N C_tail : ℝ} {N₀_tile : ℕ}
    (hB : 2 ≤ B) (hc₀ : 0 < c₀) (hc₀Le : c₀ ≤ 1 / (8 * (2 * B)))
    (hrt : 0 < r_t) (hrtLe : r_t ≤ c₀ / 2) (hry : 0 < r_y) (hCS : 0 < C_S)
    (hrtd : 0 < r_t_d) (hrtdLe : r_t_d ≤ r_t / 4) (hryd : 0 < r_y_d) (hrydLe : r_y_d ≤ r_y / 4)
    (hCdisc : 0 < C_disc) (hCN : 0 < C_N) (hCtail : 0 < C_tail)
    (hTail : ∀ R ≥ 0, brownianUnitBridgeMeasure {p | R < ‖p‖} ≤
      ENNReal.ofReal (C_tail * Real.exp (-R ^ 2 / 2)))
    {m : ℕ} {L a t₀ y₀ : ℝ} {Ω : Set (ℝ × ℝ)} {F₀ : ℝ × ℝ → ℝ}
    (hNGe : max 2 N₀_tile ≤ m + 1)
    (hLLo : B⁻¹ ≤ L) (hLHi : L ≤ ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4000))
    (hΩOpen : IsOpen Ω) (hΩSub : Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1) ⊆ Ω)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) L⁻¹) (hy₀ : y₀ ∈ Icc a (a + 1))
    (hF0Corner : F₀ (0, a) = 0)
    (hFCD : ContDiffOn ℝ 36 F₀ Ω)
    (hFPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F₀ p)
    (hFSlope : ∀ p ∈ Ω, B⁻¹ ≤ -inverseHeightPartialY F₀ p ∧ -inverseHeightPartialY F₀ p ≤ B)
    (hFDeriv : ∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Ω, ‖iteratedFDeriv ℝ k F₀ p‖ ≤ B * L ^ (k - 1))
    {x y : Fin (m + 1) → ℝ} {l u : UnitTime → EReal}
    (hl : Continuous l) (hu : Continuous u)
    (hAcc : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u))
    (hxUp : ∀ i : Fin (m + 1), Real.sqrt (L⁻¹ / ((m + 1 : ℕ) : ℝ)) * x i ≤
      F₀ (0, a + ((i.val : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ)))
    (hyUp : ∀ i : Fin (m + 1), Real.sqrt (L⁻¹ / ((m + 1 : ℕ) : ℝ)) * y i ≤
      F₀ (L⁻¹, a + ((i.val : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ)))
    (huUp : ∀ r : UnitTime, scaleERealWall (Real.sqrt (L⁻¹ / ((m + 1 : ℕ) : ℝ))) u r ≤
      (F₀ ((r : ℝ) * L⁻¹, a) : EReal))
    (hlUp : ∀ r : UnitTime, scaleERealWall (Real.sqrt (L⁻¹ / ((m + 1 : ℕ) : ℝ))) l r ≤
      (F₀ ((r : ℝ) * L⁻¹, a + 1) : EReal))
    -- Threshold inequalities for `N = m + 1`:
    (hLog10 : 10 ≤ Real.log ((m + 1 : ℕ) : ℝ))
    (hθIcc : ((Real.log ((m + 1 : ℕ) : ℝ)) ^ (9 : ℕ))⁻¹ ∈ Icc (0 : ℝ) 1)
    (hCNL : C_N * L ≤ ((m + 1 : ℕ) : ℝ))
    (hτrtd : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹ ≤ r_t_d * L⁻¹)
    (hτ4 : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹ ≤ (1 / 4 : ℝ) * L⁻¹)
    (hσryd : (Real.pi * B ^ 2) * (((m + 1 : ℕ) : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹) ≤ (r_y_d / 2) * L⁻¹)
    (h16N : 16 / ((m + 1 : ℕ) : ℝ) ≤ (Real.pi / B ^ 2) * (((m + 1 : ℕ) : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹))
    (hPadY : ((⌊(Real.log ((m + 1 : ℕ) : ℝ)) ^ (12 : ℕ)⌋₊ + 5 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
      (r_y_d / 2) * L⁻¹)
    (hDiscE : C_disc / ((m + 1 : ℕ) : ℝ) ≤ (1 / 200 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(97 / 100 : ℝ)))
    (hPadE : (4 * B) * (((⌊(Real.log ((m + 1 : ℕ) : ℝ)) ^ (12 : ℕ)⌋₊ + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      (1 / 200 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(97 / 100 : ℝ)))
    (hMeshE : (2 * B) * (2 * (((m + 1 : ℕ) : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹) / (((m + 1) ^ 3 : ℕ) : ℝ)) ≤
      (1 / 200 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(97 / 100 : ℝ)))
    (hPolyX : 4 * B ^ 2 + 4 * B + 4 ≤ ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ))
    (hPolyT1 : (c₀ + r_t_d) * L⁻¹ / ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ))
    (hPolyT2 : 2 * ((m + 1 : ℕ) : ℝ) * L / c₀ ≤ ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ))
    (hMeshTail : (((m + 1) ^ 3 + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) *
      Real.exp ((((Real.log ((m + 1 : ℕ) : ℝ)) ^ (9 : ℕ))⁻¹) ^ 2 *
        ((2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8 * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 8) -
        ((Real.log ((m + 1 : ℕ) : ℝ)) ^ (9 : ℕ))⁻¹ *
          ((⌊(Real.log ((m + 1 : ℕ) : ℝ)) ^ (12 : ℕ)⌋₊ : ℝ) + 1 / 2 -
            4096 * 2 * Real.log ((m + 1 : ℕ) : ℝ)))) ≤
      (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(30 : ℝ)))
    (hOscTail : ((2 * (m + 1) ^ 3 * (m + 1) : ℕ) : ℝ) * (2 * C_tail *
      Real.exp (-(((1 / 100 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(97 / 100 : ℝ))) /
        Real.sqrt (2 * (((m + 1 : ℕ) : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹) /
          (((m + 1 : ℕ) : ℝ) * (((m + 1) ^ 3 : ℕ) : ℝ)))) ^ 2 / 2)) ≤
      (1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(30 : ℝ)))
    (hSepHalf : ((m + 1 : ℕ) : ℝ) * C_tail *
      Real.exp (-((1 / (6 * B * ((m + 1 : ℕ) : ℝ))) /
        (4 * Real.sqrt (2 * (((m + 1 : ℕ) : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹) /
          (((m + 1 : ℕ) : ℝ) * (((m + 1) ^ 3 : ℕ) : ℝ))))) ^ 2 / 2) ≤ 1 / 2)
    (hHalf30 : (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(30 : ℝ)) ≤ 1 / 2)
    -- Upstream matching & discretization oracles:
    (hTileMatch : ∀ {F_k : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 36 F_k Ω →
      (∀ p ∈ Ω, SatisfiesInverseHeightEquation F_k p) →
      (∀ p ∈ Ω, B⁻¹ ≤ -inverseHeightPartialY F_k p ∧ -inverseHeightPartialY F_k p ≤ B) →
      (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Ω, ‖iteratedFDeriv ℝ k F_k p‖ ≤ B * L ^ (k - 1)) →
      let N : ℕ := m + 1
      let δ : ℝ := (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ^ 2
      let τ_tile : ℝ := (N : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹
      let c_y : ℝ := -inverseHeightPartialY F_k (t₀, y₀)
      let σ_tile : ℝ := (Real.pi / c_y ^ 2) * τ_tile
      let W : ℝ × ℝ → ℝ := tileLocalSuper F_k L δ τ_tile c_y t₀ y₀
      let x_star : ℝ := W (t₀, y₀)
      let ρs : ℝ := c_y⁻¹
      let us : ℝ := -deriv (fun t : ℝ => W (t, y₀)) t₀
      let τs : ℝ := c₀ * L⁻¹
      let η : ℝ := Real.pi * τs * ρs
      let x_c : ℝ := x_star + τs * us
      let ws : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
      τ_tile ≤ (r_t / 4) * L⁻¹ ∧ σ_tile ≤ (r_y / 4) * L⁻¹ ∧
      ∃ (ρ₀ : ℝ → ℝ) (a_box b_box : ℝ) (S : ℝ × ℝ → ℝ),
        a_box < x_c ∧ x_c < b_box ∧ b_box - a_box = ρs⁻¹ ∧
        ContinuousOn ρ₀ (Icc a_box b_box) ∧
        Measurable ρ₀ ∧
        (∀ ξ ∈ Icc a_box b_box, ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs) ∧
        (∀ ξ, ξ ∉ Icc a_box b_box → ρ₀ ξ = 0) ∧
        (∫ ξ : ℝ, ρ₀ ξ = 1) ∧
        (let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
         IsProbabilityMeasure μ₀ ∧
         stieltjesTransform μ₀ ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I ∧
         (∀ w ∈ Metric.ball ws (η / 2), 0 < w.im ∧ τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4) ∧
         ∀ [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ≠ 0) (hτsPos : 0 < τs),
           let y_star : ℝ := (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos).real (Ioi x_star)
           let Ω_S : Set (ℝ × ℝ) :=
             Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) ×ˢ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)
           S (τs, y_star) = x_star ∧
           ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S ∧
           (∀ p ∈ Ω_S, (4 * B)⁻¹ ≤ -inverseHeightPartialY S p ∧ -inverseHeightPartialY S p ≤ 4 * B) ∧
           (∀ p ∈ Ω_S, ∀ (hp1 : 0 < p.1),
             (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) = p.2) ∧
           (∀ (Δt Δy : ℝ), |Δt| ≤ (r_t / 4) * L⁻¹ → |Δy| ≤ (r_y / 4) * L⁻¹ →
             ∀ u ∈ Icc (0 : ℝ) 1,
               |iteratedDeriv 1 (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) u| ≤
                 C_S * L⁻¹ * (L * max |Δt| |Δy|)) ∧
           (∀ Δt Δy : ℝ, |Δt| ≤ τ_tile → |Δy| ≤ σ_tile →
             (∀ u ∈ Icc (0 : ℝ) 1, (t₀ + u * Δt, y₀ + u * Δy) ∈ Ω) →
             |S (τs + Δt, y_star + Δy) - W (t₀ + Δt, y₀ + Δy)| ≤ (1 / 100 : ℝ) * δ * τ_tile ^ 2)))
    (hDiscOracle : ∀ {x_star ρs us : ℝ},
      (2 * B)⁻¹ ≤ ρs → ρs ≤ 2 * B → |us| ≤ 2 * B →
      ∀ {ρ₀ : ℝ → ℝ} {a_box b_box : ℝ} {S : ℝ × ℝ → ℝ},
        a_box < x_star + (c₀ * L⁻¹) * us →
        x_star + (c₀ * L⁻¹) * us < b_box →
        b_box - a_box = ρs⁻¹ →
        ContinuousOn ρ₀ (Icc a_box b_box) →
        Measurable ρ₀ →
        (∀ ξ ∈ Icc a_box b_box, ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs) →
        (∀ ξ, ξ ∉ Icc a_box b_box → ρ₀ ξ = 0) →
        (∫ ξ : ℝ, ρ₀ ξ = 1) →
        let τs := c₀ * L⁻¹
        let η := Real.pi * τs * ρs
        let x_c := x_star + τs * us
        let ws : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
        let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
        ∀ [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ≠ 0) (hτsPos : 0 < τs),
          stieltjesTransform μ₀ ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I →
          (∀ w ∈ Metric.ball ws (η / 2), 0 < w.im ∧ τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4) →
          let y_star : ℝ := (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos).real (Ioi x_star)
          let Ω_S : Set (ℝ × ℝ) :=
            Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) ×ˢ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)
          S (τs, y_star) = x_star →
          ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S →
          (∀ p ∈ Ω_S, ∀ (hp1 : 0 < p.1),
            (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) = p.2) →
          (∀ (Δt Δy : ℝ), |Δt| ≤ (r_t / 4) * L⁻¹ → |Δy| ≤ (r_y / 4) * L⁻¹ →
            ∀ u ∈ Icc (0 : ℝ) 1,
              |iteratedDeriv 1 (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) u| ≤
                C_S * L⁻¹ * (L * max |Δt| |Δy|)) →
          ∃ (x_dbm : closedChamber (m + 1)) (Γ_N : ℝ → ℕ → ℝ),
            (∀ i : Fin (m + 1), |x_dbm.val i - x_star| ≤ 2 * (2 * B)) ∧
            (let μ_N : Measure ℝ := dysonEmpiricalLaw x_dbm.val
             let hμ_N := dysonEmpiricalLaw_ne_zero x_dbm.val
             let y_star_N : ℝ := (semicircleFreeConvolutionMeasure μ_N hμ_N hτsPos).real (Ioi x_star)
             (∀ {τ : ℝ}, τs / 2 ≤ τ → ∀ (hτ : 0 < τ) (ξ : ℝ),
               semicircleConvolutionDensity μ_N hμ_N hτ ξ ≤ 3 * (2 * B)) ∧
             (∀ {τ : ℝ}, τs / 2 ≤ τ → ∀ (hτ : 0 < τ),
               (∀ j < m + 1, (semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi (Γ_N τ j)) =
                 ((j : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ)) ∧
               (∀ i j : ℕ, i < j → j < m + 1 →
                 Γ_N τ j + 1 / (3 * (2 * B) * ((m + 1 : ℕ) : ℝ)) ≤ Γ_N τ i)) ∧
             4 * r_y_d * L⁻¹ ≤ y_star_N ∧
             4 * r_y_d * L⁻¹ ≤ 1 - y_star_N ∧
             (∀ {τ : ℝ}, τ ∈ Icc (τs - r_t_d * L⁻¹) (τs + r_t_d * L⁻¹) →
               ∀ j < m + 1, |((j : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ) - y_star_N| ≤ r_y_d * L⁻¹ →
                 |Γ_N τ j - S (τ, y_star + (((j : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ) - y_star_N))| ≤
                   C_disc / ((m + 1 : ℕ) : ℝ))))
    -- Level index `k ∈ [1, K_lvl]`:
    {k_lvl : ℕ} (hk1 : 1 ≤ k_lvl)
    (hkHi : ((k_lvl - 1 : ℕ) : ℝ) * ((1 / 32 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(97 / 100 : ℝ))) ≤ B + 1) :
    let N : ℕ := m + 1
    let s_sc : ℝ := Real.sqrt (L⁻¹ / (N : ℝ))
    let δ : ℝ := (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ^ 2
    let τ_tile : ℝ := (N : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹
    let ε_tile : ℝ := (N : ℝ) ^ (-(97 / 100 : ℝ))
    let h_lvl : ℝ := (1 / 32 : ℝ) * ε_tile
    let c_y : ℝ := -inverseHeightPartialY F₀ (t₀, y₀)
    let σ_tile : ℝ := (Real.pi / c_y ^ 2) * τ_tile
    let H : ℝ × ℝ → ℝ := tileGlobalSuper F₀ L δ τ_tile
    let y_idx (i : ℕ) : ℝ := a + ((i : ℝ) + 1 / 2) / (N : ℝ)
    let E_k : Set (BridgeFamily N) :=
      {p | ∀ i : Fin N, ∀ r : UnitTime, s_sc * p i r ≤ H ((r : ℝ) * L⁻¹, y_idx i.val) + (k_lvl : ℝ) * h_lvl}
    let P := normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
    P (E_k ∩ {p | ∃ i : Fin N, |y_idx i.val - y₀| ≤ σ_tile / 2 ∧
        ∃ r : UnitTime, |(r : ℝ) * L⁻¹ - t₀| ≤ τ_tile / 2 ∧
          H ((r : ℝ) * L⁻¹, y_idx i.val) + ((k_lvl - 1 : ℕ) : ℝ) * h_lvl < s_sc * p i r}) ≤
      ENNReal.ofReal ((N : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by
  intro N s_sc δ τ_tile ε_tile h_lvl c_y σ_tile H y_idx E_k P
  have hBPos : 0 < B := by linarith
  have hN2 : 2 ≤ N := (le_max_left 2 N₀_tile).trans hNGe
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hInvNPos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hNGe2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hLLo
  have hInvLLe : L⁻¹ ≤ B := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hBPos) hLLo
  have hsScPos : 0 < s_sc := Real.sqrt_pos.mpr (div_pos (inv_pos.mpr hLPos) hNPos)
  have hδPos : 0 < δ := by dsimp only [δ]; positivity
  have hτPos : 0 < τ_tile := by dsimp only [τ_tile]; positivity
  have hεPos : 0 < ε_tile := by dsimp only [ε_tile]; positivity
  have hεEq : δ * τ_tile ^ 2 = ε_tile := by
    dsimp only [δ, τ_tile, ε_tile]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNPos.le]
    have hL2 : L ^ 2 * (L⁻¹) ^ 2 = 1 := by field_simp [hLPos.ne']
    calc (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ^ 2 * ((N : ℝ) ^ (-(3 / 100 : ℝ) * 2) * (L⁻¹) ^ 2)
        = ((N : ℝ) ^ (-(91 / 100 : ℝ)) * (N : ℝ) ^ (-(3 / 100 : ℝ) * 2)) * (L ^ 2 * (L⁻¹) ^ 2) := by ring
      _ = (N : ℝ) ^ (-(97 / 100 : ℝ)) * 1 := by rw [← Real.rpow_add hNPos, hL2]; norm_num
      _ = (N : ℝ) ^ (-(97 / 100 : ℝ)) := mul_one _
  have hp0Ω : (t₀, y₀) ∈ Ω := hΩSub ⟨ht₀, hy₀⟩
  have hcyLo : B⁻¹ ≤ c_y := (hFSlope (t₀, y₀) hp0Ω).1
  have hcyHi : c_y ≤ B := (hFSlope (t₀, y₀) hp0Ω).2
  have hcyPos : 0 < c_y := lt_of_lt_of_le (inv_pos.mpr hBPos) hcyLo
  have hσPos : 0 < σ_tile := by dsimp only [σ_tile]; positivity
  have hσLo : (Real.pi / B ^ 2) * τ_tile ≤ σ_tile := by
    dsimp only [σ_tile]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left Real.pi_pos.le (sq_pos_of_pos hcyPos) (pow_le_pow_left₀ hcyPos.le hcyHi 2))
      hτPos.le
  have hσHi : σ_tile ≤ (Real.pi * B ^ 2) * τ_tile := by
    dsimp only [σ_tile]
    refine mul_le_mul_of_nonneg_right ?_ hτPos.le
    rw [div_le_iff₀ (sq_pos_of_pos hcyPos)]
    have hInv : (B⁻¹) ^ 2 ≤ c_y ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hBPos.le) hcyLo 2
    have hMul := mul_le_mul_of_nonneg_left hInv (by positivity : (0 : ℝ) ≤ Real.pi * B ^ 2)
    refine le_trans ?_ hMul
    have hCancel : Real.pi * B ^ 2 * (B⁻¹) ^ 2 = Real.pi := by field_simp [hBPos.ne']
    exact hCancel.ge
  have hσryd' : σ_tile ≤ (r_y_d / 2) * L⁻¹ := hσHi.trans hσryd
  have h16N' : 16 / (N : ℝ) ≤ σ_tile := h16N.trans hσLo
  have h16N'' : 16 * (1 / (N : ℝ)) ≤ σ_tile := by simpa only [mul_one_div] using h16N'
  -- Step 1: Shifted PDE solution `F_k(p) = F₀(p) + lam_shift` & tile subordinated matching!
  let lam_shift : ℝ := ((k_lvl - 1 : ℕ) : ℝ) * h_lvl - (1 / 20 : ℝ) * ε_tile
  let F_k (p : ℝ × ℝ) : ℝ := F₀ p + lam_shift
  have hFkCD : ContDiffOn ℝ 36 F_k Ω := hFCD.add contDiffOn_const
  have hFkDerivY (p : ℝ × ℝ) : inverseHeightPartialY F_k p = inverseHeightPartialY F₀ p := by
    unfold inverseHeightPartialY; exact deriv_add_const lam_shift
  have hFkPDE (p : ℝ × ℝ) (hp : p ∈ Ω) : SatisfiesInverseHeightEquation F_k p := by
    unfold SatisfiesInverseHeightEquation inverseHeightSecondT inverseHeightSecondY
    rw [hFkDerivY p]
    have h1 : deriv (fun t : ℝ => F_k (t, p.2)) = deriv (fun t : ℝ => F₀ (t, p.2)) := by
      ext t; exact deriv_add_const lam_shift
    have h2 : deriv (fun y : ℝ => F_k (p.1, y)) = deriv (fun y : ℝ => F₀ (p.1, y)) := by
      ext y; exact deriv_add_const lam_shift
    rw [h1, h2]; exact hFPDE p hp
  have hFkSlope (p : ℝ × ℝ) (hp : p ∈ Ω) :
      B⁻¹ ≤ -inverseHeightPartialY F_k p ∧ -inverseHeightPartialY F_k p ≤ B := by
    rw [hFkDerivY p]; exact hFSlope p hp
  have hFkDeriv (j : ℕ) (hj1 : 1 ≤ j) (hj36 : j ≤ 36) (p : ℝ × ℝ) (hp : p ∈ Ω) :
      ‖iteratedFDeriv ℝ j F_k p‖ ≤ B * L ^ (j - 1) := by
    have hEq : iteratedFDeriv ℝ j F_k p = iteratedFDeriv ℝ j F₀ p := by
      have hC : ContDiffAt ℝ j F₀ p := (hFCD.of_le (by exact_mod_cast hj36)).contDiffAt (hΩOpen.mem_nhds hp)
      have hAdd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) hC (contDiffAt_const (c := lam_shift))
      have hZ : iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => lam_shift) p = 0 := by
        rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]; rfl
      rw [show F_k = F₀ + fun _ => lam_shift from rfl, hAdd, hZ, add_zero]
    rw [hEq]; exact hFDeriv j hj1 hj36 p hp
  obtain ⟨_, _, ρ₀, a_box, b_box, S, haLt, hLtB, hBoxLen, hρCont, hρMeas, hρBds, hρOut, hρInt1,
      hProb, hm0Ws, hBall0, hSRest⟩ :=
    hTileMatch hFkCD hFkPDE hFkSlope hFkDeriv
  rw [hFkDerivY (t₀, y₀)] at haLt hLtB hBoxLen hρBds hm0Ws hBall0 hSRest
  let W_k : ℝ × ℝ → ℝ := tileLocalSuper F_k L δ τ_tile c_y t₀ y₀
  let W₀ : ℝ × ℝ → ℝ := tileLocalSuper F₀ L δ τ_tile c_y t₀ y₀
  have hWkEq (p : ℝ × ℝ) : W_k p = W₀ p + lam_shift := by
    dsimp only [W_k, W₀, tileLocalSuper, tileGlobalSuper, F_k]; ring
  let x_star : ℝ := W_k (t₀, y₀)
  let ρs : ℝ := c_y⁻¹
  let us : ℝ := -deriv (fun t : ℝ => W_k (t, y₀)) t₀
  let τs : ℝ := c₀ * L⁻¹
  have hτsPos : 0 < τs := by dsimp only [τs]; positivity
  let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
  haveI : IsProbabilityMeasure μ₀ := hProb
  have hμ₀ : μ₀ ≠ 0 := IsProbabilityMeasure.ne_zero μ₀
  let y_star : ℝ := (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos).real (Ioi x_star)
  let Ω_S : Set (ℝ × ℝ) :=
    Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) ×ˢ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)
  obtain ⟨hS0, hSCD, hSSlope, hSTail, hSRay1, hSApprox⟩ := hSRest hμ₀ hτsPos
  -- Step 2: Check `ρs, us` bounds and invoke `hDiscOracle` to get `x_dbm, Γ_N`!
  have hρsLo : (2 * B)⁻¹ ≤ ρs :=
    (inv_anti₀ hBPos (by linarith : B ≤ 2 * B)).trans (inv_anti₀ hcyPos hcyHi)
  have hρsHi : ρs ≤ 2 * B :=
    (by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hBPos) hcyLo : c_y⁻¹ ≤ B).trans (by linarith)
  have husBd : |us| ≤ 2 * B := by
    -- `deriv (fun t => W_k (t, y₀)) t₀ = deriv (fun t => F₀ (t, y₀)) t₀ + δ * (L⁻¹ - 2 * t₀)`
    have hFCDt : ContDiffAt ℝ 36 (F₀ ∘ fun t : ℝ => (t, y₀)) t₀ :=
      (hFCD.contDiffAt (hΩOpen.mem_nhds hp0Ω)).comp t₀ (contDiffAt_id.prodMk contDiffAt_const)
    have hFD : HasDerivAt (fun t : ℝ => F₀ (t, y₀)) (deriv (fun t : ℝ => F₀ (t, y₀)) t₀) t₀ :=
      (hFCDt.differentiableAt (by simp)).hasDerivAt
    have hQD : HasDerivAt (fun t : ℝ => lam_shift + δ * t * (L⁻¹ - t) + (1 / 2 : ℝ) * δ * τ_tile ^ 2 +
        tileQuadTilt c_y δ τ_tile (t - t₀) (y₀ - y₀)) (δ * (L⁻¹ - 2 * t₀)) t₀ := by
      have h1 : HasDerivAt (fun t : ℝ => δ * t * (L⁻¹ - t)) (δ * (L⁻¹ - 2 * t₀)) t₀ := by
        have ha := ((hasDerivAt_id' t₀).const_mul δ).mul ((hasDerivAt_const t₀ L⁻¹).sub (hasDerivAt_id' t₀))
        convert ha using 1; dsimp only [Pi.sub_apply]; ring
      have h2 : HasDerivAt (fun t : ℝ => tileQuadTilt c_y δ τ_tile (t - t₀) (y₀ - y₀)) 0 t₀ := by
        unfold tileQuadTilt
        exact ((((((hasDerivAt_id' t₀).sub_const t₀).pow 2).add_const _).const_mul ((1 / 2 : ℝ) * δ)).sub_const _).congr_deriv (by ring)
      have hc1 := ((hasDerivAt_const t₀ lam_shift).add h1).add (hasDerivAt_const t₀ ((1 / 2 : ℝ) * δ * τ_tile ^ 2))
      simpa only [Pi.add_def, zero_add, add_zero] using! hc1.add h2
    have hFun : (fun t : ℝ => W_k (t, y₀)) = (fun t => F₀ (t, y₀)) + fun t =>
        (lam_shift + δ * t * (L⁻¹ - t) + (1 / 2 : ℝ) * δ * τ_tile ^ 2 +
          tileQuadTilt c_y δ τ_tile (t - t₀) (y₀ - y₀)) := by
      funext t; dsimp only [W_k, tileLocalSuper, tileGlobalSuper, F_k, Pi.add_apply]; ring
    have hDerivEq : deriv (fun t : ℝ => W_k (t, y₀)) t₀ =
        deriv (fun t : ℝ => F₀ (t, y₀)) t₀ + δ * (L⁻¹ - 2 * t₀) := by
      rw [hFun, (hFD.add hQD).deriv]
    have hFtBd : |deriv (fun t : ℝ => F₀ (t, y₀)) t₀| ≤ B := by
      have hF1 : ‖iteratedFDeriv ℝ 1 F₀ (t₀, y₀)‖ ≤ B := by
        simpa only [Nat.sub_self, pow_zero, mul_one] using hFDeriv 1 le_rfl (by omega) (t₀, y₀) hp0Ω
      have hComp := ((hFCD.contDiffAt (hΩOpen.mem_nhds hp0Ω)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ y₀))
      change HasDerivAt (fun t : ℝ => F₀ (t, y₀)) ((fderiv ℝ F₀ (t₀, y₀)) (1, 0)) t₀ at hComp
      rw [hComp.deriv, ← Real.norm_eq_abs,
        show (fderiv ℝ F₀ (t₀, y₀)) (1, 0) = (iteratedFDeriv ℝ 1 F₀ (t₀, y₀)) (fun _ : Fin 1 => (1, 0)) by
          rw [iteratedFDeriv_one_apply]]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [Fin.prod_univ_one]
      have hV1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hV1, mul_one]; exact hF1
    have hShiftBd : |δ * (L⁻¹ - 2 * t₀)| ≤ B := by
      have hAbsT : |L⁻¹ - 2 * t₀| ≤ L⁻¹ := abs_le.mpr ⟨by linarith [ht₀.1, ht₀.2], by linarith [ht₀.1, ht₀.2]⟩
      rw [abs_mul, abs_of_pos hδPos]
      have hδL : δ * L⁻¹ = (N : ℝ) ^ (-(91 / 100 : ℝ)) * L := by
        dsimp only [δ]; field_simp [hLPos.ne']
      have hLe1 : (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ≤ 1 := by
        calc (N : ℝ) ^ (-(91 / 100 : ℝ)) * L
            ≤ (N : ℝ) ^ (-(91 / 100 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4000) :=
              mul_le_mul_of_nonneg_left hLHi (by positivity)
          _ = (N : ℝ) ^ (-(3639 / 4000 : ℝ)) := by rw [← Real.rpow_add hNPos]; congr 1; norm_num
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      calc δ * |L⁻¹ - 2 * t₀| ≤ δ * L⁻¹ := mul_le_mul_of_nonneg_left hAbsT hδPos.le
        _ ≤ 1 := hδL ▸ hLe1
        _ ≤ B := by linarith
    dsimp only [us]
    rw [abs_neg, hDerivEq]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨x_dbm, Γ_N, hxDbmBd, hDensCap, hQuantN, hMarginLo, hMarginHi, hQuantApprox⟩ :=
    hDiscOracle hρsLo hρsHi husBd haLt hLtB hBoxLen hρCont hρMeas hρBds hρOut hρInt1
      hμ₀ hτsPos hm0Ws hBall0 hS0 hSCD hSTail hSRay1
  let μ_N : Measure ℝ := dysonEmpiricalLaw x_dbm.val
  let hμ_N := dysonEmpiricalLaw_ne_zero x_dbm.val
  let y_star_N : ℝ := (semicircleFreeConvolutionMeasure μ_N hμ_N hτsPos).real (Ioi x_star)
  -- Step 3: Set up tile time cut `[t_L, t_R] ⊆ [0, L⁻¹]` and DBM interval `[s₁, s₂]`!
  let t_L : ℝ := max 0 (t₀ - τ_tile)
  let t_R : ℝ := min L⁻¹ (t₀ + τ_tile)
  have htL_mem : t_L ∈ Icc (0 : ℝ) L⁻¹ := ⟨le_max_left _ _, max_le (inv_pos.mpr hLPos).le (by linarith [ht₀.2, hτPos])⟩
  have htR_mem : t_R ∈ Icc (0 : ℝ) L⁻¹ := ⟨le_min (inv_pos.mpr hLPos).le (by linarith [ht₀.1, hτPos]), min_le_left _ _⟩
  have hdtLo : τ_tile ≤ t_R - t_L := by
    dsimp only [t_L, t_R]
    by_cases h1 : 0 ≤ t₀ - τ_tile
    · rw [max_eq_right h1]
      by_cases h2 : t₀ + τ_tile ≤ L⁻¹
      · rw [min_eq_right h2]; linarith
      · rw [min_eq_left (le_of_not_ge h2)]; linarith [ht₀.2]
    · rw [max_eq_left (le_of_not_ge h1)]
      have h2 : t₀ + τ_tile ≤ L⁻¹ := by linarith [hτ4, h1]
      rw [min_eq_right h2]; linarith [ht₀.1]
  have hdtHi : t_R - t_L ≤ 2 * τ_tile := by
    have h1 : t_R ≤ t₀ + τ_tile := min_le_right _ _
    have h2 : t₀ - τ_tile ≤ t_L := le_max_right _ _
    linarith
  have hdtPos : 0 < t_R - t_L := lt_of_lt_of_le hτPos hdtLo
  let u_L : UnitTime := ⟨t_L * L, mul_nonneg htL_mem.1 hLPos.le,
    by simpa only [inv_mul_cancel₀ hLPos.ne'] using mul_le_mul_of_nonneg_right htL_mem.2 hLPos.le⟩
  let u_R : UnitTime := ⟨t_R * L, mul_nonneg htR_mem.1 hLPos.le,
    by simpa only [inv_mul_cancel₀ hLPos.ne'] using mul_le_mul_of_nonneg_right htR_mem.2 hLPos.le⟩
  have huLR : u_L < u_R := by
    change t_L * L < t_R * L; exact mul_lt_mul_of_pos_right (by linarith) hLPos
  have hduEq : ((u_R : ℝ) - (u_L : ℝ)) = (t_R - t_L) * L := by
    change t_R * L - t_L * L = (t_R - t_L) * L; ring
  -- PDE time corresponding to interior unit time `s : UnitTime`:
  let t_cut (s : UnitTime) : ℝ := ((bridgeCutTime u_L u_R huLR.le s : UnitTime) : ℝ) * L⁻¹
  have htCutEq (s : UnitTime) : t_cut s = t_L + (s : ℝ) * (t_R - t_L) := by
    dsimp only [t_cut]; rw [bridgeCutTime_coe, hduEq]
    change (t_L * L + (t_R - t_L) * L * (s : ℝ)) * L⁻¹ = t_L + (s : ℝ) * (t_R - t_L)
    field_simp [hLPos.ne']
  have htCutMem (s : UnitTime) : t_cut s ∈ Icc t_L t_R := by
    rw [htCutEq s]
    exact ⟨by nlinarith only [s.property.1, hdtPos], by nlinarith only [s.property.2, hdtPos]⟩
  have htCutTile (s : UnitTime) : |t_cut s - t₀| ≤ τ_tile := by
    have h1 := htCutMem s
    have h2 : t₀ - τ_tile ≤ t_L := le_max_right _ _
    have h3 : t_R ≤ t₀ + τ_tile := min_le_right _ _
    exact abs_le.mpr ⟨by linarith only [h1.1, h2], by linarith only [h1.2, h3]⟩
  -- DBM times `τ₁, τ₂` and `s₁, s₂`:
  let τ₁ : ℝ := τs + (t_L - t₀)
  let τ₂ : ℝ := τs + (t_R - t₀)
  have hτ12 : τ₁ < τ₂ := by dsimp only [τ₁, τ₂]; linarith only [hdtPos]
  have hτ1Lo : τs / 2 ≤ τ₁ := by
    have h1 : t₀ - τ_tile ≤ t_L := le_max_right _ _
    have h2 : τ_tile ≤ (r_t / 4) * L⁻¹ := hτrtd.trans (mul_le_mul_of_nonneg_right hrtdLe (inv_nonneg.mpr hLPos.le))
    have h3 : r_t / 4 ≤ c₀ / 2 := by linarith only [hrtLe, hc₀]
    dsimp only [τ₁, τs]
    have h4 := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hLPos.le)
    linarith only [h1, h2, h4]
  have hτ1Pos : 0 < τ₁ := lt_of_lt_of_le (half_pos hτsPos) hτ1Lo
  let s₁ : ℝ := τ₁ / (N : ℝ)
  let s₂ : ℝ := τ₂ / (N : ℝ)
  have hs₁Pos : 0 < s₁ := div_pos hτ1Pos hNPos
  have hs₁₂ : s₁ < s₂ := div_lt_div_of_pos_right hτ12 hNPos
  have hΔsEq : s₂ - s₁ = (t_R - t_L) / (N : ℝ) := by
    dsimp only [s₁, s₂, τ₁, τ₂]; field_simp [hNPos.ne']; ring
  let c_dyson : ℝ := Real.sqrt (s₂ - s₁)
  let c_seg : ℝ := Real.sqrt ((u_R : ℝ) - (u_L : ℝ))
  have hcDysonPos : 0 < c_dyson := Real.sqrt_pos.mpr (sub_pos.mpr hs₁₂)
  have hcSegPos : 0 < c_seg := Real.sqrt_pos.mpr (sub_pos.mpr (show (u_L : ℝ) < (u_R : ℝ) from huLR))
  have hcProdEq : s_sc * c_seg = c_dyson := by
    dsimp only [s_sc, c_seg, c_dyson]
    rw [← Real.sqrt_mul (by positivity), hduEq, hΔsEq]
    congr 1; field_simp [hLPos.ne', hNPos.ne']
  -- Step 4: DBM uniform rigidity on `[s₁, s₂]` using `M = N ^ 3`!
  let M : ℕ := N ^ 3
  have hMPos : 0 < M := by dsimp only [M]; positivity
  let padding : ℕ := ⌊(Real.log (N : ℝ)) ^ (12 : ℕ)⌋₊
  let θ : ℝ := ((Real.log (N : ℝ)) ^ (9 : ℕ))⁻¹
  let η_osc : ℝ := (1 / 100 : ℝ) * ε_tile
  let sep : ℝ := 1 / (6 * B * (N : ℝ))
  let Γ_u (s : UnitTime) (j : ℕ) : ℝ := Γ_N (τ₁ + (s : ℝ) * (τ₂ - τ₁)) j
  have hτOfU (s : UnitTime) : τ₁ + (s : ℝ) * (τ₂ - τ₁) = τs + (t_cut s - t₀) := by
    rw [htCutEq s]; dsimp only [τ₁, τ₂]; ring
  have hτOfUMem (s : UnitTime) : τ₁ + (s : ℝ) * (τ₂ - τ₁) ∈ Icc (τs - r_t_d * L⁻¹) (τs + r_t_d * L⁻¹) := by
    rw [hτOfU s]
    have h1 := abs_le.mp ((htCutTile s).trans hτrtd)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hτOfUGeHalf (s : UnitTime) : τs / 2 ≤ τ₁ + (s : ℝ) * (τ₂ - τ₁) := by
    have hPos : 0 ≤ (s : ℝ) * (τ₂ - τ₁) := mul_nonneg s.property.1 (sub_pos.mpr hτ12).le
    linarith only [hτ1Lo, hPos]
  -- Check polynomial source bounds for `x_dbm` with `D = 2`:
  have hxStarBd : |x_star| ≤ 4 * B ^ 2 + 4 := by
    have hF0Bd := abs_sub_corner_le_of_fderiv_le hBPos hLLo hΩOpen hΩSub
      (hFCD.of_le (by norm_num)) (fun p hp => by simpa only [Nat.sub_self, pow_zero, mul_one] using hFDeriv 1 le_rfl (by omega) p hp)
      (p := (t₀, y₀)) ⟨ht₀, hy₀⟩
    rw [hF0Corner, sub_zero] at hF0Bd
    have hBar := (tile_supersolution_barriers (F := F₀) (L := L) (δ := δ) (τ_tile := τ_tile)
      (c_y := c_y) (t₀ := t₀) (y₀ := y₀) hδPos.le hcyPos).1 (t₀, y₀) ht₀
    have hW0Eq : W₀ (t₀, y₀) = tileGlobalSuper F₀ L δ τ_tile (t₀, y₀) - (1 / 4 : ℝ) * δ * τ_tile ^ 2 := by
      dsimp only [W₀, tileLocalSuper, tileQuadTilt]; ring
    have hδL2 : δ * L⁻¹ ^ 2 = (N : ℝ) ^ (-(91 / 100 : ℝ)) := by
      dsimp only [δ]; field_simp [hLPos.ne']
    have hN91 : (N : ℝ) ^ (-(91 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hN97 : ε_tile ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hW0Abs : |W₀ (t₀, y₀)| ≤ 2 * B * (B + 1) + 1 := by
      rw [hW0Eq, mul_assoc (1 / 4 : ℝ) δ _, hεEq]
      have h1 := abs_le.mp hF0Bd
      rw [mul_assoc (1 / 4 : ℝ) δ _, hδL2, mul_assoc (1 / 2 : ℝ) δ _, hεEq] at hBar
      exact abs_le.mpr ⟨by linarith only [hBar.1, h1.1, hN97], by linarith only [hBar.2, h1.2, hN91, hN97]⟩
    have hLamAbs : |lam_shift| ≤ B + 2 := by
      have hNN : (0 : ℝ) ≤ ((k_lvl - 1 : ℕ) : ℝ) * h_lvl := by positivity
      dsimp only [lam_shift, h_lvl, ε_tile, N] at hNN hN97 hεPos ⊢
      exact abs_le.mpr ⟨by linarith only [hN97, hNN, hB], by linarith only [hkHi, hεPos]⟩
    dsimp only [x_star]; rw [hWkEq]
    have hTri := abs_add_le (W₀ (t₀, y₀)) lam_shift
    nlinarith only [hW0Abs, hLamAbs, hB, hTri]
  have hxDbmPoly (i : Fin N) : |x_dbm.val i| ≤ (criticalCount m) ^ (2 : ℝ) := by
    have hCrit : criticalCount m = (N : ℝ) := by unfold criticalCount; dsimp only [N]; push_cast; rfl
    rw [hCrit]
    have h1 := hxDbmBd i
    have h2 : |x_dbm.val i| ≤ |x_star| + 4 * B := by
      have hT := abs_sub_abs_le_abs_sub (x_dbm.val i) x_star; linarith
    linarith [h2, hxStarBd, hPolyX]
  -- Single-time DBM rank-band tail at every mesh time `r : Fin (M + 1)`:
  let p_mesh : ℝ≥0∞ := ENNReal.ofReal (2 * (N : ℝ) *
    Real.exp (θ ^ 2 * ((2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8) -
      θ * ((padding : ℝ) + 1 / 2 - 4096 * 2 * Real.log (N : ℝ))))
  have hMeshBound (r : Fin (M + 1)) :
      let u_m := meshUnitTime M hMPos r
      dysonMotionMeasure (s₁ + (u_m : ℝ) * (s₂ - s₁)) x_dbm
        {y_v | ¬∀ i : Fin N,
          (padding ≤ i.val → y_v i.rev ≤ Γ_u u_m (i.val - padding)) ∧
          (i.val + padding < N → Γ_u u_m (i.val + padding) ≤ y_v i.rev)} ≤ p_mesh := by
    intro u_m
    let t_d : ℝ := s₁ + (u_m : ℝ) * (s₂ - s₁)
    have htdPos : 0 < t_d := add_pos_of_pos_of_nonneg hs₁Pos (mul_nonneg u_m.property.1 (sub_pos.mpr hs₁₂).le)
    have hτdEq : t_d * criticalCount m = τ₁ + (u_m : ℝ) * (τ₂ - τ₁) := by
      have hCrit : criticalCount m = (N : ℝ) := by unfold criticalCount; dsimp only [N]; push_cast; rfl
      rw [hCrit]; dsimp only [t_d, s₁, s₂]; field_simp [hNPos.ne']
    have hτdPos : 0 < t_d * criticalCount m := mul_pos htdPos (criticalCount_pos m)
    have hCritEq : criticalCount m = (N : ℝ) := by unfold criticalCount; dsimp only [N]; push_cast; rfl
    have htdHi : t_d ≤ (criticalCount m) ^ (2 : ℝ) := by
      rw [hCritEq]
      have h1 : t_d ≤ s₂ := by dsimp only [t_d]; nlinarith only [u_m.property.2, hs₁₂]
      have h2 : τ₂ ≤ (c₀ + r_t_d) * L⁻¹ := by
        have h3 := (hτOfUMem unitTimeOne).2
        simp only [unitTimeOne, Set.Icc.coe_one, one_mul, add_sub_cancel] at h3
        dsimp only [τs] at h3; linarith only [h3]
      exact h1.trans ((div_le_div_of_nonneg_right h2 hNPos.le).trans hPolyT1)
    have htdInvHi : t_d⁻¹ ≤ (criticalCount m) ^ (2 : ℝ) := by
      rw [hCritEq]
      have h1 : (τs / 2) / (N : ℝ) ≤ t_d := by
        have h2 : s₁ ≤ t_d := by dsimp only [t_d]; nlinarith only [u_m.property.1, hs₁₂]
        exact (div_le_div_of_nonneg_right hτ1Lo hNPos.le).trans h2
      have hInv := inv_anti₀ (div_pos (half_pos hτsPos) hNPos) h1
      refine hInv.trans ?_
      have hEq : ((τs / 2) / (N : ℝ))⁻¹ = 2 * (N : ℝ) * L / c₀ := by
        dsimp only [τs]; field_simp [hc₀.ne', hLPos.ne', hNPos.ne']
      rw [hEq]; exact hPolyT2
    have hMean := abs_closedDysonCountMean_error_le_polynomial_sources htdPos x_dbm
      (hCritEq ▸ hNGe2R) (by norm_num : (1 : ℝ) ≤ 2) hxDbmPoly htdHi htdInvHi
    have hVar := closedDysonCountVariance_le_polynomial_sources htdPos x_dbm
      (hCritEq ▸ hNGe2R) (by norm_num : (1 : ℝ) ≤ 2) hxDbmPoly htdHi htdInvHi
    have hMeanΓ : ∀ j < N, |closedDysonCountMean t_d x_dbm (Γ_u u_m j) - ((j : ℝ) + 1 / 2)| ≤
        4096 * 2 * Real.log (N : ℝ) := fun j hj => by
      have h1 := hMean (Γ_u u_m j)
      have hTailEq : (semicircleFreeConvolutionMeasure μ_N hμ_N hτdPos).real (Ioi (Γ_u u_m j)) =
          ((j : ℝ) + 1 / 2) / (N : ℝ) := by
        have hQ := (hQuantN (hτOfUGeHalf u_m) (hτdEq ▸ hτdPos)).1 j hj
        have hMeasEq : semicircleFreeConvolutionMeasure μ_N hμ_N hτdPos =
            semicircleFreeConvolutionMeasure μ_N hμ_N (hτdEq ▸ hτdPos) := by
          congr 1
        rw [hMeasEq]; exact hQ
      rw [hTailEq, hCritEq] at h1
      have hProd : (N : ℝ) * (((j : ℝ) + 1 / 2) / (N : ℝ)) = (j : ℝ) + 1 / 2 := by
        field_simp [hNPos.ne']
      rwa [hProd] at h1
    have hVarΓ : ∀ j < N, closedDysonCountVariance t_d x_dbm (Γ_u u_m j) ≤
        (2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8 := fun j _ => by
      have h1 := hVar (Γ_u u_m j); rwa [hCritEq] at h1
    exact closedDyson_rank_band_tail_of_count_control_parameter hN2 htdPos x_dbm (Γ_u u_m)
      padding hθIcc hMeanΓ hVarΓ
  -- Invoke `dysonProcessBridgeLaw_uniform_rigidity`!
  let D : Measure (BridgeFamily N) := (dysonProcessBridgeLaw hs₁Pos hs₁₂ x_dbm : Measure (BridgeFamily N))
  let B_bad : Set (BridgeFamily N) :=
    ⋃ r : Fin M, ⋃ i : Fin N,
      let u₀ := meshUnitTime M hMPos ⟨r.val, by omega⟩
      let u₁ := meshUnitTime M hMPos ⟨r.val + 1, by omega⟩
      {p | (padding ≤ i.val ∧ ∃ s : UnitTime,
            max (Γ_u u₀ (i.val - padding)) (Γ_u u₁ (i.val - padding)) + η_osc <
              p i (bridgeCutTime u₀ u₁ (meshUnitTime_step_lt M hMPos r).le s)) ∨
           (i.val + padding < N ∧ ∃ s : UnitTime,
            p i (bridgeCutTime u₀ u₁ (meshUnitTime_step_lt M hMPos r).le s) <
              min (Γ_u u₀ (i.val + padding)) (Γ_u u₁ (i.val + padding)) - η_osc)}
  have hBbadMeas : MeasurableSet B_bad := by
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun i => ?_
    have hO1 : IsOpen {p : BridgeFamily N | padding ≤ i.val ∧ ∃ s : UnitTime,
        max (Γ_u (meshUnitTime M hMPos ⟨r.val, by omega⟩) (i.val - padding))
            (Γ_u (meshUnitTime M hMPos ⟨r.val + 1, by omega⟩) (i.val - padding)) + η_osc <
          p i (bridgeCutTime _ _ (meshUnitTime_step_lt M hMPos r).le s)} := by
      by_cases hP : padding ≤ i.val
      · simp only [hP, true_and]
        rw [show {p : BridgeFamily N | ∃ s : UnitTime,
              max (Γ_u (meshUnitTime M hMPos ⟨r.val, by omega⟩) (i.val - padding))
                  (Γ_u (meshUnitTime M hMPos ⟨r.val + 1, by omega⟩) (i.val - padding)) + η_osc <
                p i (bridgeCutTime _ _ (meshUnitTime_step_lt M hMPos r).le s)} =
            ⋃ s : UnitTime, {p : BridgeFamily N |
              max (Γ_u (meshUnitTime M hMPos ⟨r.val, by omega⟩) (i.val - padding))
                  (Γ_u (meshUnitTime M hMPos ⟨r.val + 1, by omega⟩) (i.val - padding)) + η_osc <
                p i (bridgeCutTime _ _ (meshUnitTime_step_lt M hMPos r).le s)} by
          ext p; simp only [mem_iUnion, mem_setOf_eq]]
        exact isOpen_iUnion fun s => isOpen_lt continuous_const
          ((continuous_eval_const _).comp (continuous_apply i))
      · simp [hP]
    have hO2 : IsOpen {p : BridgeFamily N | i.val + padding < N ∧ ∃ s : UnitTime,
        p i (bridgeCutTime _ _ (meshUnitTime_step_lt M hMPos r).le s) <
          min (Γ_u (meshUnitTime M hMPos ⟨r.val, by omega⟩) (i.val + padding))
              (Γ_u (meshUnitTime M hMPos ⟨r.val + 1, by omega⟩) (i.val + padding)) - η_osc} := by
      by_cases hP : i.val + padding < N
      · simp only [hP, true_and]
        rw [show {p : BridgeFamily N | ∃ s : UnitTime,
              p i (bridgeCutTime _ _ (meshUnitTime_step_lt M hMPos r).le s) <
                min (Γ_u (meshUnitTime M hMPos ⟨r.val, by omega⟩) (i.val + padding))
                    (Γ_u (meshUnitTime M hMPos ⟨r.val + 1, by omega⟩) (i.val + padding)) - η_osc} =
            ⋃ s : UnitTime, {p : BridgeFamily N |
              p i (bridgeCutTime _ _ (meshUnitTime_step_lt M hMPos r).le s) <
                min (Γ_u (meshUnitTime M hMPos ⟨r.val, by omega⟩) (i.val + padding))
                    (Γ_u (meshUnitTime M hMPos ⟨r.val + 1, by omega⟩) (i.val + padding)) - η_osc} by
          ext p; simp only [mem_iUnion, mem_setOf_eq]]
        exact isOpen_iUnion fun s => isOpen_lt
          ((continuous_eval_const _).comp (continuous_apply i)) continuous_const
      · simp [hP]
    exact (hO1.union hO2).measurableSet
  have hcSubLe : Real.sqrt ((s₂ - s₁) / (M : ℝ)) ≤ Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ))) := by
    apply Real.sqrt_le_sqrt
    rw [hΔsEq, div_div]
    exact div_le_div_of_nonneg_right hdtHi (by positivity)
  have hcSubPos : 0 < Real.sqrt ((s₂ - s₁) / (M : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hs₁₂) (by exact_mod_cast hMPos))
  have hRig := dysonProcessBridgeLaw_uniform_rigidity hMPos hs₁Pos hs₁₂ x_dbm padding Γ_u
    (sep := sep) (C_tail := C_tail) (η_osc := η_osc) (by dsimp only [sep]; positivity) hCtail
    (by dsimp only [η_osc]; positivity) hTail
    (fun r i j hij hj => by
      have hQ := (hQuantN (hτOfUGeHalf (meshUnitTime M hMPos r))
        (lt_of_lt_of_le (half_pos hτsPos) (hτOfUGeHalf (meshUnitTime M hMPos r)))).2 i j hij hj
      dsimp only [Γ_u, sep, N]
      simpa only [show (3 : ℝ) * (2 * B) * ((m + 1 : ℕ) : ℝ) = 6 * B * ((m + 1 : ℕ) : ℝ) by ring] using hQ)
    hMeshBound
    (by
      refine le_trans ?_ hSepHalf
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hDiv : sep / (4 * Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ)))) ≤
          sep / (4 * Real.sqrt ((s₂ - s₁) / (M : ℝ))) :=
        div_le_div_of_nonneg_left (by dsimp only [sep]; positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hcSubLe (by norm_num))
      have hSq := pow_le_pow_left₀ (by dsimp only [sep]; positivity) hDiv 2
      linarith)
  have hDBbadLe : D B_bad ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by
    refine hRig.trans ?_
    have hT1 : ((M + 1 : ℕ) : ℝ≥0∞) * p_mesh ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by
      dsimp only [p_mesh]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hMeshTail
    have hT2 : ((2 * M * N : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * C_tail * Real.exp (-(η_osc / Real.sqrt ((s₂ - s₁) / (M : ℝ))) ^ 2 / 2)) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hOscTail)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hDiv : η_osc / Real.sqrt (2 * τ_tile / ((N : ℝ) * (M : ℝ))) ≤
          η_osc / Real.sqrt ((s₂ - s₁) / (M : ℝ)) :=
        div_le_div_of_nonneg_left (by dsimp only [η_osc]; positivity) hcSubPos hcSubLe
      have hSq := pow_le_pow_left₀ (by dsimp only [η_osc]; positivity) hDiv 2
      linarith
    calc _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) +
            ENNReal.ofReal ((1 / 4 : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := add_le_add hT1 hT2
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  let H_d : Set (BridgeFamily N) := B_badᶜ
  have hHdMeas : MeasurableSet H_d := hBbadMeas.compl
  have hHalfHd : ENNReal.ofReal (1 / 2 : ℝ) ≤ D H_d := by
    haveI : IsProbabilityMeasure D := by dsimp only [D]; infer_instance
    rw [show H_d = B_badᶜ from rfl, measure_compl hBbadMeas (measure_ne_top _ _), measure_univ]
    have h1 : ENNReal.ofReal ((1 / 2 : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) ≤ ENNReal.ofReal (1 / 2 : ℝ) :=
      ENNReal.ofReal_le_ofReal hHalf30
    have h2 : D B_bad ≤ ENNReal.ofReal (1 / 2 : ℝ) := hDBbadLe.trans h1
    have hSub := tsub_le_tsub_left h2 1
    refine le_trans ?_ hSub
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  -- Step 5: Vertical sub-block `[r₁, r₂]` inside `Fin N` and aligned DBM block `[j₁, j₁ + m']`!
  let coreSet : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N => |y_idx i.val - y₀| ≤ (7 / 8 : ℝ) * σ_tile
  have hCoreNE : coreSet.Nonempty := by
    -- Pick `i_0 = min (N - 1) ⌊(y₀ - a) * N⌋₊`: then `|y_idx i_0 - y₀| ≤ 1 / N ≤ (7/8) * σ_tile`!
    let k0 : ℕ := min (N - 1) ⌊(y₀ - a) * (N : ℝ)⌋₊
    have hk0Lt : k0 < N := by dsimp only [k0]; omega
    refine ⟨⟨k0, hk0Lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hDiff1 : |y_idx k0 - y₀| ≤ 1 / (N : ℝ) := by
      dsimp only [y_idx, k0]
      by_cases hC : ⌊(y₀ - a) * (N : ℝ)⌋₊ ≤ N - 1
      · rw [min_eq_right hC]
        have hF1 := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hy₀.1) hNPos.le)
        have hF2 := Nat.lt_floor_add_one ((y₀ - a) * (N : ℝ))
        rw [abs_le]
        constructor <;> rw [show a + ((⌊(y₀ - a) * (N : ℝ)⌋₊ : ℝ) + 1 / 2) / (N : ℝ) - y₀ =
          ((⌊(y₀ - a) * (N : ℝ)⌋₊ : ℝ) + 1 / 2 - (y₀ - a) * (N : ℝ)) / (N : ℝ) by field_simp [hNPos.ne']; ring]
        · rw [show -(1 / (N : ℝ)) = (-1) / (N : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) hNPos.le
        · exact div_le_div_of_nonneg_right (by linarith) hNPos.le
      · rw [min_eq_left (by omega)]
        have hGe : (N - 1 : ℝ) ≤ (y₀ - a) * (N : ℝ) := by
          have hN1 : (N - 1 : ℕ) ≤ ⌊(y₀ - a) * (N : ℝ)⌋₊ := by omega
          have hCast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          rw [← hCast]
          exact (Nat.cast_le.mpr hN1).trans (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hy₀.1) hNPos.le))
        have hLe : (y₀ - a) * (N : ℝ) ≤ (N : ℝ) := by nlinarith only [hy₀.2, hNPos]
        have hCast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [hCast, abs_le]
        constructor <;> rw [show a + (((N : ℝ) - 1) + 1 / 2) / (N : ℝ) - y₀ =
          ((N : ℝ) - 1 / 2 - (y₀ - a) * (N : ℝ)) / (N : ℝ) by field_simp [hNPos.ne']; ring]
        · rw [show -(1 / (N : ℝ)) = (-1) / (N : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) hNPos.le
        · exact div_le_div_of_nonneg_right (by linarith only [hGe, hLe]) hNPos.le
    change |y_idx k0 - y₀| ≤ (7 / 8 : ℝ) * σ_tile
    linarith only [hDiff1, h16N'', hInvNPos]
  let r₁ : ℕ := (coreSet.min' hCoreNE).val
  let r₂ : ℕ := (coreSet.max' hCoreNE).val
  have hr12 : r₁ ≤ r₂ := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ _))
  have hr2Lt : r₂ < N := (coreSet.max' hCoreNE).isLt
  let m' : ℕ := r₂ - r₁
  have hSubN : r₁ + m' < N := by dsimp only [m']; omega
  have hr1Mem : |y_idx r₁ - y₀| ≤ (7 / 8 : ℝ) * σ_tile :=
    (Finset.mem_filter.mp (Finset.min'_mem coreSet hCoreNE)).2
  have hr2Mem : |y_idx r₂ - y₀| ≤ (7 / 8 : ℝ) * σ_tile :=
    (Finset.mem_filter.mp (Finset.max'_mem coreSet hCoreNE)).2
  have hyIdxMono : ∀ i₁ i₂ : ℕ, i₁ ≤ i₂ → y_idx i₁ ≤ y_idx i₂ := fun i₁ i₂ hle => by
    dsimp only [y_idx]
    have hCast : (i₁ : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hle
    linarith [div_le_div_of_nonneg_right (show (i₁ : ℝ) + 1 / 2 ≤ (i₂ : ℝ) + 1 / 2 by linarith) hNPos.le]
  have hyIdxStep (i : ℕ) : y_idx (i + 1) = y_idx i + 1 / (N : ℝ) := by
    dsimp only [y_idx]; push_cast; field_simp [hNPos.ne']; ring
  -- Every index in `[r₁, r₂]` has `|y_idx i - y₀| ≤ (7/8) σ_tile`:
  have hInBlock78 (i : ℕ) (h1 : r₁ ≤ i) (h2 : i ≤ r₂) : |y_idx i - y₀| ≤ (7 / 8 : ℝ) * σ_tile := by
    have hL1 := (abs_le.mp hr1Mem).1
    have hR2 := (abs_le.mp hr2Mem).2
    exact abs_le.mpr ⟨by linarith [hyIdxMono r₁ i h1, hL1], by linarith [hyIdxMono i r₂ h2, hR2]⟩
  -- Every core index `|y_idx i - y₀| ≤ σ_tile / 2` lies in `[r₁, r₂]`:
  have hCoreInBlock (i : Fin N) (hi : |y_idx i.val - y₀| ≤ σ_tile / 2) :
      r₁ ≤ i.val ∧ i.val ≤ r₂ := by
    have hMem : i ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hi, hσPos]⟩
    exact ⟨Fin.le_def.mp (Finset.min'_le coreSet i hMem), Fin.le_def.mp (Finset.le_max' coreSet i hMem)⟩
  -- Adjacent exterior indices `r₁ - 1` (if `0 < r₁`) and `r₂ + 1` (if `r₂ + 1 < N`):
  have hr1Prev (hr1Pos : 0 < r₁) :
      (7 / 8 : ℝ) * σ_tile < y₀ - y_idx (r₁ - 1) ∧ y₀ - y_idx (r₁ - 1) ≤ σ_tile := by
    have hNot : ⟨r₁ - 1, by omega⟩ ∉ coreSet := fun hM => by
      have hLe := Fin.le_def.mp (Finset.min'_le coreSet ⟨r₁ - 1, by omega⟩ hM)
      dsimp only [r₁] at hLe; omega
    have hGt : (7 / 8 : ℝ) * σ_tile < |y_idx (r₁ - 1) - y₀| := by
      simp only [coreSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hNot; exact hNot
    have hStep : y_idx r₁ = y_idx (r₁ - 1) + 1 / (N : ℝ) := by
      simpa only [Nat.sub_add_cancel hr1Pos] using hyIdxStep (r₁ - 1)
    have h1 := abs_le.mp hr1Mem
    have hNeg : y_idx (r₁ - 1) - y₀ < 0 := by
      by_contra hGE; push_neg at hGE
      rw [abs_of_nonneg hGE] at hGt
      linarith only [hStep, h1.2, h16N'', hGt, hInvNPos]
    rw [abs_of_neg hNeg] at hGt
    exact ⟨by linarith only [hGt], by linarith only [hStep, h1.1, h16N'', hInvNPos]⟩
  have hr2Next (hr2NextLt : r₂ + 1 < N) :
      (7 / 8 : ℝ) * σ_tile < y_idx (r₂ + 1) - y₀ ∧ y_idx (r₂ + 1) - y₀ ≤ σ_tile := by
    have hNot : ⟨r₂ + 1, hr2NextLt⟩ ∉ coreSet := fun hM => by
      have hLe := Fin.le_def.mp (Finset.le_max' coreSet ⟨r₂ + 1, hr2NextLt⟩ hM)
      dsimp only [r₂] at hLe; omega
    have hGt : (7 / 8 : ℝ) * σ_tile < |y_idx (r₂ + 1) - y₀| := by
      simp only [coreSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hNot; exact hNot
    have hStep := hyIdxStep r₂
    have h1 := abs_le.mp hr2Mem
    have hPos : 0 < y_idx (r₂ + 1) - y₀ := by
      by_contra hLE; push_neg at hLE
      rw [abs_of_nonpos hLE] at hGt
      linarith only [hStep, h1.1, h16N'', hGt, hInvNPos]
    rw [abs_of_pos hPos] at hGt
    exact ⟨by linarith only [hGt], by linarith only [hStep, h1.2, h16N'', hInvNPos]⟩
  -- Aligned DBM index shift `Δ_idx := ⌊(y_star_N - (y₀ - a)) * N⌋`:
  let Δ_idx : ℤ := ⌊(y_star_N - (y₀ - a)) * (N : ℝ)⌋
  have hΔBd : ((Δ_idx : ℝ) - (y_star_N - (y₀ - a)) * (N : ℝ)) ∈ Ioc (-1 : ℝ) 0 := by
    exact ⟨by linarith [Int.lt_floor_add_one ((y_star_N - (y₀ - a)) * (N : ℝ))],
           by linarith [Int.floor_le ((y_star_N - (y₀ - a)) * (N : ℝ))]⟩
  -- For any integer `idx_i` with `|a + (idx_i + 1/2)/N - y₀| ≤ σ_tile + 1/N`, `idx_i + Δ_idx` is well inside `[padding + 2, N - padding - 3]`!
  have hMapIdxBounds (idx_i : ℤ)
      (hY : |a + ((idx_i : ℝ) + 1 / 2) / (N : ℝ) - y₀| ≤ σ_tile + 1 / (N : ℝ)) :
      ((padding + 2 : ℕ) : ℤ) ≤ idx_i + Δ_idx ∧
      idx_i + Δ_idx + ((padding + 2 : ℕ) : ℤ) < (N : ℤ) ∧
      ∀ (off : ℤ), |off| ≤ (padding : ℤ) →
        |(((idx_i + Δ_idx + off : ℤ) : ℝ) + 1 / 2) / (N : ℝ) - y_star_N| ≤ r_y_d * L⁻¹ := by
    have hOff (off : ℤ) (hoff : |off| ≤ (padding : ℤ)) :
        |(((idx_i + Δ_idx + off : ℤ) : ℝ) + 1 / 2) / (N : ℝ) - y_star_N| ≤ r_y_d * L⁻¹ := by
      have hSplit : (((idx_i + Δ_idx + off : ℤ) : ℝ) + 1 / 2) / (N : ℝ) - y_star_N =
          (a + ((idx_i : ℝ) + 1 / 2) / (N : ℝ) - y₀) +
          (((Δ_idx : ℝ) - (y_star_N - (y₀ - a)) * (N : ℝ)) + (off : ℝ)) / (N : ℝ) := by
        push_cast; field_simp [hNPos.ne']; ring
      rw [hSplit]
      have hOffR : |(off : ℝ)| ≤ (padding : ℝ) := by exact_mod_cast hoff
      have hAbs2 : |(((Δ_idx : ℝ) - (y_star_N - (y₀ - a)) * (N : ℝ)) + (off : ℝ)) / (N : ℝ)| ≤
          ((padding : ℝ) + 1) / (N : ℝ) := by
        rw [abs_div, abs_of_pos hNPos]
        apply div_le_div_of_nonneg_right _ hNPos.le
        have hD1 : |(Δ_idx : ℝ) - (y_star_N - (y₀ - a)) * (N : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨hΔBd.1.le, hΔBd.2.trans zero_le_one⟩
        exact (abs_add_le _ _).trans (by linarith)
      have hSum : σ_tile + 1 / (N : ℝ) + ((padding : ℝ) + 1) / (N : ℝ) ≤ r_y_d * L⁻¹ := by
        have hCast : ((padding + 5 : ℕ) : ℝ) = (padding : ℝ) + 5 := by push_cast; rfl
        rw [hCast] at hPadY
        have h1 : 1 / (N : ℝ) + ((padding : ℝ) + 1) / (N : ℝ) ≤ ((padding : ℝ) + 5) / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNPos.le
        linarith only [hσryd', hPadY, h1]
      exact (abs_add_le _ _).trans ((add_le_add hY hAbs2).trans hSum)
    have hMid := hOff 0 (by simp)
    have hMid0 : |(((idx_i + Δ_idx : ℤ) : ℝ) + 1 / 2) / (N : ℝ) - y_star_N| ≤ r_y_d * L⁻¹ := by
      simpa only [add_zero] using hMid
    have hRydL : 0 < r_y_d * L⁻¹ := mul_pos hryd (inv_pos.mpr hLPos)
    have hLoR : (padding : ℝ) + 2 ≤ ((idx_i + Δ_idx : ℤ) : ℝ) := by
      have h1 := (abs_le.mp hMid0).1
      have h2 : 3 * r_y_d * L⁻¹ ≤ (((idx_i + Δ_idx : ℤ) : ℝ) + 1 / 2) / (N : ℝ) := by
        linarith only [h1, hMarginLo]
      have hCast : ((padding + 5 : ℕ) : ℝ) = (padding : ℝ) + 5 := by push_cast; rfl
      rw [hCast] at hPadY
      have h3 : ((padding : ℝ) + 5) / (N : ℝ) ≤ (((idx_i + Δ_idx : ℤ) : ℝ) + 1 / 2) / (N : ℝ) := by
        linarith only [hPadY, h2, hRydL]
      have h4 := (div_le_div_iff_of_pos_right hNPos).mp h3
      linarith only [h4]
    have hHiR : ((idx_i + Δ_idx : ℤ) : ℝ) + (padding : ℝ) + 2 < (N : ℝ) := by
      have h1 := (abs_le.mp hMid0).2
      have h2 : (((idx_i + Δ_idx : ℤ) : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 - 3 * r_y_d * L⁻¹ := by
        linarith only [h1, hMarginHi]
      have hCast : ((padding + 5 : ℕ) : ℝ) = (padding : ℝ) + 5 := by push_cast; rfl
      rw [hCast] at hPadY
      have h3 : (((idx_i + Δ_idx : ℤ) : ℝ) + 1 / 2) / (N : ℝ) + ((padding : ℝ) + 5) / (N : ℝ) ≤ 1 := by
        linarith only [hPadY, h2, hRydL]
      rw [← add_div, div_le_one hNPos] at h3
      linarith only [h3]
    refine ⟨?_, ?_, hOff⟩
    · exact_mod_cast (show (((padding + 2 : ℕ) : ℤ) : ℝ) ≤ ((idx_i + Δ_idx : ℤ) : ℝ) by
        push_cast at hLoR ⊢; exact hLoR)
    · exact_mod_cast (show ((idx_i + Δ_idx + ((padding + 2 : ℕ) : ℤ) : ℤ) : ℝ) < ((N : ℤ) : ℝ) by
        push_cast at hHiR ⊢; linarith only [hHiR])
  -- Check `r₁` gives a valid `j₁ : ℕ` with `j₁ + m' + 1 < N` and `1 ≤ j₁`:
  have hr1Idx := hMapIdxBounds (r₁ : ℤ) (by
    simpa only [Int.cast_natCast] using hr1Mem.trans (by linarith only [hσPos, hInvNPos]))
  have hr2Idx := hMapIdxBounds (r₂ : ℤ) (by
    simpa only [Int.cast_natCast] using hr2Mem.trans (by linarith only [hσPos, hInvNPos]))
  let j₁ : ℕ := ((r₁ : ℤ) + Δ_idx).toNat
  have hj1Cast : (j₁ : ℤ) = (r₁ : ℤ) + Δ_idx := Int.toNat_of_nonneg (by omega)
  have hSubD : j₁ + m' < N := by dsimp only [m']; omega
  have hj1Pos : 1 ≤ j₁ := by omega
  have hj2NextLt : j₁ + m' + 1 < N := by dsimp only [m']; omega
  -- Step 6: Master approximation lemma on `H_d = B_badᶜ`!
  -- For ANY `q ∈ H_d`, `s : UnitTime`, `idx_i : ℤ` with `|a + (idx_i + 1/2)/N - y₀| ≤ σ_tile + 1/N`,
  -- and any target `y_tgt ∈ [a, a + 1]` with `|y_tgt - y₀| ≤ σ_tile` and `|y_tgt - (a + (idx_i + 1/2)/N)| ≤ 1 / N`,
  -- we have `|q ⟨(idx_i + Δ_idx).toNat, _⟩ s - W_k (t_cut s, y_tgt)| ≤ (35 / 1000) * ε_tile`!
  have hHdApprox : ∀ q ∈ H_d, ∀ (s : UnitTime) (idx_i : ℤ) (y_tgt : ℝ),
      |a + ((idx_i : ℝ) + 1 / 2) / (N : ℝ) - y₀| ≤ σ_tile + 1 / (N : ℝ) →
      y_tgt ∈ Icc a (a + 1) → |y_tgt - y₀| ≤ σ_tile →
      |y_tgt - (a + ((idx_i : ℝ) + 1 / 2) / (N : ℝ))| ≤ 1 / (N : ℝ) →
      ∀ (hjLt : (idx_i + Δ_idx).toNat < N),
        |q ⟨(idx_i + Δ_idx).toNat, hjLt⟩ s - W_k (t_cut s, y_tgt)| ≤ (35 / 1000 : ℝ) * ε_tile := by
    intro q hq s idx_i y_tgt hIdxY hyTgtMem hyTgtTile hyTgtClose hjLt
    obtain ⟨hjLo, hjHi, hjOff⟩ := hMapIdxBounds idx_i hIdxY
    let j_idx : ℕ := (idx_i + Δ_idx).toNat
    have hjEq : (j_idx : ℤ) = idx_i + Δ_idx := Int.toNat_of_nonneg (by omega)
    have hPadLo : padding ≤ j_idx := by omega
    have hPadHi : j_idx + padding < N := by omega
    -- Locate the mesh sub-interval `[u₀, u₁]` containing `s` (`r_m : Fin M`):
    let r_nat : ℕ := min (M - 1) ⌊(s : ℝ) * (M : ℝ)⌋₊
    have hrLt : r_nat < M := by dsimp only [r_nat]; omega
    let r_m : Fin M := ⟨r_nat, hrLt⟩
    let u₀ : UnitTime := meshUnitTime M hMPos ⟨r_m.val, by omega⟩
    let u₁ : UnitTime := meshUnitTime M hMPos ⟨r_m.val + 1, by omega⟩
    have hu01 : u₀ < u₁ := meshUnitTime_step_lt M hMPos r_m
    have hsIn : u₀ ≤ s ∧ s ≤ u₁ := by
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMPos
      dsimp only [u₀, u₁, r_m, r_nat, meshUnitTime]
      change ((min (M - 1) ⌊(s : ℝ) * (M : ℝ)⌋₊ : ℕ) : ℝ) / (M : ℝ) ≤ (s : ℝ) ∧
        (s : ℝ) ≤ ((min (M - 1) ⌊(s : ℝ) * (M : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (M : ℝ)
      constructor
      · rw [div_le_iff₀ hMp]
        exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg s.property.1 hMp.le))
      · rw [le_div_iff₀ hMp]
        by_cases hC : ⌊(s : ℝ) * (M : ℝ)⌋₊ ≤ M - 1
        · rw [min_eq_right hC]; push_cast; exact (Nat.lt_floor_add_one _).le
        · rw [min_eq_left (by omega)]
          have hEqM : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hMPos
          rw [hEqM]; nlinarith only [s.property.2, hMp]
    obtain ⟨s', hs'⟩ := exists_bridgeCutTime_eq u₀ u₁ s hu01 hsIn.1 hsIn.2
    -- From `q ∉ B_bad`, extract upper and lower bounds at `(r_m, ⟨j_idx, hjLt⟩, s')`:
    have hNotBad : ¬((padding ≤ j_idx ∧ ∃ u' : UnitTime,
          max (Γ_u u₀ (j_idx - padding)) (Γ_u u₁ (j_idx - padding)) + η_osc <
            q ⟨j_idx, hjLt⟩ (bridgeCutTime u₀ u₁ hu01.le u')) ∨
         (j_idx + padding < N ∧ ∃ u' : UnitTime,
          q ⟨j_idx, hjLt⟩ (bridgeCutTime u₀ u₁ hu01.le u') <
            min (Γ_u u₀ (j_idx + padding)) (Γ_u u₁ (j_idx + padding)) - η_osc)) := fun hContra =>
      hq (mem_iUnion.mpr ⟨r_m, mem_iUnion.mpr ⟨⟨j_idx, hjLt⟩, hContra⟩⟩)
    push_neg at hNotBad
    have hqUp : q ⟨j_idx, hjLt⟩ s ≤ max (Γ_u u₀ (j_idx - padding)) (Γ_u u₁ (j_idx - padding)) + η_osc := by
      simpa only [hs'] using hNotBad.1 hPadLo s'
    have hqLo : min (Γ_u u₀ (j_idx + padding)) (Γ_u u₁ (j_idx + padding)) - η_osc ≤ q ⟨j_idx, hjLt⟩ s := by
      simpa only [hs'] using hNotBad.2 hPadHi s'
    -- Bound `|Γ_u u_b (j_idx ± padding) - W_k (t_cut s, y_tgt)| ≤ (25 / 1000) * ε_tile` for `u_b ∈ {u₀, u₁}`!
    have hMeshPt (u_b : UnitTime) (hubDist : |(u_b : ℝ) - (s : ℝ)| ≤ 1 / (M : ℝ))
        (j' : ℕ) (hj'Lt : j' < N) (hj'Diff : |(j' : ℤ) - (j_idx : ℤ)| ≤ (padding : ℤ)) :
        |Γ_u u_b j' - W_k (t_cut s, y_tgt)| ≤ (25 / 1000 : ℝ) * ε_tile := by
      let τ_b : ℝ := τ₁ + (u_b : ℝ) * (τ₂ - τ₁)
      let Δy_j' : ℝ := ((j' : ℝ) + 1 / 2) / (N : ℝ) - y_star_N
      have hΔyBd : |Δy_j'| ≤ r_y_d * L⁻¹ := by
        have hOffEq : (j' : ℤ) = idx_i + Δ_idx + ((j' : ℤ) - (j_idx : ℤ)) := by omega
        have h1 := hjOff ((j' : ℤ) - (j_idx : ℤ)) hj'Diff
        rw [← hOffEq, Int.cast_natCast] at h1; exact h1
      -- (a) Discretization error `|Γ_N τ_b j' - S (τ_b, y_star + Δy_j')| ≤ (1 / 200) * ε_tile`:
      have hErr1 : |Γ_N τ_b j' - S (τ_b, y_star + Δy_j')| ≤ (1 / 200 : ℝ) * ε_tile :=
        (hQuantApprox (hτOfUMem u_b) j' hj'Lt hΔyBd).trans hDiscE
      -- (b) Vertical shift `|S(τ_b, y_star + Δy_j') - S(τ_b, y_star + (y_tgt - y₀))| ≤ (1 / 200) * ε_tile`:
      have hτbIn : τ_b ∈ Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) := by
        have h1 := hτOfUMem u_b
        have h2 : r_t_d * L⁻¹ < r_t * L⁻¹ :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt hrtdLe (by linarith only [hrt])) (inv_pos.mpr hLPos)
        exact ⟨by linarith only [h1.1, h2], by linarith only [h1.2, h2]⟩
      have hErr2 : |S (τ_b, y_star + Δy_j') - S (τ_b, y_star + (y_tgt - y₀))| ≤ (1 / 200 : ℝ) * ε_tile := by
        let y_a := min (y_star + Δy_j') (y_star + (y_tgt - y₀))
        let y_b := max (y_star + Δy_j') (y_star + (y_tgt - y₀))
        have hySub : ∀ z ∈ Icc y_a y_b, (τ_b, z) ∈ Ω_S := fun z hz => by
          have h1 : |Δy_j'| < r_y * L⁻¹ := hΔyBd.trans_lt
            (mul_lt_mul_of_pos_right (lt_of_le_of_lt hrydLe (by linarith only [hry])) (inv_pos.mpr hLPos))
          have h2 : |y_tgt - y₀| < r_y * L⁻¹ := hyTgtTile.trans_lt
            (hσryd'.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hrydLe, hry]) (inv_pos.mpr hLPos)))
          have ha1 := abs_lt.mp h1; have ha2 := abs_lt.mp h2
          exact ⟨hτbIn, ⟨lt_of_lt_of_le (lt_min (by linarith only [ha1.1]) (by linarith only [ha2.1])) hz.1,
            lt_of_le_of_lt hz.2 (max_lt (by linarith only [ha1.2]) (by linarith only [ha2.2]))⟩⟩
        have hΩSOpen : IsOpen Ω_S := isOpen_Ioo.prod isOpen_Ioo
        have hDiffY (z : ℝ) (hz : z ∈ Icc y_a y_b) :
            HasDerivAt (fun w : ℝ => S (τ_b, w)) (inverseHeightPartialY S (τ_b, z)) z := by
          have hC : ContDiffAt ℝ 1 (S ∘ fun w : ℝ => (τ_b, w)) z :=
            ((hSCD.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hΩSOpen.mem_nhds (hySub z hz))).comp z
              (contDiffAt_const.prodMk contDiffAt_id)
          exact (hC.differentiableAt one_ne_zero).hasDerivAt
        have hLip := (convex_Icc y_a y_b).norm_image_sub_le_of_norm_deriv_le
          (fun z hz => (hDiffY z hz).differentiableAt)
          (fun z hz => by
            have ⟨hLo, hHi⟩ := hSSlope (τ_b, z) (hySub z hz)
            have h4BPos : (0 : ℝ) < (4 * B)⁻¹ := by positivity
            rw [(hDiffY z hz).deriv, Real.norm_eq_abs, abs_of_neg (by linarith only [hLo, h4BPos])]
            exact hHi)
          (⟨min_le_right _ _, le_max_right _ _⟩ : y_star + (y_tgt - y₀) ∈ Icc y_a y_b)
          (⟨min_le_left _ _, le_max_left _ _⟩ : y_star + Δy_j' ∈ Icc y_a y_b)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
        have hDistY : |(y_star + Δy_j') - (y_star + (y_tgt - y₀))| ≤ ((padding + 3 : ℕ) : ℝ) / (N : ℝ) := by
          have hSplit : (y_star + Δy_j') - (y_star + (y_tgt - y₀)) =
              ((a + ((idx_i : ℝ) + 1 / 2) / (N : ℝ)) - y_tgt) +
              (((Δ_idx : ℝ) - (y_star_N - (y₀ - a)) * (N : ℝ)) + ((j' : ℤ) - (j_idx : ℤ) : ℝ)) / (N : ℝ) := by
            dsimp only [Δy_j']
            have hJeq : ((j' : ℝ) - (j_idx : ℝ)) = ((j' : ℤ) - (j_idx : ℤ) : ℝ) := by push_cast; rfl
            have hJ2 : (j_idx : ℝ) = (idx_i : ℝ) + (Δ_idx : ℝ) := by exact_mod_cast hjEq
            have h3 : (j' : ℝ) = (idx_i : ℝ) + (Δ_idx : ℝ) + ((j' : ℤ) - (j_idx : ℤ) : ℝ) := by linarith only [hJeq, hJ2]
            rw [h3]; field_simp [hNPos.ne']; ring
          rw [hSplit]
          have h1 : |(a + ((idx_i : ℝ) + 1 / 2) / (N : ℝ)) - y_tgt| ≤ 1 / (N : ℝ) := by
            rw [abs_sub_comm]; exact hyTgtClose
          have h2 : |(((Δ_idx : ℝ) - (y_star_N - (y₀ - a)) * (N : ℝ)) + ((j' : ℤ) - (j_idx : ℤ) : ℝ)) / (N : ℝ)| ≤
              ((padding : ℝ) + 1) / (N : ℝ) := by
            rw [abs_div, abs_of_pos hNPos]
            apply div_le_div_of_nonneg_right _ hNPos.le
            have hD1 : |(Δ_idx : ℝ) - (y_star_N - (y₀ - a)) * (N : ℝ)| ≤ 1 :=
              abs_le.mpr ⟨hΔBd.1.le, hΔBd.2.trans zero_le_one⟩
            have hJdiffR : |((j' : ℤ) - (j_idx : ℤ) : ℝ)| ≤ (padding : ℝ) := by exact_mod_cast hj'Diff
            exact (abs_add_le _ _).trans (by linarith only [hD1, hJdiffR])
          have hCast : ((padding + 3 : ℕ) : ℝ) = (padding : ℝ) + 3 := by push_cast; rfl
          rw [hCast]
          calc _ ≤ 1 / (N : ℝ) + ((padding : ℝ) + 1) / (N : ℝ) := (abs_add_le _ _).trans (add_le_add h1 h2)
            _ = ((padding : ℝ) + 2) / (N : ℝ) := by rw [← add_div]; ring
            _ ≤ ((padding : ℝ) + 3) / (N : ℝ) := div_le_div_of_nonneg_right (by linarith only) hNPos.le
        exact hLip.trans ((mul_le_mul_of_nonneg_left hDistY (by positivity)).trans hPadE)
      -- (c) Tile approximation `|S(τ_b, y_star + (y_tgt - y₀)) - W_k(t_cut u_b, y_tgt)| ≤ (1 / 100) * ε_tile`:
      have hErr3 : |S (τ_b, y_star + (y_tgt - y₀)) - W_k (t_cut u_b, y_tgt)| ≤ (1 / 100 : ℝ) * ε_tile := by
        have hτbEq : τ_b = τs + (t_cut u_b - t₀) := hτOfU u_b
        have hSegΩ : ∀ u ∈ Icc (0 : ℝ) 1, (t₀ + u * (t_cut u_b - t₀), y₀ + u * (y_tgt - y₀)) ∈ Ω := fun u hu => by
          apply hΩSub
          have htb : t_cut u_b ∈ Icc (0 : ℝ) L⁻¹ :=
            ⟨htL_mem.1.trans (htCutMem u_b).1, (htCutMem u_b).2.trans htR_mem.2⟩
          exact ⟨⟨by nlinarith only [hu.1, hu.2, ht₀.1, htb.1], by nlinarith only [hu.1, hu.2, ht₀.2, htb.2]⟩,
                 ⟨by nlinarith only [hu.1, hu.2, hy₀.1, hyTgtMem.1], by nlinarith only [hu.1, hu.2, hy₀.2, hyTgtMem.2]⟩⟩
        have hAp := hSApprox (t_cut u_b - t₀) (y_tgt - y₀) (htCutTile u_b) hyTgtTile hSegΩ
        rw [← hτbEq, add_sub_cancel, add_sub_cancel, mul_assoc (1 / 100 : ℝ) δ _, hεEq] at hAp
        exact hAp
      -- (d) Time mesh variation `|W_k(t_cut u_b, y_tgt) - W_k(t_cut s, y_tgt)| ≤ (1 / 200) * ε_tile`:
      have hErr4 : |W_k (t_cut u_b, y_tgt) - W_k (t_cut s, y_tgt)| ≤ (1 / 200 : ℝ) * ε_tile := by
        have hdtBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L⁻¹) :
            HasDerivAt (fun r : ℝ => W_k (r, y_tgt))
              (deriv (fun r : ℝ => F₀ (r, y_tgt)) t + δ * (L⁻¹ - 2 * t) + δ * (t - t₀)) t ∧
            |deriv (fun r : ℝ => F₀ (r, y_tgt)) t + δ * (L⁻¹ - 2 * t) + δ * (t - t₀)| ≤ 2 * B := by
          have hpΩ : (t, y_tgt) ∈ Ω := hΩSub ⟨ht, hyTgtMem⟩
          have hFCDt : ContDiffAt ℝ 36 (F₀ ∘ fun r : ℝ => (r, y_tgt)) t :=
            (hFCD.contDiffAt (hΩOpen.mem_nhds hpΩ)).comp t (contDiffAt_id.prodMk contDiffAt_const)
          have hFD : HasDerivAt (fun r : ℝ => F₀ (r, y_tgt)) (deriv (fun r : ℝ => F₀ (r, y_tgt)) t) t :=
            (hFCDt.differentiableAt (by simp)).hasDerivAt
          have hQD : HasDerivAt (fun r : ℝ => lam_shift + δ * r * (L⁻¹ - r) + (1 / 2 : ℝ) * δ * τ_tile ^ 2 +
              tileQuadTilt c_y δ τ_tile (r - t₀) (y_tgt - y₀)) (δ * (L⁻¹ - 2 * t) + δ * (t - t₀)) t := by
            have h1 : HasDerivAt (fun r : ℝ => δ * r * (L⁻¹ - r)) (δ * (L⁻¹ - 2 * t)) t := by
              have ha := ((hasDerivAt_id' t).const_mul δ).mul ((hasDerivAt_const t L⁻¹).sub (hasDerivAt_id' t))
              convert ha using 1; dsimp only [Pi.sub_apply]; ring
            have h2 : HasDerivAt (fun r : ℝ => tileQuadTilt c_y δ τ_tile (r - t₀) (y_tgt - y₀))
                (δ * (t - t₀)) t := by
              unfold tileQuadTilt
              exact ((((((hasDerivAt_id' t).sub_const t₀).pow 2).add_const _).const_mul ((1 / 2 : ℝ) * δ)).sub_const _).congr_deriv (by ring)
            have hc1 := ((hasDerivAt_const t lam_shift).add h1).add (hasDerivAt_const t ((1 / 2 : ℝ) * δ * τ_tile ^ 2))
            simpa only [Pi.add_def, zero_add, add_zero] using! hc1.add h2
          have hFun : (fun r : ℝ => W_k (r, y_tgt)) = (fun r => F₀ (r, y_tgt)) + fun r =>
              (lam_shift + δ * r * (L⁻¹ - r) + (1 / 2 : ℝ) * δ * τ_tile ^ 2 +
                tileQuadTilt c_y δ τ_tile (r - t₀) (y_tgt - y₀)) := by
            funext r; dsimp only [W_k, tileLocalSuper, tileGlobalSuper, F_k, Pi.add_apply]; ring
          refine ⟨by rw [hFun]; exact (hFD.add hQD).congr_deriv (by ring), ?_⟩
          have hFtBd : |deriv (fun r : ℝ => F₀ (r, y_tgt)) t| ≤ B := by
            have hF1 : ‖iteratedFDeriv ℝ 1 F₀ (t, y_tgt)‖ ≤ B := by
              simpa only [Nat.sub_self, pow_zero, mul_one] using hFDeriv 1 le_rfl (by omega) (t, y_tgt) hpΩ
            have hComp := ((hFCD.contDiffAt (hΩOpen.mem_nhds hpΩ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y_tgt))
            change HasDerivAt (fun r : ℝ => F₀ (r, y_tgt)) ((fderiv ℝ F₀ (t, y_tgt)) (1, 0)) t at hComp
            rw [hComp.deriv, ← Real.norm_eq_abs,
              show (fderiv ℝ F₀ (t, y_tgt)) (1, 0) = (iteratedFDeriv ℝ 1 F₀ (t, y_tgt)) (fun _ : Fin 1 => (1, 0)) by
                rw [iteratedFDeriv_one_apply]]
            refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
            simp only [Fin.prod_univ_one]
            have hV1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            rw [hV1, mul_one]; exact hF1
          have hδL1 : δ * L⁻¹ ≤ 1 := by
            have hδL : δ * L⁻¹ = (N : ℝ) ^ (-(91 / 100 : ℝ)) * L := by
              dsimp only [δ]; field_simp [hLPos.ne']
            rw [hδL]
            calc (N : ℝ) ^ (-(91 / 100 : ℝ)) * L
                ≤ (N : ℝ) ^ (-(91 / 100 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4000) :=
                  mul_le_mul_of_nonneg_left hLHi (by positivity)
              _ = (N : ℝ) ^ (-(3639 / 4000 : ℝ)) := by rw [← Real.rpow_add hNPos]; congr 1; norm_num
              _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hNGe2R]) (by norm_num)
          have hA1 : |δ * (L⁻¹ - 2 * t)| ≤ 1 := by
            rw [abs_mul, abs_of_pos hδPos]
            have hAbs : |L⁻¹ - 2 * t| ≤ L⁻¹ := abs_le.mpr ⟨by linarith only [ht.1, ht.2], by linarith only [ht.1, ht.2]⟩
            exact (mul_le_mul_of_nonneg_left hAbs hδPos.le).trans hδL1
          have hA2 : |δ * (t - t₀)| ≤ 1 := by
            rw [abs_mul, abs_of_pos hδPos]
            have hAbs : |t - t₀| ≤ L⁻¹ := abs_le.mpr ⟨by linarith only [ht.1, ht₀.2], by linarith only [ht.2, ht₀.1]⟩
            exact (mul_le_mul_of_nonneg_left hAbs hδPos.le).trans hδL1
          have hT1 := abs_add_le (deriv (fun r : ℝ => F₀ (r, y_tgt)) t + δ * (L⁻¹ - 2 * t)) (δ * (t - t₀))
          have hT2 := abs_add_le (deriv (fun r : ℝ => F₀ (r, y_tgt)) t) (δ * (L⁻¹ - 2 * t))
          linarith only [hT1, hT2, hFtBd, hA1, hA2, hB]
        have hLip := (convex_Icc (0 : ℝ) L⁻¹).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hdtBound t ht).1.differentiableAt)
          (fun t ht => by rw [(hdtBound t ht).1.deriv, Real.norm_eq_abs]; exact (hdtBound t ht).2)
          (⟨htL_mem.1.trans (htCutMem s).1, (htCutMem s).2.trans htR_mem.2⟩ : t_cut s ∈ Icc (0 : ℝ) L⁻¹)
          (⟨htL_mem.1.trans (htCutMem u_b).1, (htCutMem u_b).2.trans htR_mem.2⟩ : t_cut u_b ∈ Icc (0 : ℝ) L⁻¹)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
        have hDistT : |t_cut u_b - t_cut s| ≤ 2 * τ_tile / (M : ℝ) := by
          rw [htCutEq u_b, htCutEq s, show (t_L + (u_b : ℝ) * (t_R - t_L)) - (t_L + (s : ℝ) * (t_R - t_L)) =
            ((u_b : ℝ) - (s : ℝ)) * (t_R - t_L) by ring, abs_mul, abs_of_pos hdtPos]
          calc |(u_b : ℝ) - (s : ℝ)| * (t_R - t_L)
              ≤ (1 / (M : ℝ)) * (2 * τ_tile) := mul_le_mul hubDist hdtHi hdtPos.le (by positivity)
            _ = 2 * τ_tile / (M : ℝ) := by ring
        exact hLip.trans ((mul_le_mul_of_nonneg_left hDistT (by positivity)).trans hMeshE)
      -- Combine (a) + (b) + (c) + (d):
      have hTri : |Γ_u u_b j' - W_k (t_cut s, y_tgt)| ≤
          |Γ_N τ_b j' - S (τ_b, y_star + Δy_j')| +
          |S (τ_b, y_star + Δy_j') - S (τ_b, y_star + (y_tgt - y₀))| +
          |S (τ_b, y_star + (y_tgt - y₀)) - W_k (t_cut u_b, y_tgt)| +
          |W_k (t_cut u_b, y_tgt) - W_k (t_cut s, y_tgt)| := by
        dsimp only [Γ_u, τ_b]
        have h1 := abs_sub_le (Γ_N (τ₁ + (u_b : ℝ) * (τ₂ - τ₁)) j') (S (τ₁ + (u_b : ℝ) * (τ₂ - τ₁), y_star + Δy_j'))
          (W_k (t_cut s, y_tgt))
        have h2 := abs_sub_le (S (τ₁ + (u_b : ℝ) * (τ₂ - τ₁), y_star + Δy_j'))
          (S (τ₁ + (u_b : ℝ) * (τ₂ - τ₁), y_star + (y_tgt - y₀))) (W_k (t_cut s, y_tgt))
        have h3 := abs_sub_le (S (τ₁ + (u_b : ℝ) * (τ₂ - τ₁), y_star + (y_tgt - y₀)))
          (W_k (t_cut u_b, y_tgt)) (W_k (t_cut s, y_tgt))
        linarith only [h1, h2, h3]
      linarith only [hTri, hErr1, hErr2, hErr3, hErr4]
    -- Apply `hMeshPt` to `u₀, u₁` and `j_idx ± padding`:
    have hu0Dist : |(u₀ : ℝ) - (s : ℝ)| ≤ 1 / (M : ℝ) := by
      have hStep := meshUnitTime_step_sub M hMPos r_m
      have h1 : (u₀ : ℝ) ≤ (s : ℝ) := hsIn.1
      have h2 : (s : ℝ) ≤ (u₁ : ℝ) := hsIn.2
      exact abs_le.mpr ⟨by linarith only [hStep, h1, h2], by linarith only [hStep, h1, h2]⟩
    have hu1Dist : |(u₁ : ℝ) - (s : ℝ)| ≤ 1 / (M : ℝ) := by
      have hStep := meshUnitTime_step_sub M hMPos r_m
      have h1 : (u₀ : ℝ) ≤ (s : ℝ) := hsIn.1
      have h2 : (s : ℝ) ≤ (u₁ : ℝ) := hsIn.2
      exact abs_le.mpr ⟨by linarith only [hStep, h1, h2], by linarith only [hStep, h1, h2]⟩
    have hUp0 := (abs_le.mp (hMeshPt u₀ hu0Dist (j_idx - padding) (by omega)
      (by rw [Nat.cast_sub hPadLo]; rw [abs_le]; omega))).2
    have hUp1 := (abs_le.mp (hMeshPt u₁ hu1Dist (j_idx - padding) (by omega)
      (by rw [Nat.cast_sub hPadLo]; rw [abs_le]; omega))).2
    have hLo0 := (abs_le.mp (hMeshPt u₀ hu0Dist (j_idx + padding) hPadHi
      (by push_cast; rw [abs_le]; omega))).1
    have hLo1 := (abs_le.mp (hMeshPt u₁ hu1Dist (j_idx + padding) hPadHi
      (by push_cast; rw [abs_le]; omega))).1
    have hMaxLe : max (Γ_u u₀ (j_idx - padding)) (Γ_u u₁ (j_idx - padding)) ≤
        W_k (t_cut s, y_tgt) + (25 / 1000 : ℝ) * ε_tile := max_le (by linarith only [hUp0]) (by linarith only [hUp1])
    have hMinGe : W_k (t_cut s, y_tgt) - (25 / 1000 : ℝ) * ε_tile ≤
        min (Γ_u u₀ (j_idx + padding)) (Γ_u u₁ (j_idx + padding)) := le_min (by linarith only [hLo0]) (by linarith only [hLo1])
    rw [abs_le]
    exact ⟨by dsimp only [η_osc] at hqLo; linarith only [hqLo, hMinGe],
           by dsimp only [η_osc] at hqUp; linarith only [hqUp, hMaxLe]⟩
  -- Step 7: Cut the avoiding bridge to `[u_L, u_R]` and compare the sub-block `[r₁, r₂]` to DBM `[j₁, j₁ + m']`!
  let B_left (i : Fin N) : ℝ :=
    if t_L = 0 then F₀ (0, y_idx i.val) else H (t_L, y_idx i.val) + (k_lvl : ℝ) * h_lvl
  let B_right (i : Fin N) : ℝ :=
    if t_R = L⁻¹ then F₀ (L⁻¹, y_idx i.val) else H (t_R, y_idx i.val) + (k_lvl : ℝ) * h_lvl
  let G_int_phys : Set (BridgeFamily N) :=
    {p_int | ∀ hr1 : 0 < r₁, ∀ s : UnitTime,
      s_sc * p_int ⟨r₁ - 1, by omega⟩ s ≤ H (t_cut s, y_idx (r₁ - 1)) + (k_lvl : ℝ) * h_lvl} ∩
    {p_int | ∀ hr2 : r₂ + 1 < N, ∀ s : UnitTime,
      s_sc * p_int ⟨r₂ + 1, hr2⟩ s ≤ H (t_cut s, y_idx (r₂ + 1)) + (k_lvl : ℝ) * h_lvl}
  let coreIndices : Finset (Fin (m' + 1)) :=
    Finset.univ.filter fun idx : Fin (m' + 1) => |y_idx (subblockPick hSubN idx).val - y₀| ≤ σ_tile / 2
  have hContH (y_val : ℝ) (hy_val : y_val ∈ Icc a (a + 1)) : Continuous (fun s : UnitTime => H (t_cut s, y_val)) := by
    have hContF : Continuous (fun s : UnitTime => F₀ (t_cut s, y_val)) := by
      have hMap : Continuous (fun s : UnitTime => (t_cut s, y_val)) :=
        ((continuous_subtype_val.comp (bridgeCutTime u_L u_R huLR.le).continuous).mul continuous_const).prodMk continuous_const
      refine hFCD.continuousOn.comp_continuous hMap fun s => hΩSub ⟨⟨htL_mem.1.trans (htCutMem s).1, (htCutMem s).2.trans htR_mem.2⟩, hy_val⟩
    have hContT : Continuous (fun s : UnitTime => t_cut s) :=
      (continuous_subtype_val.comp (bridgeCutTime u_L u_R huLR.le).continuous).mul continuous_const
    exact (hContF.add ((continuous_const.mul hContT).mul (continuous_const.sub hContT))).add continuous_const
  have hContWk (y_val : ℝ) (hy_val : y_val ∈ Icc a (a + 1)) : Continuous (fun s : UnitTime => W_k (t_cut s, y_val)) := by
    have hContT : Continuous (fun s : UnitTime => t_cut s) :=
      (continuous_subtype_val.comp (bridgeCutTime u_L u_R huLR.le).continuous).mul continuous_const
    have hQ : Continuous (fun s : UnitTime => tileQuadTilt c_y δ τ_tile (t_cut s - t₀) (y_val - y₀)) := by
      unfold tileQuadTilt
      exact (continuous_const.mul (((hContT.sub continuous_const).pow 2).add continuous_const)).sub continuous_const
    have hEq : (fun s : UnitTime => W_k (t_cut s, y_val)) =
        fun s => H (t_cut s, y_val) + tileQuadTilt c_y δ τ_tile (t_cut s - t₀) (y_val - y₀) + lam_shift := by
      funext s; rw [hWkEq]; rfl
    rw [hEq]; exact ((hContH y_val hy_val).add hQ).add continuous_const
  have hyIdxMem (i : Fin N) : y_idx i.val ∈ Icc a (a + 1) := by
    dsimp only [y_idx]
    have h1 : (0 : ℝ) ≤ ((i.val : ℝ) + 1 / 2) / (N : ℝ) := by positivity
    have h2 : ((i.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNPos]
      have hLt : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
      linarith only [hLt]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  let g_idx (idx : Fin (m' + 1)) : UnitPath :=
    ⟨fun s => max (H (t_cut s, y_idx (subblockPick hSubN idx).val) + ((k_lvl - 1 : ℕ) : ℝ) * h_lvl)
        (W_k (t_cut s, y_idx (subblockPick hSubN idx).val) + (1 / 20 : ℝ) * ε_tile),
      ((hContH _ (hyIdxMem _)).add continuous_const).max ((hContWk _ (hyIdxMem _)).add continuous_const)⟩
  let G_cut : Set (ExteriorBridgeFamily N × BridgeFamily N) :=
    {z | (∀ i : Fin N, s_sc * exteriorLeftEndpoint z.1 i ≤ B_left i) ∧
         (∀ i : Fin N, s_sc * exteriorRightEndpoint z.1 i ≤ B_right i) ∧
         z.2 ∈ G_int_phys ∧
         ∃ idx ∈ coreIndices, ∃ s : UnitTime, g_idx idx s < s_sc * z.2 (subblockPick hSubN idx) s}
  have hGintClosed : IsClosed G_int_phys := by
    refine IsClosed.inter ?_ ?_
    · change IsClosed {p_int : BridgeFamily N | ∀ _ : 0 < r₁, ∀ s : UnitTime,
        s_sc * p_int ⟨r₁ - 1, by omega⟩ s ≤ H (t_cut s, y_idx (r₁ - 1)) + (k_lvl : ℝ) * h_lvl}
      by_cases hr1 : 0 < r₁
      · have hEq : {p_int : BridgeFamily N | ∀ _ : 0 < r₁, ∀ s : UnitTime,
            s_sc * p_int ⟨r₁ - 1, by omega⟩ s ≤ H (t_cut s, y_idx (r₁ - 1)) + (k_lvl : ℝ) * h_lvl} =
            ⋂ s : UnitTime, {p_int : BridgeFamily N |
              s_sc * p_int ⟨r₁ - 1, by omega⟩ s ≤ H (t_cut s, y_idx (r₁ - 1)) + (k_lvl : ℝ) * h_lvl} := by
          ext p; simp [hr1]
        rw [hEq]
        exact isClosed_iInter fun s => isClosed_le
          (continuous_const.mul ((continuous_eval_const s).comp (continuous_apply (⟨r₁ - 1, by omega⟩ : Fin N))))
          continuous_const
      · have hEq : {p_int : BridgeFamily N | ∀ _ : 0 < r₁, ∀ s : UnitTime,
            s_sc * p_int ⟨r₁ - 1, by omega⟩ s ≤ H (t_cut s, y_idx (r₁ - 1)) + (k_lvl : ℝ) * h_lvl} = Set.univ := by
          ext p; simp [hr1]
        rw [hEq]; exact isClosed_univ
    · change IsClosed {p_int : BridgeFamily N | ∀ hr2 : r₂ + 1 < N, ∀ s : UnitTime,
        s_sc * p_int ⟨r₂ + 1, hr2⟩ s ≤ H (t_cut s, y_idx (r₂ + 1)) + (k_lvl : ℝ) * h_lvl}
      by_cases hr2 : r₂ + 1 < N
      · have hEq : {p_int : BridgeFamily N | ∀ hr2 : r₂ + 1 < N, ∀ s : UnitTime,
            s_sc * p_int ⟨r₂ + 1, hr2⟩ s ≤ H (t_cut s, y_idx (r₂ + 1)) + (k_lvl : ℝ) * h_lvl} =
            ⋂ s : UnitTime, {p_int : BridgeFamily N |
              s_sc * p_int ⟨r₂ + 1, hr2⟩ s ≤ H (t_cut s, y_idx (r₂ + 1)) + (k_lvl : ℝ) * h_lvl} := by
          ext p; simp [hr2]
        rw [hEq]
        exact isClosed_iInter fun s => isClosed_le
          (continuous_const.mul ((continuous_eval_const s).comp (continuous_apply (⟨r₂ + 1, hr2⟩ : Fin N))))
          continuous_const
      · have hEq : {p_int : BridgeFamily N | ∀ hr2 : r₂ + 1 < N, ∀ s : UnitTime,
            s_sc * p_int ⟨r₂ + 1, hr2⟩ s ≤ H (t_cut s, y_idx (r₂ + 1)) + (k_lvl : ℝ) * h_lvl} = Set.univ := by
          ext p; simp [hr2]
        rw [hEq]; exact isClosed_univ
  have hGcutMeas : MeasurableSet G_cut := by
    have hM1 : MeasurableSet {z : ExteriorBridgeFamily N × BridgeFamily N |
        ∀ i : Fin N, s_sc * exteriorLeftEndpoint z.1 i ≤ B_left i} := by
      have hEq : {z : ExteriorBridgeFamily N × BridgeFamily N |
          ∀ i : Fin N, s_sc * exteriorLeftEndpoint z.1 i ≤ B_left i} =
          ⋂ i : Fin N, {z | s_sc * exteriorLeftEndpoint z.1 i ≤ B_left i} := by ext z; simp
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le
        (continuous_const.mul ((continuous_eval_const unitTimeOne).comp
          (continuous_fst.comp ((continuous_apply i).comp continuous_fst)))) continuous_const).measurableSet
    have hM2 : MeasurableSet {z : ExteriorBridgeFamily N × BridgeFamily N |
        ∀ i : Fin N, s_sc * exteriorRightEndpoint z.1 i ≤ B_right i} := by
      have hEq : {z : ExteriorBridgeFamily N × BridgeFamily N |
          ∀ i : Fin N, s_sc * exteriorRightEndpoint z.1 i ≤ B_right i} =
          ⋂ i : Fin N, {z | s_sc * exteriorRightEndpoint z.1 i ≤ B_right i} := by ext z; simp
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le
        (continuous_const.mul ((continuous_eval_const unitTimeZero).comp
          (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))) continuous_const).measurableSet
    have hM3 : MeasurableSet {z : ExteriorBridgeFamily N × BridgeFamily N | z.2 ∈ G_int_phys} :=
      (hGintClosed.preimage continuous_snd).measurableSet
    have hM4 : MeasurableSet {z : ExteriorBridgeFamily N × BridgeFamily N |
        ∃ idx ∈ coreIndices, ∃ s : UnitTime, g_idx idx s < s_sc * z.2 (subblockPick hSubN idx) s} := by
      have hEq : {z : ExteriorBridgeFamily N × BridgeFamily N |
          ∃ idx ∈ coreIndices, ∃ s : UnitTime, g_idx idx s < s_sc * z.2 (subblockPick hSubN idx) s} =
          ⋃ idx ∈ coreIndices, ⋃ s : UnitTime,
            {z | g_idx idx s < s_sc * z.2 (subblockPick hSubN idx) s} := by
        ext z; simp only [mem_iUnion, mem_setOf_eq, exists_prop]
      rw [hEq]
      refine Finset.measurableSet_biUnion _ fun idx _ => ?_
      have hAt (s : UnitTime) : Continuous
          (fun z : ExteriorBridgeFamily N × BridgeFamily N => z.2 (subblockPick hSubN idx) s) :=
        ((continuous_eval_const s).comp (continuous_apply (subblockPick hSubN idx))).comp
          (continuous_snd : Continuous (Prod.snd : ExteriorBridgeFamily N × BridgeFamily N → BridgeFamily N))
      exact (isOpen_iUnion fun s => isOpen_lt continuous_const
        (continuous_const.mul (hAt s))).measurableSet
    exact hM1.inter (hM2.inter (hM3.inter hM4))
  -- Step 8: Show `E_k ∩ CoreCross` is a.e. contained in `{p | (O p, I p) ∈ G_cut}` under `P`!
  have hSubCutAE : E_k ∩ {p | ∃ i : Fin N, |y_idx i.val - y₀| ≤ σ_tile / 2 ∧
      ∃ r : UnitTime, |(r : ℝ) * L⁻¹ - t₀| ≤ τ_tile / 2 ∧
        H ((r : ℝ) * L⁻¹, y_idx i.val) + ((k_lvl - 1 : ℕ) : ℝ) * h_lvl < s_sc * p i r} ≤ᵐ[P]
      {p | (bridgeFamilyExterior u_L u_R p, bridgeFamilyInterior u_L u_R huLR.le p) ∈ G_cut} := by
    have hEndAE : ∀ᵐ p ∂P, (fun i => p i unitTimeZero) = x ∧ (fun i => p i unitTimeOne) = y := by
      dsimp only [P, normalizedRestriction]
      exact Measure.ae_smul_measure (ae_restrict_of_ae (independentUnitBridges_endpoints_ae x y)) _
    filter_upwards [hEndAE] with p ⟨hpx, hpy⟩ ⟨hpEk, ⟨i, hiCore, r, hrCore, hCross⟩⟩
    have hExtL (j : Fin N) : exteriorLeftEndpoint (bridgeFamilyExterior u_L u_R p) j = p j u_L := by
      exact congrArg (p j) (bridgeCutTime_one unitTimeZero u_L
        (show unitTimeZero ≤ u_L from u_L.property.1))
    have hExtR (j : Fin N) : exteriorRightEndpoint (bridgeFamilyExterior u_L u_R p) j = p j u_R := by
      exact congrArg (p j) (bridgeCutTime_zero u_R unitTimeOne
        (show u_R ≤ unitTimeOne from u_R.property.2))
    refine ⟨fun j => ?_, fun j => ?_, ⟨fun hr1 s => ?_, fun hr2 s => ?_⟩, ?_⟩
    · rw [hExtL j]; dsimp only [B_left]
      split_ifs with h0
      · have huL0 : u_L = unitTimeZero := Subtype.ext (by change t_L * L = 0; rw [h0, zero_mul])
        rw [huL0, congrFun hpx j]; exact hxUp j
      · have hEq : (u_L : ℝ) * L⁻¹ = t_L := by change (t_L * L) * L⁻¹ = t_L; field_simp [hLPos.ne']
        simpa only [hEq] using hpEk j u_L
    · rw [hExtR j]; dsimp only [B_right]
      split_ifs with h1
      · have huR1 : u_R = unitTimeOne := Subtype.ext (by change t_R * L = 1; rw [h1, inv_mul_cancel₀ hLPos.ne'])
        rw [huR1, congrFun hpy j]; exact hyUp j
      · have hEq : (u_R : ℝ) * L⁻¹ = t_R := by change (t_R * L) * L⁻¹ = t_R; field_simp [hLPos.ne']
        simpa only [hEq] using hpEk j u_R
    · simpa only [bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply, t_cut] using
        hpEk ⟨r₁ - 1, by omega⟩ (bridgeCutTime u_L u_R huLR.le s)
    · simpa only [bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply, t_cut] using
        hpEk ⟨r₂ + 1, hr2⟩ (bridgeCutTime u_L u_R huLR.le s)
    · obtain ⟨hi1, hi2⟩ := hCoreInBlock i hiCore
      let idx : Fin (m' + 1) := ⟨i.val - r₁, by dsimp only [m']; omega⟩
      have hPick : subblockPick hSubN idx = i := Fin.ext (by change r₁ + (i.val - r₁) = i.val; omega)
      have hIdxMem : idx ∈ coreIndices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hPick]; exact hiCore⟩
      -- Find `s : UnitTime` with `bridgeCutTime u_L u_R huLR.le s = r`:
      have hrInLR : u_L ≤ r ∧ r ≤ u_R := by
        have h1 := abs_le.mp hrCore
        have htR_in : (r : ℝ) * L⁻¹ ∈ Icc (0 : ℝ) L⁻¹ :=
          ⟨mul_nonneg r.property.1 (inv_pos.mpr hLPos).le,
           by simpa only [one_mul] using mul_le_mul_of_nonneg_right r.property.2 (inv_pos.mpr hLPos).le⟩
        have hLo : t_L ≤ (r : ℝ) * L⁻¹ := max_le htR_in.1 (by linarith [h1.1, hτPos])
        have hHi : (r : ℝ) * L⁻¹ ≤ t_R := le_min htR_in.2 (by linarith [h1.2, hτPos])
        exact ⟨by change t_L * L ≤ (r : ℝ); have := mul_le_mul_of_nonneg_right hLo hLPos.le; rwa [mul_assoc, inv_mul_cancel₀ hLPos.ne', mul_one] at this,
               by change (r : ℝ) ≤ t_R * L; have := mul_le_mul_of_nonneg_right hHi hLPos.le; rwa [mul_assoc, inv_mul_cancel₀ hLPos.ne', mul_one] at this⟩
      obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq u_L u_R r huLR hrInLR.1 hrInLR.2
      refine ⟨idx, hIdxMem, s, ?_⟩
      have htCutS : t_cut s = (r : ℝ) * L⁻¹ := by dsimp only [t_cut]; rw [hs]
      have hBarCore := (tile_supersolution_barriers (F := F₀) (L := L) (δ := δ) (τ_tile := τ_tile)
        (c_y := c_y) (t₀ := t₀) (y₀ := y₀) hδPos.le hcyPos).2.2.2 (t_cut s, y_idx i.val)
        (by rw [htCutS]; exact hrCore) hiCore
      have hgEq : g_idx idx s = H ((r : ℝ) * L⁻¹, y_idx i.val) + ((k_lvl - 1 : ℕ) : ℝ) * h_lvl := by
        dsimp only [g_idx, ContinuousMap.coe_mk]; rw [hPick, htCutS, hWkEq]
        rw [max_eq_left]
        dsimp only [lam_shift, W₀, H] at hBarCore ⊢
        rw [htCutS] at hBarCore
        linarith only [hBarCore]
      rw [hgEq, hPick]
      simpa only [bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply, hs] using hCross
  -- Step 9: Apply `avoidingUnitBridge_twoWall_cut_event_le_of_ae` + `twoWall_subblock_upperCrossing_le_of_dyson`!
  refine (measure_mono_ae hSubCutAE).trans ?_
  refine avoidingUnitBridge_twoWall_cut_event_le_of_ae x y huLR hl hu hGcutMeas ?_
  refine Eventually.of_forall fun o _ => ?_
  intro ν I hPos
  by_cases hoGood : (∀ i : Fin N, s_sc * exteriorLeftEndpoint o i ≤ B_left i) ∧
      (∀ i : Fin N, s_sc * exteriorRightEndpoint o i ≤ B_right i)
  · -- Rescale the interior segment `[u_L, u_R]` to diffusion-1 via `twoWallAvoidingSegmentBridge_map_scale`!
    have hdPos : 0 < (u_R : ℝ) - (u_L : ℝ) := sub_pos.mpr (show (u_L : ℝ) < (u_R : ℝ) from huLR)
    let x_u := segmentEndpointNormalizer c_seg o
    let y_u := segmentRightEndpointNormalizer c_seg o
    let l_u := scaleERealWall c_seg⁻¹ (bridgeCutWall u_L u_R huLR.le l)
    let u_u := scaleERealWall c_seg⁻¹ (bridgeCutWall u_L u_R huLR.le u)
    have hluCont : Continuous l_u := continuous_scaleERealWall (inv_pos.mpr hcSegPos) (continuous_bridgeCutWall huLR.le hl)
    have huuCont : Continuous u_u := continuous_scaleERealWall (inv_pos.mpr hcSegPos) (continuous_bridgeCutWall huLR.le hu)
    let P_u := normalizedRestriction (independentUnitBridges x_u y_u) (unitBridgeAvoidanceEvent l_u u_u)
    have hMapScale : normalizedRestriction ν I = P_u.map (scaleBridgeFamily c_seg) :=
      twoWallAvoidingSegmentBridge_map_scale hdPos o (continuous_bridgeCutWall huLR.le hl)
        (continuous_bridgeCutWall huLR.le hu)
    have hAccU : 0 < independentUnitBridges x_u y_u (unitBridgeAvoidanceEvent l_u u_u) := by
      have h1 := segmentIndependentBridgeMeasure_map_scale hdPos o
      have hPreI : scaleBridgeFamily c_seg ⁻¹' I = unitBridgeAvoidanceEvent l_u u_u := by
        ext p
        simp only [I, Set.mem_preimage, unitBridgeAvoidanceEvent, mem_setOf_eq, scaleBridgeFamily,
          ContinuousMap.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hcSegPos,
          scaleERealWall_lt_coe hcSegPos, coe_lt_scaleERealWall hcSegPos, l_u, u_u]
      dsimp only [ν] at hPos
      rw [h1, Measure.map_apply (continuous_scaleBridgeFamily c_seg).measurable
        (measurableSet_unitBridgeAvoidanceEvent (continuous_bridgeCutWall huLR.le hl)
          (continuous_bridgeCutWall huLR.le hu)), hPreI] at hPos
      exact hPos
    -- Define rescaled exterior-invariant event `G_u := scaleBridgeFamily c_seg ⁻¹' G_int_phys`!
    let G_u : Set (BridgeFamily N) := scaleBridgeFamily c_seg ⁻¹' G_int_phys
    have hGuMeas : MeasurableSet G_u := (hGintClosed.preimage (continuous_scaleBridgeFamily c_seg)).measurableSet
    have hGuExt : ∀ p z, replaceBridgeSubset (subblockPick hSubN) p z ∈ G_u ↔ p ∈ G_u := fun p z => by
      simp only [G_u, Set.mem_preimage, G_int_phys, mem_setOf_eq, scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul]
      refine and_congr (forall_congr' fun hr1 => forall_congr' fun s => ?_) (forall_congr' fun hr2 => forall_congr' fun s => ?_)
      · simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul,
          replaceSubblock_off hSubN p z (i := ⟨r₁ - 1, by omega⟩) (Or.inl (by dsimp; omega))]
      · simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul,
          replaceSubblock_off hSubN p z (i := ⟨r₂ + 1, hr2⟩) (Or.inr (by dsimp [m']; omega))]
    -- Verify the 4 domination conditions `hDom` for `twoWall_subblock_upperCrossing_le_of_dyson`!
    have hDom : ∀ p ∈ G_u, ∀ q ∈ H_d,
        (∀ idx : Fin (m' + 1), c_dyson * x_u (subblockPick hSubN idx) ≤ q (subblockPick hSubD idx) unitTimeZero) ∧
        (∀ idx : Fin (m' + 1), c_dyson * y_u (subblockPick hSubN idx) ≤ q (subblockPick hSubD idx) unitTimeOne) ∧
        scaleERealWall c_dyson (subblockLowerWall hSubN l_u p) ≤ subblockLowerWall hSubD (fun _ => ⊥) q ∧
        scaleERealWall c_dyson (subblockUpperWall hSubN u_u p) ≤ subblockUpperWall hSubD (fun _ => ⊤) q := by
      intro p hpGu q hqHd
      have hBar := tile_supersolution_barriers (F := F₀) (L := L) (δ := δ) (τ_tile := τ_tile)
        (c_y := c_y) (t₀ := t₀) (y₀ := y₀) hδPos.le hcyPos
      have hPickIdx (idx : Fin (m' + 1)) :
          (subblockPick hSubD idx).val = (((subblockPick hSubN idx).val : ℤ) + Δ_idx).toNat := by
        change j₁ + idx.val = ((r₁ + idx.val : ℕ) + Δ_idx).toNat; omega
      have hcdXu (i : Fin N) : c_dyson * x_u i = s_sc * exteriorLeftEndpoint o i := by
        rw [← hcProdEq]; dsimp only [x_u, segmentEndpointNormalizer]
        field_simp [hcSegPos.ne']
      have hcdYu (i : Fin N) : c_dyson * y_u i = s_sc * exteriorRightEndpoint o i := by
        rw [← hcProdEq]; dsimp only [y_u, segmentRightEndpointNormalizer]
        field_simp [hcSegPos.ne']
      have hSub78 (idx : Fin (m' + 1)) : |y_idx (subblockPick hSubN idx).val - y₀| ≤ (7 / 8 : ℝ) * σ_tile :=
        hInBlock78 (subblockPick hSubN idx).val (by change r₁ ≤ r₁ + idx.val; omega)
          (by change r₁ + idx.val ≤ r₂; have := idx.isLt; dsimp only [m'] at this; omega)
      refine ⟨fun idx => ?_, fun idx => ?_, fun s => ?_, fun s => ?_⟩
      · -- Left endpoint domination at `s = unitTimeZero` (`t_cut 0 = t_L`):
        let i := subblockPick hSubN idx
        rw [hcdXu i]
        have h1 := hoGood.1 i
        have hAp := (abs_le.mp (hHdApprox q hqHd unitTimeZero (i.val : ℤ) (y_idx i.val)
          (by simpa only [Int.cast_natCast] using (hSub78 idx).trans (by linarith only [hσPos, hInvNPos]))
          (hyIdxMem i) ((hSub78 idx).trans (by linarith only [hσPos]))
          (by simp [y_idx]) (by rw [← hPickIdx idx]; exact (subblockPick hSubD idx).isLt))).1
        have hFinEq : (⟨((i.val : ℤ) + Δ_idx).toNat, by rw [← hPickIdx idx]; exact (subblockPick hSubD idx).isLt⟩ : Fin N) =
            subblockPick hSubD idx :=
          Fin.ext (hPickIdx idx).symm
        rw [hFinEq] at hAp
        have ht0Eq : t_cut unitTimeZero = t_L := by rw [htCutEq]; simp [unitTimeZero]
        rw [ht0Eq, hWkEq] at hAp
        dsimp only [B_left] at h1
        split_ifs at h1 with h0
        · rw [h0] at hAp
          have hBF := hBar.2.1 (0, y_idx i.val) ⟨le_rfl, (inv_pos.mpr hLPos).le⟩
          rw [mul_assoc (1 / 4 : ℝ) δ _, hεEq] at hBF
          dsimp only [W₀, lam_shift] at hAp hBF ⊢
          have hk0 : (0 : ℝ) ≤ ((k_lvl - 1 : ℕ) : ℝ) * h_lvl := by positivity
          linarith only [h1, hAp, hBF, hk0, hεPos]
        · have htLEq : t_L = t₀ - τ_tile := by
            dsimp only [t_L] at h0 ⊢
            rcases max_choice (0 : ℝ) (t₀ - τ_tile) with hm | hm
            · exact absurd hm h0
            · exact hm
          have hBH := hBar.2.2.1 (t_L, y_idx i.val) (Or.inl (by rw [htLEq]; simp [abs_of_pos hτPos]))
          rw [mul_assoc (1 / 4 : ℝ) δ _, hεEq] at hBH
          have hkSplit : (k_lvl : ℝ) * h_lvl = ((k_lvl - 1 : ℕ) : ℝ) * h_lvl + h_lvl := by
            have hK : (k_lvl : ℝ) = ((k_lvl - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hk1).symm
            rw [hK, add_mul, one_mul]
          dsimp only [W₀, H, lam_shift, h_lvl] at h1 hAp hBH hkSplit ⊢
          linarith only [h1, hAp, hBH, hkSplit, hεPos]
      · -- Right endpoint domination at `s = unitTimeOne` (`t_cut 1 = t_R`):
        let i := subblockPick hSubN idx
        rw [hcdYu i]
        have h1 := hoGood.2 i
        have hAp := (abs_le.mp (hHdApprox q hqHd unitTimeOne (i.val : ℤ) (y_idx i.val)
          (by simpa only [Int.cast_natCast] using (hSub78 idx).trans (by linarith only [hσPos, hInvNPos]))
          (hyIdxMem i) ((hSub78 idx).trans (by linarith only [hσPos]))
          (by simp [y_idx]) (by rw [← hPickIdx idx]; exact (subblockPick hSubD idx).isLt))).1
        have hFinEq : (⟨((i.val : ℤ) + Δ_idx).toNat, by rw [← hPickIdx idx]; exact (subblockPick hSubD idx).isLt⟩ : Fin N) =
            subblockPick hSubD idx :=
          Fin.ext (hPickIdx idx).symm
        rw [hFinEq] at hAp
        have ht1Eq : t_cut unitTimeOne = t_R := by rw [htCutEq]; simp [unitTimeOne]
        rw [ht1Eq, hWkEq] at hAp
        dsimp only [B_right] at h1
        split_ifs at h1 with hL1
        · rw [hL1] at hAp
          have hBF := hBar.2.1 (L⁻¹, y_idx i.val) ⟨(inv_pos.mpr hLPos).le, le_rfl⟩
          rw [mul_assoc (1 / 4 : ℝ) δ _, hεEq] at hBF
          dsimp only [W₀, lam_shift] at hAp hBF ⊢
          have hk0 : (0 : ℝ) ≤ ((k_lvl - 1 : ℕ) : ℝ) * h_lvl := by positivity
          linarith only [h1, hAp, hBF, hk0, hεPos]
        · have htREq : t_R = t₀ + τ_tile := by
            dsimp only [t_R] at hL1 ⊢
            rcases min_choice L⁻¹ (t₀ + τ_tile) with hm | hm
            · exact absurd hm hL1
            · exact hm
          have hBH := hBar.2.2.1 (t_R, y_idx i.val) (Or.inl (by rw [htREq]; simp [abs_of_pos hτPos]))
          rw [mul_assoc (1 / 4 : ℝ) δ _, hεEq] at hBH
          have hkSplit : (k_lvl : ℝ) * h_lvl = ((k_lvl - 1 : ℕ) : ℝ) * h_lvl + h_lvl := by
            have hK : (k_lvl : ℝ) = ((k_lvl - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hk1).symm
            rw [hK, add_mul, one_mul]
          dsimp only [W₀, H, lam_shift, h_lvl] at h1 hAp hBH hkSplit ⊢
          linarith only [h1, hAp, hBH, hkSplit, hεPos]
      · -- Lower wall domination at `s : UnitTime`:
        have hDLow : subblockLowerWall hSubD (fun _ => ⊥) q s = (q ⟨j₁ + m' + 1, hj2NextLt⟩ s : EReal) := by
          unfold subblockLowerWall; rw [dif_pos hj2NextLt]
        rw [hDLow]
        have hIdxBot : j₁ + m' + 1 = (((r₂ + 1 : ℕ) : ℤ) + Δ_idx).toNat := by dsimp only [m']; omega
        unfold subblockLowerWall
        by_cases hr2 : r₁ + m' + 1 < N
        · rw [dif_pos hr2]
          have hr2' : r₂ + 1 < N := by dsimp only [m'] at hr2; omega
          have hFinR2 : (⟨r₁ + m' + 1, hr2⟩ : Fin N) = ⟨r₂ + 1, hr2'⟩ := Fin.ext (by dsimp only [m']; omega)
          rw [hFinR2]
          have hP2 : s_sc * (c_seg * p ⟨r₂ + 1, hr2'⟩ s) ≤ H (t_cut s, y_idx (r₂ + 1)) + (k_lvl : ℝ) * h_lvl :=
            hpGu.2 hr2' s
          rw [← mul_assoc, hcProdEq] at hP2
          change ((c_dyson : EReal) * (p ⟨r₂ + 1, hr2'⟩ s : EReal)) ≤ (q ⟨j₁ + m' + 1, hj2NextLt⟩ s : EReal)
          rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
          obtain ⟨hGt78, hLeSig⟩ := hr2Next hr2'
          have hAbsR2 : |y_idx (r₂ + 1) - y₀| ≤ σ_tile := by
            rw [abs_of_pos (by linarith only [hGt78, hσPos])]; exact hLeSig
          have hAp := (abs_le.mp (hHdApprox q hqHd s ((r₂ + 1 : ℕ) : ℤ) (y_idx (r₂ + 1))
            (by simpa only [Int.cast_natCast] using hAbsR2.trans (by linarith only [hInvNPos]))
            (hyIdxMem ⟨r₂ + 1, hr2'⟩) hAbsR2 (by simp [y_idx]) (by rw [← hIdxBot]; exact hj2NextLt))).1
          have hFinD : (⟨(((r₂ + 1 : ℕ) : ℤ) + Δ_idx).toNat, by rw [← hIdxBot]; exact hj2NextLt⟩ : Fin N) =
              ⟨j₁ + m' + 1, hj2NextLt⟩ :=
            Fin.ext hIdxBot.symm
          rw [hFinD, hWkEq] at hAp
          -- `tileQuadTilt ≥ (17 / 128) * ε_tile` since `y_idx (r₂ + 1) - y₀ > (7 / 8) * σ_tile`!
          have hQuadBot : (17 / 128 : ℝ) * ε_tile ≤ tileQuadTilt c_y δ τ_tile (t_cut s - t₀) (y_idx (r₂ + 1) - y₀) := by
            unfold tileQuadTilt
            have hSq : ((7 / 8 : ℝ) * σ_tile) ^ 2 ≤ (y_idx (r₂ + 1) - y₀) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hGt78.le 2
            have hTerm : (c_y ^ 4 / Real.pi ^ 2) * ((7 / 8 : ℝ) * σ_tile) ^ 2 = (49 / 64 : ℝ) * τ_tile ^ 2 := by
              dsimp only [σ_tile]; field_simp [Real.pi_pos.ne', hcyPos.ne']; ring
            have hGe1 := mul_le_mul_of_nonneg_left hSq (by positivity : (0 : ℝ) ≤ c_y ^ 4 / Real.pi ^ 2)
            rw [hTerm] at hGe1
            have hSqT : 0 ≤ (t_cut s - t₀) ^ 2 := sq_nonneg _
            have hMul := mul_le_mul_of_nonneg_left (show (49 / 64 : ℝ) * τ_tile ^ 2 ≤
              (t_cut s - t₀) ^ 2 + (c_y ^ 4 / Real.pi ^ 2) * (y_idx (r₂ + 1) - y₀) ^ 2 by linarith only [hGe1, hSqT])
              (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * δ)
            have h49 : (1 / 2 : ℝ) * δ * ((49 / 64 : ℝ) * τ_tile ^ 2) = (49 / 128 : ℝ) * ε_tile := by
              rw [← hεEq]; ring
            have h14 : (1 / 4 : ℝ) * δ * τ_tile ^ 2 = (1 / 4 : ℝ) * ε_tile := by rw [← hεEq]; ring
            linarith only [hMul, h49, h14]
          have hkSplit : (k_lvl : ℝ) * h_lvl = ((k_lvl - 1 : ℕ) : ℝ) * h_lvl + h_lvl := by
            have hK : (k_lvl : ℝ) = ((k_lvl - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hk1).symm
            rw [hK, add_mul, one_mul]
          dsimp only [W₀, tileLocalSuper, H, lam_shift, h_lvl] at hP2 hAp hkSplit ⊢
          linarith only [hP2, hAp, hQuadBot, hkSplit, hεPos]
        · -- `r₂ + 1 = N`: compare `l` against `q (j₁ + m' + 1)` at `y_tgt = a + 1`!
          rw [dif_neg hr2]
          have hr2Eq : r₂ + 1 = N := by dsimp only [m'] at hr2; omega
          have hWallEq : scaleERealWall c_dyson l_u s =
              scaleERealWall s_sc l (bridgeCutTime u_L u_R huLR.le s) := by
            dsimp only [scaleERealWall, l_u, bridgeCutWall, Function.comp_apply]
            rw [← hcProdEq]
            cases l (bridgeCutTime u_L u_R huLR.le s) using EReal.rec
            · simp [← EReal.coe_mul, EReal.coe_mul_bot_of_pos hcSegPos, EReal.coe_mul_bot_of_pos (inv_pos.mpr hcSegPos),
                EReal.coe_mul_bot_of_pos hsScPos, EReal.coe_mul_bot_of_pos (mul_pos hsScPos hcSegPos)]
            · rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul]
              congr 1; field_simp [hcSegPos.ne']
            · simp [← EReal.coe_mul, EReal.coe_mul_top_of_pos hcSegPos, EReal.coe_mul_top_of_pos (inv_pos.mpr hcSegPos),
                EReal.coe_mul_top_of_pos hsScPos, EReal.coe_mul_top_of_pos (mul_pos hsScPos hcSegPos)]
          rw [hWallEq]
          refine (hlUp (bridgeCutTime u_L u_R huLR.le s)).trans ?_
          rw [EReal.coe_le_coe_iff]
          have hHalfInv : 1 / (2 * (N : ℝ)) = (1 / 2 : ℝ) * (1 / (N : ℝ)) := by ring
          have ha1Tile : |(a + 1) - y₀| ≤ σ_tile := by
            have h1 := abs_le.mp hr2Mem
            have hyr2 : y_idx r₂ = a + 1 - 1 / (2 * (N : ℝ)) := by
              dsimp only [y_idx]
              have hCast : (r₂ : ℝ) = (N : ℝ) - 1 := by
                have : (r₂ + 1 : ℕ) = N := hr2Eq
                have h2 : (r₂ : ℝ) + 1 = (N : ℝ) := by exact_mod_cast this
                linarith only [h2]
              rw [hCast]; field_simp [hNPos.ne']; ring
            rw [abs_of_nonneg (sub_nonneg.mpr hy₀.2)]
            linarith only [h1.2, hyr2, h16N'', hHalfInv, hInvNPos]
          have hIdxY : |a + (((r₂ + 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ) - y₀| ≤ σ_tile + 1 / (N : ℝ) := by
            have hEq : a + (((r₂ + 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ) - y₀ = ((a + 1) - y₀) + 1 / (2 * (N : ℝ)) := by
              rw [hr2Eq]; field_simp [hNPos.ne']; ring
            rw [hEq]
            exact (abs_add_le _ _).trans (by
              rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (N : ℝ)))]
              linarith only [ha1Tile, hHalfInv, hInvNPos])
          have hClose : |(a + 1) - (a + (((r₂ + 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ))| ≤ 1 / (N : ℝ) := by
            have hEq : (a + 1) - (a + (((r₂ + 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ)) = -(1 / (2 * (N : ℝ))) := by
              rw [hr2Eq]; field_simp [hNPos.ne']; ring
            rw [hEq, abs_neg, abs_of_pos (by positivity)]
            linarith only [hHalfInv, hInvNPos]
          have hAp := (abs_le.mp (hHdApprox q hqHd s ((r₂ + 1 : ℕ) : ℤ) (a + 1)
            (by simpa only [Int.cast_natCast] using hIdxY) ⟨by linarith only, le_rfl⟩ ha1Tile
            (by simpa only [Int.cast_natCast] using hClose) (by rw [← hIdxBot]; exact hj2NextLt))).1
          have hFinD : (⟨(((r₂ + 1 : ℕ) : ℤ) + Δ_idx).toNat, by rw [← hIdxBot]; exact hj2NextLt⟩ : Fin N) =
              ⟨j₁ + m' + 1, hj2NextLt⟩ :=
            Fin.ext hIdxBot.symm
          rw [hFinD, hWkEq] at hAp
          have hBF := hBar.2.1 (t_cut s, a + 1) ⟨htL_mem.1.trans (htCutMem s).1, (htCutMem s).2.trans htR_mem.2⟩
          rw [mul_assoc (1 / 4 : ℝ) δ _, hεEq] at hBF
          dsimp only [W₀, lam_shift] at hAp hBF ⊢
          have hk0 : (0 : ℝ) ≤ ((k_lvl - 1 : ℕ) : ℝ) * h_lvl := by positivity
          linarith only [hAp, hBF, hk0, hεPos]
      · -- Upper wall domination at `s : UnitTime`:
        have hDUp : subblockUpperWall hSubD (fun _ => ⊤) q s = (q ⟨j₁ - 1, by omega⟩ s : EReal) := by
          unfold subblockUpperWall; rw [dif_pos (by omega : 0 < j₁)]
        rw [hDUp]
        have hIdxTop : j₁ - 1 = (((r₁ : ℤ) - 1) + Δ_idx).toNat := by omega
        unfold subblockUpperWall
        by_cases hr1 : 0 < r₁
        · rw [dif_pos hr1]
          have hP1 : s_sc * (c_seg * p ⟨r₁ - 1, by omega⟩ s) ≤ H (t_cut s, y_idx (r₁ - 1)) + (k_lvl : ℝ) * h_lvl :=
            hpGu.1 hr1 s
          rw [← mul_assoc, hcProdEq] at hP1
          change ((c_dyson : EReal) * (p ⟨r₁ - 1, by omega⟩ s : EReal)) ≤ (q ⟨j₁ - 1, by omega⟩ s : EReal)
          rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
          obtain ⟨hGt78, hLeSig⟩ := hr1Prev hr1
          have hAbsR1 : |y_idx (r₁ - 1) - y₀| ≤ σ_tile := by
            rw [abs_of_neg (by linarith only [hGt78, hσPos])]; linarith only [hLeSig]
          have hCastPrev : (((r₁ : ℤ) - 1 : ℤ) : ℝ) = ((r₁ - 1 : ℕ) : ℝ) := by
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub hr1, Nat.cast_one]
          have hAp := (abs_le.mp (hHdApprox q hqHd s ((r₁ : ℤ) - 1) (y_idx (r₁ - 1))
            (by rw [hCastPrev]; exact hAbsR1.trans (by linarith only [hInvNPos]))
            (hyIdxMem ⟨r₁ - 1, by omega⟩) hAbsR1
            (by rw [hCastPrev]; simp [y_idx]) (by rw [← hIdxTop]; omega))).1
          have hFinD : (⟨(((r₁ : ℤ) - 1) + Δ_idx).toNat, by rw [← hIdxTop]; omega⟩ : Fin N) = ⟨j₁ - 1, by omega⟩ :=
            Fin.ext hIdxTop.symm
          rw [hFinD, hWkEq] at hAp
          have hQuadTop : (17 / 128 : ℝ) * ε_tile ≤ tileQuadTilt c_y δ τ_tile (t_cut s - t₀) (y_idx (r₁ - 1) - y₀) := by
            unfold tileQuadTilt
            have hSq : ((7 / 8 : ℝ) * σ_tile) ^ 2 ≤ (y_idx (r₁ - 1) - y₀) ^ 2 := by
              rw [← neg_sq (y_idx (r₁ - 1) - y₀), neg_sub]
              exact pow_le_pow_left₀ (by positivity) hGt78.le 2
            have hTerm : (c_y ^ 4 / Real.pi ^ 2) * ((7 / 8 : ℝ) * σ_tile) ^ 2 = (49 / 64 : ℝ) * τ_tile ^ 2 := by
              dsimp only [σ_tile]; field_simp [Real.pi_pos.ne', hcyPos.ne']; ring
            have hGe1 := mul_le_mul_of_nonneg_left hSq (by positivity : (0 : ℝ) ≤ c_y ^ 4 / Real.pi ^ 2)
            rw [hTerm] at hGe1
            have hSqT : 0 ≤ (t_cut s - t₀) ^ 2 := sq_nonneg _
            have hMul := mul_le_mul_of_nonneg_left (show (49 / 64 : ℝ) * τ_tile ^ 2 ≤
              (t_cut s - t₀) ^ 2 + (c_y ^ 4 / Real.pi ^ 2) * (y_idx (r₁ - 1) - y₀) ^ 2 by linarith only [hGe1, hSqT])
              (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * δ)
            have h49 : (1 / 2 : ℝ) * δ * ((49 / 64 : ℝ) * τ_tile ^ 2) = (49 / 128 : ℝ) * ε_tile := by
              rw [← hεEq]; ring
            have h14 : (1 / 4 : ℝ) * δ * τ_tile ^ 2 = (1 / 4 : ℝ) * ε_tile := by rw [← hεEq]; ring
            linarith only [hMul, h49, h14]
          have hkSplit : (k_lvl : ℝ) * h_lvl = ((k_lvl - 1 : ℕ) : ℝ) * h_lvl + h_lvl := by
            have hK : (k_lvl : ℝ) = ((k_lvl - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hk1).symm
            rw [hK, add_mul, one_mul]
          dsimp only [W₀, tileLocalSuper, H, lam_shift, h_lvl] at hP1 hAp hkSplit ⊢
          linarith only [hP1, hAp, hQuadTop, hkSplit, hεPos]
        · -- `r₁ = 0`: compare `u` against `q (j₁ - 1)` at `y_tgt = a`!
          rw [dif_neg hr1]
          have hr1Eq : r₁ = 0 := by omega
          have hWallEq : scaleERealWall c_dyson u_u s =
              scaleERealWall s_sc u (bridgeCutTime u_L u_R huLR.le s) := by
            dsimp only [scaleERealWall, u_u, bridgeCutWall, Function.comp_apply]
            rw [← hcProdEq]
            cases u (bridgeCutTime u_L u_R huLR.le s) using EReal.rec
            · simp [← EReal.coe_mul, EReal.coe_mul_bot_of_pos hcSegPos, EReal.coe_mul_bot_of_pos (inv_pos.mpr hcSegPos),
                EReal.coe_mul_bot_of_pos hsScPos, EReal.coe_mul_bot_of_pos (mul_pos hsScPos hcSegPos)]
            · rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul]
              congr 1; field_simp [hcSegPos.ne']
            · simp [← EReal.coe_mul, EReal.coe_mul_top_of_pos hcSegPos, EReal.coe_mul_top_of_pos (inv_pos.mpr hcSegPos),
                EReal.coe_mul_top_of_pos hsScPos, EReal.coe_mul_top_of_pos (mul_pos hsScPos hcSegPos)]
          rw [hWallEq]
          refine (huUp (bridgeCutTime u_L u_R huLR.le s)).trans ?_
          rw [EReal.coe_le_coe_iff]
          have hHalfInv : 1 / (2 * (N : ℝ)) = (1 / 2 : ℝ) * (1 / (N : ℝ)) := by ring
          have haTile : |a - y₀| ≤ σ_tile := by
            have h1 := abs_le.mp hr1Mem
            have hyr1 : y_idx r₁ = a + 1 / (2 * (N : ℝ)) := by
              dsimp only [y_idx]; rw [hr1Eq]; push_cast; field_simp [hNPos.ne']; ring
            rw [abs_of_nonpos (sub_nonpos.mpr hy₀.1)]
            linarith only [h1.1, hyr1, h16N'', hHalfInv, hInvNPos]
          have hIdxY : |a + (((r₁ : ℤ) - 1 : ℝ) + 1 / 2) / (N : ℝ) - y₀| ≤ σ_tile + 1 / (N : ℝ) := by
            have hEq : a + (((r₁ : ℤ) - 1 : ℝ) + 1 / 2) / (N : ℝ) - y₀ = (a - y₀) + -(1 / (2 * (N : ℝ))) := by
              rw [hr1Eq]; push_cast; field_simp [hNPos.ne']; ring
            rw [hEq]
            exact (abs_add_le _ _).trans (by
              rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (N : ℝ)))]
              linarith only [haTile, hHalfInv, hInvNPos])
          have hClose : |a - (a + (((r₁ : ℤ) - 1 : ℝ) + 1 / 2) / (N : ℝ))| ≤ 1 / (N : ℝ) := by
            have hEq : a - (a + (((r₁ : ℤ) - 1 : ℝ) + 1 / 2) / (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
              rw [hr1Eq]; push_cast; field_simp [hNPos.ne']; ring
            rw [hEq, abs_of_pos (by positivity)]
            linarith only [hHalfInv, hInvNPos]
          have hAp := (abs_le.mp (hHdApprox q hqHd s ((r₁ : ℤ) - 1) a
            (by simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one] using hIdxY)
            ⟨le_rfl, by linarith only⟩ haTile
            (by simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one] using hClose)
            (by rw [← hIdxTop]; omega))).1
          have hFinD : (⟨(((r₁ : ℤ) - 1) + Δ_idx).toNat, by rw [← hIdxTop]; omega⟩ : Fin N) = ⟨j₁ - 1, by omega⟩ :=
            Fin.ext hIdxTop.symm
          rw [hFinD, hWkEq] at hAp
          have hBF := hBar.2.1 (t_cut s, a) ⟨htL_mem.1.trans (htCutMem s).1, (htCutMem s).2.trans htR_mem.2⟩
          rw [mul_assoc (1 / 4 : ℝ) δ _, hεEq] at hBF
          dsimp only [W₀, lam_shift] at hAp hBF ⊢
          have hk0 : (0 : ℝ) ≤ ((k_lvl - 1 : ℕ) : ℝ) * h_lvl := by positivity
          linarith only [hAp, hBF, hk0, hεPos]
    -- Apply `twoWall_subblock_upperCrossing_le_of_dyson` to every `idx ∈ coreIndices` and sum!
    have hPerIdx (idx : Fin (m' + 1)) (hIdx : idx ∈ coreIndices) :
        P_u (G_u ∩ {p | ∃ s : UnitTime, c_dyson⁻¹ * g_idx idx s < p (subblockPick hSubN idx) s}) ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(30 : ℝ))) := by
      have hComp := twoWall_subblock_upperCrossing_le_of_dyson hSubN hSubD hs₁Pos hs₁₂ x_dbm
        hluCont huuCont hAccU hGuMeas hGuExt hHdMeas hHalfHd hDom idx (g_idx idx)
      refine hComp.trans ?_
      have hSubBad : {q : BridgeFamily N | ∃ s : UnitTime, g_idx idx s < q (subblockPick hSubD idx) s} ⊆ B_bad := by
        rintro q ⟨s, hs⟩
        by_contra hNotBad
        have hqHd : q ∈ H_d := hNotBad
        let i := subblockPick hSubN idx
        have hSub78 : |y_idx i.val - y₀| ≤ (7 / 8 : ℝ) * σ_tile :=
          hInBlock78 i.val (by change r₁ ≤ r₁ + idx.val; omega)
            (by change r₁ + idx.val ≤ r₂; have := idx.isLt; dsimp only [m'] at this; omega)
        have hPickIdx : (subblockPick hSubD idx).val = ((i.val : ℤ) + Δ_idx).toNat := by
          change j₁ + idx.val = ((r₁ + idx.val : ℕ) + Δ_idx).toNat; omega
        have hAp := (abs_le.mp (hHdApprox q hqHd s (i.val : ℤ) (y_idx i.val)
          (by simpa only [Int.cast_natCast] using hSub78.trans (by linarith only [hσPos, hInvNPos]))
          (hyIdxMem i) (hSub78.trans (by linarith only [hσPos]))
          (by simp [y_idx]) (by rw [← hPickIdx]; exact (subblockPick hSubD idx).isLt))).2
        have hFinD : (⟨((i.val : ℤ) + Δ_idx).toNat, by rw [← hPickIdx]; exact (subblockPick hSubD idx).isLt⟩ : Fin N) =
            subblockPick hSubD idx :=
          Fin.ext hPickIdx.symm
        rw [hFinD] at hAp
        have hGe : W_k (t_cut s, y_idx i.val) + (1 / 20 : ℝ) * ε_tile ≤ g_idx idx s := le_max_right _ _
        linarith only [hs, hAp, hGe, hεPos]
      refine (mul_le_mul_right ((measure_mono hSubBad).trans hDBbadLe) 2).trans ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    have hSecMeas : MeasurableSet {p_int : BridgeFamily N | (o, p_int) ∈ G_cut} :=
      hGcutMeas.preimage (measurable_const.prodMk measurable_id)
    rw [hMapScale, Measure.map_apply (continuous_scaleBridgeFamily c_seg).measurable hSecMeas]
    have hPreSub : scaleBridgeFamily c_seg ⁻¹' {p_int | (o, p_int) ∈ G_cut} ⊆
        ⋃ idx ∈ coreIndices, G_u ∩ {p | ∃ s : UnitTime, c_dyson⁻¹ * g_idx idx s < p (subblockPick hSubN idx) s} := by
      rintro p ⟨_, _, hpG, idx, hIdx, s, hCross⟩
      refine mem_iUnion₂.mpr ⟨idx, hIdx, hpG, s, ?_⟩
      change g_idx idx s < s_sc * (c_seg * p (subblockPick hSubN idx) s) at hCross
      rw [← mul_assoc, hcProdEq] at hCross
      simpa only [inv_mul_cancel_left₀ hcDysonPos.ne'] using mul_lt_mul_of_pos_left hCross (inv_pos.mpr hcDysonPos)
    refine (measure_mono hPreSub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun idx hIdx => hPerIdx idx hIdx).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hCard : coreIndices.card ≤ N := by
      calc coreIndices.card ≤ Fintype.card (Fin (m' + 1)) := Finset.card_le_univ _
        _ = m' + 1 := Fintype.card_fin _
        _ ≤ N := by omega
    exact_mod_cast hCard
  · -- `o` fails the `B_left`/`B_right` bound, so the section is empty!
    have hEmpty : {p_int : BridgeFamily N | (o, p_int) ∈ G_cut} = ∅ := by
      ext p_int; simp only [G_cut, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; exact hoGood ⟨h1, h2⟩
    rw [hEmpty, measure_empty]; exact bot_le

/-! ### Part 5: Pillar 2 Main Exports (`avoidingBridge_quantitative_upper/lower/concentration_of_smoothPDE`) -/

set_option maxHeartbeats 1200000 in
/-- **Pillar 2 One-Sided Upper Quantitative Concentration:**
For any `B ≥ 2`, there exists `N₀ ≥ 2` depending ONLY on `B` such that for any `N = m + 1 ≥ N₀`,
aspect ratio `L ∈ [B⁻¹, N^{1/4000}]`, smooth inverse-height PDE solution `F` on `Ω ⊇ [0, L⁻¹] × [a, a + 1]`
with `-F_y ∈ [B⁻¹, B]` and `‖D^k F‖ ≤ B L^{k-1}` (`1 ≤ k ≤ 36`), and any two-walled avoiding bridge
whose endpoints and walls lie below `F` (at spatial scaling `s_sc = √(L⁻¹ / N)`), every curve stays
below `F(r * L⁻¹, a + (i + 1/2) / N) + N^{-9/10}` uniformly over `r ∈ [0, 1]`, with failure
probability at most `N^{-23}`. (Permits `l = ⊥`.) -/
theorem avoidingBridge_quantitative_upper_of_smoothPDE {B : ℝ} (hB : 2 ≤ B) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {m : ℕ} {L a : ℝ} {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
        {x y : Fin (m + 1) → ℝ} {l u : UnitTime → EReal},
        N₀ ≤ m + 1 →
        B⁻¹ ≤ L → L ≤ ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4000) →
        IsOpen Ω → Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1) ⊆ Ω →
        ContDiffOn ℝ 36 F Ω →
        (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ Ω, B⁻¹ ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ B) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Ω, ‖iteratedFDeriv ℝ k F p‖ ≤ B * L ^ (k - 1)) →
        Continuous l → Continuous u →
        0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u) →
        let N : ℕ := m + 1
        let s_sc : ℝ := Real.sqrt (L⁻¹ / (N : ℝ))
        (∀ i : Fin N, s_sc * x i ≤ F (0, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ))) →
        (∀ i : Fin N, s_sc * y i ≤ F (L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ))) →
        (∀ r : UnitTime, scaleERealWall s_sc u r ≤ (F ((r : ℝ) * L⁻¹, a) : EReal)) →
        (∀ r : UnitTime, scaleERealWall s_sc l r ≤ (F ((r : ℝ) * L⁻¹, a + 1) : EReal)) →
        normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
          {p | ∃ i : Fin N, ∃ r : UnitTime,
            F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + (N : ℝ) ^ (-(9 / 10 : ℝ)) <
              s_sc * p i r} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(23 : ℝ))) := by
  have hBPos : 0 < B := by linarith
  -- Obtain upstream constants depending ONLY on `B`:
  obtain ⟨c₀, r_t, r_y, C_S, N₀_tile, hc₀, hc₀Le, hrt, hrtLe, hry, hCS, _, hTileGlobal⟩ :=
    exists_tile_subordinated_matching hB
  obtain ⟨r_t_d, r_y_d, C_disc, C_N, hrtd, hrtdLe, hryd, hrydLe, hCdisc, hCN, hDiscGlobal⟩ :=
    exists_discrete_dyson_approximating_subordinated_PDE (B := 2 * B) (by linarith) hc₀ hc₀Le hrt hrtLe hry hCS
  obtain ⟨C_tail, hCtail, hNearTail⟩ :=
    exists_brownianUnitBridgeMeasure_nearSharpTail (η := 1 / 2) (by norm_num) (by norm_num)
  have hTail : ∀ R ≥ 0, brownianUnitBridgeMeasure {p | R < ‖p‖} ≤
      ENNReal.ofReal (C_tail * Real.exp (-R ^ 2 / 2)) := fun R hR => by
    simpa only [show -2 * (1 - (1 / 2 : ℝ)) ^ 2 * R ^ 2 = -R ^ 2 / 2 by ring] using hNearTail R hR
  obtain ⟨N₀, hN₀Ge, hThresh⟩ := exists_quantitative_concentration_threshold (N₀_tile := N₀_tile)
    hB hc₀ hrt hry hCS hrtd hryd hCdisc hCN hCtail
  refine ⟨N₀, (le_max_left 2 N₀_tile).trans hN₀Ge, ?_⟩
  intro m L a Ω F x y l u hNGe hLLo hLHi hΩOpen hΩSub hFCD hFPDE hFSlope hFDeriv hl hu hAcc
  intro N s_sc hxUp hyUp huUp hlUp
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hLLo
  have hN2 : 2 ≤ N := (le_max_left 2 N₀_tile).trans (hN₀Ge.trans hNGe)
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsScPos : 0 < s_sc := Real.sqrt_pos.mpr (div_pos (inv_pos.mpr hLPos) hNPos)
  -- Step 1: Translate vertically by `-F(0, a)` so `F₀(0, a) = 0`!
  let c_shift : ℝ := -(s_sc⁻¹ * F (0, a))
  let F₀ (p : ℝ × ℝ) : ℝ := F p - F (0, a)
  let x₀ (i : Fin N) : ℝ := x i + c_shift
  let y₀_end (i : Fin N) : ℝ := y i + c_shift
  let l₀ : UnitTime → EReal := shiftERealWall c_shift l
  let u₀ : UnitTime → EReal := shiftERealWall c_shift u
  have hl₀ : Continuous l₀ := continuous_shiftERealWall c_shift hl
  have hu₀ : Continuous u₀ := continuous_shiftERealWall c_shift hu
  have hShiftMap := twoWall_avoidingUnitBridge_map_constShift x y hl hu c_shift
  have hAcc₀ : 0 < independentUnitBridges x₀ y₀_end (unitBridgeAvoidanceEvent l₀ u₀) := by
    have hPre : unitBlockChordShift (n := N) (unitChord c_shift c_shift) ⁻¹'
        unitBridgeAvoidanceEvent (n := N) l₀ u₀ = unitBridgeAvoidanceEvent (n := N) l u := by
      ext p
      simp only [Set.mem_preimage, unitBridgeAvoidanceEvent, unitBlockChordShift, mem_setOf_eq,
        ContinuousMap.add_apply, unitChord_const_apply, l₀, u₀, shiftERealWall]
      refine forall_congr' fun t => and_congr ?_ ?_
      · refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => add_lt_add_iff_right c_shift
      · refine forall_congr' fun i => and_congr ?_ ?_
        · cases l t using EReal.rec <;> simp [← EReal.coe_add]
        · cases u t using EReal.rec <;> simp [← EReal.coe_add]
    rw [← independentUnitBridges_map_chordShift x y c_shift c_shift,
      Measure.map_apply (continuous_unitBlockChordShift _).measurable
        (measurableSet_unitBridgeAvoidanceEvent hl₀ hu₀), hPre]
    exact hAcc
  have hF0CD : ContDiffOn ℝ 36 F₀ Ω := hFCD.sub contDiffOn_const
  have hF0DerivY (p : ℝ × ℝ) : inverseHeightPartialY F₀ p = inverseHeightPartialY F p := by
    unfold inverseHeightPartialY; exact deriv_sub_const (F (0, a))
  have hF0PDE (p : ℝ × ℝ) (hp : p ∈ Ω) : SatisfiesInverseHeightEquation F₀ p := by
    unfold SatisfiesInverseHeightEquation inverseHeightSecondT inverseHeightSecondY
    rw [hF0DerivY p]
    have h1 : deriv (fun t : ℝ => F₀ (t, p.2)) = deriv (fun t : ℝ => F (t, p.2)) := by
      ext t; exact deriv_sub_const (F (0, a))
    have h2 : deriv (fun y : ℝ => F₀ (p.1, y)) = deriv (fun y : ℝ => F (p.1, y)) := by
      ext y; exact deriv_sub_const (F (0, a))
    rw [h1, h2]; exact hFPDE p hp
  have hF0Slope (p : ℝ × ℝ) (hp : p ∈ Ω) :
      B⁻¹ ≤ -inverseHeightPartialY F₀ p ∧ -inverseHeightPartialY F₀ p ≤ B := by
    rw [hF0DerivY p]; exact hFSlope p hp
  have hF0Deriv (k : ℕ) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (p : ℝ × ℝ) (hp : p ∈ Ω) :
      ‖iteratedFDeriv ℝ k F₀ p‖ ≤ B * L ^ (k - 1) := by
    have hEq : iteratedFDeriv ℝ k F₀ p = iteratedFDeriv ℝ k F p := by
      have hC : ContDiffAt ℝ k F p := (hFCD.of_le (by exact_mod_cast hk36)).contDiffAt (hΩOpen.mem_nhds hp)
      have hAdd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) hC (contDiffAt_const (c := -F (0, a)))
      have hZ : iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => -F (0, a)) p = 0 := by
        rw [iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]; rfl
      have hFun : F₀ = F + fun _ => -F (0, a) := by funext q; simp [F₀, sub_eq_add_neg]
      rw [hFun, hAdd, hZ, add_zero]
    rw [hEq]; exact hFDeriv k hk1 hk36 p hp
  have hx0Up (i : Fin N) : s_sc * x₀ i ≤ F₀ (0, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) := by
    dsimp only [x₀, c_shift, F₀]
    rw [mul_add, mul_neg, mul_inv_cancel_left₀ hsScPos.ne']; linarith [hxUp i]
  have hy0Up (i : Fin N) : s_sc * y₀_end i ≤ F₀ (L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) := by
    dsimp only [y₀_end, c_shift, F₀]
    rw [mul_add, mul_neg, mul_inv_cancel_left₀ hsScPos.ne']; linarith [hyUp i]
  have hu0Up (r : UnitTime) : scaleERealWall s_sc u₀ r ≤ (F₀ ((r : ℝ) * L⁻¹, a) : EReal) := by
    dsimp only [u₀, F₀]
    rw [scaleERealWall_shiftERealWall hsScPos]
    have hMul : s_sc * c_shift = -F (0, a) := by dsimp only [c_shift]; field_simp [hsScPos.ne']
    rw [hMul]
    have h1 := huUp r
    unfold shiftERealWall
    cases huw : scaleERealWall s_sc u r using EReal.rec
    · simp
    · rw [huw, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    · rw [huw] at h1; exact absurd h1 (by simp)
  have hl0Up (r : UnitTime) : scaleERealWall s_sc l₀ r ≤ (F₀ ((r : ℝ) * L⁻¹, a + 1) : EReal) := by
    dsimp only [l₀, F₀]
    rw [scaleERealWall_shiftERealWall hsScPos]
    have hMul : s_sc * c_shift = -F (0, a) := by dsimp only [c_shift]; field_simp [hsScPos.ne']
    rw [hMul]
    have h1 := hlUp r
    unfold shiftERealWall
    cases hlw : scaleERealWall s_sc l r using EReal.rec
    · simp
    · rw [hlw, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    · rw [hlw] at h1; exact absurd h1 (by simp)
  -- Relate the original bad event to the shifted bad event via `hShiftMap`!
  let Bad0 : Set (BridgeFamily N) :=
    {p | ∃ i : Fin N, ∃ r : UnitTime,
      F₀ ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + (N : ℝ) ^ (-(9 / 10 : ℝ)) < s_sc * p i r}
  have hBad0Meas : MeasurableSet Bad0 := by
    have hEq : Bad0 = ⋃ i : Fin N, ⋃ r : UnitTime,
        {p : BridgeFamily N | F₀ ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) +
          (N : ℝ) ^ (-(9 / 10 : ℝ)) < s_sc * p i r} := by ext p; simp only [Bad0, mem_iUnion, mem_setOf_eq]
    rw [hEq]
    exact MeasurableSet.iUnion fun i => (isOpen_iUnion fun r =>
      isOpen_lt continuous_const (continuous_const.mul ((continuous_eval_const r).comp (continuous_apply i)))).measurableSet
  have hPreBad : unitBlockChordShift (n := N) (unitChord c_shift c_shift) ⁻¹' Bad0 =
      {p | ∃ i : Fin N, ∃ r : UnitTime,
        F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + (N : ℝ) ^ (-(9 / 10 : ℝ)) < s_sc * p i r} := by
    ext p
    simp only [Set.mem_preimage, Bad0, mem_setOf_eq, unitBlockChordShift, ContinuousMap.add_apply,
      unitChord_const_apply, F₀]
    refine exists_congr fun i => exists_congr fun r => ?_
    have hMul : s_sc * c_shift = -F (0, a) := by dsimp only [c_shift]; field_simp [hsScPos.ne']
    rw [mul_add, hMul]; constructor <;> intro h <;> linarith
  rw [← hPreBad, ← Measure.map_apply (continuous_unitBlockChordShift _).measurable hBad0Meas, hShiftMap]
  -- Step 2: Unpack threshold inequalities and set up the finite `(tile, level)` covering!
  obtain ⟨hLog10, hθIcc, hCNL, hτrtd, hτ4, hσryd, h16N, hPadY, hDiscE, hPadE, hMeshE,
      hPolyX, hPolyT1, hPolyT2, hMeshTail, hOscTail, hSepHalf, hHalf30, hSupE, hUnionE, _⟩ :=
    hThresh N hNGe hLLo hLHi
  let δ : ℝ := (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ^ 2
  let τ_tile : ℝ := (N : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹
  let ε_tile : ℝ := (N : ℝ) ^ (-(97 / 100 : ℝ))
  let h_lvl : ℝ := (1 / 32 : ℝ) * ε_tile
  let H : ℝ × ℝ → ℝ := tileGlobalSuper F₀ L δ τ_tile
  let y_idx (i : ℕ) : ℝ := a + ((i : ℝ) + 1 / 2) / (N : ℝ)
  have hδPos : 0 < δ := by dsimp only [δ]; positivity
  have hτPos : 0 < τ_tile := by dsimp only [τ_tile]; positivity
  have hεPos : 0 < ε_tile := by dsimp only [ε_tile]; positivity
  have hεEq : δ * τ_tile ^ 2 = ε_tile := by
    dsimp only [δ, τ_tile, ε_tile]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNPos.le]
    have hL2 : L ^ 2 * (L⁻¹) ^ 2 = 1 := by field_simp [hLPos.ne']
    calc (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ^ 2 * ((N : ℝ) ^ (-(3 / 100 : ℝ) * 2) * (L⁻¹) ^ 2)
        = ((N : ℝ) ^ (-(91 / 100 : ℝ)) * (N : ℝ) ^ (-(3 / 100 : ℝ) * 2)) * (L ^ 2 * (L⁻¹) ^ 2) := by ring
      _ = (N : ℝ) ^ (-(97 / 100 : ℝ)) * 1 := by rw [← Real.rpow_add hNPos, hL2]; norm_num
      _ = (N : ℝ) ^ (-(97 / 100 : ℝ)) := mul_one _
  let K_lvl : ℕ := ⌈32 * B * (N : ℝ) ^ ((97 / 100 : ℝ))⌉₊ + 1
  let n_t : ℕ := ⌈2 * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ + 1
  let n_y : ℕ := ⌈(2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ + 1
  let dt_g : ℝ := τ_tile / 2
  let dy_g : ℝ := (Real.pi / (2 * B ^ 2)) * τ_tile
  let t_grid (tp : Fin n_t) : ℝ := min L⁻¹ ((tp.val : ℝ) * dt_g)
  let y_grid (yp : Fin n_y) : ℝ := min (a + 1) (a + (yp.val : ℝ) * dy_g)
  let E_lvl (k : ℕ) : Set (BridgeFamily N) :=
    {p | ∀ i : Fin N, ∀ r : UnitTime, s_sc * p i r ≤ H ((r : ℝ) * L⁻¹, y_idx i.val) + (k : ℝ) * h_lvl}
  let P₀ := normalizedRestriction (independentUnitBridges x₀ y₀_end) (unitBridgeAvoidanceEvent l₀ u₀)
  -- Deterministic top-level cap: `unitBridgeAvoidanceEvent l₀ u₀ ⊆ E_lvl K_lvl`!
  have hTopCap : unitBridgeAvoidanceEvent l₀ u₀ ⊆ E_lvl K_lvl := by
    intro p hp i r
    have hBelowU : ((p i r : ℝ) : EReal) < u₀ r := ((hp r).2 i).2
    have hSc : ((s_sc * p i r : ℝ) : EReal) < scaleERealWall s_sc u₀ r := by
      have h1 := scaleERealWall_lt_coe hsScPos (scaleERealWall s_sc u₀) r (s_sc * p i r)
      have h2 := coe_lt_scaleERealWall hsScPos (scaleERealWall s_sc u₀) r (p i r)
      rw [scaleERealWall_inv_mul hsScPos] at h2
      exact h2.mp hBelowU
    have hLtFa : s_sc * p i r < F₀ ((r : ℝ) * L⁻¹, a) :=
      EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hSc (hu0Up r))
    have hrIn : (r : ℝ) * L⁻¹ ∈ Icc (0 : ℝ) L⁻¹ :=
      ⟨mul_nonneg r.property.1 (inv_pos.mpr hLPos).le,
       by simpa only [one_mul] using mul_le_mul_of_nonneg_right r.property.2 (inv_pos.mpr hLPos).le⟩
    have hyIn : y_idx i.val ∈ Icc a (a + 1) := by
      dsimp only [y_idx]
      have h1 : (0 : ℝ) ≤ ((i.val : ℝ) + 1 / 2) / (N : ℝ) := by positivity
      have h2 : ((i.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNPos]
        have : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
        linarith
      exact ⟨by linarith, by linarith⟩
    have hDrop := vertical_drop_le_of_slope_le hBPos hΩOpen hΩSub (hF0CD.of_le (by norm_num)) hF0Slope hrIn hyIn
    have hHGeF : F₀ ((r : ℝ) * L⁻¹, y_idx i.val) ≤ H ((r : ℝ) * L⁻¹, y_idx i.val) := by
      dsimp only [H, tileGlobalSuper]
      have h1 : 0 ≤ δ * ((r : ℝ) * L⁻¹) * (L⁻¹ - (r : ℝ) * L⁻¹) :=
        mul_nonneg (mul_nonneg hδPos.le hrIn.1) (sub_nonneg.mpr hrIn.2)
      linarith [sq_nonneg τ_tile, hδPos]
    have hKGeB : B ≤ (K_lvl : ℝ) * h_lvl := by
      dsimp only [K_lvl, h_lvl, ε_tile]
      have hC : 32 * B * (N : ℝ) ^ ((97 / 100 : ℝ)) ≤ (⌈32 * B * (N : ℝ) ^ ((97 / 100 : ℝ))⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hK1 : 32 * B * (N : ℝ) ^ ((97 / 100 : ℝ)) ≤ ((⌈32 * B * (N : ℝ) ^ ((97 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hMul := mul_le_mul_of_nonneg_right hK1 (by positivity : (0 : ℝ) ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (-(97 / 100 : ℝ)))
      refine le_trans ?_ hMul
      have hP : (N : ℝ) ^ ((97 / 100 : ℝ)) * (N : ℝ) ^ (-(97 / 100 : ℝ)) = 1 := by
        rw [← Real.rpow_add hNPos]; norm_num
      have hEq : 32 * B * (N : ℝ) ^ ((97 / 100 : ℝ)) * ((1 / 32 : ℝ) * (N : ℝ) ^ (-(97 / 100 : ℝ))) = B := by
        calc _ = B * ((N : ℝ) ^ ((97 / 100 : ℝ)) * (N : ℝ) ^ (-(97 / 100 : ℝ))) := by ring
          _ = B * 1 := by rw [hP]
          _ = B := mul_one B
      exact hEq.ge
    linarith only [hLtFa, hDrop, hHGeF, hKGeB]
  -- Cover `Bad0 ∩ unitBridgeAvoidanceEvent l₀ u₀` by `(k ∈ [1, K_lvl], tp : Fin n_t, yp : Fin n_y)`!
  let TileBad (k : ℕ) (tp : Fin n_t) (yp : Fin n_y) : Set (BridgeFamily N) :=
    let c_y := -inverseHeightPartialY F₀ (t_grid tp, y_grid yp)
    let σ_tile := (Real.pi / c_y ^ 2) * τ_tile
    E_lvl k ∩ {p | ∃ i : Fin N, |y_idx i.val - y_grid yp| ≤ σ_tile / 2 ∧
      ∃ r : UnitTime, |(r : ℝ) * L⁻¹ - t_grid tp| ≤ τ_tile / 2 ∧
        H ((r : ℝ) * L⁻¹, y_idx i.val) + ((k - 1 : ℕ) : ℝ) * h_lvl < s_sc * p i r}
  have hBadSubAE : ∀ᵐ p ∂P₀, p ∈ Bad0 →
      p ∈ ⋃ k ∈ Finset.Icc 1 K_lvl, ⋃ tp : Fin n_t, ⋃ yp : Fin n_y, TileBad k tp yp := by
    have hMemE : ∀ᵐ p ∂P₀, p ∈ unitBridgeAvoidanceEvent l₀ u₀ := by
      dsimp only [P₀, normalizedRestriction]
      exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_unitBridgeAvoidanceEvent hl₀ hu₀)) _
    filter_upwards [hMemE] with p hpAvoid hpBad
    have hpNot0 : p ∉ E_lvl 0 := by
      intro hp0
      obtain ⟨i, r, hgt⟩ := hpBad
      have hle := hp0 i r
      simp only [Nat.cast_zero, zero_mul, add_zero] at hle
      have hrIn : (r : ℝ) * L⁻¹ ∈ Icc (0 : ℝ) L⁻¹ :=
        ⟨mul_nonneg r.property.1 (inv_pos.mpr hLPos).le,
         by simpa only [one_mul] using mul_le_mul_of_nonneg_right r.property.2 (inv_pos.mpr hLPos).le⟩
      have hHHi : H ((r : ℝ) * L⁻¹, y_idx i.val) ≤
          F₀ ((r : ℝ) * L⁻¹, y_idx i.val) + (1 / 4 : ℝ) * δ * L⁻¹ ^ 2 + (1 / 2 : ℝ) * δ * τ_tile ^ 2 :=
        (tile_supersolution_barriers (F := F₀) (L := L) (δ := δ) (τ_tile := τ_tile) (c_y := 1)
          (t₀ := 0) (y₀ := a) hδPos.le zero_lt_one).1 _ hrIn |>.2
      have hδL2 : δ * L⁻¹ ^ 2 = (N : ℝ) ^ (-(91 / 100 : ℝ)) := by
        dsimp only [δ]; field_simp [hLPos.ne']
      rw [mul_assoc (1 / 4 : ℝ) δ _, hδL2, mul_assoc (1 / 2 : ℝ) δ _, hεEq] at hHHi
      linarith only [hgt, hle, hHHi, hSupE]
    have hpK : p ∈ E_lvl K_lvl := hTopCap hpAvoid
    -- Find the smallest `k ≥ 1` (`k ≤ K_lvl`) with `p ∈ E_lvl k` and `p ∉ E_lvl (k - 1)`!
    have hExK : ∃ k, p ∈ E_lvl k := ⟨K_lvl, hpK⟩
    classical
    let k_min := Nat.find hExK
    have hkMinSpec : p ∈ E_lvl k_min := Nat.find_spec hExK
    have hkMinLe : k_min ≤ K_lvl := Nat.find_min' hExK hpK
    have hkMinPos : 1 ≤ k_min := by
      by_contra h0; have hk0 : k_min = 0 := by omega
      rw [hk0] at hkMinSpec; exact hpNot0 hkMinSpec
    have hpNotPrev : p ∉ E_lvl (k_min - 1) := Nat.find_min hExK (by omega)
    simp only [E_lvl, mem_setOf_eq, not_forall, not_le] at hpNotPrev
    obtain ⟨i, r, hCross⟩ := hpNotPrev
    -- Locate grid center `(tp, yp)` covering `((r : ℝ) * L⁻¹, y_idx i.val)`!
    let t_pt : ℝ := (r : ℝ) * L⁻¹
    have htPt : t_pt ∈ Icc (0 : ℝ) L⁻¹ :=
      ⟨mul_nonneg r.property.1 (inv_pos.mpr hLPos).le,
       by simpa only [one_mul] using mul_le_mul_of_nonneg_right r.property.2 (inv_pos.mpr hLPos).le⟩
    let tp_nat : ℕ := min (n_t - 1) ⌊t_pt / dt_g⌋₊
    have htpLt : tp_nat < n_t := by dsimp only [tp_nat, n_t]; omega
    let tp : Fin n_t := ⟨tp_nat, htpLt⟩
    have htDist : |t_pt - t_grid tp| ≤ τ_tile / 2 := by
      have hdtPos : 0 < dt_g := half_pos hτPos
      have hRatio : L⁻¹ / dt_g = 2 * (N : ℝ) ^ ((3 / 100 : ℝ)) := by
        dsimp only [dt_g, τ_tile]
        rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv, Real.rpow_neg hNPos.le, inv_inv, inv_inv]
        field_simp [hLPos.ne']
      have hFloorLt : ⌊t_pt / dt_g⌋₊ ≤ n_t - 1 := by
        have hLe : t_pt / dt_g ≤ 2 * (N : ℝ) ^ ((3 / 100 : ℝ)) :=
          (div_le_div_of_nonneg_right htPt.2 hdtPos.le).trans_eq hRatio
        have h1 : ⌊t_pt / dt_g⌋₊ ≤ ⌈2 * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ :=
          Nat.floor_le_of_le (hLe.trans (Nat.le_ceil _))
        dsimp only [n_t]; omega
      have hEqTp : tp.val = ⌊t_pt / dt_g⌋₊ := min_eq_right hFloorLt
      have hF1 : (⌊t_pt / dt_g⌋₊ : ℝ) * dt_g ≤ t_pt := by
        have := Nat.floor_le (div_nonneg htPt.1 hdtPos.le)
        rwa [le_div_iff₀ hdtPos] at this
      have hF2 : t_pt < ((⌊t_pt / dt_g⌋₊ : ℝ) + 1) * dt_g := by
        have := Nat.lt_floor_add_one (t_pt / dt_g)
        rwa [div_lt_iff₀ hdtPos] at this
      have hGridEq : t_grid tp = (⌊t_pt / dt_g⌋₊ : ℝ) * dt_g := by
        dsimp only [t_grid]; rw [hEqTp, min_eq_right (hF1.trans htPt.2)]
      rw [hGridEq, abs_of_nonneg (sub_nonneg.mpr hF1)]
      dsimp only [dt_g] at hF2 ⊢; linarith
    let y_pt : ℝ := y_idx i.val
    have hyPt : y_pt ∈ Icc a (a + 1) := by
      dsimp only [y_pt, y_idx]
      have h1 : (0 : ℝ) ≤ ((i.val : ℝ) + 1 / 2) / (N : ℝ) := by positivity
      have h2 : ((i.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNPos]
        have : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
        linarith
      exact ⟨by linarith, by linarith⟩
    let yp_nat : ℕ := min (n_y - 1) ⌊(y_pt - a) / dy_g⌋₊
    have hypLt : yp_nat < n_y := by dsimp only [yp_nat, n_y]; omega
    let yp : Fin n_y := ⟨yp_nat, hypLt⟩
    have hyDist : |y_pt - y_grid yp| ≤ ((Real.pi / (-inverseHeightPartialY F₀ (t_grid tp, y_grid yp)) ^ 2) * τ_tile) / 2 := by
      have hdyPos : 0 < dy_g := by dsimp only [dy_g]; positivity
      have hRatio : (1 : ℝ) / dy_g = (2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ)) := by
        dsimp only [dy_g, τ_tile]
        rw [Real.rpow_neg hNPos.le]
        field_simp [Real.pi_pos.ne', hBPos.ne', hLPos.ne', (Real.rpow_pos_of_pos hNPos _).ne']
      have hFloorLt : ⌊(y_pt - a) / dy_g⌋₊ ≤ n_y - 1 := by
        have hLe : (y_pt - a) / dy_g ≤ (2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ)) :=
          (div_le_div_of_nonneg_right (by linarith [hyPt.2]) hdyPos.le).trans_eq hRatio
        have h1 : ⌊(y_pt - a) / dy_g⌋₊ ≤ ⌈(2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ :=
          Nat.floor_le_of_le (hLe.trans (Nat.le_ceil _))
        dsimp only [n_y]; omega
      have hEqYp : yp.val = ⌊(y_pt - a) / dy_g⌋₊ := min_eq_right hFloorLt
      have hF1 : (⌊(y_pt - a) / dy_g⌋₊ : ℝ) * dy_g ≤ y_pt - a := by
        have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hyPt.1) hdyPos.le)
        rwa [le_div_iff₀ hdyPos] at this
      have hF2 : y_pt - a < ((⌊(y_pt - a) / dy_g⌋₊ : ℝ) + 1) * dy_g := by
        have := Nat.lt_floor_add_one ((y_pt - a) / dy_g)
        rwa [div_lt_iff₀ hdyPos] at this
      have hGridEq : y_grid yp = a + (⌊(y_pt - a) / dy_g⌋₊ : ℝ) * dy_g := by
        dsimp only [y_grid]; rw [hEqYp, min_eq_right (by linarith [hyPt.2])]
      have hDistDy : |y_pt - y_grid yp| ≤ dy_g := by
        rw [hGridEq, abs_of_nonneg (by linarith)]; linarith
      have htGridMem : t_grid tp ∈ Icc (0 : ℝ) L⁻¹ :=
        ⟨le_min (inv_pos.mpr hLPos).le (mul_nonneg (Nat.cast_nonneg _) (half_pos hτPos).le), min_le_left _ _⟩
      have hyGridMem : y_grid yp ∈ Icc a (a + 1) :=
        ⟨le_min (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg yp.val) hdyPos.le]), min_le_left _ _⟩
      have hcy := hF0Slope (t_grid tp, y_grid yp) (hΩSub ⟨htGridMem, hyGridMem⟩)
      have hcyPos : 0 < -inverseHeightPartialY F₀ (t_grid tp, y_grid yp) := lt_of_lt_of_le (inv_pos.mpr hBPos) hcy.1
      have hDyLe : dy_g ≤ ((Real.pi / (-inverseHeightPartialY F₀ (t_grid tp, y_grid yp)) ^ 2) * τ_tile) / 2 := by
        dsimp only [dy_g]
        have h1 : Real.pi / B ^ 2 ≤ Real.pi / (-inverseHeightPartialY F₀ (t_grid tp, y_grid yp)) ^ 2 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (sq_pos_of_pos hcyPos) (pow_le_pow_left₀ hcyPos.le hcy.2 2)
        have h2 := mul_le_mul_of_nonneg_right h1 hτPos.le
        have hEq1 : Real.pi / (2 * B ^ 2) * τ_tile = ((Real.pi / B ^ 2) * τ_tile) / 2 := by ring
        rw [hEq1]; linarith
      exact hDistDy.trans hDyLe
    exact mem_iUnion₂.mpr ⟨k_min, Finset.mem_Icc.mpr ⟨hkMinPos, hkMinLe⟩,
      mem_iUnion.mpr ⟨tp, mem_iUnion.mpr ⟨yp, ⟨hkMinSpec, i, hyDist, r, htDist, hCross⟩⟩⟩⟩
  -- Step 3: Sum `tile_level_upperCrossing_le` over `(k, tp, yp)`!
  refine (measure_mono_ae hBadSubAE).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hPerTriple (k : ℕ) (hk : k ∈ Finset.Icc 1 K_lvl) (tp : Fin n_t) (yp : Fin n_y) :
      P₀ (TileBad k tp yp) ≤ ENNReal.ofReal ((N : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkLe : k ≤ K_lvl := (Finset.mem_Icc.mp hk).2
    have hdtPos : 0 < dt_g := half_pos hτPos
    have hdyPos : 0 < dy_g := by dsimp only [dy_g]; positivity
    have htGridMem : t_grid tp ∈ Icc (0 : ℝ) L⁻¹ :=
      ⟨le_min (inv_pos.mpr hLPos).le (mul_nonneg (Nat.cast_nonneg _) hdtPos.le), min_le_left _ _⟩
    have hyGridMem : y_grid yp ∈ Icc a (a + 1) :=
      ⟨le_min (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg yp.val) hdyPos.le]), min_le_left _ _⟩
    have hkHi : ((k - 1 : ℕ) : ℝ) * ((1 / 32 : ℝ) * (N : ℝ) ^ (-(97 / 100 : ℝ))) ≤ B + 1 := by
      have hSubLe : k - 1 ≤ ⌈32 * B * (N : ℝ) ^ ((97 / 100 : ℝ))⌉₊ := by dsimp only [K_lvl] at hkLe; omega
      have hC1 : ((k - 1 : ℕ) : ℝ) ≤ 32 * B * (N : ℝ) ^ ((97 / 100 : ℝ)) + 1 :=
        (Nat.cast_le.mpr hSubLe).trans (Nat.ceil_lt_add_one (by positivity)).le
      have hMul := mul_le_mul_of_nonneg_right hC1 (by positivity : (0 : ℝ) ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (-(97 / 100 : ℝ)))
      refine hMul.trans ?_
      have hP : (N : ℝ) ^ ((97 / 100 : ℝ)) * (N : ℝ) ^ (-(97 / 100 : ℝ)) = 1 := by
        rw [← Real.rpow_add hNPos]; norm_num
      have hN97 : (N : ℝ) ^ (-(97 / 100 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      calc (32 * B * (N : ℝ) ^ ((97 / 100 : ℝ)) + 1) * ((1 / 32 : ℝ) * (N : ℝ) ^ (-(97 / 100 : ℝ)))
          = B * ((N : ℝ) ^ ((97 / 100 : ℝ)) * (N : ℝ) ^ (-(97 / 100 : ℝ))) +
              (1 / 32 : ℝ) * (N : ℝ) ^ (-(97 / 100 : ℝ)) := by ring
        _ = B + (1 / 32 : ℝ) * (N : ℝ) ^ (-(97 / 100 : ℝ)) := by rw [hP, mul_one]
        _ ≤ B + 1 := by linarith
    exact tile_level_upperCrossing_le hB hc₀ hc₀Le hrt hrtLe hry hCS hrtd hrtdLe hryd hrydLe hCdisc hCN hCtail hTail
      (hN₀Ge.trans hNGe) hLLo hLHi hΩOpen hΩSub htGridMem hyGridMem (sub_self _)
      hF0CD hF0PDE hF0Slope hF0Deriv hl₀ hu₀ hAcc₀ hx0Up hy0Up hu0Up hl0Up
      hLog10 hθIcc hCNL hτrtd hτ4 hσryd h16N hPadY hDiscE hPadE hMeshE
      hPolyX hPolyT1 hPolyT2 hMeshTail hOscTail hSepHalf hHalf30
      (fun hFkCD hFkPDE hFkSlope hFkDeriv =>
        hTileGlobal N ((le_max_right 2 N₀_tile).trans (hN₀Ge.trans hNGe)) hLLo hLHi hΩOpen hΩSub
          htGridMem hyGridMem hFkCD hFkPDE hFkSlope hFkDeriv)
      (by
        intro x_star ρs us hρLo hρHi huB ρ₀ a_box b_box S haLt hLtB hBoxLen hρCont hρMeas hρBds hρOut hρInt1 τs η x_c ws μ₀ hProb hμ₀ hτsP hm0 hBall y_star Ω_S hS0 hSCD hSTail hSRay1
        exact hDiscGlobal ((inv_anti₀ hBPos (by linarith : B ≤ 2 * B)).trans hLLo) hρLo hρHi huB
          haLt hLtB hBoxLen hρCont hρMeas hρBds hρOut hρInt1 hμ₀ hτsP hm0 hBall hS0 hSCD hSTail hSRay1 m hCNL)
      hk1 hkHi
  have hSumK : ∑ k ∈ Finset.Icc 1 K_lvl, P₀ (⋃ tp : Fin n_t, ⋃ yp : Fin n_y, TileBad k tp yp) ≤
      ((K_lvl * n_t * n_y : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by
    calc ∑ k ∈ Finset.Icc 1 K_lvl, P₀ (⋃ tp : Fin n_t, ⋃ yp : Fin n_y, TileBad k tp yp)
        ≤ ∑ k ∈ Finset.Icc 1 K_lvl, ∑ tp : Fin n_t, ∑ yp : Fin n_y,
            ENNReal.ofReal ((N : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) :=
          Finset.sum_le_sum fun k hk => (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun tp _ => (measure_iUnion_fintype_le _ _).trans
              (Finset.sum_le_sum fun yp _ => hPerTriple k hk tp yp))
      _ = ((K_lvl * n_t * n_y : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
            show K_lvl + 1 - 1 = K_lvl by omega, nsmul_eq_mul, ← mul_assoc]
          congr 1; push_cast; ring
  refine hSumK.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast [K_lvl, n_t, n_y]
  have hComm : (((⌈32 * B * (N : ℝ) ^ ((97 / 100 : ℝ))⌉₊ : ℝ) + 1) *
      ((⌈2 * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ : ℝ) + 1) *
      ((⌈(2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ : ℝ) + 1)) *
      ((N : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) =
      ((⌈2 * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) *
      ((⌈(2 * B ^ 2 / Real.pi) * L * (N : ℝ) ^ ((3 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) *
      ((⌈32 * B * (N : ℝ) ^ ((97 / 100 : ℝ))⌉₊ + 1 : ℕ) : ℝ) *
      ((N : ℝ) * (N : ℝ) ^ (-(30 : ℝ))) := by push_cast; ring
  rw [hComm]; exact hUnionE

/-- **Pillar 2 One-Sided Lower Quantitative Concentration** (by vertical reflection of
`avoidingBridge_quantitative_upper_of_smoothPDE`). Permits `u = ⊤`. -/
theorem avoidingBridge_quantitative_lower_of_smoothPDE {B : ℝ} (hB : 2 ≤ B) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {m : ℕ} {L a : ℝ} {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
        {x y : Fin (m + 1) → ℝ} {l u : UnitTime → EReal},
        N₀ ≤ m + 1 →
        B⁻¹ ≤ L → L ≤ ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4000) →
        IsOpen Ω → Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1) ⊆ Ω →
        ContDiffOn ℝ 36 F Ω →
        (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ Ω, B⁻¹ ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ B) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Ω, ‖iteratedFDeriv ℝ k F p‖ ≤ B * L ^ (k - 1)) →
        Continuous l → Continuous u →
        0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u) →
        let N : ℕ := m + 1
        let s_sc : ℝ := Real.sqrt (L⁻¹ / (N : ℝ))
        (∀ i : Fin N, F (0, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) ≤ s_sc * x i) →
        (∀ i : Fin N, F (L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) ≤ s_sc * y i) →
        (∀ r : UnitTime, (F ((r : ℝ) * L⁻¹, a) : EReal) ≤ scaleERealWall s_sc u r) →
        (∀ r : UnitTime, (F ((r : ℝ) * L⁻¹, a + 1) : EReal) ≤ scaleERealWall s_sc l r) →
        normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
          {p | ∃ i : Fin N, ∃ r : UnitTime,
            s_sc * p i r <
              F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) - (N : ℝ) ^ (-(9 / 10 : ℝ))} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(23 : ℝ))) := by
  obtain ⟨N₀, hN₀, hUp⟩ := avoidingBridge_quantitative_upper_of_smoothPDE hB
  refine ⟨N₀, hN₀, ?_⟩
  intro m L a Ω F x y l u hNGe hLLo hLHi hΩOpen hΩSub hFCD hFPDE hFSlope hFDeriv hl hu hAcc
  intro N s_sc hxLo hyLo huLo hlLo
  have hBPos : 0 < B := by linarith
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hLLo
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsScPos : 0 < s_sc := Real.sqrt_pos.mpr (div_pos (inv_pos.mpr hLPos) hNPos)
  -- Reflect vertically: `F_r(t, y) := -F(t, 2 * a + 1 - y)` on `Ω_r := {p | (p.1, 2 * a + 1 - p.2) ∈ Ω}`!
  let Φ (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 2 * a + 1 - p.2)
  let Ω_r : Set (ℝ × ℝ) := Φ ⁻¹' Ω
  let F_r (p : ℝ × ℝ) : ℝ := -F (Φ p)
  have hΦCont : Continuous Φ := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hΩrOpen : IsOpen Ω_r := hΩOpen.preimage hΦCont
  have hΩrSub : Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1) ⊆ Ω_r := fun p hp =>
    hΩSub ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hΦCD : ContDiff ℝ 36 Φ := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have hFrCD : ContDiffOn ℝ 36 F_r Ω_r := (hFCD.comp hΦCD.contDiffOn fun _ hp => hp).neg
  have hFrY (p : ℝ × ℝ) (hp : p ∈ Ω_r) : inverseHeightPartialY F_r p = inverseHeightPartialY F (Φ p) := by
    unfold inverseHeightPartialY F_r Φ
    have hD1 : HasDerivAt (fun w : ℝ => F (p.1, w)) (inverseHeightPartialY F (p.1, 2 * a + 1 - p.2)) (2 * a + 1 - p.2) := by
      have hC : ContDiffAt ℝ 1 (F ∘ fun w : ℝ => (p.1, w)) (2 * a + 1 - p.2) :=
        ((hFCD.of_le (m := 1) (by norm_num)).contDiffAt (hΩOpen.mem_nhds hp)).comp (2 * a + 1 - p.2)
          (contDiffAt_const.prodMk contDiffAt_id)
      exact (hC.differentiableAt one_ne_zero).hasDerivAt
    have hSub : HasDerivAt (fun y : ℝ => 2 * a + 1 - y) (-1) p.2 := by
      simpa only [Pi.sub_def, zero_sub] using! (hasDerivAt_const p.2 (2 * a + 1)).sub (hasDerivAt_id' p.2)
    have hComp := (hD1.comp p.2 hSub).neg
    simpa only [Function.comp_def, Pi.neg_def, inverseHeightPartialY, mul_neg_one, neg_neg] using! hComp.deriv
  have hFrPDE (p : ℝ × ℝ) (hp : p ∈ Ω_r) : SatisfiesInverseHeightEquation F_r p := by
    have hStt : inverseHeightSecondT F_r p = -inverseHeightSecondT F (Φ p) := by
      unfold inverseHeightSecondT F_r Φ
      have h1 : deriv (fun t : ℝ => -F (t, 2 * a + 1 - p.2)) = fun t => -deriv (fun s => F (s, 2 * a + 1 - p.2)) t := by
        ext t; exact deriv.neg
      rw [h1, show (fun t => -deriv (fun s => F (s, 2 * a + 1 - p.2)) t) = -(deriv fun s => F (s, 2 * a + 1 - p.2)) from rfl, deriv.neg]
    have hSyy : inverseHeightSecondY F_r p = -inverseHeightSecondY F (Φ p) := by
      unfold inverseHeightSecondY
      have hOpenY : IsOpen {y : ℝ | (p.1, y) ∈ Ω_r} := hΩrOpen.preimage (continuous_const.prodMk continuous_id)
      have hEv : deriv (fun y : ℝ => F_r (p.1, y)) =ᶠ[𝓝 p.2] fun y => inverseHeightPartialY F (p.1, 2 * a + 1 - y) := by
        filter_upwards [hOpenY.mem_nhds hp] with y hy
        exact hFrY (p.1, y) hy
      rw [hEv.deriv_eq]
      have hOpenY2 : IsOpen {w : ℝ | (p.1, w) ∈ Ω} := hΩOpen.preimage (continuous_const.prodMk continuous_id)
      have hD2 : HasDerivAt (fun w : ℝ => inverseHeightPartialY F (p.1, w))
          (inverseHeightSecondY F (p.1, 2 * a + 1 - p.2)) (2 * a + 1 - p.2) := by
        have hSlice : ContDiffOn ℝ 2 (fun w : ℝ => F (p.1, w)) {w : ℝ | (p.1, w) ∈ Ω} :=
          (hFCD.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw => hw
        have hDC : ContDiffAt ℝ 1 (deriv (fun w : ℝ => F (p.1, w))) (2 * a + 1 - p.2) :=
          (hSlice.deriv_of_isOpen hOpenY2 (by norm_num)).contDiffAt (hOpenY2.mem_nhds hp)
        exact (hDC.differentiableAt one_ne_zero).hasDerivAt
      have hSub : HasDerivAt (fun y : ℝ => 2 * a + 1 - y) (-1) p.2 := by
        simpa only [Pi.sub_def, zero_sub] using! (hasDerivAt_const p.2 (2 * a + 1)).sub (hasDerivAt_id' p.2)
      have hComp := hD2.comp p.2 hSub
      change HasDerivAt (fun y : ℝ => inverseHeightPartialY F (p.1, 2 * a + 1 - y)) _ p.2 at hComp
      simpa only [Φ, inverseHeightSecondY, mul_neg_one] using! hComp.deriv
    dsimp only [SatisfiesInverseHeightEquation]
    rw [hFrY p hp, hStt, hSyy]
    have h1 := hFPDE (Φ p) hp; dsimp only [SatisfiesInverseHeightEquation] at h1
    linarith
  have hFrSlope (p : ℝ × ℝ) (hp : p ∈ Ω_r) :
      B⁻¹ ≤ -inverseHeightPartialY F_r p ∧ -inverseHeightPartialY F_r p ≤ B := by
    rw [hFrY p hp]; exact hFSlope (Φ p) hp
  have hFrDeriv (k : ℕ) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (p : ℝ × ℝ) (hp : p ∈ Ω_r) :
      ‖iteratedFDeriv ℝ k F_r p‖ ≤ B * L ^ (k - 1) := by
    -- `Φ` is an affine isometry with linear part `L_Φ (dt, dy) = (dt, -dy)` (`‖L_Φ‖ ≤ 1`),
    -- so `‖iteratedFDeriv ℝ k (-F ∘ Φ) p‖ = ‖iteratedFDeriv ℝ k F (Φ p)‖`!
    let LΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hΦEq : Φ = fun q => ((0 : ℝ), 2 * a + 1) + LΦ q := by
      funext q; ext <;> simp [Φ, LΦ]; ring
    have hNormLΦ (v : ℝ × ℝ) : ‖LΦ v‖ = ‖v‖ := by
      simp [LΦ, Prod.norm_def]
    have hCompCD : ContDiffAt ℝ k (F ∘ Φ) p :=
      ((hFCD.of_le (by exact_mod_cast hk36)).contDiffAt (hΩOpen.mem_nhds hp)).comp p
        (hΦCD.of_le (by exact_mod_cast hk36)).contDiffAt
    have hNegNorm : ‖iteratedFDeriv ℝ k F_r p‖ = ‖iteratedFDeriv ℝ k (F ∘ Φ) p‖ := by
      have hNeg := iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := k) (f := F ∘ Φ) (x := p)
      change ‖iteratedFDeriv ℝ k (-(F ∘ Φ)) p‖ = _
      rw [hNeg, norm_neg]
    rw [hNegNorm]
    have hCompEq : iteratedFDeriv ℝ k (F ∘ Φ) p =
        (iteratedFDeriv ℝ k F (Φ p)).compContinuousLinearMap (fun _ => LΦ) := by
      let s : Set (ℝ × ℝ) := {w : ℝ × ℝ | ((0 : ℝ), 2 * a + 1) + w ∈ Ω}
      have hsOpen : IsOpen s := hΩOpen.preimage (continuous_const.add continuous_id)
      have hPreOpen : IsOpen (LΦ ⁻¹' s) := hsOpen.preimage LΦ.continuous
      have hΦp : ((0 : ℝ), 2 * a + 1) + LΦ p = Φ p := (congrFun hΦEq p).symm
      have hInS : LΦ p ∈ s := by show ((0 : ℝ), 2 * a + 1) + LΦ p ∈ Ω; rw [hΦp]; exact hp
      have hShift : (fun q => F (((0 : ℝ), 2 * a + 1) + LΦ q)) =
          (fun w => F (((0 : ℝ), 2 * a + 1) + w)) ∘ LΦ := rfl
      rw [show F ∘ Φ = fun q => F (((0 : ℝ), 2 * a + 1) + LΦ q) by rw [hΦEq]; rfl, hShift]
      have hFOn : ContDiffOn ℝ k (fun w : ℝ × ℝ => F (((0 : ℝ), 2 * a + 1) + w)) s :=
        (hFCD.of_le (by exact_mod_cast hk36)).comp (contDiffOn_const.add contDiffOn_id) fun _ hw => hw
      have hCompW := LΦ.iteratedFDerivWithin_comp_right hFOn hsOpen.uniqueDiffOn hPreOpen.uniqueDiffOn hInS le_rfl
      rw [iteratedFDerivWithin_of_isOpen k hPreOpen hInS,
          iteratedFDerivWithin_of_isOpen k hsOpen hInS] at hCompW
      rw [hCompW]
      congr 1
      have hTrans : iteratedFDeriv ℝ k (fun w : ℝ × ℝ => F (((0 : ℝ), 2 * a + 1) + w)) (LΦ p) =
          iteratedFDeriv ℝ k F (((0 : ℝ), 2 * a + 1) + LΦ p) :=
        iteratedFDeriv_comp_add_left k ((0 : ℝ), 2 * a + 1) (LΦ p)
      rw [hTrans, hΦp]
    rw [hCompEq]
    refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_).trans (hFDeriv k hk1 hk36 (Φ p) hp)
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
    congr 1; refine Finset.prod_congr rfl fun j _ => hNormLΦ (v j)
  -- Apply `hUp` to the reflected bridge `(fun i => -x i.rev, fun i => -y i.rev, negERealWall u, negERealWall l)`!
  have hyRev (i : Fin N) : a + ((i.rev.val : ℝ) + 1 / 2) / (N : ℝ) =
      2 * a + 1 - (a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) := by
    have hRev : (i.rev.val : ℝ) = (N : ℝ) - 1 - (i.val : ℝ) := by
      have h1 : i.rev.val + i.val + 1 = N := by simp [Fin.val_rev]; omega
      have h2 : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h1
      linarith
    rw [hRev]; field_simp [hNPos.ne']; ring
  have hReflMap := twoWall_avoidingUnitBridge_map_reflect x y hl hu
  have hAccR : 0 < independentUnitBridges (fun i => -x i.rev) (fun i => -y i.rev)
      (unitBridgeAvoidanceEvent (negERealWall u) (negERealWall l)) := by
    have hPre : reflectBridgeGroup (n := N) ⁻¹'
        unitBridgeAvoidanceEvent (n := N) (negERealWall u) (negERealWall l) =
        unitBridgeAvoidanceEvent (n := N) l u := by
      ext p
      simp only [Set.mem_preimage, unitBridgeAvoidanceEvent, reflectBridgeGroup_apply, negERealWall, mem_setOf_eq]
      refine forall_congr' fun t => ?_
      constructor
      · intro ⟨hOrd, hWall⟩
        refine ⟨fun i j hij => by simpa only [Fin.rev_rev, neg_lt_neg_iff] using hOrd j.rev i.rev (Fin.rev_lt_rev.mpr hij),
          fun i => ?_⟩
        have ⟨hL, hU⟩ := hWall i.rev; rw [Fin.rev_rev] at hL hU
        exact ⟨by rwa [EReal.coe_neg, EReal.neg_lt_neg_iff] at hU, by rwa [EReal.coe_neg, EReal.neg_lt_neg_iff] at hL⟩
      · intro ⟨hOrd, hWall⟩
        refine ⟨fun i j hij => neg_lt_neg (hOrd j.rev i.rev (Fin.rev_lt_rev.mpr hij)), fun i => ?_⟩
        have ⟨hL, hU⟩ := hWall i.rev
        exact ⟨by rw [EReal.coe_neg, EReal.neg_lt_neg_iff]; exact hU, by rw [EReal.coe_neg, EReal.neg_lt_neg_iff]; exact hL⟩
    rw [← independentUnitBridges_reflect x y,
      Measure.map_apply (continuous_reflectBridgeGroup N).measurable
        (measurableSet_unitBridgeAvoidanceEvent (continuous_negERealWall hu) (continuous_negERealWall hl)), hPre]
    exact hAcc
  let BadR : Set (BridgeFamily N) :=
    {p | ∃ i : Fin N, ∃ r : UnitTime,
      F_r ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + (N : ℝ) ^ (-(9 / 10 : ℝ)) < s_sc * p i r}
  have hBadRMeas : MeasurableSet BadR := by
    have hEq : BadR = ⋃ i : Fin N, ⋃ r : UnitTime,
        {p : BridgeFamily N | F_r ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) +
          (N : ℝ) ^ (-(9 / 10 : ℝ)) < s_sc * p i r} := by ext p; simp only [BadR, mem_iUnion, mem_setOf_eq]
    rw [hEq]
    exact MeasurableSet.iUnion fun i => (isOpen_iUnion fun r =>
      isOpen_lt continuous_const (continuous_const.mul ((continuous_eval_const r).comp (continuous_apply i)))).measurableSet
  have hPreBadR : reflectBridgeGroup (n := N) ⁻¹' BadR =
      {p | ∃ i : Fin N, ∃ r : UnitTime,
        s_sc * p i r < F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) - (N : ℝ) ^ (-(9 / 10 : ℝ))} := by
    ext p
    simp only [Set.mem_preimage, BadR, mem_setOf_eq, reflectBridgeGroup_apply, F_r, Φ]
    constructor
    · rintro ⟨i, r, hgt⟩
      refine ⟨i.rev, r, ?_⟩
      rw [hyRev i]; linarith
    · rintro ⟨i, r, hlt⟩
      refine ⟨i.rev, r, ?_⟩
      rw [Fin.rev_rev, ← hyRev i.rev, Fin.rev_rev]; linarith
  rw [← hPreBadR, ← Measure.map_apply (continuous_reflectBridgeGroup N).measurable hBadRMeas, hReflMap]
  refine hUp hNGe hLLo hLHi hΩrOpen hΩrSub hFrCD hFrPDE hFrSlope hFrDeriv
    (continuous_negERealWall hu) (continuous_negERealWall hl) hAccR
    (fun i => by dsimp only [F_r, Φ]; rw [← hyRev i]; linarith [hxLo i.rev])
    (fun i => by dsimp only [F_r, Φ]; rw [← hyRev i]; linarith [hyLo i.rev])
    (fun r => by
      dsimp only [F_r, Φ]
      rw [scaleERealWall_negERealWall hsScPos, show 2 * a + 1 - a = a + 1 by ring, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hlLo r))
    (fun r => by
      dsimp only [F_r, Φ]
      rw [scaleERealWall_negERealWall hsScPos, show 2 * a + 1 - (a + 1) = a by ring, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (huLo r))

/-- **Pillar 2 Main Two-Sided Quantitative Concentration Export:**
For any regularity bound `B ≥ 2`, there exists `N₀ ≥ 2` depending ONLY on `B` such that for any
`N = m + 1 ≥ N₀`, aspect ratio `L ∈ [B⁻¹, N^{1/4000}]`, smooth inverse-height PDE solution `F` on
`Ω ⊇ [0, L⁻¹] × [a, a + 1]` (`ContDiffOn ℝ 36 F Ω`, `-F_y ∈ [B⁻¹, B]`, `‖D^k F‖ ≤ B L^{k-1}` for
`1 ≤ k ≤ 36`), boundary tolerance `ε_bd ≥ 0`, and diffusion-1 two-walled avoiding bridge whose
endpoints and walls agree with `F` within `ε_bd` at scaling `s_sc = √(L⁻¹ / N)`, every curve stays
within `ε_bd + N^{-9/10}` of `F(r * L⁻¹, a + (i + 1/2) / N)` uniformly over `r ∈ [0, 1]`, with
failure probability at most `N^{-22}`. -/
theorem avoidingBridge_quantitative_concentration_of_smoothPDE {B : ℝ} (hB : 2 ≤ B) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {m : ℕ} {L a ε_bd : ℝ} {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
        {x y : Fin (m + 1) → ℝ} {l u : UnitTime → EReal},
        N₀ ≤ m + 1 →
        B⁻¹ ≤ L → L ≤ ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4000) →
        0 ≤ ε_bd →
        IsOpen Ω → Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1) ⊆ Ω →
        ContDiffOn ℝ 36 F Ω →
        (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ Ω, B⁻¹ ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ B) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Ω, ‖iteratedFDeriv ℝ k F p‖ ≤ B * L ^ (k - 1)) →
        Continuous l → Continuous u →
        0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u) →
        let N : ℕ := m + 1
        let s_sc : ℝ := Real.sqrt (L⁻¹ / (N : ℝ))
        (∀ i : Fin N, |s_sc * x i - F (0, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ))| ≤ ε_bd) →
        (∀ i : Fin N, |s_sc * y i - F (L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ))| ≤ ε_bd) →
        (∀ r : UnitTime,
          ((F ((r : ℝ) * L⁻¹, a) - ε_bd : ℝ) : EReal) ≤ scaleERealWall s_sc u r ∧
          scaleERealWall s_sc u r ≤ ((F ((r : ℝ) * L⁻¹, a) + ε_bd : ℝ) : EReal)) →
        (∀ r : UnitTime,
          ((F ((r : ℝ) * L⁻¹, a + 1) - ε_bd : ℝ) : EReal) ≤ scaleERealWall s_sc l r ∧
          scaleERealWall s_sc l r ≤ ((F ((r : ℝ) * L⁻¹, a + 1) + ε_bd : ℝ) : EReal)) →
        normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
          {p | ∃ i : Fin N, ∃ r : UnitTime,
            ε_bd + (N : ℝ) ^ (-(9 / 10 : ℝ)) <
              |s_sc * p i r - F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ))|} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(22 : ℝ))) := by
  obtain ⟨N₁, hN₁, hUp⟩ := avoidingBridge_quantitative_upper_of_smoothPDE hB
  obtain ⟨N₂, hN₂, hLo⟩ := avoidingBridge_quantitative_lower_of_smoothPDE hB
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro m L a ε_bd Ω F x y l u hNGe hLLo hLHi _ hΩOpen hΩSub hFCD hFPDE hFSlope hFDeriv hl hu hAcc
  intro N s_sc hxBd hyBd huBd hlBd
  have hN2 : 2 ≤ N := hN₁.trans ((le_max_left _ _).trans hNGe)
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  -- Helper: adding a constant `c` preserves all derivative hypotheses on `F`!
  have hShiftProps (c : ℝ) :
      ContDiffOn ℝ 36 (fun p => F p + c) Ω ∧
      (∀ p ∈ Ω, SatisfiesInverseHeightEquation (fun p => F p + c) p) ∧
      (∀ p ∈ Ω, B⁻¹ ≤ -inverseHeightPartialY (fun p => F p + c) p ∧
        -inverseHeightPartialY (fun p => F p + c) p ≤ B) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Ω, ‖iteratedFDeriv ℝ k (fun p => F p + c) p‖ ≤ B * L ^ (k - 1)) := by
    have hY (p : ℝ × ℝ) : inverseHeightPartialY (fun q => F q + c) p = inverseHeightPartialY F p := by
      unfold inverseHeightPartialY; exact deriv_add_const c
    refine ⟨hFCD.add contDiffOn_const, fun p hp => ?_, fun p hp => by rw [hY p]; exact hFSlope p hp,
      fun k hk1 hk36 p hp => ?_⟩
    · unfold SatisfiesInverseHeightEquation inverseHeightSecondT inverseHeightSecondY
      rw [hY p]
      have h1 : deriv (fun t : ℝ => F (t, p.2) + c) = deriv (fun t : ℝ => F (t, p.2)) := by ext t; exact deriv_add_const c
      have h2 : deriv (fun y : ℝ => F (p.1, y) + c) = deriv (fun y : ℝ => F (p.1, y)) := by ext y; exact deriv_add_const c
      rw [h1, h2]; exact hFPDE p hp
    · have hC : ContDiffAt ℝ k F p := (hFCD.of_le (by exact_mod_cast hk36)).contDiffAt (hΩOpen.mem_nhds hp)
      have hAdd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) hC (contDiffAt_const (c := c))
      have hZ : iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => c) p = 0 := by
        rw [iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]; rfl
      rw [show (fun p => F p + c) = F + fun _ => c from rfl, hAdd, hZ, add_zero]
      exact hFDeriv k hk1 hk36 p hp
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hShiftProps ε_bd
  obtain ⟨hM1, hM2, hM3, hM4⟩ := hShiftProps (-ε_bd)
  have hUpper := hUp ((le_max_left _ _).trans hNGe) hLLo hLHi hΩOpen hΩSub hP1 hP2 hP3 hP4 hl hu hAcc
    (fun i => by linarith [(abs_le.mp (hxBd i)).2])
    (fun i => by linarith [(abs_le.mp (hyBd i)).2])
    (fun r => (huBd r).2) (fun r => (hlBd r).2)
  have hLower := hLo ((le_max_right _ _).trans hNGe) hLLo hLHi hΩOpen hΩSub hM1 hM2 hM3 hM4 hl hu hAcc
    (fun i => by linarith [(abs_le.mp (hxBd i)).1])
    (fun i => by linarith [(abs_le.mp (hyBd i)).1])
    (fun r => by simpa only [sub_eq_add_neg] using (huBd r).1)
    (fun r => by simpa only [sub_eq_add_neg] using (hlBd r).1)
  have hSub : {p : BridgeFamily N | ∃ i : Fin N, ∃ r : UnitTime,
        ε_bd + (N : ℝ) ^ (-(9 / 10 : ℝ)) < |s_sc * p i r - F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ))|} ⊆
      {p : BridgeFamily N | ∃ i : Fin N, ∃ r : UnitTime,
        (F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + ε_bd) + (N : ℝ) ^ (-(9 / 10 : ℝ)) < s_sc * p i r} ∪
      {p : BridgeFamily N | ∃ i : Fin N, ∃ r : UnitTime,
        s_sc * p i r < (F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + -ε_bd) - (N : ℝ) ^ (-(9 / 10 : ℝ))} := by
    rintro p ⟨i, r, hgt⟩
    rcases lt_or_ge (s_sc * p i r - F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ))) 0 with hNeg | hPos
    · right; refine ⟨i, r, ?_⟩; rw [abs_of_neg hNeg] at hgt; linarith
    · left; refine ⟨i, r, ?_⟩; rw [abs_of_nonneg hPos] at hgt; linarith
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hUpper hLower).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2Le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hPow : (N : ℝ) ^ (-(22 : ℝ)) = (N : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) := by
    rw [← Real.rpow_one_add' hNPos.le (by norm_num)]; norm_num
  rw [hPow]
  have hSum : (N : ℝ) ^ (-(23 : ℝ)) + (N : ℝ) ^ (-(23 : ℝ)) = 2 * (N : ℝ) ^ (-(23 : ℝ)) := by ring
  rw [hSum]
  exact mul_le_mul_of_nonneg_right h2Le (by positivity)

end

end AggarwalHuang

