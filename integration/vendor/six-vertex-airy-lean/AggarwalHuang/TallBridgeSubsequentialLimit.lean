import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import AggarwalHuang.TallBridgeTimeOscillation
import AggarwalHuang.FreeBridgeCorollary113Unconditional
import AggarwalHuang.TallRectangleInverseShift

/-!
# Subsequential hydrodynamic limits of fixed-boundary tall bridges

Combines the uniform-in-rank time oscillation (`TallBridgeTimeOscillation`) with
unconditional Corollary 11.3 (`FreeBridgeCorollary113Unconditional`) to extract
weakly continuous, compactly supported, interior-`L∞` subsequential limits of
`freeOrderedBridgeMeasure` along any sequence of exact aspect ratios `n = L^(3/2) k`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators

noncomputable section

/-! ### Part 1: Uniform-in-rank all-time grid oscillation and global spatial bound -/

/-- Endpoint norm bound for `tallRankReferenceSample G k n` when `G` is a
`TallRectangleEndpointProfile L U`. -/
theorem tallRankReferenceSample_abs_le {L U : ℝ} {G : ℝ → ℝ} {k n : ℕ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hk : 0 < k) (hG : TallRectangleEndpointProfile L U G)
    (hRatio : (n : ℝ) = L ^ (3 / 2 : ℝ) * (k : ℝ)) (i : Fin n) :
    |tallRankReferenceSample G k n i| ≤ U * L + U + L ^ (3 / 2 : ℝ) / (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hMass : (n : ℝ) / (k : ℝ) = L ^ (3 / 2 : ℝ) := (div_eq_iff hk0.ne').mpr hRatio
  have hr : tallRectangleRank k i.val ∈ Icc (0 : ℝ) (L ^ (3 / 2 : ℝ)) := by
    rw [← hMass]; exact tallRectangleRank_mem i
  have hVal : G (tallRectangleRank k i.val) ∈ Icc (-U * L) U := hG.2.2.1 _ hr
  have hGAbs : |G (tallRectangleRank k i.val)| ≤ U * L + U := by
    rw [abs_le]
    have hUL : 0 ≤ U * L := mul_nonneg hU (by linarith only [hL])
    exact ⟨by linarith only [hVal.1, hU], by linarith only [hVal.2, hUL]⟩
  have hShift : |tallRectangleRank k i.val / (k : ℝ)| ≤ L ^ (3 / 2 : ℝ) / (k : ℝ) := by
    rw [abs_of_nonneg (div_nonneg hr.1 hk0.le)]
    exact div_le_div_of_nonneg_right hr.2 hk0.le
  unfold tallRankReferenceSample
  calc |G (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ)|
      ≤ |G (tallRectangleRank k i.val)| + |tallRectangleRank k i.val / (k : ℝ)| := abs_sub _ _
    _ ≤ (U * L + U) + L ^ (3 / 2 : ℝ) / (k : ℝ) := add_le_add hGAbs hShift

set_option maxHeartbeats 1200000 in
/-- Uniform-in-rank all-time spatial bound and grid oscillation for `freeOrderedBridgeMeasure`
between two `TallRectangleEndpointProfile L U` endpoints. -/
theorem freeOrderedBridge_grid_oscillation {L U : ℝ} {G H : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H) :
    let M := L ^ (3 / 2 : ℝ)
    let C₀ : ℝ := 30 * (4 * Real.sqrt M + 1) + 1
    let R₀ : ℝ := U * L + U + M
    let R_bnd : ℝ := R₀ + C₀
    let C_osc : ℝ := 2 * (2 * C₀ + 4 * R_bnd)
    ∀ (D : ℕ), 2 ≤ D → ∀ (k : ℕ), 25 ≤ k →
      ∀ (n : ℕ), k ≤ n → (n : ℝ) = M * (k : ℝ) →
        ∃ E : Set (BridgeFamily n), MeasurableSet E ∧
          (freeOrderedBridgeMeasure
            (tallFixedBridgeEndpoint G k n) (tallFixedBridgeEndpoint H k n)).real Eᶜ ≤
              (((D : ℝ) + 2) * 32 * (n : ℝ) * Real.exp (-(k : ℝ) / 2)) ∧
          ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧
            (∀ (j : Fin n) (t : UnitTime), |p j t / tallBridgeHeightScale k| ≤ R_bnd) ∧
            (∀ (j : Fin n) (s t : UnitTime), |(t : ℝ) - (s : ℝ)| ≤ (D : ℝ)⁻¹ →
              |p j t / tallBridgeHeightScale k - p j s / tallBridgeHeightScale k| ≤
                2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))) := by
  intro M C₀ R₀ R_bnd C_osc D hD k hk n hkn hRatio
  have hM1 : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hkPos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hS : 0 < tallBridgeHeightScale k := tallBridgeHeightScale_pos hkPos
  have hS_sq : tallBridgeHeightScale k ^ 2 = (k : ℝ) := tallBridgeHeightScale_sq hkPos
  have hS_eq : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq hS.le, hS_sq]
  have hS1 : (1 : ℝ) ≤ tallBridgeHeightScale k := by
    rw [hS_eq]; have : (1 : ℝ) ≤ k := by exact_mod_cast hkPos
    simpa using Real.sqrt_le_sqrt this
  have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkR.ne').mpr hRatio
  have hnPos : 0 < n := hkPos.trans_le hkn
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N + 1 := ⟨n - 1, by omega⟩
  let a := tallFixedBridgeEndpoint G k (N + 1)
  let b := tallFixedBridgeEndpoint H k (N + 1)
  have haStrict : StrictAnti a := fun _ _ hij =>
    mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hG.2.1 hij) hS
  have hbStrict : StrictAnti b := fun _ _ hij =>
    mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hH.2.1 hij) hS
  haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure a b) :=
    freeOrderedBridgeMeasure_isProbability haStrict hbStrict
  let u : ℝ := Real.sqrt (k : ℝ)
  have hu5 : 5 ≤ u := by
    have h25 : (25 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have := Real.sqrt_le_sqrt h25
    simpa [u, show Real.sqrt 25 = 5 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using this
  let R_k : ℝ := 30 * (4 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u)
  have hRk_div : R_k / tallBridgeHeightScale k = 30 * (4 * Real.sqrt M + 1) := by
    have hSqrtN : Real.sqrt ((N + 1 : ℕ) : ℝ) = Real.sqrt M * Real.sqrt (k : ℝ) := by
      rw [hRatio, Real.sqrt_mul hM0.le]
    dsimp only [R_k, u]; rw [hSqrtN, hS_eq]
    have hsq : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR).ne'
    field_simp [hsq]
  have hRk_plus1 : R_k / tallBridgeHeightScale k + 1 / tallBridgeHeightScale k ≤ C₀ := by
    have hInv1 : (1 : ℝ) / tallBridgeHeightScale k ≤ 1 := div_le_one_of_le₀ hS1 hS.le
    dsimp only [C₀]; linarith only [hRk_div, hInv1]
  have hExpEq : -(u ^ 2 / 2) = -(k : ℝ) / 2 := by
    dsimp only [u]; rw [Real.sq_sqrt hkR.le]; ring
  let pProb : ℝ := 32 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) / 2)
  have hpProb0 : 0 ≤ pProb := by positivity
  -- Global endpoint Hölder event
  let Bad0 : Set (Block N) :=
    {p | ∃ (j : Fin (N + 1)) (t : UnitTime),
      R_k * (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ) + 1 < |p j t - unitChord (a j) (b j) t|}
  have hBad0Meas : MeasurableSet Bad0 := by
    have hEq : Bad0 = ⋃ j : Fin (N + 1), ⋃ t : UnitTime,
        {p : Block N | R_k * (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ) + 1 <
          |p j t - unitChord (a j) (b j) t|} := by
      ext p; simp only [Bad0, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun j => isOpen_iUnion fun t =>
      isOpen_lt continuous_const (((continuous_eval_const t).comp (continuous_apply j)).sub
        continuous_const).abs).measurableSet
  have hBad0Pr : freeOrderedBridgeMeasure a b Bad0 ≤ ENNReal.ofReal pProb := by
    simpa only [Bad0, R_k, pProb, hExpEq] using
      freeBridge_allRanks_holder_endpoints haStrict hbStrict hu5 zero_lt_one
  -- Grid points `t_r = r / D`
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  let εD : ℝ := (D : ℝ) ^ (-(1 / 3 : ℝ))
  have hεDPos : 0 < εD := Real.rpow_pos_of_pos hDR _
  let gridPt (r : ℕ) (hr : r ≤ D) : UnitTime :=
    ⟨(r : ℝ) / (D : ℝ), div_nonneg (Nat.cast_nonneg r) hDR.le,
      (div_le_one hDR).mpr (by exact_mod_cast hr)⟩
  let subA (r : Fin D) : UnitTime :=
    if 2 * r.val ≤ D then gridPt r.val r.isLt.le else unitTimeZero
  let subB (r : Fin D) : UnitTime :=
    if 2 * r.val ≤ D then unitTimeOne else gridPt (r.val + 1) r.isLt
  have hSubLt (r : Fin D) : subA r < subB r := by
    dsimp only [subA, subB]
    split_ifs with hHalf
    · change (r.val : ℝ) / (D : ℝ) < 1
      exact (div_lt_one hDR).mpr (by exact_mod_cast r.isLt)
    · change (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) / (D : ℝ)
      positivity
  have hSubLen (r : Fin D) : (1 / 2 : ℝ) ≤ (subB r : ℝ) - (subA r : ℝ) := by
    dsimp only [subA, subB]
    split_ifs with hHalf
    · change (1 / 2 : ℝ) ≤ 1 - (r.val : ℝ) / (D : ℝ)
      have h1 : (2 : ℝ) * (r.val : ℝ) ≤ (D : ℝ) := by exact_mod_cast hHalf
      have h2 : (r.val : ℝ) / (D : ℝ) ≤ 1 / 2 := (div_le_iff₀ hDR).mpr (by linarith only [h1])
      linarith only [h2]
    · push_neg at hHalf
      change (1 / 2 : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) / (D : ℝ) - 0
      rw [sub_zero, le_div_iff₀ hDR]
      have h1 : (D : ℝ) < 2 * (r.val : ℝ) := by exact_mod_cast hHalf
      push_cast; linarith only [h1]
  let BadCut (r : Fin D) : Set (Block N) :=
    {p | ∃ (j : Fin (N + 1)) (v : UnitTime),
      Real.sqrt ((subB r : ℝ) - (subA r : ℝ)) *
        (R_k * (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ) + εD) <
        |p j (bridgeCutTime (subA r) (subB r) (hSubLt r).le v) -
          unitChord (p j (subA r)) (p j (subB r)) v|}
  have hBadCutMeas (r : Fin D) : MeasurableSet (BadCut r) := by
    have hEq : BadCut r = ⋃ j : Fin (N + 1), ⋃ v : UnitTime,
        {p : Block N | Real.sqrt ((subB r : ℝ) - (subA r : ℝ)) *
          (R_k * (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ) + εD) <
          |p j (bridgeCutTime (subA r) (subB r) (hSubLt r).le v) -
            unitChord (p j (subA r)) (p j (subB r)) v|} := by
      ext p; simp only [BadCut, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    refine (isOpen_iUnion fun j => isOpen_iUnion fun v => isOpen_lt continuous_const ?_).measurableSet
    have hc1 : Continuous (fun p : Block N => p j (bridgeCutTime (subA r) (subB r) (hSubLt r).le v)) :=
      (continuous_eval_const _).comp (continuous_apply j)
    have hc2 : Continuous (fun p : Block N => unitChord (p j (subA r)) (p j (subB r)) v) := by
      simp only [unitChord_apply]
      have hA : Continuous (fun p : Block N => p j (subA r)) :=
        (continuous_eval_const _).comp (continuous_apply j)
      have hB : Continuous (fun p : Block N => p j (subB r)) :=
        (continuous_eval_const _).comp (continuous_apply j)
      exact hA.add ((hB.sub hA).mul continuous_const)
    exact (hc1.sub hc2).abs
  have hBadCutPr (r : Fin D) : freeOrderedBridgeMeasure a b (BadCut r) ≤ ENNReal.ofReal pProb := by
    simpa only [BadCut, R_k, pProb, hExpEq] using
      freeBridge_allRanks_cut_chord_oscillation haStrict hbStrict (hSubLt r) hu5 hεDPos
  let Bad : Set (Block N) := Bad0 ∪ ⋃ r : Fin D, BadCut r
  have hBadMeas : MeasurableSet Bad := hBad0Meas.union (MeasurableSet.iUnion hBadCutMeas)
  let E : Set (Block N) := Badᶜ ∩ freeBridgeOrdered (N + 1)
  have hEMeas : MeasurableSet E := hBadMeas.compl.inter (measurableSet_freeBridgeOrdered (N + 1))
  refine ⟨E, hEMeas, ?_, ?_⟩
  · rw [freeOrderedBridgeMeasure_real_compl_ordered a b hBadMeas.compl, compl_compl]
    have hUnion : freeOrderedBridgeMeasure a b Bad ≤ ENNReal.ofReal (((D : ℝ) + 1) * pProb) := by
      refine (measure_union_le _ _).trans ?_
      have hSum : freeOrderedBridgeMeasure a b (⋃ r : Fin D, BadCut r) ≤
          ENNReal.ofReal ((D : ℝ) * pProb) := by
        refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun r _ => hBadCutPr r).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine (add_le_add hBad0Pr hSum).trans ?_
      rw [← ENNReal.ofReal_add hpProb0 (mul_nonneg (Nat.cast_nonneg D) hpProb0)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    have hReal : (freeOrderedBridgeMeasure a b).real Bad ≤ ((D : ℝ) + 1) * pProb := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hUnion).trans
        (by rw [ENNReal.toReal_ofReal (by positivity)])
    refine hReal.trans ?_
    dsimp only [pProb]; nlinarith only [hpProb0]
  · rintro p ⟨hpNotBad, hpOrd⟩
    have hpNot0 : p ∉ Bad0 := fun h => hpNotBad (Or.inl h)
    have hpNotCut (r : Fin D) : p ∉ BadCut r := fun h => hpNotBad (Or.inr (mem_iUnion.mpr ⟨r, h⟩))
    have hR0_end (j : Fin (N + 1)) : |a j / tallBridgeHeightScale k| ≤ R₀ ∧
        |b j / tallBridgeHeightScale k| ≤ R₀ := by
      have haEq : a j / tallBridgeHeightScale k = tallRankReferenceSample G k (N + 1) j := by
        simp [a, tallFixedBridgeEndpoint, mul_div_cancel_left₀ _ hS.ne']
      have hbEq : b j / tallBridgeHeightScale k = tallRankReferenceSample H k (N + 1) j := by
        simp [b, tallFixedBridgeEndpoint, mul_div_cancel_left₀ _ hS.ne']
      have hK1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
      have hMk : M / (k : ℝ) ≤ M := div_le_self hM0.le hK1
      rw [haEq, hbEq]
      exact ⟨(tallRankReferenceSample_abs_le hL hU hkPos hG hRatio j).trans
          (by dsimp only [R₀, M]; linarith only [hMk]),
        (tallRankReferenceSample_abs_le hL hU hkPos hH hRatio j).trans
          (by dsimp only [R₀, M]; linarith only [hMk])⟩
    -- 1. Uniform global spatial bound
    have hBnd (j : Fin (N + 1)) (t : UnitTime) : |p j t / tallBridgeHeightScale k| ≤ R_bnd := by
      have hNot := not_exists.mp (not_exists.mp hpNot0 j) t
      push_neg at hNot
      have hMinLe : min (t : ℝ) (1 - (t : ℝ)) ≤ 1 := (min_le_left _ _).trans t.property.2
      have hMinNN : 0 ≤ min (t : ℝ) (1 - (t : ℝ)) := le_min t.property.1 (sub_nonneg.mpr t.property.2)
      have hwLe : (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hMinNN hMinLe (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hRkNN : 0 ≤ R_k := by positivity
      have hDiff : |p j t / tallBridgeHeightScale k - unitChord (a j / tallBridgeHeightScale k)
          (b j / tallBridgeHeightScale k) t| ≤ C₀ := by
        have hPull : p j t / tallBridgeHeightScale k -
            unitChord (a j / tallBridgeHeightScale k) (b j / tallBridgeHeightScale k) t =
            (p j t - unitChord (a j) (b j) t) / tallBridgeHeightScale k := by
          simp only [unitChord_apply]; ring
        rw [hPull, abs_div, abs_of_pos hS]
        calc |p j t - unitChord (a j) (b j) t| / tallBridgeHeightScale k
            ≤ (R_k * (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ) + 1) / tallBridgeHeightScale k :=
              div_le_div_of_nonneg_right hNot hS.le
          _ ≤ (R_k * 1 + 1) / tallBridgeHeightScale k := by gcongr
          _ = R_k / tallBridgeHeightScale k + 1 / tallBridgeHeightScale k := by ring
          _ ≤ C₀ := hRk_plus1
      have hChord : |unitChord (a j / tallBridgeHeightScale k) (b j / tallBridgeHeightScale k) t| ≤ R₀ := by
        rw [show unitChord (a j / tallBridgeHeightScale k) (b j / tallBridgeHeightScale k) t =
            (1 - (t : ℝ)) * (a j / tallBridgeHeightScale k) + (t : ℝ) * (b j / tallBridgeHeightScale k) by
          rw [unitChord_apply]; ring]
        have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
        have h2 : 0 ≤ (t : ℝ) := t.property.1
        calc |(1 - (t : ℝ)) * (a j / tallBridgeHeightScale k) + (t : ℝ) * (b j / tallBridgeHeightScale k)|
            ≤ |(1 - (t : ℝ)) * (a j / tallBridgeHeightScale k)| + |(t : ℝ) * (b j / tallBridgeHeightScale k)| :=
              abs_add_le _ _
          _ = (1 - (t : ℝ)) * |a j / tallBridgeHeightScale k| + (t : ℝ) * |b j / tallBridgeHeightScale k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
          _ ≤ (1 - (t : ℝ)) * R₀ + (t : ℝ) * R₀ :=
              add_le_add (mul_le_mul_of_nonneg_left (hR0_end j).1 h1)
                (mul_le_mul_of_nonneg_left (hR0_end j).2 h2)
          _ = R₀ := by ring
      have hTri : |p j t / tallBridgeHeightScale k| ≤
          |unitChord (a j / tallBridgeHeightScale k) (b j / tallBridgeHeightScale k) t| +
          |p j t / tallBridgeHeightScale k - unitChord (a j / tallBridgeHeightScale k)
            (b j / tallBridgeHeightScale k) t| := by
        simpa only [add_sub_cancel] using abs_add_le
          (unitChord (a j / tallBridgeHeightScale k) (b j / tallBridgeHeightScale k) t)
          (p j t / tallBridgeHeightScale k - unitChord (a j / tallBridgeHeightScale k)
            (b j / tallBridgeHeightScale k) t)
      dsimp only [R_bnd]; linarith only [hTri, hChord, hDiff]
    have hDInvLe : (D : ℝ)⁻¹ ≤ εD := by
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hTwoPow : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      have h1 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using h1
    have hCellOsc (r : Fin D) (j : Fin (N + 1)) (s t : UnitTime)
        (hs : (r.val : ℝ) / (D : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) / (D : ℝ))
        (ht : (r.val : ℝ) / (D : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) / (D : ℝ)) :
        |p j t / tallBridgeHeightScale k - p j s / tallBridgeHeightScale k| ≤ C_osc * εD := by
      let d_r : ℝ := (subB r : ℝ) - (subA r : ℝ)
      have hdPos : 0 < d_r := sub_pos.mpr (hSubLt r)
      have hdHalf : (1 / 2 : ℝ) ≤ d_r := hSubLen r
      have hdLe1 : d_r ≤ 1 := by
        have h1 := (subB r).property.2; have h2 := (subA r).property.1
        dsimp only [d_r]; linarith only [h1, h2]
      have hSqrtLe1 : Real.sqrt d_r ≤ 1 := by simpa using Real.sqrt_le_sqrt hdLe1
      let anchor : UnitTime := if 2 * r.val ≤ D then subA r else subB r
      have hAnchor (u_pt : UnitTime)
          (hu : (r.val : ℝ) / (D : ℝ) ≤ (u_pt : ℝ) ∧ (u_pt : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) / (D : ℝ)) :
          |p j u_pt / tallBridgeHeightScale k - p j anchor / tallBridgeHeightScale k| ≤
            (2 * C₀ + 4 * R_bnd) * εD := by
        have huIn : (subA r : ℝ) ≤ (u_pt : ℝ) ∧ (u_pt : ℝ) ≤ (subB r : ℝ) := by
          dsimp only [subA, subB]
          split_ifs with hHalf
          · exact ⟨hu.1, u_pt.property.2⟩
          · exact ⟨u_pt.property.1, hu.2⟩
        let v_val : ℝ := ((u_pt : ℝ) - (subA r : ℝ)) / d_r
        have hvMem : v_val ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr huIn.1) hdPos.le,
            (div_le_one hdPos).mpr (by dsimp only [d_r]; linarith only [huIn.2])⟩
        let v : UnitTime := ⟨v_val, hvMem⟩
        have hCutEq : bridgeCutTime (subA r) (subB r) (hSubLt r).le v = u_pt := by
          apply Subtype.ext
          rw [bridgeCutTime_coe]
          change (subA r : ℝ) + ((subB r : ℝ) - (subA r : ℝ)) * v_val = (u_pt : ℝ)
          dsimp only [v_val, d_r]
          rw [mul_div_cancel₀ _ hdPos.ne']; ring
        have hNot := not_exists.mp (not_exists.mp (hpNotCut r) j) v
        push_neg at hNot
        rw [hCutEq] at hNot
        have hStepEq : ((r.val + 1 : ℕ) : ℝ) / (D : ℝ) - (r.val : ℝ) / (D : ℝ) = (D : ℝ)⁻¹ := by
          push_cast; field_simp [hDR.ne']; ring
        have hSideBound : (if 2 * r.val ≤ D then (v : ℝ) else 1 - (v : ℝ)) ≤ 2 * (D : ℝ)⁻¹ := by
          split_ifs with hHalf
          · have hA : (subA r : ℝ) = (r.val : ℝ) / (D : ℝ) := by simp [subA, hHalf, gridPt]
            change ((u_pt : ℝ) - (subA r : ℝ)) / d_r ≤ 2 * (D : ℝ)⁻¹
            rw [hA]
            calc ((u_pt : ℝ) - (r.val : ℝ) / (D : ℝ)) / d_r
                ≤ (D : ℝ)⁻¹ / (1 / 2 : ℝ) :=
                  div_le_div₀ (by positivity) (by linarith only [hu.2, hStepEq]) (by norm_num) hdHalf
              _ = 2 * (D : ℝ)⁻¹ := by ring
          · have hB : (subB r : ℝ) = ((r.val + 1 : ℕ) : ℝ) / (D : ℝ) := by simp [subB, hHalf, gridPt]
            have h1v : 1 - (v : ℝ) = ((subB r : ℝ) - (u_pt : ℝ)) / d_r := by
              change 1 - ((u_pt : ℝ) - (subA r : ℝ)) / d_r = _
              dsimp only [d_r] at hdPos ⊢; field_simp [hdPos.ne']; ring
            rw [h1v, hB]
            calc (((r.val + 1 : ℕ) : ℝ) / (D : ℝ) - (u_pt : ℝ)) / d_r
                ≤ (D : ℝ)⁻¹ / (1 / 2 : ℝ) :=
                  div_le_div₀ (by positivity) (by linarith only [hu.1, hStepEq]) (by norm_num) hdHalf
              _ = 2 * (D : ℝ)⁻¹ := by ring
        have hMinBound : min (v : ℝ) (1 - (v : ℝ)) ≤ 2 * (D : ℝ)⁻¹ := by
          by_cases hHalf : 2 * r.val ≤ D
          · exact (min_le_left _ _).trans (by simpa [hHalf] using hSideBound)
          · exact (min_le_right _ _).trans (by simpa [hHalf] using hSideBound)
        have hPowBound : (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ) ≤ 2 * εD := by
          have hNN : 0 ≤ min (v : ℝ) (1 - (v : ℝ)) := le_min v.property.1 (sub_nonneg.mpr v.property.2)
          calc (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ)
              ≤ (2 * (D : ℝ)⁻¹) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hNN hMinBound (by norm_num)
            _ = (2 : ℝ) ^ (1 / 3 : ℝ) * ((D : ℝ)⁻¹) ^ (1 / 3 : ℝ) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ = (2 : ℝ) ^ (1 / 3 : ℝ) * εD := by
                dsimp only [εD]; rw [Real.inv_rpow hDR.le, Real.rpow_neg hDR.le]
            _ ≤ 2 * εD := mul_le_mul_of_nonneg_right hTwoPow hεDPos.le
        have hOscDiv : |p j u_pt / tallBridgeHeightScale k -
            unitChord (p j (subA r) / tallBridgeHeightScale k)
              (p j (subB r) / tallBridgeHeightScale k) v| ≤ 2 * C₀ * εD := by
          have hPull : p j u_pt / tallBridgeHeightScale k -
              unitChord (p j (subA r) / tallBridgeHeightScale k)
                (p j (subB r) / tallBridgeHeightScale k) v =
              (p j u_pt - unitChord (p j (subA r)) (p j (subB r)) v) / tallBridgeHeightScale k := by
            simp only [unitChord_apply]; ring
          rw [hPull, abs_div, abs_of_pos hS]
          have hMinNN : 0 ≤ min (v : ℝ) (1 - (v : ℝ)) := le_min v.property.1 (sub_nonneg.mpr v.property.2)
          have hNN : 0 ≤ R_k * (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ) + εD :=
            add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hMinNN _)) hεDPos.le
          have hStep1 : |p j u_pt - unitChord (p j (subA r)) (p j (subB r)) v| / tallBridgeHeightScale k ≤
              (R_k * (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ) + εD) / tallBridgeHeightScale k :=
            (div_le_div_of_nonneg_right hNot hS.le).trans
              (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hSqrtLe1 hNN).trans (by rw [one_mul])) hS.le)
          have hInv1 : εD / tallBridgeHeightScale k ≤ εD := div_le_self hεDPos.le hS1
          have hRkNN : 0 ≤ R_k := by positivity
          calc |p j u_pt - unitChord (p j (subA r)) (p j (subB r)) v| / tallBridgeHeightScale k
              ≤ (R_k / tallBridgeHeightScale k) * (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ) +
                  εD / tallBridgeHeightScale k := by
                refine hStep1.trans_eq ?_; ring
            _ ≤ (R_k / tallBridgeHeightScale k) * (2 * εD) + εD :=
                add_le_add (mul_le_mul_of_nonneg_left hPowBound (div_nonneg hRkNN hS.le)) hInv1
            _ ≤ 2 * C₀ * εD := by
                rw [hRk_div]; dsimp only [C₀]; nlinarith only [hεDPos]
        have hChordDrift : |unitChord (p j (subA r) / tallBridgeHeightScale k)
            (p j (subB r) / tallBridgeHeightScale k) v - p j anchor / tallBridgeHeightScale k| ≤
            4 * R_bnd * εD := by
          have hBA : |p j (subB r) / tallBridgeHeightScale k - p j (subA r) / tallBridgeHeightScale k| ≤
              2 * R_bnd := by
            calc |p j (subB r) / tallBridgeHeightScale k - p j (subA r) / tallBridgeHeightScale k|
                ≤ |p j (subB r) / tallBridgeHeightScale k| + |p j (subA r) / tallBridgeHeightScale k| :=
                  abs_sub _ _
              _ ≤ R_bnd + R_bnd := add_le_add (hBnd j (subB r)) (hBnd j (subA r))
              _ = 2 * R_bnd := by ring
          have hRb0 : 0 ≤ R_bnd := by dsimp only [R_bnd, R₀, C₀]; positivity
          by_cases hHalf : 2 * r.val ≤ D
          · have hAnc : anchor = subA r := by simp [anchor, hHalf]
            rw [hAnc, unitChord_apply]
            have hEq : (p j (subA r) / tallBridgeHeightScale k +
                (p j (subB r) / tallBridgeHeightScale k - p j (subA r) / tallBridgeHeightScale k) * (v : ℝ)) -
                p j (subA r) / tallBridgeHeightScale k =
                (v : ℝ) * (p j (subB r) / tallBridgeHeightScale k - p j (subA r) / tallBridgeHeightScale k) := by ring
            rw [hEq, abs_mul, abs_of_nonneg v.property.1]
            have hvB : (v : ℝ) ≤ 2 * (D : ℝ)⁻¹ := by simpa [hHalf] using hSideBound
            calc (v : ℝ) * |p j (subB r) / tallBridgeHeightScale k - p j (subA r) / tallBridgeHeightScale k|
                ≤ (2 * (D : ℝ)⁻¹) * (2 * R_bnd) := mul_le_mul hvB hBA (abs_nonneg _) (by positivity)
              _ = 4 * R_bnd * (D : ℝ)⁻¹ := by ring
              _ ≤ 4 * R_bnd * εD := mul_le_mul_of_nonneg_left hDInvLe (by positivity)
          · have hAnc : anchor = subB r := by simp [anchor, hHalf]
            rw [hAnc, unitChord_apply]
            have hEq : (p j (subA r) / tallBridgeHeightScale k +
                (p j (subB r) / tallBridgeHeightScale k - p j (subA r) / tallBridgeHeightScale k) * (v : ℝ)) -
                p j (subB r) / tallBridgeHeightScale k =
                -(1 - (v : ℝ)) * (p j (subB r) / tallBridgeHeightScale k - p j (subA r) / tallBridgeHeightScale k) := by ring
            rw [hEq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr v.property.2)]
            have hvB : 1 - (v : ℝ) ≤ 2 * (D : ℝ)⁻¹ := by simpa [hHalf] using hSideBound
            calc (1 - (v : ℝ)) * |p j (subB r) / tallBridgeHeightScale k - p j (subA r) / tallBridgeHeightScale k|
                ≤ (2 * (D : ℝ)⁻¹) * (2 * R_bnd) := mul_le_mul hvB hBA (abs_nonneg _) (by positivity)
              _ = 4 * R_bnd * (D : ℝ)⁻¹ := by ring
              _ ≤ 4 * R_bnd * εD := mul_le_mul_of_nonneg_left hDInvLe (by positivity)
        have hTri := abs_add_le
          (p j u_pt / tallBridgeHeightScale k - unitChord (p j (subA r) / tallBridgeHeightScale k)
            (p j (subB r) / tallBridgeHeightScale k) v)
          (unitChord (p j (subA r) / tallBridgeHeightScale k)
            (p j (subB r) / tallBridgeHeightScale k) v - p j anchor / tallBridgeHeightScale k)
        rw [sub_add_sub_cancel] at hTri
        linarith only [hTri, hOscDiv, hChordDrift]
      have hTri := abs_sub_le (p j t / tallBridgeHeightScale k)
        (p j anchor / tallBridgeHeightScale k) (p j s / tallBridgeHeightScale k)
      rw [abs_sub_comm (p j anchor / tallBridgeHeightScale k)] at hTri
      have h1 := hAnchor t ht
      have h2 := hAnchor s hs
      dsimp only [C_osc]; linarith only [hTri, h1, h2]
    refine ⟨hpOrd, hBnd, fun j s t hst => ?_⟩
    -- WLOG `s ≤ t`
    wlog hle : (s : ℝ) ≤ (t : ℝ) generalizing s t
    · rw [abs_sub_comm]
      exact this t s (by rwa [abs_sub_comm]) (le_of_not_ge hle)
    have hDist : (t : ℝ) - (s : ℝ) ≤ (D : ℝ)⁻¹ := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hst
    -- Locate cell index `r_s = min (⌊D * s⌋₊) (D - 1)` for `s`
    let rs : ℕ := min ⌊(D : ℝ) * (s : ℝ)⌋₊ (D - 1)
    have hrsLt : rs < D := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hsCell : (rs : ℝ) / (D : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ ((rs + 1 : ℕ) : ℝ) / (D : ℝ) := by
      constructor
      · rw [div_le_iff₀ hDR]
        have h1 : (rs : ℝ) ≤ (⌊(D : ℝ) * (s : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
        have h2 : (⌊(D : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (D : ℝ) * (s : ℝ) :=
          Nat.floor_le (mul_nonneg hDR.le s.property.1)
        linarith only [h1, h2]
      · rw [le_div_iff₀ hDR]
        by_cases hCap : ⌊(D : ℝ) * (s : ℝ)⌋₊ ≤ D - 1
        · have hrsEq : rs = ⌊(D : ℝ) * (s : ℝ)⌋₊ := min_eq_left hCap
          rw [hrsEq]; push_cast
          have h1 : (D : ℝ) * (s : ℝ) ≤ (⌊(D : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1 :=
            (Nat.lt_floor_add_one ((D : ℝ) * (s : ℝ))).le
          linarith only [h1]
        · have hrsEq : rs = D - 1 := min_eq_right (by omega)
          have hAdd : rs + 1 = D := by omega
          rw [hAdd]; nlinarith only [hDR, s.property.2]
    by_cases htSame : (t : ℝ) ≤ ((rs + 1 : ℕ) : ℝ) / (D : ℝ)
    · have htCell : (rs : ℝ) / (D : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((rs + 1 : ℕ) : ℝ) / (D : ℝ) :=
        ⟨hsCell.1.trans hle, htSame⟩
      have h1 := hCellOsc ⟨rs, hrsLt⟩ j s t hsCell htCell
      have hC0 : 0 ≤ C_osc * εD := by dsimp only [C_osc, C₀, R_bnd, R₀]; positivity
      linarith only [h1, hC0]
    · push_neg at htSame
      have hrs1Lt : rs + 1 < D := by
        by_contra hGe
        have hEq : rs + 1 = D := by omega
        rw [hEq, div_self hDR.ne'] at htSame
        exact htSame.not_ge t.property.2
      have htNext : ((rs + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (t : ℝ) ∧
          (t : ℝ) ≤ ((rs + 2 : ℕ) : ℝ) / (D : ℝ) := by
        refine ⟨htSame.le, ?_⟩
        have hStep : ((rs + 2 : ℕ) : ℝ) / (D : ℝ) = ((rs + 1 : ℕ) : ℝ) / (D : ℝ) + (D : ℝ)⁻¹ := by
          push_cast; field_simp [hDR.ne']; ring
        linarith only [hsCell.2, hDist, hStep]
      let mid : UnitTime := gridPt (rs + 1) hrs1Lt.le
      have hMid1 : (rs : ℝ) / (D : ℝ) ≤ (mid : ℝ) ∧ (mid : ℝ) ≤ ((rs + 1 : ℕ) : ℝ) / (D : ℝ) := by
        refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ rs) hDR.le, le_rfl⟩
      have hMid2 : ((rs + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (mid : ℝ) ∧
          (mid : ℝ) ≤ ((rs + 2 : ℕ) : ℝ) / (D : ℝ) := by
        refine ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (rs + 1)) hDR.le⟩
      have h1 := hCellOsc ⟨rs, hrsLt⟩ j s mid hsCell hMid1
      have h2 := hCellOsc ⟨rs + 1, hrs1Lt⟩ j mid t hMid2 htNext
      have hTri := abs_sub_le (p j t / tallBridgeHeightScale k)
        (p j mid / tallBridgeHeightScale k) (p j s / tallBridgeHeightScale k)
      linarith only [hTri, h1, h2]

/-! ### Part 2: Converting Corollary 11.3 to deterministic Lipschitz interior measures -/

/-- Upper bound for `G r - G 0` from `TallRectangleEndpointProfile L U G`:
centered profiles satisfy the `B - r^(2/3) / B` decay required by Corollary 11.3. -/
theorem tallRectangleEndpointProfile_centered_bounds {L U : ℝ} {G : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hG : TallRectangleEndpointProfile L U G) :
    let W := tallRectangleCenterBound U (U * L)
    let B := max 5 (W + 1)
    let G0 : ℝ → ℝ := fun r => G r - G 0
    TallRectangleEndpointProfile L W G0 ∧
    (∀ r ∈ Icc (0 : ℝ) (L ^ (3 / 2 : ℝ)),
      G0 r ∈ Icc (-B - B * r ^ (2 / 3 : ℝ)) (B - r ^ (2 / 3 : ℝ) / B)) ∧
    G0 0 = 0 := by
  intro W B G0
  have hM0 : 0 ≤ L ^ (3 / 2 : ℝ) := by positivity
  have hUL : 0 ≤ U * L := mul_nonneg hU (by linarith only [hL])
  have h0Mem : (0 : ℝ) ∈ Icc (0 : ℝ) (L ^ (3 / 2 : ℝ)) := ⟨le_rfl, hM0⟩
  have hG0Low : -(U * L) ≤ G 0 := by
    have h := (hG.2.2.1 0 h0Mem).1; linarith only [h]
  have hProf0 : TallRectangleEndpointProfile L W G0 :=
    tallRectangleEndpointProfile_center hL hU hUL hG0Low hG
  have hW10 : 10 ≤ W := by
    dsimp only [W, tallRectangleCenterBound]
    have h1 : 0 ≤ U * (1 + U * L) ^ (3 / 2 : ℝ) := by positivity
    linarith only [hU, h1]
  have hW0 : 0 < W := by linarith only [hW10]
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left 5 _)
  have hWB : W + 1 ≤ B := le_max_right _ _
  have hWpow : W ^ (2 / 3 : ℝ) ≤ W := by
    have h1 : W ^ (2 / 3 : ℝ) ≤ W ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hW10]) (by norm_num)
    simpa using h1
  refine ⟨hProf0, fun r hr => ⟨?_, ?_⟩, sub_self _⟩
  · -- Lower bound: `G0 r ≥ -W * r^(2/3) ≥ -B - B * r^(2/3)`
    have hGap := hProf0.2.2.2.1 0 h0Mem r hr hr.1
    rw [show G0 0 = 0 from sub_self _, zero_sub, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0),
      sub_zero] at hGap
    have hrPow : 0 ≤ r ^ (2 / 3 : ℝ) := Real.rpow_nonneg hr.1 _
    nlinarith only [hGap, hWB, hB0, hrPow]
  · -- Upper bound: `G0 r ≤ B - r^(2/3) / B`
    by_cases hNeg1 : G0 r ≤ -1
    · have hTail : r ≤ (tallRankProfileMeasure G0 (L ^ (3 / 2 : ℝ))).real (Ici (G0 r)) := by
        have hGM := measurable_tallRankProfile_of_continuousOn hM0 hProf0.1
        rw [tallRankProfileMeasure_tail hGM]
        have hSub : Ioc 0 r ⊆ {s | s ∈ Ioc 0 (L ^ (3 / 2 : ℝ)) ∧ G0 r ≤ G0 s} := fun s hs =>
          ⟨⟨hs.1, hs.2.trans hr.2⟩, hProf0.2.1 ⟨hs.1.le, hs.2.trans hr.2⟩ hr hs.2⟩
        have hSubset : {s | s ∈ Ioc 0 (L ^ (3 / 2 : ℝ)) ∧ G0 r ≤ G0 s} ⊆ Ioc 0 (L ^ (3 / 2 : ℝ)) := fun _ h => h.1
        have hFiniteInterval : volume (Ioc 0 (L ^ (3 / 2 : ℝ))) < ∞ := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top
        have hFin : volume {s | s ∈ Ioc 0 (L ^ (3 / 2 : ℝ)) ∧ G0 r ≤ G0 s} ≠ ∞ :=
          ne_of_lt ((measure_mono hSubset).trans_lt hFiniteInterval)
        have hM := measureReal_mono (μ := volume) hSub hFin
        rwa [Real.volume_real_Ioc_of_le hr.1, sub_zero] at hM
      have hEnv := hProf0.2.2.2.2.2.2.1 (G0 r) hNeg1
      have hLe : r ≤ W * (-G0 r) ^ (3 / 2 : ℝ) := by
        rw [abs_of_nonpos (by linarith only [hNeg1])] at hEnv
        exact hTail.trans hEnv
      have hDiv : r / W ≤ (-G0 r) ^ (3 / 2 : ℝ) := (div_le_iff₀ hW0).mpr (by linarith only [hLe])
      have hPow := Real.rpow_le_rpow (div_nonneg hr.1 hW0.le) hDiv (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul (by linarith only [hNeg1]), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one, Real.div_rpow hr.1 hW0.le] at hPow
      have hInv : r ^ (2 / 3 : ℝ) / B ≤ r ^ (2 / 3 : ℝ) / W ^ (2 / 3 : ℝ) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hr.1 _) (Real.rpow_pos_of_pos hW0 _)
          (hWpow.trans (by linarith only [hWB]))
      linarith only [hPow, hInv, hB0]
    · push_neg at hNeg1
      have hTail : r ≤ (tallRankProfileMeasure G0 (L ^ (3 / 2 : ℝ))).real (Ici (-1)) := by
        have hGM := measurable_tallRankProfile_of_continuousOn hM0 hProf0.1
        rw [tallRankProfileMeasure_tail hGM]
        have hSub : Ioc 0 r ⊆ {s | s ∈ Ioc 0 (L ^ (3 / 2 : ℝ)) ∧ (-1 : ℝ) ≤ G0 s} := fun s hs =>
          ⟨⟨hs.1, hs.2.trans hr.2⟩, hNeg1.le.trans (hProf0.2.1 ⟨hs.1.le, hs.2.trans hr.2⟩ hr hs.2)⟩
        have hSubset : {s | s ∈ Ioc 0 (L ^ (3 / 2 : ℝ)) ∧ (-1 : ℝ) ≤ G0 s} ⊆ Ioc 0 (L ^ (3 / 2 : ℝ)) := fun _ h => h.1
        have hFiniteInterval : volume (Ioc 0 (L ^ (3 / 2 : ℝ))) < ∞ := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top
        have hFin : volume {s | s ∈ Ioc 0 (L ^ (3 / 2 : ℝ)) ∧ (-1 : ℝ) ≤ G0 s} ≠ ∞ :=
          ne_of_lt ((measure_mono hSubset).trans_lt hFiniteInterval)
        have hM := measureReal_mono (μ := volume) hSub hFin
        rwa [Real.volume_real_Ioc_of_le hr.1, sub_zero] at hM
      have hEnv := hProf0.2.2.2.2.2.2.1 (-1) le_rfl
      rw [abs_neg, abs_one, Real.one_rpow, mul_one] at hEnv
      have hrW : r ≤ W := hTail.trans hEnv
      have hrPow : r ^ (2 / 3 : ℝ) ≤ W ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hr.1 hrW (by norm_num)
      have hFrac : r ^ (2 / 3 : ℝ) / B ≤ 1 :=
        (div_le_one hB0).mpr (hrPow.trans (hWpow.trans (by linarith only [hWB])))
      have hG0Le0 : G0 r ≤ 0 := by
        have h1 := hProf0.2.1 h0Mem hr hr.1
        rw [show G0 0 = 0 from sub_self _] at h1; exact h1
      linarith only [hG0Le0, hFrac, hWB, hW0]

/-- Converting `finiteBridgeQuantileEvent` at time `τ` into `TallTailApprox ε`. -/
theorem tallTailApprox_of_finiteBridgeQuantileEvent {m k : ℕ} {ν : Measure ℝ}
    [IsFiniteMeasure ν] {τ : UnitTime} {d : ℕ → ℕ} {Dmax : ℕ} {ε : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hMass : ν.real univ = ((m + 2 : ℕ) : ℝ) / (k : ℝ))
    (hdLe : ∀ i : Fin (m + 2), d i.val ≤ Dmax)
    (hDε : ((Dmax : ℝ) + 2) / (k : ℝ) ≤ ε)
    {p : Block (m + 1)} (hpOrd : p ∈ freeBridgeOrdered (m + 2))
    (hpQ : p ∈ finiteBridgeQuantileEvent (m + 1) (m + 2) τ
      ((k : ℝ) ^ (-(1 / 2 : ℝ))) (finiteClassicalLocation ν (m + 2)) d 0) :
    TallTailApprox ε
      (tallEmpiricalTail k (fun i => p i τ / tallBridgeHeightScale k))
      (fun z => ν.real (Ici z)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hS : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (tallBridgeHeightScale_pos hk).le, tallBridgeHeightScale_sq hk]
  have hScaleEq : ∀ i : Fin (m + 2),
      (k : ℝ) ^ (-(1 / 2 : ℝ)) * p i τ = p i τ / tallBridgeHeightScale k := by
    intro i
    rw [hS, Real.rpow_neg hkR.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div]
  let x (i : Fin (m + 2)) : ℝ := p i τ / tallBridgeHeightScale k
  have hxAnti : Antitone x := fun i j hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact div_le_div_of_nonneg_right ((hpOrd τ).1 i j hlt).le (tallBridgeHeightScale_pos hk).le
  have hRankFormula (j : ℕ) :
      ν.real univ * (2 * (j : ℝ) - 1) / (2 * ((m + 2 : ℕ) : ℝ)) = ((j : ℝ) - 1 / 2) / (k : ℝ) := by
    rw [hMass]; field_simp [hkR.ne', hnR.ne']
  have hQuantGe {r z : ℝ} (hr0 : 0 < r) (hrM : r < ν.real univ)
      (hz : z ≤ upperTailQuantile (fun s => ν.real (Ici s)) r) :
      r ≤ ν.real (Ici (z - ε)) := by
    let S := {s : ℝ | r ≤ ν.real (Ici s)}
    have hNonempty : S.Nonempty := by
      have hLim := (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp (tendsto_measure_Ici_atBot ν)
      obtain ⟨w, hw⟩ := (hLim.eventually_const_lt hrM).exists
      exact ⟨w, hw.le⟩
    have hBdd : BddAbove S := bddAbove_upperTailQuantile_level (measure_ne_top ν univ) hr0
    have hLt : z - ε < sSup S := lt_of_lt_of_le (sub_lt_self z hε) hz
    obtain ⟨w, hwS, hzw⟩ := exists_lt_of_lt_csSup hNonempty hLt
    exact hwS.trans (measureReal_mono (Ici_subset_Ici.mpr hzw.le) (measure_ne_top _ _))
  have hQuantLe {r z : ℝ} (hr0 : 0 < r)
      (hz : upperTailQuantile (fun s => ν.real (Ici s)) r ≤ z) :
      ν.real (Ici (z + ε)) < r := by
    let S := {s : ℝ | r ≤ ν.real (Ici s)}
    have hBdd : BddAbove S := bddAbove_upperTailQuantile_level (measure_ne_top ν univ) hr0
    by_contra! hGe
    have hMem : z + ε ∈ S := hGe
    have h1 : z + ε ≤ sSup S := le_csSup hBdd hMem
    change sSup S ≤ z at hz
    linarith only [h1, hz, hε]
  intro z
  constructor
  · -- Lower bound: `ν.real (Ici (z + ε)) - ε ≤ tallEmpiricalTail k x z`
    by_cases hSmall : ν.real (Ici (z + ε)) ≤ ε
    · have hNN : 0 ≤ tallEmpiricalTail k x z := by unfold tallEmpiricalTail; positivity
      linarith only [hSmall, hNN]
    · push_neg at hSmall
      let t_val : ℝ := ν.real (Ici (z + ε))
      have htLeM : t_val ≤ ((m + 2 : ℕ) : ℝ) / (k : ℝ) := by
        rw [← hMass]; exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
      let j0 : ℕ := ⌊t_val * (k : ℝ)⌋₊
      have hj0Ge : Dmax + 2 ≤ j0 := by
        refine Nat.le_floor ?_
        have h1 : ((Dmax : ℝ) + 2) ≤ ε * (k : ℝ) := (div_le_iff₀ hkR).mp hDε
        have h2 : ε * (k : ℝ) < t_val * (k : ℝ) := mul_lt_mul_of_pos_right hSmall hkR
        push_cast; linarith only [h1, h2]
      have hj0Le : j0 ≤ m + 2 := by
        have h1 : t_val * (k : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := (le_div_iff₀ hkR).mp htLeM
        exact Nat.floor_le_of_le h1
      let idx : ℕ := j0 - Dmax - 2
      have hIdxLt : idx < m + 2 := by omega
      let i0 : Fin (m + 2) := ⟨idx, hIdxLt⟩
      have hLowQ := hpQ.1 i0 i0.isLt
      simp only [EReal.coe_zero, sub_zero, hScaleEq] at hLowQ
      let rIdx : ℕ := idx + 1 + d idx
      have hrIdxLe : rIdx ≤ j0 := by
        have hdi : d idx ≤ Dmax := hdLe i0
        have hIdxEq : idx = j0 - Dmax - 2 := rfl
        change idx + 1 + d idx ≤ j0
        omega
      have hrIdxLeN : rIdx ≤ m + 2 := hrIdxLe.trans hj0Le
      have hrIdxPos : 1 ≤ rIdx := by dsimp only [rIdx]; omega
      have hClassEq : finiteClassicalLocation ν (m + 2) ((idx : ℤ) + 1 + (d idx : ℤ)) =
          (upperTailQuantile (fun s => ν.real (Ici s)) (((rIdx : ℝ) - 1 / 2) / (k : ℝ)) : EReal) := by
        have hIntEq : (idx : ℤ) + 1 + (d idx : ℤ) = (rIdx : ℤ) := by dsimp only [rIdx]; omega
        rw [hIntEq, finiteClassicalLocation, if_neg (by omega), if_neg (by omega)]
        congr 2; exact_mod_cast hRankFormula rIdx
      rw [hClassEq] at hLowQ
      have hLowReal : upperTailQuantile (fun s => ν.real (Ici s)) (((rIdx : ℝ) - 1 / 2) / (k : ℝ)) ≤ x i0 :=
        EReal.coe_le_coe_iff.mp hLowQ
      have hzLeX : z ≤ x i0 := by
        by_contra! hLt
        have hrPos : 0 < ((rIdx : ℝ) - 1 / 2) / (k : ℝ) := by
          have : (1 : ℝ) ≤ (rIdx : ℝ) := by exact_mod_cast hrIdxPos
          exact div_pos (by linarith only [this]) hkR
        have hBad := hQuantLe hrPos (hLowReal.trans hLt.le)
        have hLeT : ((rIdx : ℝ) - 1 / 2) / (k : ℝ) ≤ t_val := by
          have h1 : (rIdx : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast hrIdxLe
          have h2 : (j0 : ℝ) ≤ t_val * (k : ℝ) := Nat.floor_le (by positivity)
          exact (div_le_iff₀ hkR).mpr (by linarith only [h1, h2])
        linarith only [hBad, hLeT]
      have hEmpGe := tallEmpiricalTail_lower (k := k) hxAnti i0 hzLeX
      have hj0Gt : t_val * (k : ℝ) - 1 < (j0 : ℝ) := by
        have := Nat.lt_floor_add_one (t_val * (k : ℝ)); linarith only [this]
      have hIdxReal : ((idx : ℝ) + 1) = (j0 : ℝ) - (Dmax : ℝ) - 1 := by
        have hNat : idx + 1 + Dmax + 1 = j0 := by dsimp only [idx]; omega
        have hCast : ((idx + 1 + Dmax + 1 : ℕ) : ℝ) = (j0 : ℝ) := by exact_mod_cast hNat
        push_cast at hCast; linarith only [hCast]
      have hLowBnd : t_val - ε ≤ ((idx : ℝ) + 1) / (k : ℝ) := by
        rw [hIdxReal]
        have h1 : ((Dmax : ℝ) + 2) / (k : ℝ) ≤ ε := hDε
        have h2 : (t_val * (k : ℝ) - 1 - (Dmax : ℝ) - 1) / (k : ℝ) =
            t_val - ((Dmax : ℝ) + 2) / (k : ℝ) := by field_simp [hkR.ne']; ring
        have h3 : (t_val * (k : ℝ) - 1 - (Dmax : ℝ) - 1) / (k : ℝ) ≤
            ((j0 : ℝ) - (Dmax : ℝ) - 1) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hj0Gt]) hkR.le
        linarith only [h1, h2, h3]
      exact hLowBnd.trans hEmpGe
  · -- Upper bound: `tallEmpiricalTail k x z ≤ ν.real (Ici (z - ε)) + ε`
    by_cases hAllSmall : ∀ i : Fin (m + 2), i.val < Dmax + 1 ∨ x i < z
    · have hSub : (Finset.univ.filter fun i : Fin (m + 2) => z ≤ x i) ⊆
          (Finset.univ.filter fun i : Fin (m + 2) => i.val < Dmax + 1) := by
        intro i hi
        have hzx := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hAllSmall i with hLt | hBad
        · exact hLt
        · exact absurd hzx (not_le.mpr hBad)
      have hCard : (Finset.univ.filter fun i : Fin (m + 2) => z ≤ x i).card ≤ Dmax + 1 := by
        refine (Finset.card_le_card hSub).trans ?_
        have hLe : (Finset.univ.filter fun i : Fin (m + 2) => i.val < Dmax + 1).card ≤
            (Finset.range (Dmax + 1)).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun i hi =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => Fin.ext h)
        rwa [Finset.card_range] at hLe
      have hTailLe : tallEmpiricalTail k x z ≤ ((Dmax : ℝ) + 1) / (k : ℝ) := by
        unfold tallEmpiricalTail
        exact div_le_div_of_nonneg_right (by exact_mod_cast hCard) hkR.le
      have hNN : 0 ≤ ν.real (Ici (z - ε)) := ENNReal.toReal_nonneg
      have hStep : ((Dmax : ℝ) + 1) / (k : ℝ) ≤ ((Dmax : ℝ) + 2) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hkR.le
      linarith only [hTailLe, hStep, hDε, hNN]
    · push_neg at hAllSmall
      let S_idx := Finset.univ.filter fun i : Fin (m + 2) => z ≤ x i
      have hSNonempty : S_idx.Nonempty := by
        obtain ⟨i, _, hi⟩ := hAllSmall
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let iMax : Fin (m + 2) := S_idx.max' hSNonempty
      have hiMaxMem : z ≤ x iMax := (Finset.mem_filter.mp (Finset.max'_mem S_idx hSNonempty)).2
      have hiMaxGe : Dmax + 1 ≤ iMax.val := by
        obtain ⟨i, hiD, hix⟩ := hAllSmall
        have hiMem : i ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩
        exact hiD.trans (Finset.le_max' S_idx i hiMem)
      have hCardLe : S_idx.card ≤ iMax.val + 1 := by
        have hSub : S_idx ⊆ Finset.univ.filter fun i : Fin (m + 2) => i.val < iMax.val + 1 := by
          intro i hi
          have hLe : i ≤ iMax := Finset.le_max' S_idx i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hLe⟩
        refine (Finset.card_le_card hSub).trans ?_
        have hLe : (Finset.univ.filter fun i : Fin (m + 2) => i.val < iMax.val + 1).card ≤
            (Finset.range (iMax.val + 1)).card :=
          Finset.card_le_card_of_injOn Fin.val
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
        rwa [Finset.card_range] at hLe
      have hUpQ := hpQ.2 iMax iMax.isLt
      simp only [EReal.coe_zero, add_zero, hScaleEq] at hUpQ
      let rIdx : ℕ := iMax.val + 1 - d iMax.val
      have hrIdxPos : 1 ≤ rIdx := by
        have := hdLe iMax; dsimp only [rIdx]; omega
      have hrIdxLeN : rIdx ≤ m + 2 := by dsimp only [rIdx]; omega
      have hClassEq : finiteClassicalLocation ν (m + 2) ((iMax.val : ℤ) + 1 - (d iMax.val : ℤ)) =
          (upperTailQuantile (fun s => ν.real (Ici s)) (((rIdx : ℝ) - 1 / 2) / (k : ℝ)) : EReal) := by
        have := hdLe iMax
        have hIntEq : (iMax.val : ℤ) + 1 - (d iMax.val : ℤ) = (rIdx : ℤ) := by dsimp only [rIdx]; omega
        rw [hIntEq, finiteClassicalLocation, if_neg (by omega), if_neg (by omega)]
        congr 2; exact_mod_cast hRankFormula rIdx
      rw [hClassEq] at hUpQ
      have hUpReal : z ≤ upperTailQuantile (fun s => ν.real (Ici s)) (((rIdx : ℝ) - 1 / 2) / (k : ℝ)) :=
        hiMaxMem.trans (EReal.coe_le_coe_iff.mp hUpQ)
      have hrPos : 0 < ((rIdx : ℝ) - 1 / 2) / (k : ℝ) := by
        have : (1 : ℝ) ≤ (rIdx : ℝ) := by exact_mod_cast hrIdxPos
        exact div_pos (by linarith only [this]) hkR
      have hrLtM : ((rIdx : ℝ) - 1 / 2) / (k : ℝ) < ν.real univ := by
        rw [hMass]
        apply div_lt_div_of_pos_right _ hkR
        have : (rIdx : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hrIdxLeN
        linarith only [this]
      have hNuGe := hQuantGe hrPos hrLtM hUpReal
      have hTailLe : tallEmpiricalTail k x z ≤ ((iMax.val : ℝ) + 1) / (k : ℝ) := by
        unfold tallEmpiricalTail
        exact div_le_div_of_nonneg_right (by exact_mod_cast hCardLe) hkR.le
      have hGap : ((iMax.val : ℝ) + 1) - ((rIdx : ℝ) - 1 / 2) ≤ (Dmax : ℝ) + 2 := by
        have hd := hdLe iMax
        have hNat : rIdx + d iMax.val = iMax.val + 1 := by dsimp only [rIdx]; omega
        have hCast : (rIdx : ℝ) + (d iMax.val : ℝ) = (iMax.val : ℝ) + 1 := by exact_mod_cast hNat
        have hdCast : (d iMax.val : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hd
        linarith only [hCast, hdCast]
      have hDivGap : ((iMax.val : ℝ) + 1) / (k : ℝ) - ((rIdx : ℝ) - 1 / 2) / (k : ℝ) ≤ ε := by
        rw [← sub_div]
        exact (div_le_div_of_nonneg_right hGap hkR.le).trans hDε
      linarith only [hTailLe, hNuGe, hDivGap]

set_option maxHeartbeats 1200000 in
/-- Deterministic Lipschitz compactly supported interior approximation measures
at every `τ ∈ [δ, 1 - δ]` directly from `exists_freeBridgeCorollary113_unconditional_at_paper_times`,
translated back from the centered coordinates. -/
theorem exists_tallBridge_interior_lipschitz_measures {L U δ : ℝ} {G H : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H) :
    ∃ (C_lip R_sup : ℝ) (K₀ : ℕ), 0 < C_lip ∧ 0 < R_sup ∧ 4 ≤ K₀ ∧
      ∀ (k : ℕ), K₀ ≤ k → ∀ (n : ℕ), k ≤ n → (n : ℝ) = L ^ (3 / 2 : ℝ) * (k : ℝ) →
        ∀ (τ : UnitTime), δ ≤ (τ : ℝ) → (τ : ℝ) ≤ 1 - δ →
          ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
            ν univ = ENNReal.ofReal (L ^ (3 / 2 : ℝ)) ∧
            (∀ x y : ℝ, x ≤ y → ν.real (Ici x) - ν.real (Ici y) ≤ C_lip * (y - x)) ∧
            ν (Icc (-R_sup) R_sup)ᶜ = 0 ∧
            ∀ (ε : ℝ), 0 < ε →
              ((⌈(10 : ℝ) * Real.log (n : ℝ) * Real.sqrt (n : ℝ)⌉₊ : ℝ) + 2) / (k : ℝ) ≤ ε →
              (freeOrderedBridgeMeasure
                (tallFixedBridgeEndpoint G k n) (tallFixedBridgeEndpoint H k n)).real
                {p : BridgeFamily n | p ∈ freeBridgeOrdered n ∧
                  TallTailApprox ε (tallEmpiricalTail k (fun i => p i τ / tallBridgeHeightScale k))
                    (fun z => ν.real (Ici z))}ᶜ ≤
                Real.exp (-(100 / 96 : ℝ) * Real.log (n : ℝ) ^ 2) := by
  let M := L ^ (3 / 2 : ℝ)
  have hM1 : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  let W := tallRectangleCenterBound U (U * L)
  let B₀ := max 5 (W + 1)
  let B := max B₀ (δ⁻¹ + 1) + 1
  have hB5 : 5 ≤ B := by
    have h1 : (5 : ℝ) ≤ B₀ := le_max_left _ _
    have h2 : B₀ ≤ max B₀ (δ⁻¹ + 1) := le_max_left _ _
    dsimp only [B]; linarith only [h1, h2]
  have hB_ge_B0 : B₀ + 1 ≤ B := by
    have h2 : B₀ ≤ max B₀ (δ⁻¹ + 1) := le_max_left _ _
    dsimp only [B]; linarith only [h2]
  have hBInv_le : B⁻¹ ≤ δ := by
    have h1 : δ⁻¹ ≤ B := by
      have := le_max_right B₀ (δ⁻¹ + 1); dsimp only [B]; linarith only [this]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ0) h1
  obtain ⟨R, hR2, K_cor, hKcor, hCor⟩ :=
    exists_freeBridgeCorollary113_unconditional_at_paper_times
      (Dpoly := 2) (C := 10) (B := B) (by norm_num) (by norm_num) hB5
  have hR0 : 0 < R := by linarith only [hR2]
  let R_top : ℝ := U * L + U + 1
  have hRtop0 : 0 < R_top := by
    have : 0 ≤ U * L := mul_nonneg hU (by linarith only [hL])
    dsimp only [R_top]; linarith only [this, hU]
  let R_sup : ℝ := R * L + R * L ^ (3 / 4 : ℝ) + R_top + 1
  let C_lip : ℝ := R * (max 1 (R * L)) ^ (3 / 4 : ℝ) + 1
  let K₀ : ℕ := max (max K_cor 4) (⌈M⌉₊ + 1)
  refine ⟨C_lip, R_sup, K₀, by positivity, by positivity,
    (le_max_right K_cor 4).trans (le_max_left _ _), ?_⟩
  intro k hk n hkn hRatio τ hτLo hτHi
  have hkCor : K_cor ≤ k := ((le_max_left K_cor 4).trans (le_max_left _ _)).trans hk
  have hk4 : 4 ≤ k := ((le_max_right K_cor 4).trans (le_max_left _ _)).trans hk
  have hkM : M ≤ (k : ℝ) := by
    have h1 : ⌈M⌉₊ ≤ k := (Nat.le_succ _).trans ((le_max_right _ _).trans hk)
    exact (Nat.le_ceil M).trans (by exact_mod_cast h1)
  have hkPos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hS : 0 < tallBridgeHeightScale k := tallBridgeHeightScale_pos hkPos
  have hS_eq : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq hS.le, tallBridgeHeightScale_sq hkPos]
  have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkR.ne').mpr hRatio
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hPoly : ((m + 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ (2 : ℝ) := by
    rw [hRatio, Real.rpow_two]; nlinarith only [hkM, hkR]
  have hLleN : L ≤ ((m + 2 : ℕ) : ℝ) := by
    have hLM : L ≤ M := by
      have : L ^ (1 : ℝ) ≤ L ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      simpa using this
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkPos
    rw [hRatio]; nlinarith only [hLM, hk1, hM0]
  -- Center `G` and `H`
  obtain ⟨hG0Prof, hG0Bnd, hG0Zero⟩ := tallRectangleEndpointProfile_centered_bounds hL hU hG
  obtain ⟨hH0Prof, hH0Bnd, hH0Zero⟩ := tallRectangleEndpointProfile_centered_bounds hL hU hH
  let G0 : ℝ → ℝ := fun r => G r - G 0
  let H0 : ℝ → ℝ := fun r => H r - H 0
  let x0 := tallFixedBridgeEndpoint G0 k (m + 2)
  let y0 := tallFixedBridgeEndpoint H0 k (m + 2)
  have hx0Strict : StrictAnti x0 := fun _ _ hij =>
    mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hG0Prof.2.1 hij) hS
  have hy0Strict : StrictAnti y0 := fun _ _ hij =>
    mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hH0Prof.2.1 hij) hS
  have hScaleMul (J : ℝ → ℝ) (i : Fin (m + 2)) :
      (k : ℝ) ^ (-(1 / 2 : ℝ)) * tallFixedBridgeEndpoint J k (m + 2) i =
        tallRankReferenceSample J k (m + 2) i := by
    unfold tallFixedBridgeEndpoint
    rw [hS_eq, Real.rpow_neg hkR.le, ← Real.sqrt_eq_rpow, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hkR).ne', one_mul]
  have hEndBnd (i : Fin (m + 2)) :
      (k : ℝ) ^ (-(1 / 2 : ℝ)) * x0 i ∈ Icc
        (-B - B * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ))
        (B - (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B) ∧
      (k : ℝ) ^ (-(1 / 2 : ℝ)) * y0 i ∈ Icc
        (-B - B * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ))
        (B - (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B) := by
    have hOneSide {J : ℝ → ℝ}
        (hJB : ∀ r ∈ Icc (0 : ℝ) M, J r ∈ Icc (-B₀ - B₀ * r ^ (2 / 3 : ℝ)) (B₀ - r ^ (2 / 3 : ℝ) / B₀)) :
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * tallFixedBridgeEndpoint J k (m + 2) i ∈ Icc
          (-B - B * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ))
          (B - (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B) := by
      rw [hScaleMul]
      let r := tallRectangleRank k i.val
      have hr : r ∈ Icc (0 : ℝ) M := by rw [← hMass]; exact tallRectangleRank_mem i
      have hJr := hJB r hr
      have hrk : r / (k : ℝ) ≤ 1 := (div_le_one hkR).mpr (hr.2.trans hkM)
      have hrk0 : 0 ≤ r / (k : ℝ) := div_nonneg hr.1 hkR.le
      have hB0pos : 0 < B₀ := lt_of_lt_of_le (by norm_num) (le_max_left 5 (W + 1))
      have hBpos : 0 < B := by linarith only [hB5]
      have hPowNN : 0 ≤ r ^ (2 / 3 : ℝ) := Real.rpow_nonneg hr.1 _
      have hInvLe : r ^ (2 / 3 : ℝ) / B ≤ r ^ (2 / 3 : ℝ) / B₀ :=
        div_le_div_of_nonneg_left hPowNN hB0pos (by linarith only [hB_ge_B0])
      change J r - r / (k : ℝ) ∈ Icc (-B - B * r ^ (2 / 3 : ℝ)) (B - r ^ (2 / 3 : ℝ) / B)
      refine ⟨?_, ?_⟩
      · nlinarith only [hJr.1, hrk, hB_ge_B0, hPowNN]
      · linarith only [hJr.2, hrk0, hB_ge_B0, hInvLe]
    exact ⟨hOneSide hG0Bnd, hOneSide hH0Bnd⟩
  have hTopZero : (k : ℝ) ^ (-(1 / 2 : ℝ)) * x0 0 ≤ 0 ∧ (k : ℝ) ^ (-(1 / 2 : ℝ)) * y0 0 ≤ 0 := by
    have hOne {J : ℝ → ℝ} (hJAnti : AntitoneOn J (Icc 0 M)) (hJ0 : J 0 = 0) :
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * tallFixedBridgeEndpoint J k (m + 2) 0 ≤ 0 := by
      rw [hScaleMul]; unfold tallRankReferenceSample
      have hr : tallRectangleRank k (0 : Fin (m + 2)).val ∈ Icc (0 : ℝ) M := by
        rw [← hMass]; exact tallRectangleRank_mem 0
      have h1 : J (tallRectangleRank k (0 : Fin (m + 2)).val) ≤ J 0 :=
        hJAnti ⟨le_rfl, hM0.le⟩ hr hr.1
      rw [hJ0] at h1
      have h2 : 0 ≤ tallRectangleRank k (0 : Fin (m + 2)).val / (k : ℝ) :=
        div_nonneg hr.1 hkR.le
      linarith only [h1, h2]
    exact ⟨hOne hG0Prof.2.1 hG0Zero, hOne hH0Prof.2.1 hH0Zero⟩
  have hτ0 : 0 < (τ : ℝ) := lt_of_lt_of_le hδ0 hτLo
  have hτ1 : (τ : ℝ) < 1 := lt_of_le_of_lt hτHi (by linarith only [hδ0])
  obtain ⟨ν0, r0, hr0Int, hν0Dens, hν0Fin, hν0Mass, hr0Bnd, hr0Supp, _, _, _, hQProb⟩ :=
    hCor k hkCor m hkn hPoly L hL hLleN hMass 3 le_rfl hx0Strict hy0Strict hEndBnd hTopZero
      τ hτ0 hτ1 (hBInv_le.trans hτLo) (hτHi.trans (by linarith only [hBInv_le]))
  -- Shift `ν0` back by `c_τ := unitChord (G 0) (H 0) τ`
  let cτ : ℝ := unitChord (G 0) (H 0) τ
  let ν : Measure ℝ := ν0.map (fun z => z + cτ)
  have hShiftM : Measurable (fun z : ℝ => z + cτ) := measurable_id.add_const cτ
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hν0Univ : ν0 univ = ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν0 univ)]
    exact congrArg ENNReal.ofReal (hν0Mass.trans hMass)
  have hνUniv : ν univ = ENNReal.ofReal M := by
    rw [Measure.map_apply hShiftM MeasurableSet.univ, preimage_univ, hν0Univ]
  have hCτAbs : |cτ| ≤ R_top := by
    have h0Mem : (0 : ℝ) ∈ Icc (0 : ℝ) M := ⟨le_rfl, hM0.le⟩
    have hUL : 0 ≤ U * L := mul_nonneg hU (by linarith only [hL])
    have hG0Abs : |G 0| ≤ R_top := by
      rw [abs_le]; have h := hG.2.2.1 0 h0Mem; dsimp only [R_top]
      exact ⟨by linarith only [h.1, hU], by linarith only [h.2, hUL]⟩
    have hH0Abs : |H 0| ≤ R_top := by
      rw [abs_le]; have h := hH.2.2.1 0 h0Mem; dsimp only [R_top]
      exact ⟨by linarith only [h.1, hU], by linarith only [h.2, hUL]⟩
    dsimp only [cτ]
    rw [show unitChord (G 0) (H 0) τ = (1 - (τ : ℝ)) * G 0 + (τ : ℝ) * H 0 by rw [unitChord_apply]; ring]
    have h1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.property.2
    have h2 : 0 ≤ (τ : ℝ) := τ.property.1
    calc |(1 - (τ : ℝ)) * G 0 + (τ : ℝ) * H 0|
        ≤ |(1 - (τ : ℝ)) * G 0| + |(τ : ℝ) * H 0| := abs_add_le _ _
      _ = (1 - (τ : ℝ)) * |G 0| + (τ : ℝ) * |H 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (1 - (τ : ℝ)) * R_top + (τ : ℝ) * R_top :=
          add_le_add (mul_le_mul_of_nonneg_left hG0Abs h1) (mul_le_mul_of_nonneg_left hH0Abs h2)
      _ = R_top := by ring
  -- Lipschitz bound on `ν.real (Ici ·)`
  have hLip (x y : ℝ) (hxy : x ≤ y) : ν.real (Ici x) - ν.real (Ici y) ≤ C_lip * (y - x) := by
    have hPre (z : ℝ) : (fun u : ℝ => u + cτ) ⁻¹' Ici z = Ici (z - cτ) := by
      ext u; simp [sub_le_iff_le_add]
    have hEq (z : ℝ) : ν.real (Ici z) = ν0.real (Ici (z - cτ)) := by
      rw [measureReal_def, Measure.map_apply hShiftM measurableSet_Ici, hPre]; rfl
    rw [hEq x, hEq y]
    have hDiff : ν0.real (Ici (x - cτ)) - ν0.real (Ici (y - cτ)) = ν0.real (Ico (x - cτ) (y - cτ)) := by
      have hDisj : Disjoint (Ico (x - cτ) (y - cτ)) (Ici (y - cτ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => (not_le.mpr h1.2) h2
      have hU : Ico (x - cτ) (y - cτ) ∪ Ici (y - cτ) = Ici (x - cτ) :=
        Set.Ico_union_Ici_eq_Ici (by linarith only [hxy])
      rw [← hU, measureReal_union hDisj measurableSet_Ici]
      ring
    rw [hDiff, measureReal_def, hν0Dens, withDensity_apply _ measurableSet_Ico]
    have hr0Le : ∀ q : ℝ, ENNReal.ofReal (r0 q) ≤ ENNReal.ofReal C_lip := fun q => by
      apply ENNReal.ofReal_le_ofReal
      by_cases hIn : q ∈ Icc (-R * L) (R * L ^ (3 / 4 : ℝ))
      · have h1 := (hr0Bnd q).2
        have hNeg : -q ≤ R * L := by linarith only [hIn.1]
        have hMax : max 1 (-q) ≤ max 1 (R * L) := max_le_max le_rfl hNeg
        have hPow : (max 1 (-q)) ^ (3 / 4 : ℝ) ≤ (max 1 (R * L)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hMax (by norm_num)
        have hMul : R * (max 1 (-q)) ^ (3 / 4 : ℝ) ≤ R * (max 1 (R * L)) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hPow hR0.le
        dsimp only [C_lip]; linarith only [h1, hMul]
      · rw [hr0Supp q hIn]; positivity
    have hLint : (∫⁻ q in Ico (x - cτ) (y - cτ), ENNReal.ofReal (r0 q)) ≤
        ENNReal.ofReal C_lip * volume (Ico (x - cτ) (y - cτ)) := by
      calc (∫⁻ q in Ico (x - cτ) (y - cτ), ENNReal.ofReal (r0 q))
          ≤ ∫⁻ _ in Ico (x - cτ) (y - cτ), ENNReal.ofReal C_lip := setLIntegral_mono' measurableSet_Ico
            fun q _ => hr0Le q
        _ = ENNReal.ofReal C_lip * volume (Ico (x - cτ) (y - cτ)) := by
            rw [setLIntegral_const]
    rw [Real.volume_Ico, show (y - cτ) - (x - cτ) = y - x by ring,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C_lip)] at hLint
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLint).trans
      (by rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hxy))])
  -- Compact support of `ν` in `Icc (-R_sup) R_sup`
  have hSupp : ν (Icc (-R_sup) R_sup)ᶜ = 0 := by
    rw [Measure.map_apply hShiftM measurableSet_Icc.compl, hν0Dens,
      withDensity_apply _ (hShiftM measurableSet_Icc.compl)]
    refine (setLIntegral_eq_zero_iff' (hShiftM measurableSet_Icc.compl)
      (hr0Int.aemeasurable.ennreal_ofReal).restrict).mpr ?_
    refine ae_of_all _ fun q hq => ?_
    have hOut : q ∉ Icc (-R * L) (R * L ^ (3 / 4 : ℝ)) := by
      intro hIn
      apply hq
      have hAbs := abs_le.mp hCτAbs
      have hRL0 : 0 ≤ R * L := by positivity
      have hRL34 : 0 ≤ R * L ^ (3 / 4 : ℝ) := by positivity
      refine ⟨?_, ?_⟩ <;> dsimp only [R_sup]
      · linarith only [hIn.1, hAbs.1, hRL34]
      · linarith only [hIn.2, hAbs.2, hRL0]
    simp [hr0Supp q hOut]
  refine ⟨ν, inferInstance, hνUniv, hLip, hSupp, ?_⟩
  -- Transfer probability bound via `freeOrderedBridgeMeasure_map_chordShift`
  intro ε hε hDε
  let Dmax : ℕ := ⌈(10 : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ)⌉₊
  let d (j : ℕ) : ℕ := ⌈(10 : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) * Real.sqrt (max ((j : ℝ) + 1) (k : ℝ))⌉₊
  have hdLe (i : Fin (m + 2)) : d i.val ≤ Dmax := by
    apply Nat.ceil_mono
    have hLog0 : 0 ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 2 by omega))
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (mul_nonneg (by norm_num) hLog0)
    exact max_le (by exact_mod_cast i.isLt) (by exact_mod_cast hkn)
  let S := tallBridgeHeightScale k
  let shift := unitBlockChordShift (n := m + 2) (unitChord (S * G 0) (S * H 0))
  let invShift := unitBlockChordShift (n := m + 2) (unitChord (-(S * G 0)) (-(S * H 0)))
  have hShiftMeas : Measurable shift := (continuous_unitBlockChordShift _).measurable
  have hInvMeas : Measurable invShift := (continuous_unitBlockChordShift _).measurable
  have hMapLaw : (freeOrderedBridgeMeasure x0 y0).map shift =
      freeOrderedBridgeMeasure (tallFixedBridgeEndpoint G k (m + 2)) (tallFixedBridgeEndpoint H k (m + 2)) := by
    have hEqG : tallFixedBridgeEndpoint G k (m + 2) = fun i => x0 i + S * G 0 := by
      have h1 := tallFixedBridgeEndpoint_translate (G := G0) (k := k) (n := m + 2) (G 0)
      simpa only [G0, sub_add_cancel, S, x0] using h1
    have hEqH : tallFixedBridgeEndpoint H k (m + 2) = fun i => y0 i + S * H 0 := by
      have h1 := tallFixedBridgeEndpoint_translate (G := H0) (k := k) (n := m + 2) (H 0)
      simpa only [H0, sub_add_cancel, S, y0] using h1
    rw [hEqG, hEqH]
    exact freeOrderedBridgeMeasure_map_chordShift x0 y0 (S * G 0) (S * H 0)
  let Target : Set (BridgeFamily (m + 2)) :=
    {p | p ∈ freeBridgeOrdered (m + 2) ∧
      TallTailApprox ε (tallEmpiricalTail k (fun i => p i τ / S)) (fun z => ν.real (Ici z))}
  let Q0 := finiteBridgeQuantileEvent (m + 1) (m + 2) τ ((k : ℝ) ^ (-(1 / 2 : ℝ)))
    (finiteClassicalLocation ν0 (m + 2)) d 0
  have hQ0Meas : MeasurableSet Q0 := (isClosed_finiteBridgeQuantileEvent ..).measurableSet
  have hSub : Q0 ∩ freeBridgeOrdered (m + 2) ⊆ shift ⁻¹' Target := by
    rintro p ⟨hpQ, hpOrd⟩
    have hOrd' : shift p ∈ freeBridgeOrdered (m + 2) := by
      change p ∈ shift ⁻¹' freeBridgeOrdered (m + 2)
      rwa [freeBridgeOrdered_chordShift_preimage]
    refine ⟨hOrd', ?_⟩
    have hkPos : 0 < k := by omega
    have hBase := tallTailApprox_of_finiteBridgeQuantileEvent hkPos hε hν0Mass hdLe hDε hpOrd hpQ
    have hVal : (fun i => shift p i τ / S) = fun i => p i τ / S + cτ := by
      funext i
      change (p i τ + unitChord (S * G 0) (S * H 0) τ) / S = p i τ / S + unitChord (G 0) (H 0) τ
      simp only [unitChord_apply]; dsimp only [S]; field_simp [hS.ne']
    rw [hVal]
    intro z
    rw [tallEmpiricalTail_translate]
    have hPre (w : ℝ) : ν.real (Ici w) = ν0.real (Ici (w - cτ)) := by
      rw [measureReal_def, Measure.map_apply hShiftM measurableSet_Ici]
      have : (fun u : ℝ => u + cτ) ⁻¹' Ici w = Ici (w - cτ) := by ext u; simp [sub_le_iff_le_add]
      rw [this]; rfl
    dsimp only
    rw [hPre (z + ε), hPre (z - ε), show z + ε - cτ = (z - cτ) + ε by ring,
      show z - ε - cτ = (z - cτ) - ε by ring]
    exact hBase (z - cτ)
  have hTargetMeas : MeasurableSet Target :=
    (measurableSet_freeBridgeOrdered (m + 2)).inter
      (((isClosed_tallEmpiricalTailApprox k ε ν (measure_ne_top ν univ)).preimage
        (continuous_pi fun i => ((continuous_eval_const τ).comp (continuous_apply i)).div_const S)).measurableSet)
  rw [← hMapLaw, measureReal_def, Measure.map_apply hShiftMeas hTargetMeas.compl]
  have hMono : (freeOrderedBridgeMeasure x0 y0) (shift ⁻¹' Targetᶜ) ≤
      (freeOrderedBridgeMeasure x0 y0) (Q0 ∩ freeBridgeOrdered (m + 2))ᶜ :=
    measure_mono (compl_subset_compl.mpr hSub)
  have hEqOrd : (freeOrderedBridgeMeasure x0 y0).real (Q0 ∩ freeBridgeOrdered (m + 2))ᶜ =
      (freeOrderedBridgeMeasure x0 y0).real Q0ᶜ :=
    freeOrderedBridgeMeasure_real_compl_ordered x0 y0 hQ0Meas
  haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure x0 y0) :=
    freeOrderedBridgeMeasure_isProbability hx0Strict hy0Strict
  calc ((freeOrderedBridgeMeasure x0 y0) (shift ⁻¹' Targetᶜ)).toReal
      ≤ ((freeOrderedBridgeMeasure x0 y0) (Q0 ∩ freeBridgeOrdered (m + 2))ᶜ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hMono
    _ = (freeOrderedBridgeMeasure x0 y0).real Q0ᶜ := hEqOrd
    _ ≤ (ENNReal.ofReal (Real.exp (-((10 : ℝ) ^ 2 / 96) * Real.log ((m + 2 : ℕ) : ℝ) ^ 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hQProb
    _ = Real.exp (-(100 / 96 : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) ^ 2) := by
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]; norm_num

/-! ### Part 3: Measure reconstruction from a Lipschitz antitone tail and weak continuity -/

/-- Reconstruct a finite compactly supported measure with bounded density `0 ≤ ρ ≤ C`
from any `C`-Lipschitz antitone tail function `T : ℝ → [0, M]`. -/
theorem measure_of_lipschitz_antitone_tail {M R C : ℝ} {T : ℝ → ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hAnti : Antitone T)
    (hLip : ∀ x y : ℝ, x ≤ y → T x - T y ≤ C * (y - x))
    (hLeft : ∀ x : ℝ, x ≤ -R → T x = M)
    (hRight : ∀ x : ℝ, R ≤ x → T x = 0) :
    ∃ (μ : Measure ℝ) (ρ : ℝ → ℝ),
      IsFiniteMeasure μ ∧
      μ univ = ENNReal.ofReal M ∧
      (∀ z : ℝ, μ.real (Ici z) = T z) ∧
      μ (Icc (-R) R)ᶜ = 0 ∧
      Integrable ρ volume ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
      (∀ x : ℝ, 0 ≤ ρ x ∧ ρ x ≤ C) := by
  have hTCont : Continuous T := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (C + 1), div_pos hε (by linarith only [hC]), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hAnti hxy))]
      have h1 := hLip x y hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy
      have h2 := mul_le_mul_of_nonneg_left hy.le hC
      have h3 : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hC])]; nlinarith only [hε, hC]
      linarith only [h1, h2, h3]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hAnti hyx))]
      have h1 := hLip y x hyx
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy
      have h2 := mul_le_mul_of_nonneg_left hy.le hC
      have h3 : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hC])]; nlinarith only [hε, hC]
      linarith only [h1, h2, h3]
  let f : StieltjesFunction ℝ :=
    { toFun := fun x => M - T x
      mono' := fun _ _ h => sub_le_sub_left (hAnti h) M
      right_continuous' := fun x => (continuous_const.sub hTCont).continuousWithinAt }
  have hfBot : Tendsto f atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-R)] with x hx
    change 0 = M - T x; rw [hLeft x hx, sub_self]
  have hfTop : Tendsto f atTop (𝓝 M) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with x hx
    change M = M - T x; rw [hRight x hx, sub_zero]
  let μ : Measure ℝ := f.measure
  haveI : IsFiniteMeasure μ := f.isFiniteMeasure hfBot hfTop
  have hUniv : μ univ = ENNReal.ofReal M := by
    simpa only [sub_zero] using f.measure_univ hfBot hfTop
  have hfCont : Continuous f := continuous_const.sub hTCont
  have hLeftLim (z : ℝ) : Function.leftLim f z = f z :=
    leftLim_eq_of_tendsto (hfCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hTail (z : ℝ) : μ.real (Ici z) = T z := by
    have hTzNN : 0 ≤ T z := by
      have h1 : T (max z R) = 0 := hRight _ (le_max_right _ _)
      have h2 : T (max z R) ≤ T z := hAnti (le_max_left _ _)
      linarith only [h1, h2]
    rw [measureReal_def, f.measure_Ici hfTop z, hLeftLim]
    change (ENNReal.ofReal (M - (M - T z))).toReal = T z
    rw [sub_sub_cancel, ENNReal.toReal_ofReal hTzNN]
  have hSupp : μ (Icc (-R) R)ᶜ = 0 := by
    have hEq : (Icc (-R) R)ᶜ = Iio (-R) ∪ Ioi R := by
      ext x; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
    rw [hEq]
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    have hLimL : Function.leftLim f (-R) = 0 := by
      rw [hLeftLim]
      change M - T (-R) = 0; rw [hLeft (-R) le_rfl, sub_self]
    have h1 : μ (Iio (-R)) = 0 := by rw [f.measure_Iio hfBot (-R), hLimL, sub_self, ENNReal.ofReal_zero]
    have h2 : μ (Ioi R) = 0 := by
      rw [f.measure_Ioi hfTop R]; change ENNReal.ofReal (M - (M - T R)) = 0
      rw [hRight R le_rfl, sub_zero, sub_self, ENNReal.ofReal_zero]
    rw [h1, h2, add_zero]
  -- Show `μ ≤ ENNReal.ofReal C • volume` via `g(x) = C * x - f(x)`
  let g : StieltjesFunction ℝ :=
    { toFun := fun x => C * x - f x
      mono' := fun x y hxy => by
        change C * x - (M - T x) ≤ C * y - (M - T y)
        have := hLip x y hxy; linarith only [this]
      right_continuous' := fun x =>
        ((continuous_const.mul continuous_id).sub (continuous_const.sub hTCont)).continuousWithinAt }
  have hSumEq : f + g = C.toNNReal • StieltjesFunction.id := by
    ext x
    change (M - T x) + (C * x - (M - T x)) = (C.toNNReal : ℝ) * x
    rw [Real.coe_toNNReal C hC]; ring
  have hIdVol : StieltjesFunction.id.measure = volume :=
    Measure.ext_of_Ioc _ _ fun a b hab => by
      rw [StieltjesFunction.measure_Ioc, Real.volume_Ioc]; rfl
  have hLeVol : μ ≤ ENNReal.ofReal C • volume := by
    have hAdd : μ + g.measure = ENNReal.ofReal C • volume := by
      calc
        μ + g.measure = (f + g).measure := (StieltjesFunction.measure_add f g).symm
        _ = (C.toNNReal • StieltjesFunction.id).measure := by rw [hSumEq]
        _ = C.toNNReal • StieltjesFunction.id.measure := StieltjesFunction.measure_smul _ _
        _ = ENNReal.ofReal C • volume := by rw [hIdVol] <;> rfl
    rw [← hAdd]
    exact Measure.le_add_right le_rfl
  have hAC : μ ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hvol => by
    have h := hLeVol s
    rw [Measure.smul_apply, smul_eq_mul, hvol, mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  have hDensRN : volume.withDensity (μ.rnDeriv volume) = μ :=
    Measure.withDensity_rnDeriv_eq μ volume hAC
  have hRNLe : μ.rnDeriv volume ≤ᵐ[volume] fun _ => ENNReal.ofReal C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv volume) fun s _ _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (hLeVol s)
  let ρ : ℝ → ℝ := fun x => min C (μ.rnDeriv volume x).toReal
  have hρMeas : Measurable ρ :=
    measurable_const.min (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hρBnd (x : ℝ) : 0 ≤ ρ x ∧ ρ x ≤ C :=
    ⟨le_min hC ENNReal.toReal_nonneg, min_le_left _ _⟩
  have hρEqAE : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [hRNLe] with x hx
    have hFin : μ.rnDeriv volume x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
    have hToReal : (μ.rnDeriv volume x).toReal ≤ C := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
      rwa [ENNReal.toReal_ofReal hC] at this
    dsimp only [ρ]
    rw [min_eq_right hToReal, ENNReal.ofReal_toReal hFin]
  have hWithDens : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    rw [← hDensRN, withDensity_congr_ae hρEqAE.symm]
  have hρInt : Integrable ρ volume := by
    refine ⟨hρMeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (hρBnd x).1)]
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hWithDens, hUniv]
    exact ENNReal.ofReal_lt_top
  exact ⟨μ, ρ, inferInstance, hUniv, hTail, hSupp, hρInt, hWithDens, hρBnd⟩

/-- Auxiliary piecewise-linear ramp `z ↦ clamp ((z - a)/h) 0 1`. -/
private def linearRamp (a h z : ℝ) : ℝ := max 0 (min 1 ((z - a) / h))

private theorem continuous_linearRamp (a h : ℝ) : Continuous (linearRamp a h) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const h))

private theorem linearRamp_mem_Icc (a h z : ℝ) : linearRamp a h z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem linearRamp_eq_zero {a h z : ℝ} (hh : 0 < h) (hz : z ≤ a) :
    linearRamp a h z = 0 := by
  unfold linearRamp
  have h1 : (z - a) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hh.le
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private theorem linearRamp_eq_one {a h z : ℝ} (hh : 0 < h) (hz : a + h ≤ z) :
    linearRamp a h z = 1 := by
  unfold linearRamp
  have h1 : 1 ≤ (z - a) / h := (one_le_div hh).mpr (by linarith only [hz])
  rw [min_eq_left h1, max_eq_right zero_le_one]

private theorem linearRamp_eq_frac {a h z : ℝ} (hh : 0 < h) (h1 : a ≤ z) (h2 : z ≤ a + h) :
    linearRamp a h z = (z - a) / h := by
  unfold linearRamp
  have hLo : 0 ≤ (z - a) / h := div_nonneg (sub_nonneg.mpr h1) hh.le
  have hHi : (z - a) / h ≤ 1 := (div_le_one hh).mpr (by linarith only [h2])
  rw [min_eq_right hHi, max_eq_right hLo]

private theorem integral_linearRamp_eq_avg_tail {μ : Measure ℝ} [IsFiniteMeasure μ]
    (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ z, linearRamp a h z ∂μ) = h⁻¹ * ∫ u in Ioc a (a + h), μ.real (Ici u) := by
  have hPoint (z : ℝ) :
      linearRamp a h z = h⁻¹ * ∫ u in Ioc a (a + h), (Ici u).indicator (fun _ => (1 : ℝ)) z := by
    have hIndEq : (fun u : ℝ => (Ici u).indicator (fun _ => (1 : ℝ)) z) =
        (Iic z).indicator (fun _ => (1 : ℝ)) := by
      ext u; simp [Set.indicator_apply, mem_Ici, mem_Iic]
    rw [hIndEq, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    have hInter : Ioc a (a + h) ∩ Iic z = Ioc a (min (a + h) z) := by
      ext u; simp [mem_Ioc, le_min_iff, and_assoc]
    rw [hInter, measureReal_def, Real.volume_Ioc]
    rcases le_total z a with hza | haz
    · rw [linearRamp_eq_zero hh hza]
      have hSub : min (a + h) z - a ≤ 0 := by
        have := min_le_right (a + h) z; linarith only [this, hza]
      rw [ENNReal.ofReal_of_nonpos hSub, ENNReal.toReal_zero, mul_zero]
    · rcases le_total z (a + h) with hzah | hahz
      · rw [linearRamp_eq_frac hh haz hzah, min_eq_right hzah,
          ENNReal.toReal_ofReal (sub_nonneg.mpr haz), div_eq_inv_mul]
      · rw [linearRamp_eq_one hh hahz, min_eq_left hahz, add_sub_cancel_left,
          ENNReal.toReal_ofReal hh.le, inv_mul_cancel₀ hh.ne']
  simp_rw [hPoint, integral_const_mul]
  congr 1
  -- Fubini on `μ × (volume.restrict (Ioc a (a + h)))`
  let νI : Measure ℝ := volume.restrict (Ioc a (a + h))
  haveI : IsFiniteMeasure νI := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let g' (z u : ℝ) : ℝ := (Ici u).indicator (fun _ => (1 : ℝ)) z
  have hgMeas : Measurable (Function.uncurry g') := by
    have hSet : {p : ℝ × ℝ | p.2 ≤ p.1} = {p : ℝ × ℝ | p.2 - p.1 ≤ 0} := by
      ext p; simp [sub_nonpos]
    have hMeasS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := by
      rw [hSet]; exact measurableSet_le (measurable_snd.sub measurable_fst) measurable_const
    have hEq : Function.uncurry g' = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) := by
      ext ⟨z, u⟩; simp [g', Set.indicator_apply, mem_Ici]
    rw [hEq]; exact measurable_const.indicator hMeasS
  have hgInt : Integrable (Function.uncurry g') (μ.prod νI) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hgMeas.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry, g']; rw [Real.norm_eq_abs]
    by_cases hp : p.1 ∈ Ici p.2 <;> simp [hp]
  have hSwap := integral_integral_swap (μ := μ) (ν := νI) hgInt
  change (∫ z, ∫ u, g' z u ∂νI ∂μ) = ∫ u, μ.real (Ici u) ∂νI
  rw [hSwap]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only [g']
  rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]

private theorem abs_integral_linearRamp_sub_le {μ ν : Measure ℝ} {M η a h : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) (hh : 0 < h)
    (hμTot : μ univ = ENNReal.ofReal M) (hνTot : ν univ = ENNReal.ofReal M)
    (hApprox : TallTailApprox η (fun z => μ.real (Ici z)) (fun z => ν.real (Ici z))) :
    |(∫ z, linearRamp a h z ∂μ) - (∫ z, linearRamp a h z ∂ν)| ≤ η * M / h + η := by
  haveI : IsFiniteMeasure μ := ⟨by rw [hμTot]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure ν := ⟨by rw [hνTot]; exact ENNReal.ofReal_lt_top⟩
  rw [integral_linearRamp_eq_avg_tail a hh, integral_linearRamp_eq_avg_tail a hh, ← mul_sub]
  have hIntBound (σ : Measure ℝ) [IsFiniteMeasure σ] (hσ : σ univ = ENNReal.ofReal M)
      (c d : ℝ) : IntegrableOn (fun u => σ.real (Ici u)) (Ioc c d) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
      (Antitone.measurable fun _ _ hle =>
        measureReal_mono (Ici_subset_Ici.mpr hle) (measure_ne_top _ _)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, measureReal_def, abs_of_nonneg ENNReal.toReal_nonneg]
    have h1 := measureReal_mono (μ := σ) (subset_univ (Ici u)) (measure_ne_top _ _)
    rwa [measureReal_def, measureReal_def, hσ, ENNReal.toReal_ofReal hM] at h1
  have hμLeM (u : ℝ) : μ.real (Ici u) ≤ M := by
    have h1 := measureReal_mono (μ := μ) (subset_univ (Ici u)) (measure_ne_top _ _)
    rwa [measureReal_def, measureReal_def, hμTot, ENNReal.toReal_ofReal hM] at h1
  have hνLeM (u : ℝ) : ν.real (Ici u) ≤ M := by
    have h1 := measureReal_mono (μ := ν) (subset_univ (Ici u)) (measure_ne_top _ _)
    rwa [measureReal_def, measureReal_def, hνTot, ENNReal.toReal_ofReal hM] at h1
  have hOneSide {σ τ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
      (hσ : σ univ = ENNReal.ofReal M) (hτ : τ univ = ENNReal.ofReal M)
      (hUpper : ∀ u, σ.real (Ici u) ≤ τ.real (Ici (u - η)) + η) :
      (∫ u in Ioc a (a + h), σ.real (Ici u)) - (∫ u in Ioc a (a + h), τ.real (Ici u)) ≤
        η * M + η * h := by
    have hInt1 := hIntBound σ hσ a (a + h)
    have hInt2 := hIntBound τ hτ a (a + h)
    have hShiftInt : IntegrableOn (fun u => τ.real (Ici (u - η))) (Ioc a (a + h)) volume := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
        (Antitone.measurable fun _ _ hle =>
          measureReal_mono (Ici_subset_Ici.mpr (sub_le_sub_right hle η)) (measure_ne_top _ _)).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, measureReal_def, abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 := measureReal_mono (μ := τ) (subset_univ (Ici (u - η))) (measure_ne_top _ _)
      rwa [measureReal_def, measureReal_def, hτ, ENNReal.toReal_ofReal hM] at h1
    have hStep1 : (∫ u in Ioc a (a + h), σ.real (Ici u)) ≤
        (∫ u in Ioc a (a + h), τ.real (Ici (u - η))) + η * h := by
      have hCInt : IntegrableOn (fun _ : ℝ => η) (Ioc a (a + h)) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hMono := setIntegral_mono_on hInt1 (hShiftInt.add hCInt) measurableSet_Ioc
        fun u _ => hUpper u
      dsimp only [Pi.add_apply] at hMono
      rw [integral_add hShiftInt hCInt, setIntegral_const, smul_eq_mul, measureReal_def,
        Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hh.le, mul_comm] at hMono
      exact hMono
    have hShiftEq : (∫ u in Ioc a (a + h), τ.real (Ici (u - η))) =
        ∫ u in Ioc (a - η) (a + h - η), τ.real (Ici u) := by
      have hEq := integral_sub_right_eq_self (μ := volume)
        (fun u => (Ioc (a - η) (a + h - η)).indicator (fun w => τ.real (Ici w)) u) η
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc, ← hEq]
      congr 1; ext u; simp only [Set.indicator_apply, mem_Ioc, sub_lt_sub_iff_right, sub_le_sub_iff_right]
    have hDiffIoc : (∫ u in Ioc (a - η) (a + h - η), τ.real (Ici u)) -
        (∫ u in Ioc a (a + h), τ.real (Ici u)) ≤ η * M := by
      have hSub1 : Ioc (a - η) (a + h - η) ⊆ Ioc (a - η) a ∪ Ioc a (a + h) := by
        intro u hu; rcases le_or_gt u a with hua | hau
        · exact Or.inl ⟨hu.1, hua⟩
        · exact Or.inr ⟨hau, hu.2.trans (by linarith only [hη])⟩
      have hDisj : Disjoint (Ioc (a - η) a) (Ioc a (a + h)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => (not_lt_of_ge h1.2) h2.1
      have hIntA := hIntBound τ hτ (a - η) a
      have hMono := setIntegral_mono_set (hIntA.union hInt2)
        (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (ae_of_all _ fun _ hmem => hSub1 hmem)
      rw [setIntegral_union hDisj measurableSet_Ioc hIntA hInt2] at hMono
      have hTailA : (∫ u in Ioc (a - η) a, τ.real (Ici u)) ≤ η * M := by
        have hMInt : IntegrableOn (fun _ : ℝ => M) (Ioc (a - η) a) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        refine (setIntegral_mono_on hIntA hMInt measurableSet_Ioc fun u _ => ?_).trans_eq ?_
        · have h1 := measureReal_mono (μ := τ) (subset_univ (Ici u)) (measure_ne_top _ _)
          rwa [measureReal_def, measureReal_def, hτ, ENNReal.toReal_ofReal hM] at h1
        · rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
            sub_sub_cancel, ENNReal.toReal_ofReal hη.le]
      linarith only [hMono, hTailA]
    linarith only [hStep1, hShiftEq, hDiffIoc]
  have hPos := hOneSide hμTot hνTot fun u => (hApprox u).2
  have hNeg := hOneSide hνTot hμTot fun u => (hApprox.swap u).2
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
  have hAbs : |(∫ u in Ioc a (a + h), μ.real (Ici u)) - (∫ u in Ioc a (a + h), ν.real (Ici u))| ≤
      η * M + η * h := abs_le.mpr ⟨by linarith only [hNeg], hPos⟩
  calc h⁻¹ * |(∫ u in Ioc a (a + h), μ.real (Ici u)) - (∫ u in Ioc a (a + h), ν.real (Ici u))|
      ≤ h⁻¹ * (η * M + η * h) := mul_le_mul_of_nonneg_left hAbs (inv_nonneg.mpr hh.le)
    _ = η * M / h + η := by field_simp [hh.ne']

/-- Weak continuity of a family of uniformly compactly supported finite measures
that is continuous in Lévy distance (`TallTailApprox`). -/
theorem continuous_integral_of_tallTailApprox_continuous {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    {ν : UnitTime → Measure ℝ}
    (hTot : ∀ t, ν t univ = ENNReal.ofReal M)
    (hSupp : ∀ t, ν t (Icc (-R) R)ᶜ = 0)
    (hLevy : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ s t : UnitTime,
      |(t : ℝ) - (s : ℝ)| < δ →
        TallTailApprox ε (fun z => (ν s).real (Ici z)) (fun z => (ν t).real (Ici z)))
    (f : ℝ →ᵇ ℝ) :
    Continuous (fun t : UnitTime => ∫ z, f z ∂ν t) := by
  haveI (t : UnitTime) : IsFiniteMeasure (ν t) := ⟨by rw [hTot t]; exact ENNReal.ofReal_lt_top⟩
  rw [Metric.continuous_iff]
  intro s ε hε
  let L_box : ℝ := R + 1
  have hLbox : 0 < L_box := by dsimp only [L_box]; linarith only [hR]
  have hUC := (isCompact_Icc (a := -L_box) (b := L_box)).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  obtain ⟨δ_f, hδfPos, hMod⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / (4 * (M + 1))) (by positivity)
  let N : ℕ := max 1 (⌈(2 * L_box) / δ_f⌉₊ + 1)
  have hNPos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNPos
  let h : ℝ := (2 * L_box) / (N : ℝ)
  have hhPos : 0 < h := div_pos (by positivity) hNR
  have hhLt : h < δ_f := by
    have hGe : (2 * L_box) / δ_f < (N : ℝ) := by
      have h1 : (2 * L_box) / δ_f ≤ (⌈(2 * L_box) / δ_f⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(2 * L_box) / δ_f⌉₊ + 1 : ℕ) ≤ N := le_max_right _ _
      have h3 : ((⌈(2 * L_box) / δ_f⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast h2
      linarith only [h1, h3]
    exact (div_lt_iff₀ hNR).mpr ((div_lt_iff₀ hδfPos).mp hGe |>.trans_eq (mul_comm _ _))
  let a (i : ℕ) : ℝ := -L_box + (i : ℝ) * h
  let g (z : ℝ) : ℝ := f (a 0) + ∑ i ∈ Finset.range N, (f (a (i + 1)) - f (a i)) * linearRamp (a i) h z
  have hgApprox : ∀ z ∈ Icc (-R) R, |f z - g z| ≤ ε / (4 * (M + 1)) := by
    intro z hz
    have hzBox : z ∈ Icc (-L_box) L_box := ⟨by dsimp only [L_box]; linarith only [hz.1],
      by dsimp only [L_box]; linarith only [hz.2]⟩
    let j : ℕ := min ⌊(z + L_box) / h⌋₊ (N - 1)
    have hjLt : j < N := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hjLo : a j ≤ z := by
      dsimp only [a]
      have h1 : (j : ℝ) ≤ (⌊(z + L_box) / h⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
      have h2 : (⌊(z + L_box) / h⌋₊ : ℝ) ≤ (z + L_box) / h :=
        Nat.floor_le (div_nonneg (by linarith only [hzBox.1]) hhPos.le)
      have h3 : (j : ℝ) * h ≤ z + L_box := (le_div_iff₀ hhPos).mp (h1.trans h2)
      linarith only [h3]
    have hjHi : z ≤ a (j + 1) := by
      dsimp only [a]
      by_cases hCap : ⌊(z + L_box) / h⌋₊ ≤ N - 1
      · have hjEq : j = ⌊(z + L_box) / h⌋₊ := min_eq_left hCap
        rw [hjEq]; push_cast
        have h1 : (z + L_box) / h < (⌊(z + L_box) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : z + L_box < ((⌊(z + L_box) / h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hhPos).mp h1
        linarith only [h2]
      · have hjEq : j = N - 1 := min_eq_right (by omega)
        have hAdd : j + 1 = N := by omega
        rw [hAdd]; dsimp only [h]; rw [mul_div_cancel₀ _ hNR.ne']
        linarith only [hzBox.2]
    have haStep (i : ℕ) : a i + h = a (i + 1) := by dsimp only [a]; push_cast; ring
    have hTerm (i : ℕ) :
        (f (a (i + 1)) - f (a i)) * linearRamp (a i) h z =
          if i < j then f (a (i + 1)) - f (a i)
          else if i = j then (f (a (j + 1)) - f (a j)) * ((z - a j) / h)
          else 0 := by
      split_ifs with hlt heq
      · have hGe : a i + h ≤ z := by
          rw [haStep]
          have : a (i + 1) ≤ a j := by
            dsimp only [a]; gcongr; exact_mod_cast hlt
          exact this.trans hjLo
        rw [linearRamp_eq_one hhPos hGe, mul_one]
      · subst heq
        rw [linearRamp_eq_frac hhPos hjLo (by rwa [haStep])]
      · have hGt : j + 1 ≤ i := by omega
        have hLe : z ≤ a i := hjHi.trans (by
          dsimp only [a]
          have h1 : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hGt
          nlinarith only [h1, hhPos])
        rw [linearRamp_eq_zero hhPos hLe, mul_zero]
    have hgVal : g z = (1 - (z - a j) / h) * f (a j) + ((z - a j) / h) * f (a (j + 1)) := by
      dsimp only [g]
      have hSplit : ∑ i ∈ Finset.range N, (f (a (i + 1)) - f (a i)) * linearRamp (a i) h z =
          (∑ i ∈ Finset.range j, (f (a (i + 1)) - f (a i))) +
          (f (a (j + 1)) - f (a j)) * ((z - a j) / h) := by
        have hEqSum : ∑ i ∈ Finset.range N, (f (a (i + 1)) - f (a i)) * linearRamp (a i) h z =
            ∑ i ∈ Finset.range N, (if i < j then f (a (i + 1)) - f (a i)
              else if i = j then (f (a (j + 1)) - f (a j)) * ((z - a j) / h) else 0) :=
          Finset.sum_congr rfl fun i _ => hTerm i
        rw [hEqSum, Finset.sum_ite, Finset.sum_ite]
        have hF1 : (Finset.range N).filter (fun i => i < j) = Finset.range j := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        have hF2 : ((Finset.range N).filter (fun i => ¬ i < j)).filter (fun i => i = j) = {j} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
        rw [hF1, hF2, Finset.sum_singleton, Finset.sum_const_zero, add_zero]
      rw [hSplit, Finset.sum_range_sub (fun i => f (a i)) j]
      ring
    have haMem (i : ℕ) (hi : i ≤ N) : a i ∈ Icc (-L_box) L_box := by
      dsimp only [a]
      refine ⟨by nlinarith only [hhPos, Nat.cast_nonneg (α := ℝ) i], ?_⟩
      have hiR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
      have h1 : (i : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hiR hhPos.le
      have h2 : (N : ℝ) * h = 2 * L_box := mul_div_cancel₀ _ hNR.ne'
      linarith only [h1, h2]
    have hDist1 : dist z (a j) < δ_f := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hjLo)]
      have hLe : z - a j ≤ h := by linarith only [hjHi, haStep j]
      exact hLe.trans_lt hhLt
    have hDist2 : dist z (a (j + 1)) < δ_f := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hjHi)]
      have hLe : a (j + 1) - z ≤ h := by linarith only [hjLo, haStep j]
      exact hLe.trans_lt hhLt
    have hf1 : |f z - f (a j)| < ε / (4 * (M + 1)) := by
      rw [← Real.dist_eq]; exact hMod z hzBox (a j) (haMem j hjLt.le) hDist1
    have hf2 : |f z - f (a (j + 1))| < ε / (4 * (M + 1)) := by
      rw [← Real.dist_eq]; exact hMod z hzBox (a (j + 1)) (haMem (j + 1) hjLt) hDist2
    let θ := (z - a j) / h
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hjLo) hhPos.le
    have hθ1 : θ ≤ 1 := (div_le_one hhPos).mpr (by linarith only [hjHi, haStep j])
    rw [hgVal]
    have hPull : f z - ((1 - θ) * f (a j) + θ * f (a (j + 1))) =
        (1 - θ) * (f z - f (a j)) + θ * (f z - f (a (j + 1))) := by ring
    rw [show (z - a j) / h = θ from rfl, hPull]
    calc |(1 - θ) * (f z - f (a j)) + θ * (f z - f (a (j + 1)))|
        ≤ |(1 - θ) * (f z - f (a j))| + |θ * (f z - f (a (j + 1)))| := abs_add_le _ _
      _ = (1 - θ) * |f z - f (a j)| + θ * |f z - f (a (j + 1))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * (ε / (4 * (M + 1))) + θ * (ε / (4 * (M + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left hf1.le (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left hf2.le hθ0)
      _ = ε / (4 * (M + 1)) := by ring
  -- Bound `|∫ g d(ν s) - ∫ g d(ν t)|` using `abs_integral_linearRamp_sub_le`
  let V : ℝ := ∑ i ∈ Finset.range N, |f (a (i + 1)) - f (a i)|
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let η : ℝ := ε / (2 * (V + 1) * (M / h + 1))
  have hηPos : 0 < η := by positivity
  obtain ⟨δ, hδPos, hδLevy⟩ := hLevy η hηPos
  refine ⟨δ, hδPos, fun t ht => ?_⟩
  have hts : |(t : ℝ) - (s : ℝ)| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht
  have hApp := hδLevy s t hts
  have hFgDiff (u : UnitTime) : |(∫ z, f z ∂ν u) - (∫ z, g z ∂ν u)| ≤ ε / 4 := by
    have hfInt : Integrable f (ν u) := f.integrable (ν u)
    have hgInt : Integrable g (ν u) := by
      have hSum : Integrable (fun z : ℝ =>
          ∑ i ∈ Finset.range N, (f (a (i + 1)) - f (a i)) * linearRamp (a i) h z) (ν u) := by
        apply integrable_finsetSum (Finset.range N)
        intro i _
        exact (Integrable.mono' (integrable_const (1 : ℝ))
          (continuous_linearRamp (a i) h).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (linearRamp_mem_Icc (a i) h z).1]
            exact (linearRamp_mem_Icc (a i) h z).2)).const_mul _
      exact (integrable_const (f (a 0))).add hSum
    rw [← integral_sub hfInt hgInt]
    have hAE : ∀ᵐ z ∂ν u, ‖f z - g z‖ ≤ ε / (4 * (M + 1)) := by
      have hMem : ∀ᵐ z ∂ν u, z ∈ Icc (-R) R := by
        rw [ae_iff]; exact hSupp u
      filter_upwards [hMem] with z hz
      rw [Real.norm_eq_abs]; exact hgApprox z hz
    calc |∫ z, (f z - g z) ∂ν u|
        = ‖∫ z, (f z - g z) ∂ν u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖f z - g z‖ ∂ν u := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / (4 * (M + 1))) ∂ν u :=
          integral_mono_ae (hfInt.sub hgInt).norm (integrable_const _) hAE
      _ = M * (ε / (4 * (M + 1))) := by
          rw [integral_const, smul_eq_mul, measureReal_def, hTot u, ENNReal.toReal_ofReal hM]
      _ ≤ ε / 4 := by
          have hFrac : M / (M + 1) ≤ 1 := (div_le_one (by linarith only [hM])).mpr (by linarith)
          calc M * (ε / (4 * (M + 1))) = (M / (M + 1)) * (ε / 4) := by
                field_simp [(by linarith only [hM] : M + 1 ≠ 0)]
            _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hFrac (by positivity)
            _ = ε / 4 := one_mul _
  have hgDiff : |(∫ z, g z ∂ν s) - (∫ z, g z ∂ν t)| < ε / 2 := by
    have hExpand (u : UnitTime) :
        (∫ z, g z ∂ν u) = M * f (a 0) +
          ∑ i ∈ Finset.range N, (f (a (i + 1)) - f (a i)) * ∫ z, linearRamp (a i) h z ∂ν u := by
      dsimp only [g]
      have hRampInt (i : ℕ) : Integrable (fun z => (f (a (i + 1)) - f (a i)) * linearRamp (a i) h z) (ν u) :=
        (Integrable.mono' (integrable_const (1 : ℝ))
          (continuous_linearRamp (a i) h).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (linearRamp_mem_Icc (a i) h z).1]
            exact (linearRamp_mem_Icc (a i) h z).2)).const_mul _
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hRampInt i),
        integral_const, smul_eq_mul, measureReal_def, hTot u, ENNReal.toReal_ofReal hM,
        integral_finsetSum _ fun i _ => hRampInt i]
      congr 1; apply Finset.sum_congr rfl; intro i _
      exact integral_const_mul _ _
    rw [hExpand s, hExpand t, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ Finset.range N, ((f (a (i + 1)) - f (a i)) * ∫ z, linearRamp (a i) h z ∂ν s -
            (f (a (i + 1)) - f (a i)) * ∫ z, linearRamp (a i) h z ∂ν t)|
        ≤ ∑ i ∈ Finset.range N, |(f (a (i + 1)) - f (a i)) *
            ((∫ z, linearRamp (a i) h z ∂ν s) - (∫ z, linearRamp (a i) h z ∂ν t))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          apply Finset.sum_congr rfl; intro i _; rw [mul_sub]
      _ ≤ ∑ i ∈ Finset.range N, |f (a (i + 1)) - f (a i)| * (η * M / h + η) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_integral_linearRamp_sub_le hM hηPos hhPos (hTot s) (hTot t) hApp) (abs_nonneg _)
      _ = V * (η * (M / h + 1)) := by
          rw [← Finset.sum_mul]; dsimp only [V]; ring
      _ < (V + 1) * (η * (M / h + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one V) (by positivity)
      _ = ε / 2 := by
          dsimp only [η]; field_simp [(by positivity : (V + 1 : ℝ) ≠ 0),
            (by positivity : M / h + 1 ≠ 0)]
  rw [Real.dist_eq, abs_sub_comm]
  have h1 := hFgDiff s
  have h2 := hFgDiff t
  have hTri : |(∫ z, f z ∂ν s) - (∫ z, f z ∂ν t)| ≤
      |(∫ z, f z ∂ν s) - (∫ z, g z ∂ν s)| + |(∫ z, g z ∂ν s) - (∫ z, g z ∂ν t)| +
      |(∫ z, f z ∂ν t) - (∫ z, g z ∂ν t)| := by
    have hA := abs_sub_le (∫ z, f z ∂ν s) (∫ z, g z ∂ν s) (∫ z, f z ∂ν t)
    have hB := abs_sub_le (∫ z, g z ∂ν s) (∫ z, g z ∂ν t) (∫ z, f z ∂ν t)
    rw [abs_sub_comm (∫ z, g z ∂ν t) (∫ z, f z ∂ν t)] at hB
    linarith only [hA, hB]
  linarith only [hTri, h1, h2, hgDiff]

/-! ### Part 4: Subsequential limit extraction and the Urysohn subsequence principle -/

/-- A regular hydrodynamic limit process for fixed tall-rectangle endpoints:
every subsequential limit extracted from `freeOrderedBridgeMeasure` enjoys
uniform compact support, `1/3`-Hölder Lévy continuity in time, weak continuity,
and uniform interior `L∞` densities on every compact subinterval `[δ, 1 - δ]`. -/
structure TallBridgeRegularLimit (L : ℝ) (G H : ℝ → ℝ) (ν : UnitTime → Measure ℝ) : Prop where
  total : ∀ t, ν t univ = ENNReal.ofReal (L ^ (3 / 2 : ℝ))
  start : ν unitTimeZero = tallRankProfileMeasure G (L ^ (3 / 2 : ℝ))
  finish : ν unitTimeOne = tallRankProfileMeasure H (L ^ (3 / 2 : ℝ))
  continuous : ∀ f : ℝ →ᵇ ℝ, Continuous fun t => ∫ z, f z ∂ν t
  compactSupport : ∃ R_s > (0 : ℝ), ∀ t : UnitTime, ν t (Icc (-R_s) R_s)ᶜ = 0
  holder : ∃ C_h > (0 : ℝ), ∀ s t : UnitTime,
    TallTailApprox (C_h * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ))
      (fun z => (ν s).real (Ici z)) (fun z => (ν t).real (Ici z))
  interiorDensity : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C_δ > (0 : ℝ),
    ∀ t : UnitTime, δ ≤ (t : ℝ) → (t : ℝ) ≤ 1 - δ →
      ∃ ρ : ℝ → ℝ, Integrable ρ volume ∧
        ν t = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
        ∀ x : ℝ, 0 ≤ ρ x ∧ ρ x ≤ C_δ

/-- Subsequential empirical convergence along a strictly increasing sequence `kSeq`. -/
def TallSubseqConverges (L : ℝ) (G H : ℝ → ℝ) (kSeq : ℕ → ℕ) (ν : UnitTime → Measure ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ n : ℕ, kSeq j ≤ n → (n : ℝ) = L ^ (3 / 2 : ℝ) * (kSeq j : ℝ) →
      ∃ E : Set (BridgeFamily n), MeasurableSet E ∧
        (freeOrderedBridgeMeasure
          (tallFixedBridgeEndpoint G (kSeq j) n)
          (tallFixedBridgeEndpoint H (kSeq j) n)).real Eᶜ ≤ ρ ∧
        ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t : UnitTime,
          TallTailApprox ε
            (tallEmpiricalTail (kSeq j) (fun i => p i t / tallBridgeHeightScale (kSeq j)))
            (fun z => (ν t).real (Ici z))

/-- Helper: Lipschitz tail equivalence — if `T₁, T₂` are `C`-Lipschitz antitone and
`TallTailApprox η T₁ T₂`, then `|T₁ z - T₂ z| ≤ (C + 1) * η` for all `z`. -/
private theorem abs_sub_le_of_tallTailApprox_of_lipschitz {C η : ℝ} {T₁ T₂ : ℝ → ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hLip₂ : ∀ x y : ℝ, x ≤ y → T₂ x - T₂ y ≤ C * (y - x))
    (hApp : TallTailApprox η T₁ T₂) (z : ℝ) :
    |T₁ z - T₂ z| ≤ (C + 1) * η := by
  have h1 := (hApp z).1
  have h2 := (hApp z).2
  have hL1 : T₂ z - T₂ (z + η) ≤ C * η := by
    have := hLip₂ z (z + η) (by linarith only [hη]); linarith only [this]
  have hL2 : T₂ (z - η) - T₂ z ≤ C * η := by
    have := hLip₂ (z - η) z (by linarith only [hη]); linarith only [this]
  rw [abs_le]
  exact ⟨by linarith only [h1, hL1], by linarith only [h2, hL2]⟩

/-- Helper: extending a `C`-Lipschitz antitone function from `ℚ` to `ℝ` with constant tails
outside `[-R, R]`. -/
private theorem exists_lipschitz_extension_from_rat {M R C : ℝ} {f : ℚ → ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hAnti : Antitone f)
    (hLip : ∀ p q : ℚ, p ≤ q → f p - f q ≤ C * ((q : ℝ) - (p : ℝ)))
    (hLeft : ∀ q : ℚ, (q : ℝ) ≤ -R → f q = M)
    (hRight : ∀ q : ℚ, R ≤ (q : ℝ) → f q = 0) :
    ∃ T : ℝ → ℝ, (∀ q : ℚ, T (q : ℝ) = f q) ∧ Antitone T ∧
      (∀ x y : ℝ, x ≤ y → T x - T y ≤ C * (y - x)) ∧
      (∀ x : ℝ, x ≤ -R → T x = M) ∧
      (∀ x : ℝ, R ≤ x → T x = 0) := by
  let T (x : ℝ) : ℝ := sInf ((fun q : ℚ => f q) '' {q : ℚ | (q : ℝ) ≤ x})
  have hNonempty (x : ℝ) : ((fun q : ℚ => f q) '' {q : ℚ | (q : ℝ) ≤ x}).Nonempty := by
    obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨f q, q, hq.le, rfl⟩
  have hBdd (x : ℝ) : BddBelow ((fun q : ℚ => f q) '' {q : ℚ | (q : ℝ) ≤ x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    obtain ⟨r, hr⟩ := exists_rat_gt (max (q : ℝ) R)
    have hqr : q ≤ r := by exact_mod_cast ((le_max_left _ _).trans_lt hr).le
    have hrR : R ≤ (r : ℝ) := ((le_max_right _ _).trans_lt hr).le
    have h1 := hAnti hqr
    rwa [hRight r hrR] at h1
  have hAtRat (q : ℚ) : T (q : ℝ) = f q := by
    apply le_antisymm
    · exact csInf_le (hBdd (q : ℝ)) ⟨q, (le_rfl : (q : ℝ) ≤ (q : ℝ)), rfl⟩
    · refine le_csInf (hNonempty (q : ℝ)) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hAnti (by exact_mod_cast hp)
  have hTAnti : Antitone T := fun x y hxy =>
    csInf_le_csInf (hBdd y) (hNonempty x)
      (Set.image_mono fun q (hq : (q : ℝ) ≤ x) => hq.trans hxy)
  have hTLip (x y : ℝ) (hxy : x ≤ y) : T x - T y ≤ C * (y - x) := by
    by_contra! hBad
    let δ := (T x - T y - C * (y - x)) / (2 * (C + 1))
    have hδ : 0 < δ := div_pos (sub_pos.mpr hBad) (by linarith only [hC])
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - δ < x by linarith only [hδ])
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y < y + δ by linarith only [hδ])
    have hpq : p ≤ q := by exact_mod_cast (hp2.le.trans (hxy.trans hq1.le))
    have hTx : T x ≤ f p := by rw [← hAtRat p]; exact hTAnti hp2.le
    have hTy : f q ≤ T y := by rw [← hAtRat q]; exact hTAnti hq1.le
    have h1 : f p - f q ≤ C * ((q : ℝ) - (p : ℝ)) := hLip p q hpq
    have h2 : (q : ℝ) - (p : ℝ) ≤ (y - x) + 2 * δ := by linarith only [hp1, hq2]
    have h3 : C * ((q : ℝ) - (p : ℝ)) ≤ C * (y - x) + 2 * C * δ := by
      have := mul_le_mul_of_nonneg_left h2 hC; linarith only [this]
    have h4 : 2 * C * δ < T x - T y - C * (y - x) := by
      dsimp only [δ]
      rw [show 2 * C * ((T x - T y - C * (y - x)) / (2 * (C + 1))) =
          (C / (C + 1)) * (T x - T y - C * (y - x)) by field_simp [(by linarith only [hC] : C + 1 ≠ 0)]]
      have hFrac : C / (C + 1) < 1 := (div_lt_one (by linarith only [hC])).mpr (lt_add_one C)
      nlinarith only [hFrac, hBad]
    linarith only [hTx, hTy, h1, h3, h4]
  have hTLeft (x : ℝ) (hx : x ≤ -R) : T x = M := by
    apply le_antisymm
    · obtain ⟨q, hq⟩ := exists_rat_lt x
      calc T x ≤ f q := csInf_le (hBdd x) ⟨q, hq.le, rfl⟩
        _ = M := hLeft q (hq.le.trans hx)
    · refine le_csInf (hNonempty x) ?_
      rintro _ ⟨q, hqx, rfl⟩
      dsimp only
      rw [hLeft q (hqx.trans hx)]
  have hTRight (x : ℝ) (hx : R ≤ x) : T x = 0 := by
    apply le_antisymm
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show R < x + 1 by linarith only [hx])
      by_cases hEq : R = x
      · subst hEq
        by_contra! hPos
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show R - T R / (2 * (C + 1)) < R by
          have : 0 < T R / (2 * (C + 1)) := div_pos hPos (by linarith only [hC])
          linarith only [this])
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show R < R + T R / (2 * (C + 1)) by
          have : 0 < T R / (2 * (C + 1)) := div_pos hPos (by linarith only [hC])
          linarith only [this])
        have h1 : T R ≤ f q := by rw [← hAtRat q]; exact hTAnti hq2.le
        have h2 : f q - f r ≤ C * ((r : ℝ) - (q : ℝ)) := hLip q r (by exact_mod_cast (hq2.trans hr1).le)
        rw [hRight r hr1.le, sub_zero] at h2
        have hHalf : T R / (2 * (C + 1)) + T R / (2 * (C + 1)) = T R / (C + 1) := by
          field_simp [(by linarith only [hC] : C + 1 ≠ 0)]; ring
        have h3 : (r : ℝ) - (q : ℝ) < T R / (C + 1) := by linarith only [hq1, hr2, hHalf]
        have h4 : C * ((r : ℝ) - (q : ℝ)) ≤ C * (T R / (C + 1)) :=
          mul_le_mul_of_nonneg_left h3.le hC
        have h5 : C * (T R / (C + 1)) < T R := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hC])]; nlinarith only [hPos, hC]
        linarith only [h1, h2, h4, h5]
      · have hLt : R < x := lt_of_le_of_ne hx hEq
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hLt
        calc T x ≤ f r := csInf_le (hBdd x) ⟨r, hr2.le, rfl⟩
          _ = 0 := hRight r hr1.le
    · refine le_csInf (hNonempty x) ?_
      rintro _ ⟨q, _, rfl⟩
      obtain ⟨r, hr⟩ := exists_rat_gt (max (q : ℝ) R)
      have h1 := hAnti (by exact_mod_cast ((le_max_left _ _).trans_lt hr).le : q ≤ r)
      rwa [hRight r ((le_max_right _ _).trans_lt hr).le] at h1
  exact ⟨T, hAtRat, hTAnti, hTLip, hTLeft, hTRight⟩

set_option maxHeartbeats 2000000 in
/-- **Main Subsequential Limit Theorem (Module 1B)**:
Along any strictly increasing sequence `kSeq` of integers admitting exact aspect
ratios `n_j = L^(3/2) * kSeq j`, there exists a strictly increasing subsequence
`φ : ℕ → ℕ` and a regular hydrodynamic limit `ν : UnitTime → Measure ℝ`
(`TallBridgeRegularLimit L G H ν`) to which the empirical measure process of
`freeOrderedBridgeMeasure` converges uniformly in time in Lévy distance. -/
theorem exists_tallBridge_subsequential_limit {L U : ℝ} {G H : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H)
    (kSeq : ℕ → ℕ) (hkStrict : StrictMono kSeq)
    (hExact : ∀ j : ℕ, ∃ n : ℕ, kSeq j ≤ n ∧ (n : ℝ) = L ^ (3 / 2 : ℝ) * (kSeq j : ℝ)) :
    ∃ (φ : ℕ → ℕ) (ν : UnitTime → Measure ℝ),
      StrictMono φ ∧
      TallBridgeRegularLimit L G H ν ∧
      TallSubseqConverges L G H (kSeq ∘ φ) ν := by
  classical
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM1 : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hkAtTop : Tendsto kSeq atTop atTop := hkStrict.tendsto_atTop
  let nSeq (j : ℕ) : ℕ := Classical.choose (hExact j)
  have hnSpec (j : ℕ) : kSeq j ≤ nSeq j ∧ (nSeq j : ℝ) = M * (kSeq j : ℝ) :=
    Classical.choose_spec (hExact j)
  -- Constants from Part 1 (`freeOrderedBridge_grid_oscillation`)
  let C₀ : ℝ := 30 * (4 * Real.sqrt M + 1) + 1
  let R₀ : ℝ := U * L + U + M
  let R_bnd : ℝ := R₀ + C₀
  let C_osc : ℝ := 2 * (2 * C₀ + 4 * R_bnd)
  have hRbndPos : 0 < R_bnd := by dsimp only [R_bnd, R₀, C₀]; positivity
  have hCoscPos : 0 < C_osc := by dsimp only [C_osc, C₀, R_bnd, R₀]; positivity
  have hOsc := freeOrderedBridge_grid_oscillation hL hU hG hH
  -- For each level `m : ℕ`, define `δ_m := 1 / (2 * (m + 2))` and invoke Part 2
  let δLev (m : ℕ) : ℝ := (2 * ((m : ℝ) + 2))⁻¹
  have hδLevPos (m : ℕ) : 0 < δLev m := by dsimp only [δLev]; positivity
  have hδLevLt (m : ℕ) : δLev m < 1 / 2 := by
    dsimp only [δLev]
    rw [one_div]
    exact (inv_lt_inv₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 2)) (by positivity)).mpr
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith only [this])
  have hCorLev (m : ℕ) :=
    exists_tallBridge_interior_lipschitz_measures hL hU (hδLevPos m) (hδLevLt m) hG hH
  choose C_lip_m R_sup_m K₀_m hClipPos hRsupPos hK04 hCorSpec using hCorLev
  -- Interior rational times `QTime`
  let QTime := {q : ℚ // (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1}
  have hQTime_mem (τ : QTime) : (τ.1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨τ.2.1.le, τ.2.2.le⟩
  let toUT (τ : QTime) : UnitTime := ⟨(τ.1 : ℝ), hQTime_mem τ⟩
  -- Smallest level `m_τ` with `δLev m_τ ≤ min τ (1 - τ)`
  have hExistsLev (τ : QTime) : ∃ m : ℕ, δLev m ≤ (τ.1 : ℝ) ∧ (τ.1 : ℝ) ≤ 1 - δLev m := by
    let d : ℝ := min (τ.1 : ℝ) (1 - (τ.1 : ℝ))
    have hd : 0 < d := lt_min τ.2.1 (sub_pos.mpr τ.2.2)
    refine ⟨⌈d⁻¹⌉₊, ?_, ?_⟩
    · have h1 : d⁻¹ ≤ 2 * ((⌈d⁻¹⌉₊ : ℝ) + 2) := by
        have := Nat.le_ceil d⁻¹; linarith only [this, inv_pos.mpr hd]
      have h2 : δLev ⌈d⁻¹⌉₊ ≤ d := by
        dsimp only [δLev]; simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hd) h1
      exact h2.trans (min_le_left _ _)
    · have h1 : d⁻¹ ≤ 2 * ((⌈d⁻¹⌉₊ : ℝ) + 2) := by
        have := Nat.le_ceil d⁻¹; linarith only [this, inv_pos.mpr hd]
      have h2 : δLev ⌈d⁻¹⌉₊ ≤ d := by
        dsimp only [δLev]; simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hd) h1
      have h3 : d ≤ 1 - (τ.1 : ℝ) := min_le_right _ _
      linarith only [h2, h3]
  let mOf (τ : QTime) : ℕ := Nat.find (hExistsLev τ)
  have hmOfSpec (τ : QTime) : δLev (mOf τ) ≤ (τ.1 : ℝ) ∧ (τ.1 : ℝ) ≤ 1 - δLev (mOf τ) :=
    Nat.find_spec (hExistsLev τ)
  -- For `j : ℕ` and `τ : QTime`, pick the deterministic measure `νDet j τ` from `hCorSpec (mOf τ)`
  let νDet (j : ℕ) (τ : QTime) : Measure ℝ :=
    if hk : K₀_m (mOf τ) ≤ kSeq j then
      Classical.choose (hCorSpec (mOf τ) (kSeq j) hk (nSeq j) (hnSpec j).1 (hnSpec j).2
        (toUT τ) (hmOfSpec τ).1 (hmOfSpec τ).2)
    else 0
  have hνDet_spec (j : ℕ) (τ : QTime) (hk : K₀_m (mOf τ) ≤ kSeq j) :
      IsFiniteMeasure (νDet j τ) ∧
      νDet j τ univ = ENNReal.ofReal M ∧
      (∀ x y : ℝ, x ≤ y → (νDet j τ).real (Ici x) - (νDet j τ).real (Ici y) ≤
        C_lip_m (mOf τ) * (y - x)) ∧
      νDet j τ (Icc (-R_sup_m (mOf τ)) (R_sup_m (mOf τ)))ᶜ = 0 ∧
      ∀ (ε : ℝ), 0 < ε →
        ((⌈(10 : ℝ) * Real.log (nSeq j : ℝ) * Real.sqrt (nSeq j : ℝ)⌉₊ : ℝ) + 2) / (kSeq j : ℝ) ≤ ε →
        (freeOrderedBridgeMeasure
          (tallFixedBridgeEndpoint G (kSeq j) (nSeq j))
          (tallFixedBridgeEndpoint H (kSeq j) (nSeq j))).real
          {p : BridgeFamily (nSeq j) | p ∈ freeBridgeOrdered (nSeq j) ∧
            TallTailApprox ε
              (tallEmpiricalTail (kSeq j) (fun i => p i (toUT τ) / tallBridgeHeightScale (kSeq j)))
              (fun z => (νDet j τ).real (Ici z))}ᶜ ≤
          Real.exp (-(100 / 96 : ℝ) * Real.log (nSeq j : ℝ) ^ 2) := by
    dsimp only [νDet]; rw [dif_pos hk]
    exact Classical.choose_spec (hCorSpec (mOf τ) (kSeq j) hk (nSeq j) (hnSpec j).1 (hnSpec j).2
      (toUT τ) (hmOfSpec τ).1 (hmOfSpec τ).2)
  have hνDet_in_Icc (j : ℕ) (τ : QTime) (q : ℚ) : (νDet j τ).real (Ici (q : ℝ)) ∈ Icc (0 : ℝ) M := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    by_cases hk : K₀_m (mOf τ) ≤ kSeq j
    · obtain ⟨hFin, hTot, _, _, _⟩ := hνDet_spec j τ hk
      have h1 := measureReal_mono (μ := νDet j τ) (subset_univ (Ici (q : ℝ))) (measure_ne_top _ _)
      rwa [measureReal_def, measureReal_def, hTot, ENNReal.toReal_ofReal hM0.le] at h1
    · dsimp only [νDet]; rw [dif_neg hk]; simp [hM0.le]
  -- Tychonoff subsequence extraction on `Idx := QTime × ℚ → Icc 0 M`
  let Idx := QTime × ℚ
  haveI : Countable Idx := inferInstance
  letI : CompactSpace (Icc (0 : ℝ) M) := isCompact_iff_compactSpace.mp isCompact_Icc
  let X := Idx → Icc (0 : ℝ) M
  let seqPt (j : ℕ) : X := fun idx => ⟨(νDet j idx.1).real (Ici (idx.2 : ℝ)), hνDet_in_Icc j idx.1 idx.2⟩
  obtain ⟨limPt, _, φ, hφMono, hφLim⟩ :=
    (isCompact_univ (X := X)).tendsto_subseq (x := seqPt) (fun _ => mem_univ _)
  have hφAtTop : Tendsto (kSeq ∘ φ) atTop atTop := hkAtTop.comp hφMono.tendsto_atTop
  have hPtLim (τ : QTime) (q : ℚ) :
      Tendsto (fun m => (νDet (φ m) τ).real (Ici (q : ℝ))) atTop (𝓝 ((limPt (τ, q) : Icc (0 : ℝ) M) : ℝ)) := by
    have h1 := (continuous_apply (τ, q)).continuousAt.tendsto.comp hφLim
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  -- Asymptotic helpers for error and failure probability along `kSeq ∘ φ`
  have hOscProbZero (D : ℕ) :
      Tendsto (fun m => (((D : ℝ) + 2) * 32 * (nSeq (φ m) : ℝ) *
        Real.exp (-((kSeq (φ m) : ℝ)) / 2))) atTop (𝓝 0) := by
    have hEq (m : ℕ) : (((D : ℝ) + 2) * 32 * (nSeq (φ m) : ℝ) *
        Real.exp (-((kSeq (φ m) : ℝ)) / 2)) =
        (((D : ℝ) + 2) * 32 * M * 2) *
          (((kSeq (φ m) : ℝ) / 2) * Real.exp (-((kSeq (φ m) : ℝ) / 2))) := by
      rw [(hnSpec (φ m)).2]; ring
    simp_rw [hEq]
    have hTend : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa only [pow_one] using h1
    have hHalf : Tendsto (fun m : ℕ => (kSeq (φ m) : ℝ) / 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφAtTop).atTop_div_const (by norm_num)
    simpa only [mul_zero, Function.comp_def] using! (hTend.comp hHalf).const_mul (((D : ℝ) + 2) * 32 * M * 2)
  have hCorErrZero :
      Tendsto (fun m =>
        ((⌈(10 : ℝ) * Real.log (nSeq (φ m) : ℝ) * Real.sqrt (nSeq (φ m) : ℝ)⌉₊ : ℝ) + 2) /
          (kSeq (φ m) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ (?_ :
      Tendsto (fun m => (10 * Real.sqrt M) * (Real.log (nSeq (φ m) : ℝ) / (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ)) +
        3 / (kSeq (φ m) : ℝ)) atTop (𝓝 0))
    · filter_upwards [hφAtTop.eventually_ge_atTop 1] with m hm
      dsimp only [Function.comp_apply] at hm
      have hkR : (0 : ℝ) < kSeq (φ m) := by exact_mod_cast (show 0 < kSeq (φ m) by omega)
      have hn1 : (1 : ℝ) ≤ (nSeq (φ m) : ℝ) := by
        rw [(hnSpec (φ m)).2]
        have h1 : (1 : ℝ) ≤ kSeq (φ m) := by exact_mod_cast hm
        nlinarith only [hM1, h1]
      have hLog0 : 0 ≤ Real.log (nSeq (φ m) : ℝ) := Real.log_nonneg hn1
      have hCeil : (⌈(10 : ℝ) * Real.log (nSeq (φ m) : ℝ) * Real.sqrt (nSeq (φ m) : ℝ)⌉₊ : ℝ) ≤
          10 * Real.log (nSeq (φ m) : ℝ) * Real.sqrt (nSeq (φ m) : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hSqrt : Real.sqrt (nSeq (φ m) : ℝ) = Real.sqrt M * (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [(hnSpec (φ m)).2, Real.sqrt_mul hM0.le, Real.sqrt_eq_rpow (kSeq (φ m) : ℝ)]
      have hDiv : (10 * Real.log (nSeq (φ m) : ℝ) * Real.sqrt (nSeq (φ m) : ℝ) + 3) / (kSeq (φ m) : ℝ) =
          (10 * Real.sqrt M) * (Real.log (nSeq (φ m) : ℝ) / (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ)) +
            3 / (kSeq (φ m) : ℝ) := by
        rw [hSqrt, add_div]
        congr 1
        have hPow : (kSeq (φ m) : ℝ) = (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ) * (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hkR]; norm_num
        have hPos : (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hkR _).ne'
        calc 10 * Real.log (nSeq (φ m) : ℝ) * (Real.sqrt M * (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ)) / (kSeq (φ m) : ℝ)
            = 10 * Real.log (nSeq (φ m) : ℝ) * (Real.sqrt M * (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ)) /
                ((kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ) * (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ)) := by rw [← hPow]
          _ = 10 * Real.sqrt M * (Real.log (nSeq (φ m) : ℝ) / (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ)) := by
                field_simp [hPos]
      rw [← hDiv]
      exact div_le_div_of_nonneg_right (by linarith only [hCeil]) hkR.le
    · have hLogOver : Tendsto (fun m => Real.log (nSeq (φ m) : ℝ) / (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        have hLittle := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 1 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
        have hComp := hLittle.comp (tendsto_natCast_atTop_atTop.comp hφAtTop)
        have hEq : ∀ᶠ m in atTop,
            Real.log (nSeq (φ m) : ℝ) / (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ) =
              Real.log M / (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ) +
              (Real.log (kSeq (φ m) : ℝ) ^ (1 : ℝ) / (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ)) := by
          filter_upwards [hφAtTop.eventually_ge_atTop 1] with m hm
          dsimp only [Function.comp_apply] at hm
          have hkR : (0 : ℝ) < kSeq (φ m) := by exact_mod_cast (show 0 < kSeq (φ m) by omega)
          rw [(hnSpec (φ m)).2, Real.log_mul hM0.ne' hkR.ne', Real.rpow_one, add_div]
        have hConst : Tendsto (fun m => Real.log M / (kSeq (φ m) : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
              (tendsto_natCast_atTop_atTop.comp hφAtTop))
        simpa only [add_zero] using (hConst.add hComp).congr' (hEq.mono fun _ h => h.symm)
      have hInv : Tendsto (fun m => 3 / (kSeq (φ m) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφAtTop)
      simpa only [mul_zero, add_zero, Function.comp_def] using! (hLogOver.const_mul (10 * Real.sqrt M)).add hInv
  have hCorProbZero :
      Tendsto (fun m => Real.exp (-(100 / 96 : ℝ) * Real.log (nSeq (φ m) : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hnAtTop : Tendsto (fun m => (nSeq (φ m) : ℝ)) atTop atTop := by
      have h1 := (tendsto_natCast_atTop_atTop.comp hφAtTop).const_mul_atTop hM0
      exact h1.congr fun m => ((hnSpec (φ m)).2).symm
    have hLogSq : Tendsto (fun m => Real.log (nSeq (φ m) : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp hnAtTop)
    have hNeg : Tendsto (fun m => -(100 / 96 : ℝ) * Real.log (nSeq (φ m) : ℝ) ^ 2) atTop atBot := by
      simpa only [Function.comp_def, neg_mul] using!
        Filter.tendsto_neg_atTop_atBot.comp (hLogSq.const_mul_atTop (by norm_num : (0 : ℝ) < 100 / 96))
    exact Real.tendsto_exp_atBot.comp hNeg
  -- Helper: probability space instance for `freeOrderedBridgeMeasure` along `kSeq (φ m)`
  have hBridgeProb (m : ℕ) (hk : 1 ≤ kSeq (φ m)) :
      IsProbabilityMeasure (freeOrderedBridgeMeasure
        (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
        (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)))) := by
    have hkPos : 0 < kSeq (φ m) := by omega
    have hkR : (0 : ℝ) < kSeq (φ m) := by exact_mod_cast hkPos
    have hMass : (nSeq (φ m) : ℝ) / (kSeq (φ m) : ℝ) = M := (div_eq_iff hkR.ne').mpr (hnSpec (φ m)).2
    have hS : 0 < tallBridgeHeightScale (kSeq (φ m)) := tallBridgeHeightScale_pos hkPos
    exact freeOrderedBridgeMeasure_isProbability
      (fun _ _ hij => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hG.2.1 hij) hS)
      (fun _ _ hij => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hH.2.1 hij) hS)
  -- Properties of `limPt (τ, q)` on `ℚ`
  have hLimAnti (τ : QTime) : Antitone (fun q : ℚ => (limPt (τ, q) : ℝ)) := by
    intro p q hpq
    exact le_of_tendsto_of_tendsto (hPtLim τ q) (hPtLim τ p)
      (by
        filter_upwards [hφAtTop.eventually_ge_atTop (K₀_m (mOf τ))] with m hm
        obtain ⟨hFin, _, _, _, _⟩ := hνDet_spec (φ m) τ hm
        exact measureReal_mono (Ici_subset_Ici.mpr (by exact_mod_cast hpq)) (measure_ne_top _ _))
  have hLimLip (τ : QTime) (p q : ℚ) (hpq : p ≤ q) :
      (limPt (τ, p) : ℝ) - (limPt (τ, q) : ℝ) ≤ C_lip_m (mOf τ) * ((q : ℝ) - (p : ℝ)) := by
    exact le_of_tendsto ((hPtLim τ p).sub (hPtLim τ q))
      (by
        filter_upwards [hφAtTop.eventually_ge_atTop (K₀_m (mOf τ))] with m hm
        obtain ⟨_, _, hLip, _, _⟩ := hνDet_spec (φ m) τ hm
        exact hLip p q (by exact_mod_cast hpq))
  have hLimSupp (τ : QTime) :
      (∀ q : ℚ, (q : ℝ) ≤ -R_bnd → (limPt (τ, q) : ℝ) = M) ∧
      (∀ q : ℚ, R_bnd ≤ (q : ℝ) → (limPt (τ, q) : ℝ) = 0) := by
    -- By intersecting `hOsc` (with `D = 2`) and `hνDet_spec` at `τ` for arbitrarily small `ε > 0`
    have hClose (ε : ℝ) (hε : 0 < ε) (q : ℚ) :
        ((q : ℝ) ≤ -R_bnd - ε → M - ε ≤ (limPt (τ, q) : ℝ)) ∧
        (R_bnd + ε < (q : ℝ) → (limPt (τ, q) : ℝ) ≤ ε) := by
      have hEv : ∀ᶠ m in atTop,
          ((q : ℝ) ≤ -R_bnd - ε → M - ε ≤ (νDet (φ m) τ).real (Ici (q : ℝ))) ∧
          (R_bnd + ε < (q : ℝ) → (νDet (φ m) τ).real (Ici (q : ℝ)) ≤ ε) := by
        filter_upwards [hφAtTop.eventually_ge_atTop (max 25 (K₀_m (mOf τ))),
          (hOscProbZero 2).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
          hCorProbZero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
          hCorErrZero.eventually_le_const hε] with m hm hP1 hP2 hErr
        have hm25 : 25 ≤ kSeq (φ m) := (le_max_left _ _).trans hm
        have hmK : K₀_m (mOf τ) ≤ kSeq (φ m) := (le_max_right _ _).trans hm
        haveI := hBridgeProb m (by omega)
        obtain ⟨E1, _, hE1P, hE1G⟩ := hOsc 2 le_rfl (kSeq (φ m)) hm25 (nSeq (φ m)) (hnSpec (φ m)).1 (hnSpec (φ m)).2
        obtain ⟨hFin, _, _, _, hCorP⟩ := hνDet_spec (φ m) τ hmK
        let E2 := {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          TallTailApprox ε
            (tallEmpiricalTail (kSeq (φ m)) (fun i => p i (toUT τ) / tallBridgeHeightScale (kSeq (φ m))))
            (fun z => (νDet (φ m) τ).real (Ici z))}
        have hE2P := hCorP ε hε hErr
        let Q := freeOrderedBridgeMeasure
          (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
          (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)))
        have hInter : (E1 ∩ E2).Nonempty := by
          by_contra hEmp
          have hTot : Q.real (E1 ∩ E2)ᶜ = 1 := by
            rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_def, measure_univ,
              ENNReal.toReal_one]
          have hSub : Q.real (E1 ∩ E2)ᶜ ≤ Q.real E1ᶜ + Q.real E2ᶜ := by
            rw [compl_inter]; exact measureReal_union_le _ _
          linarith only [hTot, hSub, hE1P, hE2P, hP1, hP2]
        obtain ⟨p, hp1, hp2⟩ := hInter
        have hBnd := (hE1G p hp1).2.1
        have hApp := hp2.2
        have hkPos : 0 < kSeq (φ m) := by omega
        have hkR : (0 : ℝ) < kSeq (φ m) := by exact_mod_cast hkPos
        constructor
        · intro hqL
          have hEmpM : tallEmpiricalTail (kSeq (φ m))
              (fun i => p i (toUT τ) / tallBridgeHeightScale (kSeq (φ m))) ((q : ℝ) + ε) = M := by
            unfold tallEmpiricalTail
            have hFilt : (Finset.univ.filter fun j : Fin (nSeq (φ m)) =>
                (q : ℝ) + ε ≤ p j (toUT τ) / tallBridgeHeightScale (kSeq (φ m))) = Finset.univ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have := (abs_le.mp (hBnd j (toUT τ))).1; linarith only [this, hqL]
            rw [hFilt, Finset.card_univ, Fintype.card_fin]
            exact (div_eq_iff hkR.ne').mpr (hnSpec (φ m)).2
          have hUp := (hApp ((q : ℝ) + ε)).2
          rw [hEmpM, add_sub_cancel_right] at hUp
          linarith only [hUp]
        · intro hqR
          have hEmp0 : tallEmpiricalTail (kSeq (φ m))
              (fun i => p i (toUT τ) / tallBridgeHeightScale (kSeq (φ m))) ((q : ℝ) - ε) = 0 := by
            unfold tallEmpiricalTail
            have hFilt : (Finset.univ.filter fun j : Fin (nSeq (φ m)) =>
                (q : ℝ) - ε ≤ p j (toUT τ) / tallBridgeHeightScale (kSeq (φ m))) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro j _
              have := (abs_le.mp (hBnd j (toUT τ))).2
              push_neg; linarith only [this, hqR]
            rw [hFilt, Finset.card_empty, Nat.cast_zero, zero_div]
          have hLo := (hApp ((q : ℝ) - ε)).1
          rw [hEmp0, sub_add_cancel] at hLo
          linarith only [hLo]
      exact ⟨fun hqL => ge_of_tendsto (hPtLim τ q) (hEv.mono fun _ h => h.1 hqL),
        fun hqR => le_of_tendsto (hPtLim τ q) (hEv.mono fun _ h => h.2 hqR)⟩
    constructor
    · intro q hq
      apply le_antisymm (limPt (τ, q)).2.2
      by_contra! hLt
      have hGap : 0 < M - (limPt (τ, q) : ℝ) := sub_pos.mpr hLt
      let ε := (M - (limPt (τ, q) : ℝ)) / (2 * (C_lip_m (mOf τ) + 1))
      have hε : 0 < ε := div_pos hGap (by linarith only [hClipPos (mOf τ)])
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show (q : ℝ) - 2 * ε < (q : ℝ) - ε by linarith only [hε])
      have hpL : (p : ℝ) ≤ -R_bnd - ε := by linarith only [hp2, hq]
      have h1 := (hClose ε hε p).1 hpL
      have h2 := hLimLip τ p q (Rat.cast_le.mp (hp2.le.trans (by linarith only [hε])))
      have h3 : (q : ℝ) - (p : ℝ) < 2 * ε := by linarith only [hp1]
      have h4 : C_lip_m (mOf τ) * ((q : ℝ) - (p : ℝ)) ≤ 2 * C_lip_m (mOf τ) * ε := by
        have := mul_le_mul_of_nonneg_left h3.le (hClipPos (mOf τ)).le; linarith only [this]
      have h5 : (2 * C_lip_m (mOf τ) + 1) * ε < M - (limPt (τ, q) : ℝ) := by
        dsimp only [ε]
        rw [show (2 * C_lip_m (mOf τ) + 1) * ((M - (limPt (τ, q) : ℝ)) / (2 * (C_lip_m (mOf τ) + 1))) =
            ((2 * C_lip_m (mOf τ) + 1) / (2 * (C_lip_m (mOf τ) + 1))) * (M - (limPt (τ, q) : ℝ)) by
          field_simp [(by linarith only [hClipPos (mOf τ)] : 2 * (C_lip_m (mOf τ) + 1) ≠ 0)]]
        have hF : (2 * C_lip_m (mOf τ) + 1) / (2 * (C_lip_m (mOf τ) + 1)) < 1 :=
          (div_lt_one (by linarith only [hClipPos (mOf τ)])).mpr (by linarith)
        nlinarith only [hF, hGap]
      linarith only [h1, h2, h4, h5]
    · intro q hq
      apply le_antisymm _ (limPt (τ, q)).2.1
      by_contra! hPos
      let ε := (limPt (τ, q) : ℝ) / (2 * (C_lip_m (mOf τ) + 1))
      have hε : 0 < ε := div_pos hPos (by linarith only [hClipPos (mOf τ)])
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show (q : ℝ) + ε < (q : ℝ) + 2 * ε by linarith only [hε])
      have hpR : R_bnd + ε < (p : ℝ) := by linarith only [hp1, hq]
      have h1 := (hClose ε hε p).2 hpR
      have h2 := hLimLip τ q p (Rat.cast_le.mp (le_trans (by linarith only [hε]) hp1.le))
      have h3 : (p : ℝ) - (q : ℝ) < 2 * ε := by linarith only [hp2]
      have h4 : C_lip_m (mOf τ) * ((p : ℝ) - (q : ℝ)) ≤ 2 * C_lip_m (mOf τ) * ε := by
        have := mul_le_mul_of_nonneg_left h3.le (hClipPos (mOf τ)).le; linarith only [this]
      have h5 : (2 * C_lip_m (mOf τ) + 1) * ε < (limPt (τ, q) : ℝ) := by
        dsimp only [ε]
        rw [show (2 * C_lip_m (mOf τ) + 1) * ((limPt (τ, q) : ℝ) / (2 * (C_lip_m (mOf τ) + 1))) =
            ((2 * C_lip_m (mOf τ) + 1) / (2 * (C_lip_m (mOf τ) + 1))) * (limPt (τ, q) : ℝ) by
          field_simp [(by linarith only [hClipPos (mOf τ)] : 2 * (C_lip_m (mOf τ) + 1) ≠ 0)]]
        have hF : (2 * C_lip_m (mOf τ) + 1) / (2 * (C_lip_m (mOf τ) + 1)) < 1 :=
          (div_lt_one (by linarith only [hClipPos (mOf τ)])).mpr (by linarith)
        nlinarith only [hF, hPos]
      linarith only [h1, h2, h4, h5]
  -- Extend each rational-time tail `limPt (τ, ·)` from `ℚ` to `ℝ`
  have hExtRat (τ : QTime) := exists_lipschitz_extension_from_rat hM0.le hRbndPos.le
    (hClipPos (mOf τ)).le (hLimAnti τ) (hLimLip τ) (hLimSupp τ).1 (hLimSupp τ).2
  choose T_rat hTrat_eq hTrat_anti hTrat_lip hTrat_left hTrat_right using hExtRat
  -- Uniform `TallTailApprox` convergence of `νDet (φ m) τ` to `T_rat τ` for every fixed `τ : QTime`
  have hRatConv (τ : QTime) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m in atTop, TallTailApprox ε
        (fun z => (νDet (φ m) τ).real (Ici z)) (T_rat τ) := by
    let R_max : ℝ := max R_bnd (R_sup_m (mOf τ))
    have hRmax0 : 0 ≤ R_max := hRbndPos.le.trans (le_max_left _ _)
    let N_m : ℕ := max 1 ⌈(2 * (R_max + 1)) / (ε / (6 * (C_lip_m (mOf τ) + 1)))⌉₊
    have hNmPos : 0 < N_m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hNmR : (0 : ℝ) < N_m := by exact_mod_cast hNmPos
    let step : ℝ := (2 * (R_max + 1)) / (N_m : ℝ)
    have hStepPos : 0 < step := div_pos (by positivity) hNmR
    have hStepLe : step ≤ ε / (6 * (C_lip_m (mOf τ) + 1)) := by
      rw [div_le_iff₀ hNmR]
      have h1 : (2 * (R_max + 1)) / (ε / (6 * (C_lip_m (mOf τ) + 1))) ≤ (N_m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have h2 := (div_le_iff₀ (div_pos hε (by linarith only [hClipPos (mOf τ)]))).mp h1
      linarith only [h2]
    have hPick (i : Fin (N_m + 1)) : ∃ q : ℚ,
        -R_max + (i.val : ℝ) * step - step / 4 < (q : ℝ) ∧
        (q : ℝ) < -R_max + (i.val : ℝ) * step + step / 4 :=
      exists_rat_btwn (by linarith only [hStepPos])
    choose qMesh hqLo hqHi using hPick
    have hEvMesh : ∀ᶠ m in atTop, ∀ i : Fin (N_m + 1),
        |(νDet (φ m) τ).real (Ici (qMesh i : ℝ)) - T_rat τ (qMesh i : ℝ)| ≤ ε / 2 := by
      rw [eventually_all]
      intro i
      have hT := hPtLim τ (qMesh i)
      rw [← hTrat_eq τ (qMesh i)] at hT
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT (ε / 2) (half_pos hε)
      exact Filter.eventually_atTop.mpr ⟨N, fun m hm => by simpa only [Real.dist_eq] using (hN m hm).le⟩
    filter_upwards [hφAtTop.eventually_ge_atTop (K₀_m (mOf τ)), hEvMesh] with m hm hCloseM
    obtain ⟨hFin, hTot, hLipDet, hSuppDet, _⟩ := hνDet_spec (φ m) τ hm
    have hDetLeft (x : ℝ) (hx : x ≤ -R_max) : (νDet (φ m) τ).real (Ici x) = M := by
      have hSub : (Ici x)ᶜ ⊆ (Icc (-R_sup_m (mOf τ)) (R_sup_m (mOf τ)))ᶜ := fun y hy hIn =>
        hy (hx.trans ((neg_le_neg (le_max_right R_bnd _)).trans hIn.1))
      have hCompl0 : νDet (φ m) τ (Ici x)ᶜ = 0 := measure_mono_null hSub hSuppDet
      have hSum : νDet (φ m) τ (Ici x) + νDet (φ m) τ (Ici x)ᶜ = νDet (φ m) τ univ :=
        measure_add_measure_compl measurableSet_Ici
      rw [hCompl0, add_zero, hTot] at hSum
      rw [measureReal_def, hSum, ENNReal.toReal_ofReal hM0.le]
    have hDetRight (x : ℝ) (hx : R_max ≤ x) : (νDet (φ m) τ).real (Ici x) = 0 := by
      have hZero : (νDet (φ m) τ).real (Ici x) ≤ 0 := by
        by_contra! hPos
        have hStep0 : ∀ δ > 0, (νDet (φ m) τ).real (Ici (x + δ)) = 0 := fun δ hδ => by
          have hS0 : Ici (x + δ) ⊆ (Icc (-R_sup_m (mOf τ)) (R_sup_m (mOf τ)))ᶜ := fun y hy hIn =>
            (not_lt.mpr (hIn.2.trans (le_max_right R_bnd _))) (by linarith only [hx, hδ, mem_Ici.mp hy])
          rw [measureReal_def, measure_mono_null hS0 hSuppDet, ENNReal.toReal_zero]
        let δ := (νDet (φ m) τ).real (Ici x) / (2 * (C_lip_m (mOf τ) + 1))
        have hδ : 0 < δ := div_pos hPos (by linarith only [hClipPos (mOf τ)])
        have h1 := hLipDet x (x + δ) (by linarith only [hδ])
        rw [hStep0 δ hδ, sub_zero, add_sub_cancel_left] at h1
        have h2 : C_lip_m (mOf τ) * δ < (νDet (φ m) τ).real (Ici x) := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hClipPos (mOf τ)])]
          nlinarith only [hPos, hClipPos (mOf τ)]
        linarith only [h1, h2]
      exact le_antisymm hZero ENNReal.toReal_nonneg
    have hUnif (z : ℝ) : |(νDet (φ m) τ).real (Ici z) - T_rat τ z| ≤ ε := by
      by_cases hzL : z ≤ -R_max
      · rw [hDetLeft z hzL, hTrat_left τ z (hzL.trans (neg_le_neg (le_max_left _ _))), sub_self, abs_zero]
        exact hε.le
      · by_cases hzR : R_max ≤ z
        · rw [hDetRight z hzR, hTrat_right τ z ((le_max_left _ _).trans hzR), sub_self, abs_zero]
          exact hε.le
        · push_neg at hzL hzR
          let j : ℕ := min ⌊(z + R_max) / step⌋₊ N_m
          have hjLt : j < N_m + 1 := lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)
          let jF : Fin (N_m + 1) := ⟨j, hjLt⟩
          have hDist : |z - (qMesh jF : ℝ)| ≤ 5 * step / 4 := by
            have hLo : -R_max + (j : ℝ) * step ≤ z := by
              have h1 : (j : ℝ) ≤ (⌊(z + R_max) / step⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
              have h2 : (⌊(z + R_max) / step⌋₊ : ℝ) ≤ (z + R_max) / step :=
                Nat.floor_le (div_nonneg (by linarith only [hzL]) hStepPos.le)
              have h3 := (le_div_iff₀ hStepPos).mp (h1.trans h2)
              linarith only [h3]
            have hHi : z ≤ -R_max + ((j : ℝ) + 1) * step := by
              by_cases hCap : ⌊(z + R_max) / step⌋₊ ≤ N_m
              · have hjEq : j = ⌊(z + R_max) / step⌋₊ := min_eq_left hCap
                rw [hjEq]
                have h1 : (z + R_max) / step < (⌊(z + R_max) / step⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
                have h2 := (div_lt_iff₀ hStepPos).mp h1; linarith only [h2]
              · have hjEq : j = N_m := min_eq_right (by omega)
                rw [hjEq]
                have hMul : (N_m : ℝ) * step = 2 * (R_max + 1) := mul_div_cancel₀ _ hNmR.ne'
                nlinarith only [hMul, hStepPos, hzR]
            rw [abs_le]
            exact ⟨by linarith only [hLo, hqHi jF, hStepPos], by linarith only [hHi, hqLo jF, hStepPos]⟩
          have hLipAbs {F : ℝ → ℝ} (hFA : Antitone F)
              (hFL : ∀ x y, x ≤ y → F x - F y ≤ C_lip_m (mOf τ) * (y - x)) (x y : ℝ) :
              |F x - F y| ≤ C_lip_m (mOf τ) * |x - y| := by
            rcases le_total x y with hxy | hyx
            · rw [abs_of_nonneg (sub_nonneg.mpr (hFA hxy)), abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr hxy)]
              exact hFL x y hxy
            · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hFA hyx)),
                abs_of_nonneg (sub_nonneg.mpr hyx)]
              exact hFL y x hyx
          have h1 := hLipAbs (fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _))
            hLipDet z (qMesh jF : ℝ)
          have h2 := hCloseM jF
          have h3 := hLipAbs (hTrat_anti τ) (hTrat_lip τ) (qMesh jF : ℝ) z
          rw [abs_sub_comm (qMesh jF : ℝ) z] at h3
          have hStepSmall : C_lip_m (mOf τ) * |z - (qMesh jF : ℝ)| ≤ ε / 4 := by
            have hA := mul_le_mul_of_nonneg_left hDist (hClipPos (mOf τ)).le
            have hB := mul_le_mul_of_nonneg_left hStepLe (by linarith only [hClipPos (mOf τ)] : 0 ≤ (5 / 4 : ℝ) * C_lip_m (mOf τ))
            have hC1 : C_lip_m (mOf τ) / (C_lip_m (mOf τ) + 1) ≤ 1 :=
              (div_le_one (by linarith only [hClipPos (mOf τ)])).mpr (by linarith)
            calc C_lip_m (mOf τ) * |z - (qMesh jF : ℝ)|
                ≤ (5 / 4 : ℝ) * C_lip_m (mOf τ) * step := by linarith only [hA]
              _ ≤ (5 / 4 : ℝ) * C_lip_m (mOf τ) * (ε / (6 * (C_lip_m (mOf τ) + 1))) := hB
              _ = (5 / 24 : ℝ) * (C_lip_m (mOf τ) / (C_lip_m (mOf τ) + 1)) * ε := by
                  field_simp [(by linarith only [hClipPos (mOf τ)] : C_lip_m (mOf τ) + 1 ≠ 0)]; ring
              _ ≤ (5 / 24 : ℝ) * 1 * ε := by gcongr
              _ ≤ ε / 4 := by linarith only [hε]
          have hTri1 := abs_sub_le ((νDet (φ m) τ).real (Ici z))
            ((νDet (φ m) τ).real (Ici (qMesh jF : ℝ))) (T_rat τ z)
          have hTri2 := abs_sub_le ((νDet (φ m) τ).real (Ici (qMesh jF : ℝ)))
            (T_rat τ (qMesh jF : ℝ)) (T_rat τ z)
          linarith only [hTri1, hTri2, h1, h2, h3, hStepSmall]
    intro z
    have h1 := abs_le.mp (hUnif z)
    have hA1 : T_rat τ (z + ε) ≤ T_rat τ z := hTrat_anti τ (by linarith only [hε])
    have hA2 : T_rat τ z ≤ T_rat τ (z - ε) := hTrat_anti τ (by linarith only [hε])
    exact ⟨by linarith only [h1.1, hA1], by linarith only [h1.2, hA2]⟩
  -- Grid-oscillation transfer: for any `D ≥ 2`, two rational times `τ₁, τ₂` within `1/D` satisfy `TallTailApprox`
  have hEmpOsc {n k : ℕ} {x y : Fin n → ℝ} {η : ℝ} (hη : 0 ≤ η)
      (hxy : ∀ j : Fin n, |x j - y j| ≤ η) :
      TallTailApprox η (tallEmpiricalTail k x) (tallEmpiricalTail k y) := by
    intro z
    constructor
    · refine (sub_le_self _ hη).trans (tallEmpiricalTail_le_of_inclusion fun j hj => ?_)
      have := (abs_le.mp (hxy j)).1; linarith only [this, hj]
    · refine (tallEmpiricalTail_le_of_inclusion fun j hj => ?_).trans (le_add_of_nonneg_right hη)
      have := (abs_le.mp (hxy j)).2; linarith only [this, hj]
  -- Helper: endpoint tails `T₀, T₁`
  let μ₀ := tallRankProfileMeasure G M
  let μ₁ := tallRankProfileMeasure H M
  have hGM := measurable_tallRankProfile_of_continuousOn hM0.le hG.1
  have hHM := measurable_tallRankProfile_of_continuousOn hM0.le hH.1
  have hμ₀Tot : μ₀ univ = ENNReal.ofReal M := by
    have h1 := tallRankProfileMeasure_total hM0.le hGM
    have hFin : μ₀ univ ≠ ∞ := by
      unfold μ₀ tallRankProfileMeasure
      rw [Measure.map_apply hGM MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hFin]; exact congrArg ENNReal.ofReal h1
  have hμ₁Tot : μ₁ univ = ENNReal.ofReal M := by
    have h1 := tallRankProfileMeasure_total hM0.le hHM
    have hFin : μ₁ univ ≠ ∞ := by
      unfold μ₁ tallRankProfileMeasure
      rw [Measure.map_apply hHM MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hFin]; exact congrArg ENNReal.ofReal h1
  -- Time oscillation between any two times in `{0, 1} ∪ QTime`
  let T_base (t : UnitTime) : ℝ → ℝ :=
    if h0 : (t : ℝ) = 0 then fun z => μ₀.real (Ici z)
    else if h1 : (t : ℝ) = 1 then fun z => μ₁.real (Ici z)
    else if hq : ∃ q : QTime, (q.1 : ℝ) = (t : ℝ) then T_rat (Classical.choose hq)
    else fun _ => 0
  have hTbase0 : T_base unitTimeZero = fun z => μ₀.real (Ici z) := by
    dsimp only [T_base]; rw [dif_pos (show (unitTimeZero : ℝ) = 0 from rfl)]
  have hTbase1 : T_base unitTimeOne = fun z => μ₁.real (Ici z) := by
    dsimp only [T_base]
    rw [dif_neg (by change (1 : ℝ) ≠ 0; norm_num), dif_pos (show (unitTimeOne : ℝ) = 1 from rfl)]
  have hTbase_eq_rat (τ : QTime) : T_base (toUT τ) = T_rat τ := by
    have h0 : (toUT τ : ℝ) ≠ 0 := τ.2.1.ne'
    have h1 : (toUT τ : ℝ) ≠ 1 := τ.2.2.ne
    have hq : ∃ q : QTime, (q.1 : ℝ) = (toUT τ : ℝ) := ⟨τ, rfl⟩
    dsimp only [T_base]; rw [dif_neg h0, dif_neg h1, dif_pos hq]
    have hEq : Classical.choose hq = τ := Subtype.ext (Rat.cast_injective (Classical.choose_spec hq))
    rw [hEq]
  have hTbase_conv_single (t : UnitTime) (ht : t = unitTimeZero ∨ t = unitTimeOne ∨ ∃ τ : QTime, toUT τ = t)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m in atTop,
        (freeOrderedBridgeMeasure
          (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
          (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)))).real
          {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
            TallTailApprox ε
              (tallEmpiricalTail (kSeq (φ m)) (fun i => p i t / tallBridgeHeightScale (kSeq (φ m))))
              (T_base t)}ᶜ ≤
          Real.exp (-(100 / 96 : ℝ) * Real.log (nSeq (φ m) : ℝ) ^ 2) := by
    rcases ht with rfl | rfl | ⟨τ, rfl⟩
    · -- `t = 0`: deterministic endpoint `tallRankReferenceSample G`
      have hEvG := hφAtTop.eventually (eventually_tallRankReferenceSample_tailApprox hM0 hε hG.2.1 hG.1)
      filter_upwards [hEvG] with m ⟨hkPos, hRef⟩
      have hkR : (0 : ℝ) < kSeq (φ m) := by exact_mod_cast hkPos
      have hMass : (nSeq (φ m) : ℝ) / (kSeq (φ m) : ℝ) = M := (div_eq_iff hkR.ne').mpr (hnSpec (φ m)).2
      have hApproxG := (hRef (nSeq (φ m)) hMass).2
      haveI := hBridgeProb m hkPos
      let Q := freeOrderedBridgeMeasure
        (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
        (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)))
      have hAE : ∀ᵐ p ∂Q, p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          ∀ i : Fin (nSeq (φ m)), p i unitTimeZero = tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)) i := by
        have hOrdAE : ∀ᵐ p ∂Q, p ∈ freeBridgeOrdered (nSeq (φ m)) := by
          rw [ae_iff]
          have hEq0 : Q.real (freeBridgeOrdered (nSeq (φ m)))ᶜ = 0 := by
            rw [freeOrderedBridgeMeasure_real_apply, measureReal_restrict_apply (measurableSet_freeBridgeOrdered _).compl,
              compl_inter_self, measureReal_empty, zero_div]
          have hFin : Q (freeBridgeOrdered (nSeq (φ m)))ᶜ ≠ ∞ := measure_ne_top _ _
          exact ((ENNReal.toReal_eq_zero_iff _).mp hEq0).resolve_right hFin
        have hEndAE : ∀ᵐ p ∂Q, ∀ i : Fin (nSeq (φ m)),
            p i unitTimeZero = tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)) i := by
          have hEach (i : Fin (nSeq (φ m))) :
              ∀ᵐ p ∂independentUnitBridges (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
                (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m))),
                p i unitTimeZero = tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)) i := by
            have hEval := measurePreserving_eval
              (fun j : Fin (nSeq (φ m)) => brownianUnitBridgeFromTo
                (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)) j)
                (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)) j)) i
            have h0 : ∀ᵐ f ∂brownianUnitBridgeFromTo
                (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)) i)
                (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)) i),
                f unitTimeZero = tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)) i := by
              exact (brownianUnitBridgeFromTo_endpoints_ae _ _).mono fun _ hf => hf.1
            exact hEval.quasiMeasurePreserving.ae h0
          have hAll := ae_all_iff.mpr hEach
          dsimp only [Q, freeOrderedBridgeMeasure]
          have hRes := ae_restrict_of_ae (s := freeBridgeOrdered (nSeq (φ m))) hAll
          rw [ae_iff] at hRes ⊢
          rw [Measure.smul_apply, smul_eq_mul, hRes, mul_zero]
        filter_upwards [hOrdAE, hEndAE] with p h1 h2; exact ⟨h1, h2⟩
      have hSubAE : ∀ᵐ p ∂Q, p ∈ {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          TallTailApprox ε
            (tallEmpiricalTail (kSeq (φ m)) (fun i => p i unitTimeZero / tallBridgeHeightScale (kSeq (φ m))))
            (T_base unitTimeZero)} := by
        filter_upwards [hAE] with p ⟨hpOrd, hp0⟩
        refine ⟨hpOrd, ?_⟩
        have hEqArr : (fun i => p i unitTimeZero / tallBridgeHeightScale (kSeq (φ m))) =
            tallRankReferenceSample G (kSeq (φ m)) (nSeq (φ m)) := by
          funext i; rw [hp0 i]; exact congrFun (tallFixedBridgeEndpoint_normalized hkPos) i
        rw [hEqArr, hTbase0]
        exact hApproxG
      have hZero : Q {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          TallTailApprox ε
            (tallEmpiricalTail (kSeq (φ m)) (fun i => p i unitTimeZero / tallBridgeHeightScale (kSeq (φ m))))
            (T_base unitTimeZero)}ᶜ = 0 := ae_iff.mp hSubAE
      change Q.real _ ≤ _
      rw [measureReal_def, hZero, ENNReal.toReal_zero]
      exact Real.exp_nonneg _
    · -- `t = 1`: deterministic endpoint `tallRankReferenceSample H`
      have hEvH := hφAtTop.eventually (eventually_tallRankReferenceSample_tailApprox hM0 hε hH.2.1 hH.1)
      filter_upwards [hEvH] with m ⟨hkPos, hRef⟩
      have hkR : (0 : ℝ) < kSeq (φ m) := by exact_mod_cast hkPos
      have hMass : (nSeq (φ m) : ℝ) / (kSeq (φ m) : ℝ) = M := (div_eq_iff hkR.ne').mpr (hnSpec (φ m)).2
      have hApproxH := (hRef (nSeq (φ m)) hMass).2
      haveI := hBridgeProb m hkPos
      let Q := freeOrderedBridgeMeasure
        (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
        (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)))
      have hAE : ∀ᵐ p ∂Q, p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          ∀ i : Fin (nSeq (φ m)), p i unitTimeOne = tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)) i := by
        have hOrdAE : ∀ᵐ p ∂Q, p ∈ freeBridgeOrdered (nSeq (φ m)) := by
          rw [ae_iff]
          have hEq0 : Q.real (freeBridgeOrdered (nSeq (φ m)))ᶜ = 0 := by
            rw [freeOrderedBridgeMeasure_real_apply, measureReal_restrict_apply (measurableSet_freeBridgeOrdered _).compl,
              compl_inter_self, measureReal_empty, zero_div]
          exact ((ENNReal.toReal_eq_zero_iff _).mp hEq0).resolve_right (measure_ne_top _ _)
        have hEndAE : ∀ᵐ p ∂Q, ∀ i : Fin (nSeq (φ m)),
            p i unitTimeOne = tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)) i := by
          have hEach (i : Fin (nSeq (φ m))) :
              ∀ᵐ p ∂independentUnitBridges (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
                (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m))),
                p i unitTimeOne = tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)) i := by
            have hEval := measurePreserving_eval
              (fun j : Fin (nSeq (φ m)) => brownianUnitBridgeFromTo
                (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)) j)
                (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)) j)) i
            have h0 : ∀ᵐ f ∂brownianUnitBridgeFromTo
                (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)) i)
                (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)) i),
                f unitTimeOne = tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)) i := by
              exact (brownianUnitBridgeFromTo_endpoints_ae _ _).mono fun _ hf => hf.2
            exact hEval.quasiMeasurePreserving.ae h0
          have hAll := ae_all_iff.mpr hEach
          dsimp only [Q, freeOrderedBridgeMeasure]
          have hRes := ae_restrict_of_ae (s := freeBridgeOrdered (nSeq (φ m))) hAll
          rw [ae_iff] at hRes ⊢
          rw [Measure.smul_apply, smul_eq_mul, hRes, mul_zero]
        filter_upwards [hOrdAE, hEndAE] with p h1 h2; exact ⟨h1, h2⟩
      have hSubAE : ∀ᵐ p ∂Q, p ∈ {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          TallTailApprox ε
            (tallEmpiricalTail (kSeq (φ m)) (fun i => p i unitTimeOne / tallBridgeHeightScale (kSeq (φ m))))
            (T_base unitTimeOne)} := by
        filter_upwards [hAE] with p ⟨hpOrd, hp1⟩
        refine ⟨hpOrd, ?_⟩
        have hEqArr : (fun i => p i unitTimeOne / tallBridgeHeightScale (kSeq (φ m))) =
            tallRankReferenceSample H (kSeq (φ m)) (nSeq (φ m)) := by
          funext i; rw [hp1 i]; exact congrFun (tallFixedBridgeEndpoint_normalized hkPos) i
        rw [hEqArr, hTbase1]
        exact hApproxH
      have hZero : Q {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          TallTailApprox ε
            (tallEmpiricalTail (kSeq (φ m)) (fun i => p i unitTimeOne / tallBridgeHeightScale (kSeq (φ m))))
            (T_base unitTimeOne)}ᶜ = 0 := ae_iff.mp hSubAE
      change Q.real _ ≤ _
      rw [measureReal_def, hZero, ENNReal.toReal_zero]
      exact Real.exp_nonneg _
    · -- `t = toUT τ` for `τ : QTime`
      filter_upwards [hφAtTop.eventually_ge_atTop (K₀_m (mOf τ)),
        hCorErrZero.eventually_le_const (half_pos hε),
        hRatConv τ (ε / 2) (half_pos hε)] with m hm hErr hRC
      obtain ⟨_, _, _, _, hCorP⟩ := hνDet_spec (φ m) τ hm
      have hP := hCorP (ε / 2) (half_pos hε) hErr
      have hSub : {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          TallTailApprox (ε / 2)
            (tallEmpiricalTail (kSeq (φ m)) (fun i => p i (toUT τ) / tallBridgeHeightScale (kSeq (φ m))))
            (fun z => (νDet (φ m) τ).real (Ici z))} ⊆
          {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
          TallTailApprox ε
            (tallEmpiricalTail (kSeq (φ m)) (fun i => p i (toUT τ) / tallBridgeHeightScale (kSeq (φ m))))
            (T_base (toUT τ))} := by
        rintro p ⟨hpOrd, hpA⟩
        refine ⟨hpOrd, ?_⟩
        rw [hTbase_eq_rat τ]
        simpa only [add_halves] using hpA.trans hRC
      haveI := hBridgeProb m (by dsimp only [Function.comp_apply] at hm; have := hK04 (mOf τ); omega)
      exact (measureReal_mono (compl_subset_compl.mpr hSub) (measure_ne_top _ _)).trans hP
  -- Time Hölder modulus on `{0, 1} ∪ QTime`
  have hBaseHolder (s t : UnitTime)
      (hs : s = unitTimeZero ∨ s = unitTimeOne ∨ ∃ τ : QTime, toUT τ = s)
      (ht : t = unitTimeZero ∨ t = unitTimeOne ∨ ∃ τ : QTime, toUT τ = t)
      (D : ℕ) (hD : 2 ≤ D) (hDist : |(t : ℝ) - (s : ℝ)| ≤ (D : ℝ)⁻¹) :
      TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))) (T_base s) (T_base t) := by
    have hDPos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hηPos : 0 < 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    have hBaseAnti : Antitone (T_base t) := by
      rcases ht with rfl | rfl | ⟨τ, rfl⟩
      · haveI : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀Tot]; exact ENNReal.ofReal_lt_top⟩
        rw [hTbase0]
        exact fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top μ₀ _)
      · haveI : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁Tot]; exact ENNReal.ofReal_lt_top⟩
        rw [hTbase1]
        exact fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top μ₁ _)
      · rw [hTbase_eq_rat τ]; exact hTrat_anti τ
    -- Prove `TallTailApprox (2*C_osc*D^(-1/3) + 2*ε)` for every `ε > 0`, then pass `ε → 0`
    have hApproxPlus (ε : ℝ) (hε : 0 < ε) :
        TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) + 2 * ε) (T_base s) (T_base t) := by
      obtain ⟨m, hm25, hP0, hP1, hP2, hPs, hPt⟩ :=
        ((hφAtTop.eventually_ge_atTop 25).and
         (((hOscProbZero D).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
          ((hCorProbZero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
           ((hCorProbZero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
            ((hTbase_conv_single s hs ε hε).and (hTbase_conv_single t ht ε hε)))))).exists
      dsimp only [Function.comp_apply] at hm25
      haveI := hBridgeProb m (by omega)
      obtain ⟨E0, _, hE0P, hE0G⟩ := hOsc D hD (kSeq (φ m)) hm25 (nSeq (φ m)) (hnSpec (φ m)).1 (hnSpec (φ m)).2
      let Es := {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
        TallTailApprox ε (tallEmpiricalTail (kSeq (φ m)) (fun i => p i s / tallBridgeHeightScale (kSeq (φ m)))) (T_base s)}
      let Et := {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
        TallTailApprox ε (tallEmpiricalTail (kSeq (φ m)) (fun i => p i t / tallBridgeHeightScale (kSeq (φ m)))) (T_base t)}
      let Q := freeOrderedBridgeMeasure
        (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
        (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)))
      have hInter : ((E0 ∩ Es) ∩ Et).Nonempty := by
        by_contra hEmp
        have hTot : Q.real ((E0 ∩ Es) ∩ Et)ᶜ = 1 := by
          rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_def, measure_univ,
            ENNReal.toReal_one]
        have hSub : Q.real ((E0 ∩ Es) ∩ Et)ᶜ ≤ Q.real E0ᶜ + Q.real Esᶜ + Q.real Etᶜ := by
          rw [compl_inter, compl_inter]
          exact (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
        linarith only [hTot, hSub, hE0P, hPs, hPt, hP0, hP1, hP2]
      obtain ⟨p, ⟨hp0, hps⟩, hpt⟩ := hInter
      have hMove := hEmpOsc (k := kSeq (φ m)) hηPos.le
        (fun j => by rw [abs_sub_comm]; exact (hE0G p hp0).2.2 j s t hDist)
      have hChain := (hps.2.swap.trans hMove).trans hpt.2
      simpa only [show ε + 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) + ε =
        2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) + 2 * ε by ring] using hChain
    -- Let `ε → 0⁺` using right-continuity of `T_base t` (Wait: `T_base t` is left-continuous! Specifically `Ici` is right-continuous from below!)
    -- Actually `T_base t` is continuous for `t ∈ QTime`, and for `t ∈ {0, 1}` we can pass `ε → 0` for `Ici (z + η)`?
    -- Wait: at an atom of `μ₀` or `μ₁`, `z ↦ μ₀.real (Ici z)` is LEFT-continuous, NOT right-continuous!
    -- Wait: let's check BOTH inequalities as `ε → 0⁺`!
    -- Upper bound: `T_base s z ≤ T_base t (z - η - 2 ε) + η + 2 ε`. As `ε → 0⁺`, `z - η - 2 ε ↗ z - η`!
    --   WAIT: `Ici (z - η - 2 ε) ↓ Ici (z - η)`, so `μ.real (Ici (z - η - 2 ε)) ↓ μ.real (Ici (z - η))`!
    --   THAT'S CONTINUITY FROM ABOVE (`tendsto_measure_iInter_atTop`), WHICH HOLDS FOR **EVERY** FINITE MEASURE (EVEN WITH ATOMS)!!
    -- Lower bound: `T_base t (z + η + 2 ε) - η - 2 ε ≤ T_base s z`.
    --   Wait: if `t` has an atom at `z + η`, `T_base t (z + η + 2 ε) → μ(Ioi (z + η))` which could be `< μ(Ici (z + η))`!
    --   HOWEVER, by symmetry (`swap`!), the lower bound `T_base t (z + η) - η ≤ T_base s z` is EQUIVALENT to the UPPER bound
    --   `T_base t w ≤ T_base s (w - η) + η` (at `w = z + η`), which ONLY uses continuity from ABOVE of `T_base s`!!
    --   OH!! WHAT A GENIUS OBSERVATION!!
    have hUpperLim {u v : UnitTime}
        (hv : v = unitTimeZero ∨ v = unitTimeOne ∨ ∃ τ : QTime, toUT τ = v)
        (hPlus : ∀ ε > 0, TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) + 2 * ε) (T_base u) (T_base v))
        (z : ℝ) :
        T_base u z ≤ T_base v (z - 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))) +
          2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) := by
      let η := 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))
      have hLeftCont (w : ℝ) : Tendsto (fun j : ℕ => T_base v (w - 2 * (((j : ℝ) + 1)⁻¹))) atTop (𝓝 (T_base v w)) := by
        rcases hv with rfl | rfl | ⟨τ, rfl⟩
        · haveI : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀Tot]; exact ENNReal.ofReal_lt_top⟩
          have hAnt : Antitone (fun j : ℕ => Ici (w - 2 * (((j : ℝ) + 1)⁻¹))) := fun i j hij =>
            Ici_subset_Ici.mpr (by
              have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)
                (add_le_add_left (by exact_mod_cast hij : (i : ℝ) ≤ j) 1)
              linarith only [h1])
          have hInter : (⋂ j : ℕ, Ici (w - 2 * (((j : ℝ) + 1)⁻¹))) = Ici w := by
            ext x; simp only [mem_iInter, mem_Ici]
            constructor
            · intro hx; by_contra! hlt
              have hT : Tendsto (fun j : ℕ => 2 * (((j : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
                have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
                  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
                simpa only [mul_zero, Function.comp_def] using! (tendsto_inv_atTop_zero.comp h1).const_mul 2
              obtain ⟨j, hj⟩ := (hT.eventually_lt_const (sub_pos.mpr hlt)).exists
              have := hx j; linarith only [this, hj]
            · intro hx j; have : (0 : ℝ) < 2 * (((j : ℝ) + 1)⁻¹) := by positivity
              linarith only [hx, this]
          have hM := tendsto_measure_iInter_atTop (μ := μ₀) (fun _ => measurableSet_Ici.nullMeasurableSet)
            hAnt ⟨0, measure_ne_top _ _⟩
          rw [hInter] at hM
          rw [hTbase0]
          simpa only [Function.comp_def, measureReal_def] using! (ENNReal.tendsto_toReal (measure_ne_top μ₀ _)).comp hM
        · haveI : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁Tot]; exact ENNReal.ofReal_lt_top⟩
          have hAnt : Antitone (fun j : ℕ => Ici (w - 2 * (((j : ℝ) + 1)⁻¹))) := fun i j hij =>
            Ici_subset_Ici.mpr (by
              have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)
                (add_le_add_left (by exact_mod_cast hij : (i : ℝ) ≤ j) 1)
              linarith only [h1])
          have hInter : (⋂ j : ℕ, Ici (w - 2 * (((j : ℝ) + 1)⁻¹))) = Ici w := by
            ext x; simp only [mem_iInter, mem_Ici]
            constructor
            · intro hx; by_contra! hlt
              have hT : Tendsto (fun j : ℕ => 2 * (((j : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
                have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
                  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
                simpa only [mul_zero, Function.comp_def] using! (tendsto_inv_atTop_zero.comp h1).const_mul 2
              obtain ⟨j, hj⟩ := (hT.eventually_lt_const (sub_pos.mpr hlt)).exists
              have := hx j; linarith only [this, hj]
            · intro hx j; have : (0 : ℝ) < 2 * (((j : ℝ) + 1)⁻¹) := by positivity
              linarith only [hx, this]
          have hM := tendsto_measure_iInter_atTop (μ := μ₁) (fun _ => measurableSet_Ici.nullMeasurableSet)
            hAnt ⟨0, measure_ne_top _ _⟩
          rw [hInter] at hM
          rw [hTbase1]
          simpa only [Function.comp_def, measureReal_def] using! (ENNReal.tendsto_toReal (measure_ne_top μ₁ _)).comp hM
        · rw [hTbase_eq_rat τ]
          have hCont : Continuous (T_rat τ) := by
            rw [Metric.continuous_iff]
            intro x ε hε
            refine ⟨ε / (C_lip_m (mOf τ) + 1), div_pos hε (by linarith only [hClipPos (mOf τ)]), fun y hy => ?_⟩
            rw [Real.dist_eq] at hy ⊢
            rcases le_total x y with hxy | hyx
            · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hTrat_anti τ hxy))]
              have h1 := hTrat_lip τ x y hxy
              rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy
              have h2 := mul_le_mul_of_nonneg_left hy.le (hClipPos (mOf τ)).le
              have h3 : C_lip_m (mOf τ) * (ε / (C_lip_m (mOf τ) + 1)) < ε := by
                rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hClipPos (mOf τ)])]
                nlinarith only [hε, hClipPos (mOf τ)]
              linarith only [h1, h2, h3]
            · rw [abs_of_nonneg (sub_nonneg.mpr (hTrat_anti τ hyx))]
              have h1 := hTrat_lip τ y x hyx
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy
              have h2 := mul_le_mul_of_nonneg_left hy.le (hClipPos (mOf τ)).le
              have h3 : C_lip_m (mOf τ) * (ε / (C_lip_m (mOf τ) + 1)) < ε := by
                rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hClipPos (mOf τ)])]
                nlinarith only [hε, hClipPos (mOf τ)]
              linarith only [h1, h2, h3]
          have hArg : Tendsto (fun j : ℕ => w - 2 * (((j : ℝ) + 1)⁻¹)) atTop (𝓝 w) := by
            have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
              tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
            simpa only [mul_zero, sub_zero, Function.comp_def] using!
              tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp h1).const_mul 2)
          exact (hCont.continuousAt.tendsto).comp hArg
      have hLimRHS : Tendsto (fun j : ℕ =>
          T_base v (z - η - 2 * (((j : ℝ) + 1)⁻¹)) + (η + 2 * (((j : ℝ) + 1)⁻¹))) atTop
          (𝓝 (T_base v (z - η) + η)) := by
        have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun j : ℕ => η + 2 * (((j : ℝ) + 1)⁻¹)) atTop (𝓝 η) := by
          simpa only [mul_zero, add_zero, Function.comp_def] using!
            tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp h1).const_mul 2)
        exact (hLeftCont (z - η)).add h2
      refine ge_of_tendsto hLimRHS (Eventually.of_forall fun j => ?_)
      have hjPos : 0 < ((j : ℝ) + 1)⁻¹ := by positivity
      have hUp := (hPlus (((j : ℝ) + 1)⁻¹) hjPos z).2
      simpa only [η, sub_add_eq_sub_sub] using hUp
    intro z
    constructor
    · have hSym := hUpperLim hs (fun ε hε => (hApproxPlus ε hε).swap)
        (z + 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))
      rw [add_sub_cancel_right] at hSym
      linarith only [hSym]
    · exact hUpperLim ht hApproxPlus z
  -- Uniform-in-`δ` Lipschitz bound on `T_rat` for ALL `τ ∈ [δ, 1 - δ]`
  have hUnifLipRat (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
      ∃ C_δ > (0 : ℝ), ∀ τ : QTime, δ ≤ (τ.1 : ℝ) → (τ.1 : ℝ) ≤ 1 - δ →
        ∀ x y : ℝ, x ≤ y → T_rat τ x - T_rat τ y ≤ C_δ * (y - x) := by
    -- Find `m0` with `δLev m0 ≤ δ`
    let m0 : ℕ := ⌈δ⁻¹⌉₊
    have hm0Le : δLev m0 ≤ δ := by
      have h1 : δ⁻¹ ≤ 2 * ((m0 : ℝ) + 2) := by
        have := Nat.le_ceil δ⁻¹; linarith only [this, inv_pos.mpr hδ0]
      dsimp only [δLev]; simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ0) h1
    let C_δ : ℝ := 1 + ∑ m ∈ Finset.range (m0 + 1), C_lip_m m
    have hCδPos : 0 < C_δ := by
      have hSum : 0 ≤ ∑ m ∈ Finset.range (m0 + 1), C_lip_m m :=
        Finset.sum_nonneg fun m _ => (hClipPos m).le
      dsimp only [C_δ]; linarith only [hSum]
    refine ⟨C_δ, hCδPos, fun τ hτLo hτHi x y hxy => ?_⟩
    have hmLe : mOf τ ≤ m0 := Nat.find_min' (hExistsLev τ)
      ⟨hm0Le.trans hτLo, hτHi.trans (by linarith only [hm0Le])⟩
    have hCLe : C_lip_m (mOf τ) ≤ C_δ := by
      have hMem : mOf τ ∈ Finset.range (m0 + 1) := Finset.mem_range.mpr (by omega)
      have h1 := Finset.single_le_sum (fun m _ => (hClipPos m).le) hMem
      dsimp only [C_δ]; linarith only [h1]
    exact (hTrat_lip τ x y hxy).trans (mul_le_mul_of_nonneg_right hCLe (sub_nonneg.mpr hxy))
  -- Extend `T_rat` continuously to ALL interior times `t ∈ (0, 1)`
  have hInteriorExt (t : UnitTime) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
      ∃ T : ℝ → ℝ,
        (∀ D : ℕ, 2 ≤ D → ∀ τ : QTime, |(t : ℝ) - (τ.1 : ℝ)| < (D : ℝ)⁻¹ →
          TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))) (T_rat τ) T) ∧
        Antitone T ∧
        (∀ x : ℝ, x ≤ -R_bnd → T x = M) ∧
        (∀ x : ℝ, R_bnd ≤ x → T x = 0) ∧
        ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), δ ≤ (t : ℝ) → (t : ℝ) ≤ 1 - δ →
          ∀ C_δ > (0 : ℝ),
            (∀ τ : QTime, δ ≤ (τ.1 : ℝ) → (τ.1 : ℝ) ≤ 1 - δ →
              ∀ x y : ℝ, x ≤ y → T_rat τ x - T_rat τ y ≤ C_δ * (y - x)) →
            ∀ x y : ℝ, x ≤ y → T x - T y ≤ C_δ * (y - x) := by
    let δ₀ : ℝ := min (t : ℝ) (1 - (t : ℝ)) / 2
    have hδ0Pos : 0 < δ₀ := half_pos (lt_min ht0 (sub_pos.mpr ht1))
    have hδ0Lt : δ₀ < 1 / 2 := by
      have h1 : min (t : ℝ) (1 - (t : ℝ)) ≤ 1 / 2 := by
        rcases le_total (t : ℝ) (1 / 2) with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith only [h])
      dsimp only [δ₀]; linarith only [h1]
    obtain ⟨C0_lip, hC0pos, hC0spec⟩ := hUnifLipRat δ₀ hδ0Pos hδ0Lt
    -- Pick a sequence of rationals `qSeq n : QTime` converging to `t` with `|qSeq n - t| < 1 / (n + 2)` and in `[δ₀, 1 - δ₀]`
    have hPickQ (j : ℕ) : ∃ τ : QTime,
        |(τ.1 : ℝ) - (t : ℝ)| < min δ₀ (((j : ℝ) + 2)⁻¹) := by
      let r := min δ₀ (((j : ℝ) + 2)⁻¹)
      have hr : 0 < r := lt_min hδ0Pos (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) - r < (t : ℝ) + r by linarith only [hr])
      have hqMem : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 := by
        have h1 : δ₀ < (t : ℝ) := lt_of_lt_of_le (half_lt_self (lt_min ht0 (sub_pos.mpr ht1))) (min_le_left _ _)
        have h2 : δ₀ < 1 - (t : ℝ) := lt_of_lt_of_le (half_lt_self (lt_min ht0 (sub_pos.mpr ht1))) (min_le_right _ _)
        have hr1 : r ≤ δ₀ := min_le_left _ _
        exact ⟨by linarith only [hq1, h1, hr1], by linarith only [hq2, h2, hr1]⟩
      exact ⟨⟨q, hqMem⟩, abs_lt.mpr ⟨by linarith only [hq1], by linarith only [hq2]⟩⟩
    choose qSeq hqDist using hPickQ
    have hqInδ₀ (j : ℕ) : δ₀ ≤ ((qSeq j).1 : ℝ) ∧ ((qSeq j).1 : ℝ) ≤ 1 - δ₀ := by
      have h1 : |(qSeq j).1 - (t : ℝ)| < δ₀ := (hqDist j).trans_le (min_le_left _ _)
      have h2 : 2 * δ₀ ≤ (t : ℝ) := by dsimp only [δ₀]; linarith only [min_le_left (t : ℝ) (1 - (t : ℝ))]
      have h3 : 2 * δ₀ ≤ 1 - (t : ℝ) := by dsimp only [δ₀]; linarith only [min_le_right (t : ℝ) (1 - (t : ℝ))]
      have hA := abs_lt.mp h1
      exact ⟨by linarith only [hA.1, h2], by linarith only [hA.2, h3]⟩
    -- Cauchy sequence in `ℝ` uniformly in `z`
    have hCauchy (z : ℝ) : CauchySeq (fun j : ℕ => T_rat (qSeq j) z) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let D : ℕ := max 2 (⌈((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ)⌉₊ + 1)
      have hD2 : 2 ≤ D := le_max_left _ _
      have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
      have hSmall : (C0_lip + 1) * (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))) < ε := by
        have hGe : ((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ) < (D : ℝ) := by
          have h1 := Nat.le_ceil (((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ))
          have h2 : (⌈((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ)⌉₊ + 1 : ℕ) ≤ D := le_max_right _ _
          have h3 : ((⌈((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ)⌉₊ : ℝ) + 1) ≤ (D : ℝ) := by exact_mod_cast h2
          linarith only [h1, h3]
        have hPow := Real.rpow_lt_rpow (by positivity) hGe (by norm_num : (0 : ℝ) < 1 / 3)
        rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
          div_lt_iff₀ hε] at hPow
        have hPos : 0 < (D : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hDR _
        rw [Real.rpow_neg hDR.le]
        have hMul : (C0_lip + 1) * (2 * C_osc * ((D : ℝ) ^ (1 / 3 : ℝ))⁻¹) =
            (2 * C_osc * (C0_lip + 1)) / (D : ℝ) ^ (1 / 3 : ℝ) := by ring
        rw [hMul, div_lt_iff₀ hPos]
        linarith only [hPow.trans_eq (mul_comm _ _)]
      refine ⟨2 * D, fun i hi j hj => ?_⟩
      have hDist : |((qSeq j).1 : ℝ) - ((qSeq i).1 : ℝ)| ≤ (D : ℝ)⁻¹ := by
        have hi1 : |((qSeq i).1 : ℝ) - (t : ℝ)| < ((i : ℝ) + 2)⁻¹ := (hqDist i).trans_le (min_le_right _ _)
        have hj1 : |((qSeq j).1 : ℝ) - (t : ℝ)| < ((j : ℝ) + 2)⁻¹ := (hqDist j).trans_le (min_le_right _ _)
        have hi2 : ((i : ℝ) + 2)⁻¹ ≤ (2 * (D : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (by
            have h1 : ((2 * D : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
            push_cast at h1; linarith only [h1])
        have hj2 : ((j : ℝ) + 2)⁻¹ ≤ (2 * (D : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (by
            have h1 : ((2 * D : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            push_cast at h1; linarith only [h1])
        have hTri := abs_sub_le ((qSeq j).1 : ℝ) (t : ℝ) ((qSeq i).1 : ℝ)
        rw [abs_sub_comm (t : ℝ) ((qSeq i).1 : ℝ)] at hTri
        have hSum : (2 * (D : ℝ))⁻¹ + (2 * (D : ℝ))⁻¹ = (D : ℝ)⁻¹ := by field_simp [hDR.ne']; ring
        linarith only [hTri, hi1, hj1, hi2, hj2, hSum]
      have hApp := hBaseHolder (toUT (qSeq i)) (toUT (qSeq j))
        (Or.inr (Or.inr ⟨qSeq i, rfl⟩)) (Or.inr (Or.inr ⟨qSeq j, rfl⟩)) D hD2 hDist
      rw [hTbase_eq_rat, hTbase_eq_rat] at hApp
      rw [Real.dist_eq]
      exact (abs_sub_le_of_tallTailApprox_of_lipschitz hC0pos.le (by positivity)
        (hC0spec (qSeq j) (hqInδ₀ j).1 (hqInδ₀ j).2) hApp z).trans_lt hSmall
    let T (z : ℝ) : ℝ := limUnder atTop (fun j : ℕ => T_rat (qSeq j) z)
    have hTLim (z : ℝ) : Tendsto (fun j : ℕ => T_rat (qSeq j) z) atTop (𝓝 (T z)) :=
      (hCauchy z).tendsto_limUnder
    refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
    · intro D hD τ hτt
      have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
      have hGap : 0 < (D : ℝ)⁻¹ - |(t : ℝ) - (τ.1 : ℝ)| := sub_pos.mpr hτt
      have hEv : ∀ᶠ j in atTop, |((qSeq j).1 : ℝ) - (τ.1 : ℝ)| ≤ (D : ℝ)⁻¹ := by
        have hInv0 : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        filter_upwards [hInv0.eventually_lt_const hGap] with j hj
        have h1 : |((qSeq j).1 : ℝ) - (t : ℝ)| < ((j : ℝ) + 2)⁻¹ := (hqDist j).trans_le (min_le_right _ _)
        have hTri := abs_sub_le ((qSeq j).1 : ℝ) (t : ℝ) (τ.1 : ℝ)
        linarith only [hTri, h1, hj]
      intro z
      constructor
      · refine le_of_tendsto ((hTLim (z + 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))).sub_const _) ?_
        filter_upwards [hEv] with j hj
        have hApp := hBaseHolder (toUT τ) (toUT (qSeq j))
          (Or.inr (Or.inr ⟨τ, rfl⟩)) (Or.inr (Or.inr ⟨qSeq j, rfl⟩)) D hD hj
        rw [hTbase_eq_rat, hTbase_eq_rat] at hApp
        exact (hApp z).1
      · refine ge_of_tendsto ((hTLim (z - 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))).add_const _) ?_
        filter_upwards [hEv] with j hj
        have hApp := hBaseHolder (toUT τ) (toUT (qSeq j))
          (Or.inr (Or.inr ⟨τ, rfl⟩)) (Or.inr (Or.inr ⟨qSeq j, rfl⟩)) D hD hj
        rw [hTbase_eq_rat, hTbase_eq_rat] at hApp
        exact (hApp z).2
    · intro x y hxy
      exact le_of_tendsto_of_tendsto (hTLim y) (hTLim x)
        (Eventually.of_forall fun j => hTrat_anti (qSeq j) hxy)
    · intro x hx
      exact tendsto_nhds_unique (hTLim x) (tendsto_const_nhds.congr fun j => (hTrat_left (qSeq j) x hx).symm)
    · intro x hx
      exact tendsto_nhds_unique (hTLim x) (tendsto_const_nhds.congr fun j => (hTrat_right (qSeq j) x hx).symm)
    · intro δ hδ htLo htHi C_δ hCδPos hLipδ x y hxy
      -- Wait: `qSeq j` might slightly exit `[δ, 1 - δ]` if `t = δ`! Use a slight interior `δ' = δ / 2`?
      -- Actually, for ANY `x ≤ y`, pick `δ_j`? No, if `t = δ`, we can still take `qSeq_in j ∈ [δ, 1 - δ]` converging to `t`!
      -- Even simpler: ANY sequence `rSeq j : QTime` inside `[δ, 1 - δ]` with `rSeq j → t` has `T_rat (rSeq j) → T`!
      have hPickIn (j : ℕ) : ∃ τ : QTime,
          δ ≤ (τ.1 : ℝ) ∧ (τ.1 : ℝ) ≤ 1 - δ ∧ |(τ.1 : ℝ) - (t : ℝ)| < ((j : ℝ) + 2)⁻¹ := by
        let lo : ℝ := max δ ((t : ℝ) - ((j : ℝ) + 2)⁻¹)
        let hi : ℝ := min (1 - δ) ((t : ℝ) + ((j : ℝ) + 2)⁻¹)
        have hLt : lo < hi := by
          have hStep : (0 : ℝ) < ((j : ℝ) + 2)⁻¹ := by positivity
          have h1 : δ < 1 - δ := by linarith only [hδ.2]
          dsimp only [lo, hi]
          exact max_lt (lt_min h1 (by linarith only [htLo, hStep]))
            (lt_min (by linarith only [htHi, hStep]) (by linarith only [hStep]))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hLt
        have hqLo : δ ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
        have hqHi : (q : ℝ) ≤ 1 - δ := hq2.le.trans (min_le_left _ _)
        have hqMem : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 :=
          ⟨lt_of_lt_of_le hδ.1 hqLo, lt_of_le_of_lt hqHi (by linarith only [hδ.1])⟩
        refine ⟨⟨q, hqMem⟩, hqLo, hqHi, abs_lt.mpr ⟨?_, ?_⟩⟩
        · have := (le_max_right δ _).trans_lt hq1; linarith only [this]
        · have := hq2.trans_le (min_le_right (1 - δ) _); linarith only [this]
      choose rSeq hrLo hrHi hrDist using hPickIn
      have hRConv (z : ℝ) : Tendsto (fun j : ℕ => T_rat (rSeq j) z) atTop (𝓝 (T z)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let D : ℕ := max 2 (⌈((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ)⌉₊ + 1)
        have hD2 : 2 ≤ D := le_max_left _ _
        have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
        have hSmall : (C0_lip + 1) * (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))) < ε := by
          have hGe : ((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ) < (D : ℝ) := by
            have h1 := Nat.le_ceil (((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ))
            have h2 : (⌈((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ)⌉₊ + 1 : ℕ) ≤ D := le_max_right _ _
            have h3 : ((⌈((2 * C_osc * (C0_lip + 1)) / ε) ^ (3 : ℝ)⌉₊ : ℝ) + 1) ≤ (D : ℝ) := by exact_mod_cast h2
            linarith only [h1, h3]
          have hPow := Real.rpow_lt_rpow (by positivity) hGe (by norm_num : (0 : ℝ) < 1 / 3)
          rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
            div_lt_iff₀ hε] at hPow
          have hPos : 0 < (D : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hDR _
          rw [Real.rpow_neg hDR.le]
          have hMul : (C0_lip + 1) * (2 * C_osc * ((D : ℝ) ^ (1 / 3 : ℝ))⁻¹) =
              (2 * C_osc * (C0_lip + 1)) / (D : ℝ) ^ (1 / 3 : ℝ) := by ring
          rw [hMul, div_lt_iff₀ hPos]
          linarith only [hPow.trans_eq (mul_comm _ _)]
        have hTLip0 (u v : ℝ) (huv : u ≤ v) : T u - T v ≤ C0_lip * (v - u) :=
          le_of_tendsto ((hTLim u).sub (hTLim v))
            (Eventually.of_forall fun j => hC0spec (qSeq j) (hqInδ₀ j).1 (hqInδ₀ j).2 u v huv)
        refine ⟨D, fun j hj => ?_⟩
        have hNear : |(t : ℝ) - ((rSeq j).1 : ℝ)| < (D : ℝ)⁻¹ := by
          rw [abs_sub_comm]
          exact (hrDist j).trans_le (inv_anti₀ hDR (by
            have h1 : (D : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            linarith only [h1]))
        -- Use `hBaseHolder` via `qSeq` to get `TallTailApprox` between `T_rat (rSeq j)` and `T`
        have hGap : 0 < (D : ℝ)⁻¹ - |(t : ℝ) - ((rSeq j).1 : ℝ)| := sub_pos.mpr hNear
        have hEv : ∀ᶠ l in atTop, |((qSeq l).1 : ℝ) - ((rSeq j).1 : ℝ)| ≤ (D : ℝ)⁻¹ := by
          have hInv0 : Tendsto (fun l : ℕ => ((l : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
          filter_upwards [hInv0.eventually_lt_const hGap] with l hl
          have h1 : |((qSeq l).1 : ℝ) - (t : ℝ)| < ((l : ℝ) + 2)⁻¹ := (hqDist l).trans_le (min_le_right _ _)
          have hTri := abs_sub_le ((qSeq l).1 : ℝ) (t : ℝ) ((rSeq j).1 : ℝ)
          linarith only [hTri, h1, hl]
        have hApp : TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))) (T_rat (rSeq j)) T := by
          intro w
          constructor
          · refine le_of_tendsto ((hTLim (w + 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))).sub_const _) ?_
            filter_upwards [hEv] with l hl
            have hA := hBaseHolder (toUT (rSeq j)) (toUT (qSeq l))
              (Or.inr (Or.inr ⟨rSeq j, rfl⟩)) (Or.inr (Or.inr ⟨qSeq l, rfl⟩)) D hD2 hl
            rw [hTbase_eq_rat, hTbase_eq_rat] at hA; exact (hA w).1
          · refine ge_of_tendsto ((hTLim (w - 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))).add_const _) ?_
            filter_upwards [hEv] with l hl
            have hA := hBaseHolder (toUT (rSeq j)) (toUT (qSeq l))
              (Or.inr (Or.inr ⟨rSeq j, rfl⟩)) (Or.inr (Or.inr ⟨qSeq l, rfl⟩)) D hD2 hl
            rw [hTbase_eq_rat, hTbase_eq_rat] at hA; exact (hA w).2
        rw [Real.dist_eq]
        exact (abs_sub_le_of_tallTailApprox_of_lipschitz hC0pos.le (by positivity) hTLip0 hApp z).trans_lt hSmall
      exact le_of_tendsto ((hRConv x).sub (hRConv y))
        (Eventually.of_forall fun j => hLipδ (rSeq j) (hrLo j) (hrHi j) x y hxy)
  -- Construct `ν : UnitTime → Measure ℝ`
  have hBuildInt (t : UnitTime) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ univ = ENNReal.ofReal M ∧
        μ (Icc (-R_bnd) R_bnd)ᶜ = 0 ∧
        (∀ D : ℕ, 2 ≤ D → ∀ τ : QTime, |(t : ℝ) - (τ.1 : ℝ)| < (D : ℝ)⁻¹ →
          TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ))) (T_rat τ) (fun z => μ.real (Ici z))) ∧
        (∀ δ ∈ Ioo (0 : ℝ) (1 / 2), δ ≤ (t : ℝ) → (t : ℝ) ≤ 1 - δ →
          ∀ C_δ > (0 : ℝ),
            (∀ τ : QTime, δ ≤ (τ.1 : ℝ) → (τ.1 : ℝ) ≤ 1 - δ →
              ∀ x y : ℝ, x ≤ y → T_rat τ x - T_rat τ y ≤ C_δ * (y - x)) →
            ∃ ρ : ℝ → ℝ, Integrable ρ volume ∧
              μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
              ∀ x : ℝ, 0 ≤ ρ x ∧ ρ x ≤ C_δ) := by
    obtain ⟨T, hTApp, hTAnti, hTLeft, hTRight, hTLip⟩ := hInteriorExt t ht0 ht1
    let δ₀ : ℝ := min (t : ℝ) (1 - (t : ℝ)) / 2
    have hδ0Pos : 0 < δ₀ := half_pos (lt_min ht0 (sub_pos.mpr ht1))
    have hδ0Lt : δ₀ < 1 / 2 := by
      have h1 : min (t : ℝ) (1 - (t : ℝ)) ≤ 1 / 2 := by
        rcases le_total (t : ℝ) (1 / 2) with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith only [h])
      dsimp only [δ₀]; linarith only [h1]
    have htLo0 : δ₀ ≤ (t : ℝ) := (half_le_self (le_min ht0.le (sub_nonneg.mpr ht1.le))).trans (min_le_left _ _)
    have htHi0 : (t : ℝ) ≤ 1 - δ₀ := by
      have := (half_le_self (le_min ht0.le (sub_nonneg.mpr ht1.le))).trans (min_le_right (t : ℝ) (1 - (t : ℝ)))
      dsimp only [δ₀]; linarith only [this]
    obtain ⟨C0_lip, hC0pos, hC0spec⟩ := hUnifLipRat δ₀ hδ0Pos hδ0Lt
    obtain ⟨μ, _, hFin, hUniv, hTail, hSupp, _, _, _⟩ :=
      measure_of_lipschitz_antitone_tail hM0.le hRbndPos.le hC0pos.le hTAnti
        (hTLip δ₀ ⟨hδ0Pos, hδ0Lt⟩ htLo0 htHi0 C0_lip hC0pos hC0spec) hTLeft hTRight
    refine ⟨μ, hFin, hUniv, hSupp, ?_, ?_⟩
    · intro D hD τ hτt; simpa only [hTail] using hTApp D hD τ hτt
    · intro δ hδ htLo htHi C_δ hCδPos hLipδ
      obtain ⟨μ', ρ', _, hUniv', hTail', _, hρInt, hρWD, hρBnd⟩ :=
        measure_of_lipschitz_antitone_tail hM0.le hRbndPos.le hCδPos.le hTAnti
          (hTLip δ hδ htLo htHi C_δ hCδPos hLipδ) hTLeft hTRight
      have hEq : μ = μ' := measure_eq_of_tallTailApprox (by rw [hUniv]; exact ENNReal.ofReal_ne_top)
        (by rw [hUniv']; exact ENNReal.ofReal_ne_top) fun ε hε z => by
          dsimp only
          rw [hTail z, hTail' (z + ε), hTail' (z - ε)]
          exact ⟨(sub_le_self _ hε.le).trans (hTAnti (by linarith only [hε])),
            (hTAnti (by linarith only [hε])).trans (le_add_of_nonneg_right hε.le)⟩
      rw [hEq]; exact ⟨ρ', hρInt, hρWD, hρBnd⟩
  let ν (t : UnitTime) : Measure ℝ :=
    if h0 : (t : ℝ) = 0 then μ₀
    else if h1 : (t : ℝ) = 1 then μ₁
    else Classical.choose (hBuildInt t (lt_of_le_of_ne t.property.1 (Ne.symm h0))
      (lt_of_le_of_ne t.property.2 h1))
  have hν0 : ν unitTimeZero = μ₀ := by dsimp only [ν]; rw [dif_pos (show (unitTimeZero : ℝ) = 0 from rfl)]
  have hν1 : ν unitTimeOne = μ₁ := by
    have h10 : (unitTimeOne : ℝ) ≠ 0 := by change (1 : ℝ) ≠ 0; norm_num
    have h11 : (unitTimeOne : ℝ) = 1 := rfl
    dsimp only [ν]; rw [dif_neg h10, dif_pos h11]
  have hνInt_spec (t : UnitTime) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :=
    Classical.choose_spec (hBuildInt t ht0 ht1)
  have hνInt_eq (t : UnitTime) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
      ν t = Classical.choose (hBuildInt t ht0 ht1) := by
    dsimp only [ν]; rw [dif_neg ht0.ne', dif_neg ht1.ne]
  have hνTot (t : UnitTime) : ν t univ = ENNReal.ofReal M := by
    by_cases h0 : (t : ℝ) = 0
    · dsimp only [ν]; rw [dif_pos h0]; exact hμ₀Tot
    · by_cases h1 : (t : ℝ) = 1
      · dsimp only [ν]; rw [dif_neg h0, dif_pos h1]; exact hμ₁Tot
      · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm h0)
        have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
        rw [hνInt_eq t ht0 ht1]
        exact (hνInt_spec t ht0 ht1).2.1
  have hνSupp (t : UnitTime) : ν t (Icc (-R_bnd) R_bnd)ᶜ = 0 := by
    have hEndRange (J : ℝ → ℝ) (hJ : TallRectangleEndpointProfile L U J) :
        ∀ r ∈ Icc (0 : ℝ) M, J r ∈ Icc (-R_bnd) R_bnd := fun r hr => by
      have h1 := hJ.2.2.1 r hr
      have hUL : 0 ≤ U * L := mul_nonneg hU (by linarith only [hL])
      have hC0p : 0 ≤ C₀ := by dsimp only [C₀]; positivity
      refine ⟨?_, ?_⟩ <;> dsimp only [R_bnd, R₀]
      · linarith only [h1.1, hU, hM0, hC0p]
      · linarith only [h1.2, hUL, hM0, hC0p]
    by_cases h0 : (t : ℝ) = 0
    · dsimp only [ν]; rw [dif_pos h0]
      exact tallRankProfileMeasure_supported hGM (hEndRange G hG)
    · by_cases h1 : (t : ℝ) = 1
      · dsimp only [ν]; rw [dif_neg h0, dif_pos h1]
        exact tallRankProfileMeasure_supported hHM (hEndRange H hH)
      · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm h0)
        have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
        rw [hνInt_eq t ht0 ht1]
        exact (hνInt_spec t ht0 ht1).2.2.1
  -- Show `(ν (toUT τ)).real (Ici z) = T_rat τ z` for every `τ : QTime`
  have hνAtRat (τ : QTime) (z : ℝ) : (ν (toUT τ)).real (Ici z) = T_rat τ z := by
    have hEq := hνInt_eq (toUT τ) τ.2.1 τ.2.2
    have hAppAll := (hνInt_spec (toUT τ) τ.2.1 τ.2.2).2.2.2.1
    rw [hEq]
    have hZero : ∀ ε > 0, |(Classical.choose (hBuildInt (toUT τ) τ.2.1 τ.2.2)).real (Ici z) - T_rat τ z| ≤ ε := by
      intro ε hε
      let D : ℕ := max 2 (⌈((2 * C_osc * (C_lip_m (mOf τ) + 1)) / ε) ^ (3 : ℝ)⌉₊ + 1)
      have hD2 : 2 ≤ D := le_max_left _ _
      have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
      have hApp := (hAppAll D hD2 τ (by simp [toUT]; positivity)).swap
      have hLip := abs_sub_le_of_tallTailApprox_of_lipschitz (hClipPos (mOf τ)).le (by positivity)
        (hTrat_lip τ) hApp z
      refine hLip.trans ?_
      have hGe : ((2 * C_osc * (C_lip_m (mOf τ) + 1)) / ε) ^ (3 : ℝ) < (D : ℝ) := by
        have h1 := Nat.le_ceil (((2 * C_osc * (C_lip_m (mOf τ) + 1)) / ε) ^ (3 : ℝ))
        have h2 : (⌈((2 * C_osc * (C_lip_m (mOf τ) + 1)) / ε) ^ (3 : ℝ)⌉₊ + 1 : ℕ) ≤ D := le_max_right _ _
        have h3 : ((⌈((2 * C_osc * (C_lip_m (mOf τ) + 1)) / ε) ^ (3 : ℝ)⌉₊ : ℝ) + 1) ≤ (D : ℝ) := by exact_mod_cast h2
        linarith only [h1, h3]
      have hC_pos : 0 < C_lip_m (mOf τ) := hClipPos (mOf τ)
      have hPow := Real.rpow_lt_rpow (by positivity) hGe (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
        div_lt_iff₀ hε] at hPow
      have hPos : 0 < (D : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hDR _
      rw [Real.rpow_neg hDR.le]
      have hMul : (C_lip_m (mOf τ) + 1) * (2 * C_osc * ((D : ℝ) ^ (1 / 3 : ℝ))⁻¹) =
          (2 * C_osc * (C_lip_m (mOf τ) + 1)) / (D : ℝ) ^ (1 / 3 : ℝ) := by ring
      rw [hMul, div_le_iff₀ hPos]
      linarith only [hPow.trans_eq (mul_comm _ _)]
    by_contra hne
    have hPos : 0 < |(Classical.choose (hBuildInt (toUT τ) τ.2.1 τ.2.2)).real (Ici z) - T_rat τ z| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hBad := hZero _ (half_pos hPos)
    linarith only [hPos, hBad]
  -- Global `1/3`-Hölder Lévy bound for `ν` across ALL `s, t : UnitTime`
  have hνGridHolder (D : ℕ) (hD : 2 ≤ D) (s t : UnitTime) (hst : |(t : ℝ) - (s : ℝ)| ≤ (D : ℝ)⁻¹) :
      TallTailApprox (6 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))
        (fun z => (ν s).real (Ici z)) (fun z => (ν t).real (Ici z)) := by
    -- Pick rational interior witnesses `τ_s, τ_t` arbitrarily close to `s, t`, or exact `0, 1`
    have hApproxOne (u : UnitTime) (r : ℝ) (hr : 0 < r) :
        ∃ w : UnitTime, (w = unitTimeZero ∨ w = unitTimeOne ∨ ∃ τ : QTime, toUT τ = w) ∧
          |(w : ℝ) - (u : ℝ)| < r ∧
          TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))
            (fun z => (ν u).real (Ici z)) (T_base w) := by
      by_cases h0 : (u : ℝ) = 0
      · have hu0 : u = unitTimeZero := Subtype.ext h0
        subst hu0
        refine ⟨unitTimeZero, Or.inl rfl, by simpa using hr, fun z => ?_⟩
        rw [hν0, hTbase0]
        haveI : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀Tot]; exact ENNReal.ofReal_lt_top⟩
        have hη : 0 ≤ 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
        exact ⟨(sub_le_self _ hη).trans (measureReal_mono (Ici_subset_Ici.mpr (by linarith only [hη])) (measure_ne_top _ _)),
          (measureReal_mono (Ici_subset_Ici.mpr (by linarith only [hη])) (measure_ne_top _ _)).trans (le_add_of_nonneg_right hη)⟩
      · by_cases h1 : (u : ℝ) = 1
        · have hu1 : u = unitTimeOne := Subtype.ext h1
          subst hu1
          refine ⟨unitTimeOne, Or.inr (Or.inl rfl), by simpa using hr, fun z => ?_⟩
          rw [hν1, hTbase1]
          haveI : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁Tot]; exact ENNReal.ofReal_lt_top⟩
          have hη : 0 ≤ 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
          exact ⟨(sub_le_self _ hη).trans (measureReal_mono (Ici_subset_Ici.mpr (by linarith only [hη])) (measure_ne_top _ _)),
            (measureReal_mono (Ici_subset_Ici.mpr (by linarith only [hη])) (measure_ne_top _ _)).trans (le_add_of_nonneg_right hη)⟩
        · have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm h0)
          have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 h1
          have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
          let rad := min (min r ((D : ℝ)⁻¹)) (min (u : ℝ) (1 - (u : ℝ)))
          have hrad : 0 < rad := lt_min (lt_min hr (inv_pos.mpr hDR)) (lt_min hu0 (sub_pos.mpr hu1))
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) - rad < (u : ℝ) + rad by linarith only [hrad])
          have hqMem : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 := by
            have hA : rad ≤ (u : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
            have hB : rad ≤ 1 - (u : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
            exact ⟨by linarith only [hq1, hA], by linarith only [hq2, hB]⟩
          let τ : QTime := ⟨q, hqMem⟩
          have hDist : |(τ.1 : ℝ) - (u : ℝ)| < rad := abs_lt.mpr ⟨by linarith only [hq1], by linarith only [hq2]⟩
          refine ⟨toUT τ, Or.inr (Or.inr ⟨τ, rfl⟩),
            hDist.trans_le ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
          rw [hTbase_eq_rat τ, hνInt_eq u hu0 hu1]
          exact ((hνInt_spec u hu0 hu1).2.2.2.1 D hD τ
            (by rw [abs_sub_comm]; exact hDist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).swap
    -- Apply with `2 * D`? Wait: if `|t - s| ≤ D⁻¹`, choose `w_s, w_t` within `(4*D)⁻¹` so `|w_t - w_s| ≤ (3/2) D⁻¹`...
    -- Even cleaner: take `D_big = D`, wait if `|t - s| = D⁻¹` then `|w_t - w_s|` could slightly exceed `D⁻¹` unless we pick `w_s, w_t` BETWEEN `s` and `t`!
    -- If `s = t`, trivial! If `s ≠ t`, pick `w_s, w_t` strictly between `s` and `t` so `|w_t - w_s| ≤ |t - s| ≤ D⁻¹`!
    by_cases heq : s = t
    · subst heq
      haveI : IsFiniteMeasure (ν s) := ⟨by rw [hνTot s]; exact ENNReal.ofReal_lt_top⟩
      have hη : 0 ≤ 6 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      intro z
      exact ⟨(sub_le_self _ hη).trans (measureReal_mono (Ici_subset_Ici.mpr (by linarith only [hη])) (measure_ne_top _ _)),
        (measureReal_mono (Ici_subset_Ici.mpr (by linarith only [hη])) (measure_ne_top _ _)).trans (le_add_of_nonneg_right hη)⟩
    · wlog hlt : (s : ℝ) < (t : ℝ) generalizing s t
      · have hgt : (t : ℝ) < (s : ℝ) := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => heq (Subtype.ext h.symm))
        exact (this t s (by rwa [abs_sub_comm]) (fun h => heq h.symm) hgt).swap
      have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
      let δ_in := min (((t : ℝ) - (s : ℝ)) / 2) ((D : ℝ)⁻¹)
      have hδin : 0 < δ_in := lt_min (half_pos (sub_pos.mpr hlt)) (inv_pos.mpr hDR)
      -- Pick `τ_s ∈ (s, s + δ_in)` and `τ_t ∈ (t - δ_in, t)` both in `QTime`!
      obtain ⟨qs, hqs1, hqs2⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ) + δ_in by linarith only [hδin])
      obtain ⟨qt, hqt1, hqt2⟩ := exists_rat_btwn (show (t : ℝ) - δ_in < (t : ℝ) by linarith only [hδin])
      have hqsMem : (0 : ℝ) < (qs : ℝ) ∧ (qs : ℝ) < 1 :=
        ⟨lt_of_le_of_lt s.property.1 hqs1,
         lt_of_lt_of_le (hqs2.trans_le (by have := min_le_left (((t : ℝ) - (s : ℝ)) / 2) ((D : ℝ)⁻¹); linarith only [this, hlt])) t.property.2⟩
      have hqtMem : (0 : ℝ) < (qt : ℝ) ∧ (qt : ℝ) < 1 :=
        ⟨lt_of_le_of_lt s.property.1 (by have := min_le_left (((t : ℝ) - (s : ℝ)) / 2) ((D : ℝ)⁻¹); linarith only [this, hlt, hqt1]),
         lt_of_lt_of_le hqt2 t.property.2⟩
      let τs : QTime := ⟨qs, hqsMem⟩
      let τt : QTime := ⟨qt, hqtMem⟩
      have hSt : |((τt).1 : ℝ) - ((τs).1 : ℝ)| ≤ (D : ℝ)⁻¹ := by
        have h1 : (qs : ℝ) ≤ (qt : ℝ) := by
          have := min_le_left (((t : ℝ) - (s : ℝ)) / 2) ((D : ℝ)⁻¹)
          linarith only [hqs2, hqt1, this]
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        have hts : (t : ℝ) - (s : ℝ) ≤ (D : ℝ)⁻¹ := by rwa [abs_of_nonneg (sub_pos.mpr hlt).le] at hst
        linarith only [hqs1, hqt2, hts]
      have hAppMid := hBaseHolder (toUT τs) (toUT τt)
        (Or.inr (Or.inr ⟨τs, rfl⟩)) (Or.inr (Or.inr ⟨τt, rfl⟩)) D hD hSt
      rw [hTbase_eq_rat, hTbase_eq_rat] at hAppMid
      have hAppS : TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))
          (fun z => (ν s).real (Ici z)) (T_rat τs) := by
        have hDistS : |(s : ℝ) - (τs.1 : ℝ)| < (D : ℝ)⁻¹ := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqs1)]
          exact (sub_lt_iff_lt_add'.mpr hqs2).trans_le (min_le_right _ _)
        by_cases hs0 : (s : ℝ) = 0
        · have hsEq : s = unitTimeZero := Subtype.ext hs0
          subst hsEq; rw [hν0]
          have hA := hBaseHolder unitTimeZero (toUT τs) (Or.inl rfl) (Or.inr (Or.inr ⟨τs, rfl⟩)) D hD
            (by rw [abs_sub_comm]; exact hDistS.le)
          rwa [hTbase0, hTbase_eq_rat] at hA
        · have hsPos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs0)
          have hsLt1 : (s : ℝ) < 1 := lt_of_lt_of_le hlt t.property.2
          rw [hνInt_eq s hsPos hsLt1]
          exact ((hνInt_spec s hsPos hsLt1).2.2.2.1 D hD τs hDistS).swap
      have hAppT : TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))
          (T_rat τt) (fun z => (ν t).real (Ici z)) := by
        have hDistT : |(t : ℝ) - (τt.1 : ℝ)| < (D : ℝ)⁻¹ := by
          rw [abs_of_pos (sub_pos.mpr hqt2)]
          exact (sub_lt_iff_lt_add.mpr (by linarith only [hqt1])).trans_le (min_le_right _ _)
        by_cases ht1 : (t : ℝ) = 1
        · have htEq : t = unitTimeOne := Subtype.ext ht1
          subst htEq; rw [hν1]
          have hA := hBaseHolder (toUT τt) unitTimeOne (Or.inr (Or.inr ⟨τt, rfl⟩)) (Or.inr (Or.inl rfl)) D hD hDistT.le
          rwa [hTbase1, hTbase_eq_rat] at hA
        · have htPos : 0 < (t : ℝ) := lt_of_le_of_lt s.property.1 hlt
          have htLt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
          rw [hνInt_eq t htPos htLt1]
          exact (hνInt_spec t htPos htLt1).2.2.2.1 D hD τt hDistT
      have hChain := (hAppS.trans hAppMid).trans hAppT
      simpa only [show 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) + 2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) +
        2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) = 6 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) by ring] using hChain
  -- Convert grid Hölder to continuous `C_h * |t - s|^(1/3)` Hölder for ALL `s, t : UnitTime`
  let C_h : ℝ := 12 * C_osc
  have hChPos : 0 < C_h := by positivity
  have hνHolder : ∀ s t : UnitTime,
      TallTailApprox (C_h * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ))
        (fun z => (ν s).real (Ici z)) (fun z => (ν t).real (Ici z)) := by
    intro s t
    haveI : IsFiniteMeasure (ν t) := ⟨by rw [hνTot t]; exact ENNReal.ofReal_lt_top⟩
    have hAntT : Antitone (fun z => (ν t).real (Ici z)) :=
      fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
    by_cases hEq : (t : ℝ) = (s : ℝ)
    · have hst : s = t := Subtype.ext hEq.symm
      subst hst
      simp only [sub_self, abs_zero, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero]
      intro z; simp
    · have hdPos : 0 < |(t : ℝ) - (s : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hEq)
      have hdLe1 : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith only [t.property.1, s.property.2],
          by linarith only [t.property.2, s.property.1]⟩
      by_cases hBig : (1 / 2 : ℝ) < |(t : ℝ) - (s : ℝ)|
      · -- Two steps of `D = 2` cover any `s, t`
        let mid : UnitTime := ⟨1 / 2, by norm_num, by norm_num⟩
        have hsMid : |(mid : ℝ) - (s : ℝ)| ≤ ((2 : ℕ) : ℝ)⁻¹ := by
          change |(1 / 2 : ℝ) - (s : ℝ)| ≤ ((2 : ℕ) : ℝ)⁻¹
          push_cast; rw [abs_le]; exact ⟨by linarith only [s.property.2], by linarith only [s.property.1]⟩
        have hMidt : |(t : ℝ) - (mid : ℝ)| ≤ ((2 : ℕ) : ℝ)⁻¹ := by
          change |(t : ℝ) - (1 / 2 : ℝ)| ≤ ((2 : ℕ) : ℝ)⁻¹
          push_cast; rw [abs_le]; exact ⟨by linarith only [t.property.1], by linarith only [t.property.2]⟩
        have hA := (hνGridHolder 2 le_rfl s mid hsMid).trans (hνGridHolder 2 le_rfl mid t hMidt)
        refine hA.mono hAntT ?_
        have hPow : ((2 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) := by
          push_cast; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.rpow_le_rpow (by norm_num) (by linarith only [hBig]) (by norm_num)
        dsimp only [C_h]; nlinarith only [hPow, hCoscPos]
      · push_neg at hBig
        let D : ℕ := ⌊|(t : ℝ) - (s : ℝ)|⁻¹⌋₊
        have hD2 : 2 ≤ D := Nat.le_floor (by
          have h2 : (2 : ℝ) ≤ |(t : ℝ) - (s : ℝ)|⁻¹ := by
            rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ hdPos hBig
          exact_mod_cast h2)
        have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
        have hDist : |(t : ℝ) - (s : ℝ)| ≤ (D : ℝ)⁻¹ := by
          have h1 : (D : ℝ) ≤ |(t : ℝ) - (s : ℝ)|⁻¹ := Nat.floor_le (by positivity)
          simpa only [inv_inv] using inv_anti₀ hDR h1
        have hA := hνGridHolder D hD2 s t hDist
        refine hA.mono hAntT ?_
        have hDGe : |(t : ℝ) - (s : ℝ)|⁻¹ / 2 ≤ (D : ℝ) := by
          have h1 : |(t : ℝ) - (s : ℝ)|⁻¹ < (D : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
          linarith only [h1, h2]
        have hInvLe : (D : ℝ)⁻¹ ≤ 2 * |(t : ℝ) - (s : ℝ)| := by
          have h1 := inv_anti₀ (by positivity : 0 < |(t : ℝ) - (s : ℝ)|⁻¹ / 2) hDGe
          rw [inv_div, div_inv_eq_mul] at h1
          exact h1
        have hPow : (D : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 2 * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) := by
          rw [Real.rpow_neg hDR.le, ← Real.inv_rpow hDR.le]
          calc ((D : ℝ)⁻¹) ^ (1 / 3 : ℝ)
              ≤ (2 * |(t : ℝ) - (s : ℝ)|) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hInvLe (by norm_num)
            _ = (2 : ℝ) ^ (1 / 3 : ℝ) * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) :=
                Real.mul_rpow (by norm_num) hdPos.le
            _ ≤ 2 * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) := by
                have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
                  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 3 : ℝ) ≤ 1)
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
        dsimp only [C_h]; nlinarith only [hPow, hCoscPos]
  -- Weak continuity of `ν` via `continuous_integral_of_tallTailApprox_continuous`
  have hνCont : ∀ f : ℝ →ᵇ ℝ, Continuous (fun t : UnitTime => ∫ z, f z ∂ν t) := by
    refine continuous_integral_of_tallTailApprox_continuous hM0.le hRbndPos.le hνTot hνSupp ?_
    intro ε hε
    refine ⟨(ε / C_h) ^ (3 : ℝ), by positivity, fun s t hts => ?_⟩
    haveI : IsFiniteMeasure (ν t) := ⟨by rw [hνTot t]; exact ENNReal.ofReal_lt_top⟩
    have hAntT : Antitone (fun z => (ν t).real (Ici z)) :=
      fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
    refine (hνHolder s t).mono hAntT ?_
    have hPow := Real.rpow_le_rpow (abs_nonneg _) hts.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hPow
    exact (mul_le_mul_of_nonneg_left hPow hChPos.le).trans_eq (mul_div_cancel₀ _ hChPos.ne')
  -- Regularity bundle `TallBridgeRegularLimit L G H ν`
  have hReg : TallBridgeRegularLimit L G H ν :=
    { total := hνTot
      start := hν0
      finish := hν1
      continuous := hνCont
      compactSupport := ⟨R_bnd, hRbndPos, hνSupp⟩
      holder := ⟨C_h, hChPos, hνHolder⟩
      interiorDensity := fun δ hδ => by
        obtain ⟨C_δ, hCδPos, hLipδ⟩ := hUnifLipRat δ hδ.1 hδ.2
        refine ⟨C_δ, hCδPos, fun t htLo htHi => ?_⟩
        have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le hδ.1 htLo
        have ht1 : (t : ℝ) < 1 := lt_of_le_of_lt htHi (by linarith only [hδ.1])
        rw [hνInt_eq t ht0 ht1]
        exact (hνInt_spec t ht0 ht1).2.2.2.2 δ hδ htLo htHi C_δ hCδPos hLipδ }
  -- Prove `TallSubseqConverges L G H (kSeq ∘ φ) ν`
  have hSubConv : TallSubseqConverges L G H (kSeq ∘ φ) ν := by
    intro ε hε ρ hρ
    let D : ℕ := max 2 (⌈((24 * C_osc) / ε) ^ (3 : ℝ)⌉₊ + 1)
    have hD2 : 2 ≤ D := le_max_left _ _
    have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hDosc : 6 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) < ε / 4 := by
      have hGe : ((24 * C_osc) / ε) ^ (3 : ℝ) < (D : ℝ) := by
        have h1 := Nat.le_ceil (((24 * C_osc) / ε) ^ (3 : ℝ))
        have h2 : (⌈((24 * C_osc) / ε) ^ (3 : ℝ)⌉₊ + 1 : ℕ) ≤ D := le_max_right _ _
        have h3 : ((⌈((24 * C_osc) / ε) ^ (3 : ℝ)⌉₊ : ℝ) + 1) ≤ (D : ℝ) := by exact_mod_cast h2
        linarith only [h1, h3]
      have hPow := Real.rpow_lt_rpow (by positivity) hGe (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
        div_lt_iff₀ hε] at hPow
      have hPos : 0 < (D : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hDR _
      rw [Real.rpow_neg hDR.le]
      have hMul : 6 * C_osc * ((D : ℝ) ^ (1 / 3 : ℝ))⁻¹ =
          ((24 * C_osc) / (D : ℝ) ^ (1 / 3 : ℝ)) / 4 := by ring
      rw [hMul]
      have hFin : 24 * C_osc / (D : ℝ) ^ (1 / 3 : ℝ) < ε :=
        (div_lt_iff₀ hPos).mpr (by linarith only [hPow.trans_eq (mul_comm _ _)])
      linarith only [hFin]
    -- Grid points `gridUT r = r / D` for `r : Fin (D + 1)`
    let gridUT (r : Fin (D + 1)) : UnitTime :=
      ⟨(r.val : ℝ) / (D : ℝ), div_nonneg (Nat.cast_nonneg _) hDR.le,
        (div_le_one hDR).mpr (by exact_mod_cast Nat.lt_succ_iff.mp r.isLt)⟩
    have hGridIsBase (r : Fin (D + 1)) :
        gridUT r = unitTimeZero ∨ gridUT r = unitTimeOne ∨ ∃ τ : QTime, toUT τ = gridUT r := by
      by_cases hr0 : r.val = 0
      · left; apply Subtype.ext; simp [gridUT, unitTimeZero, hr0]
      · by_cases hrD : r.val = D
        · right; left; apply Subtype.ext; simp [gridUT, unitTimeOne, hrD, div_self hDR.ne']
        · right; right
          have hrPos : (0 : ℝ) < (r.val : ℝ) / (D : ℝ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hr0) hDR
          have hrLt1 : (r.val : ℝ) / (D : ℝ) < 1 := (div_lt_one hDR).mpr (by exact_mod_cast (show r.val < D by omega))
          refine ⟨⟨(r.val : ℚ) / (D : ℚ), by push_cast; exact hrPos, by push_cast; exact hrLt1⟩, ?_⟩
          apply Subtype.ext; simp [toUT, gridUT]
    have hGridEqν (r : Fin (D + 1)) : T_base (gridUT r) = fun z => (ν (gridUT r)).real (Ici z) := by
      rcases hGridIsBase r with h0 | h1 | ⟨τ, hτ⟩
      · rw [h0, hν0, hTbase0]
      · rw [h1, hν1, hTbase1]
      · rw [← hτ, hTbase_eq_rat τ]; funext z; exact (hνAtRat τ z).symm
    have hAllGrid : ∀ᶠ m in atTop, ∀ r : Fin (D + 1),
        (freeOrderedBridgeMeasure
          (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
          (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)))).real
          {p : BridgeFamily (nSeq (φ m)) | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
            TallTailApprox (ε / 4)
              (tallEmpiricalTail (kSeq (φ m)) (fun i => p i (gridUT r) / tallBridgeHeightScale (kSeq (φ m))))
              (fun z => (ν (gridUT r)).real (Ici z))}ᶜ ≤
          Real.exp (-(100 / 96 : ℝ) * Real.log (nSeq (φ m) : ℝ) ^ 2) := by
      rw [eventually_all]
      intro r
      simpa only [hGridEqν r] using hTbase_conv_single (gridUT r) (hGridIsBase r) (ε / 4) (by positivity)
    filter_upwards [hφAtTop.eventually_ge_atTop 25,
      (hOscProbZero D).eventually_le_const (half_pos hρ),
      hCorProbZero.eventually_le_const (div_pos (half_pos hρ) (by positivity : (0 : ℝ) < D + 1)),
      hAllGrid] with m hm25 hOscP hCorP hGridP n hkn hRatio
    have hnEq : n = nSeq (φ m) := by
      have h1 : (n : ℝ) = (nSeq (φ m) : ℝ) := hRatio.trans (hnSpec (φ m)).2.symm
      exact_mod_cast h1
    subst hnEq
    dsimp only [Function.comp_apply] at hm25 ⊢
    haveI := hBridgeProb m (by omega)
    let Q := freeOrderedBridgeMeasure
      (tallFixedBridgeEndpoint G (kSeq (φ m)) (nSeq (φ m)))
      (tallFixedBridgeEndpoint H (kSeq (φ m)) (nSeq (φ m)))
    obtain ⟨E0, hE0M, hE0P, hE0G⟩ := hOsc D hD2 (kSeq (φ m)) hm25 (nSeq (φ m)) (hnSpec (φ m)).1 (hnSpec (φ m)).2
    change Q.real E0ᶜ ≤ _ at hE0P
    let Er (r : Fin (D + 1)) : Set (BridgeFamily (nSeq (φ m))) :=
      {p | p ∈ freeBridgeOrdered (nSeq (φ m)) ∧
        TallTailApprox (ε / 4)
          (tallEmpiricalTail (kSeq (φ m)) (fun i => p i (gridUT r) / tallBridgeHeightScale (kSeq (φ m))))
          (fun z => (ν (gridUT r)).real (Ici z))}
    have hErM (r : Fin (D + 1)) : MeasurableSet (Er r) :=
      (measurableSet_freeBridgeOrdered _).inter
        (((isClosed_tallEmpiricalTailApprox (kSeq (φ m)) (ε / 4) (ν (gridUT r))
          (by rw [hνTot]; exact ENNReal.ofReal_ne_top)).preimage
          (continuous_pi fun i => ((continuous_eval_const (gridUT r)).comp (continuous_apply i)).div_const _)).measurableSet)
    let E : Set (BridgeFamily (nSeq (φ m))) := E0 ∩ ⋂ r : Fin (D + 1), Er r
    refine ⟨E, hE0M.inter (MeasurableSet.iInter hErM), ?_, ?_⟩
    · -- Probability bound on `Eᶜ`
      change Q.real Eᶜ ≤ ρ
      have hCompl : Eᶜ = E0ᶜ ∪ ⋃ r : Fin (D + 1), (Er r)ᶜ := by
        dsimp only [E]; rw [compl_inter, compl_iInter]
      rw [hCompl]
      have hU1 : Q.real (E0ᶜ ∪ ⋃ r : Fin (D + 1), (Er r)ᶜ) ≤
          Q.real E0ᶜ + Q.real (⋃ r : Fin (D + 1), (Er r)ᶜ) := measureReal_union_le _ _
      have hU2 : Q.real (⋃ r : Fin (D + 1), (Er r)ᶜ) ≤ ∑ r : Fin (D + 1), Q.real (Er r)ᶜ := by
        rw [measureReal_def]
        have h1 : Q (⋃ r : Fin (D + 1), (Er r)ᶜ) ≤ ∑ r : Fin (D + 1), Q (Er r)ᶜ :=
          measure_iUnion_fintype_le Q _
        have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) h1
        rwa [ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at h2
      have hU3 : ∑ r : Fin (D + 1), Q.real (Er r)ᶜ ≤ ρ / 2 := by
        calc ∑ r : Fin (D + 1), Q.real (Er r)ᶜ
            ≤ ∑ _ : Fin (D + 1), (ρ / 2) / ((D : ℝ) + 1) :=
              Finset.sum_le_sum fun r _ => (hGridP r).trans hCorP
          _ = ((D + 1 : ℕ) : ℝ) * ((ρ / 2) / ((D : ℝ) + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ρ / 2 := by push_cast; field_simp [(by positivity : (D : ℝ) + 1 ≠ 0)]
      linarith only [hU1, hU2, hU3, hE0P, hOscP]
    · -- All-time `TallTailApprox ε` on `E`
      rintro p ⟨hp0, hpGrid⟩
      refine ⟨(hE0G p hp0).1, fun t => ?_⟩
      let idx : ℕ := min ⌊(D : ℝ) * (t : ℝ)⌋₊ D
      have hIdxLt : idx < D + 1 := Nat.lt_succ_of_le (min_le_right _ _)
      let r : Fin (D + 1) := ⟨idx, hIdxLt⟩
      have hDist : |(t : ℝ) - (gridUT r : ℝ)| ≤ (D : ℝ)⁻¹ := by
        have hLo : (idx : ℝ) / (D : ℝ) ≤ (t : ℝ) := by
          rw [div_le_iff₀ hDR]
          have h1 : (idx : ℝ) ≤ (⌊(D : ℝ) * (t : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
          have h2 : (⌊(D : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ (D : ℝ) * (t : ℝ) :=
            Nat.floor_le (mul_nonneg hDR.le t.property.1)
          linarith only [h1, h2]
        have hHi : (t : ℝ) - (idx : ℝ) / (D : ℝ) ≤ (D : ℝ)⁻¹ := by
          by_cases hCap : ⌊(D : ℝ) * (t : ℝ)⌋₊ ≤ D
          · have hEq : idx = ⌊(D : ℝ) * (t : ℝ)⌋₊ := min_eq_left hCap
            rw [hEq]
            have h1 : (D : ℝ) * (t : ℝ) < (⌊(D : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 : ((D : ℝ) * (t : ℝ) - (⌊(D : ℝ) * (t : ℝ)⌋₊ : ℝ)) / (D : ℝ) < 1 / (D : ℝ) :=
              div_lt_div_of_pos_right (by linarith only [h1]) hDR
            have hEqD : ((D : ℝ) * (t : ℝ) - (⌊(D : ℝ) * (t : ℝ)⌋₊ : ℝ)) / (D : ℝ) =
                (t : ℝ) - (⌊(D : ℝ) * (t : ℝ)⌋₊ : ℝ) / (D : ℝ) := by field_simp [hDR.ne']
            rw [hEqD, one_div] at h2; exact h2.le
          · have hEq : idx = D := min_eq_right (by omega)
            rw [hEq, div_self hDR.ne']
            linarith only [t.property.2, inv_pos.mpr hDR]
        rw [abs_of_nonneg (sub_nonneg.mpr hLo)]; exact hHi
      have hOscMove : TallTailApprox (2 * C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)))
          (tallEmpiricalTail (kSeq (φ m)) (fun i => p i t / tallBridgeHeightScale (kSeq (φ m))))
          (tallEmpiricalTail (kSeq (φ m)) (fun i => p i (gridUT r) / tallBridgeHeightScale (kSeq (φ m)))) :=
        hEmpOsc (by positivity) (fun j => (hE0G p hp0).2.2 j (gridUT r) t hDist)
      have hAtGrid := (mem_iInter.mp hpGrid r).2
      have hNuMove := hνGridHolder D hD2 (gridUT r) t hDist
      have hChain := (hOscMove.trans hAtGrid).trans hNuMove
      haveI : IsFiniteMeasure (ν t) := ⟨by rw [hνTot t]; exact ENNReal.ofReal_lt_top⟩
      have hAntT : Antitone (fun z => (ν t).real (Ici z)) :=
        fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
      refine hChain.mono hAntT ?_
      have hNN : 0 ≤ C_osc * (D : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      linarith only [hDosc, hNN]
  exact ⟨φ, ν, hφMono, hReg, hSubConv⟩

/-- **Urysohn Subsequence Principle (Module 1B)**:
If `L ≥ 1`, `U ≥ 0`, `G H` satisfy `TallRectangleEndpointProfile L U`, and every two
regular subsequential limits along sequences of exact aspect ratios agree, then the
full sequence satisfies `IsTallFixedBridgeLimit L G H ν` (handling both rational and
irrational `L^(3/2)` uniformly). -/
theorem isTallFixedBridgeLimit_of_unique_subseq {L U : ℝ} {G H : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H)
    (hUnique : ∀ (k₁ k₂ : ℕ → ℕ), StrictMono k₁ → StrictMono k₂ →
      (∀ j, ∃ n, k₁ j ≤ n ∧ (n : ℝ) = L ^ (3 / 2 : ℝ) * (k₁ j : ℝ)) →
      (∀ j, ∃ n, k₂ j ≤ n ∧ (n : ℝ) = L ^ (3 / 2 : ℝ) * (k₂ j : ℝ)) →
      ∀ (ν₁ ν₂ : UnitTime → Measure ℝ),
        TallBridgeRegularLimit L G H ν₁ → TallBridgeRegularLimit L G H ν₂ →
        TallSubseqConverges L G H k₁ ν₁ → TallSubseqConverges L G H k₂ ν₂ →
        ν₁ = ν₂) :
    ∃ ν : UnitTime → Measure ℝ, IsTallFixedBridgeLimit L G H ν := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM1 : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  let GoodK : Set ℕ := {k : ℕ | ∃ n : ℕ, k ≤ n ∧ (n : ℝ) = M * (k : ℝ)}
  by_cases hInf : GoodK.Infinite
  · -- Extract a strictly increasing enumeration `kBase` of `GoodK`
    have hExistsNext : ∀ m : ℕ, ∃ k ∈ GoodK, m < k := fun m => by
      by_contra! hBdd
      exact hInf ((Set.finite_Iic m).subset fun k hk => hBdd k hk)
    let kBase : ℕ → ℕ := Nat.rec (Classical.choose (hExistsNext 0))
      (fun _ prev => Classical.choose (hExistsNext prev))
    have hkBaseGood (j : ℕ) : kBase j ∈ GoodK := by
      cases j with
      | zero => exact (Classical.choose_spec (hExistsNext 0)).1
      | succ j => exact (Classical.choose_spec (hExistsNext (kBase j))).1
    have hkBaseStrict : StrictMono kBase := strictMono_nat_of_lt_succ fun j =>
      (Classical.choose_spec (hExistsNext (kBase j))).2
    obtain ⟨φ₀, ν, hφ₀Mono, hReg, hConv₀⟩ :=
      exists_tallBridge_subsequential_limit hL hU hG hH kBase hkBaseStrict hkBaseGood
    refine ⟨ν, ⟨hReg.total, hReg.start, hReg.finish, hReg.continuous, ?_⟩⟩
    -- Prove full convergence by contradiction via Urysohn subsequence extraction
    intro ε hε ρ hρ
    by_contra hNotEv
    rw [Filter.not_eventually] at hNotEv
    -- `hNotEv : ∃ᶠ k in atTop, ¬ (∀ n, k ≤ n → n = M * k → ∃ E, ...)`
    have hBadNext : ∀ m : ℕ, ∃ k : ℕ, m < k ∧
        ∃ n : ℕ, k ≤ n ∧ (n : ℝ) = M * (k : ℝ) ∧
          ¬ ∃ E : Set (BridgeFamily n), MeasurableSet E ∧
            (freeOrderedBridgeMeasure
              (tallFixedBridgeEndpoint G k n) (tallFixedBridgeEndpoint H k n)).real Eᶜ ≤ ρ ∧
            ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t : UnitTime,
              TallTailApprox ε
                (tallEmpiricalTail k (fun i => p i t / tallBridgeHeightScale k))
                (fun z => (ν t).real (Ici z)) := fun m => by
      obtain ⟨k, hkm, hBad⟩ := (Filter.frequently_atTop.mp hNotEv) (m + 1)
      rw [not_forall] at hBad; obtain ⟨n, hBad⟩ := hBad
      rw [Classical.not_imp] at hBad; obtain ⟨hkn, hBad⟩ := hBad
      rw [Classical.not_imp] at hBad; obtain ⟨hRatio, hNoE⟩ := hBad
      exact ⟨k, by omega, n, hkn, hRatio, hNoE⟩
    let kBad : ℕ → ℕ := Nat.rec (Classical.choose (hBadNext 0))
      (fun _ prev => Classical.choose (hBadNext prev))
    have hkBadSpec (j : ℕ) : ∃ n : ℕ, kBad j ≤ n ∧ (n : ℝ) = M * (Nat.cast (kBad j) : ℝ) ∧
        ¬ ∃ E : Set (BridgeFamily n), MeasurableSet E ∧
          (freeOrderedBridgeMeasure
            (tallFixedBridgeEndpoint G (kBad j) n) (tallFixedBridgeEndpoint H (kBad j) n)).real Eᶜ ≤ ρ ∧
          ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t : UnitTime,
            TallTailApprox ε
              (tallEmpiricalTail (kBad j) (fun i => p i t / tallBridgeHeightScale (kBad j)))
              (fun z => (ν t).real (Ici z)) := by
      cases j with
      | zero => exact (Classical.choose_spec (hBadNext 0)).2
      | succ j => exact (Classical.choose_spec (hBadNext (kBad j))).2
    have hkBadStrict : StrictMono kBad := strictMono_nat_of_lt_succ fun j =>
      (Classical.choose_spec (hBadNext (kBad j))).1
    have hkBadExact (j : ℕ) : ∃ n : ℕ, kBad j ≤ n ∧ (n : ℝ) = M * (Nat.cast (kBad j) : ℝ) := by
      obtain ⟨n, hkn, hRatio, _⟩ := hkBadSpec j
      exact ⟨n, hkn, hRatio⟩
    obtain ⟨ψ, ν', hψMono, hReg', hConv'⟩ :=
      exists_tallBridge_subsequential_limit hL hU hG hH kBad hkBadStrict hkBadExact
    have hEq : ν' = ν := hUnique (kBad ∘ ψ) (kBase ∘ φ₀)
      (hkBadStrict.comp hψMono) (hkBaseStrict.comp hφ₀Mono)
      (fun j => hkBadExact (ψ j)) (fun j => hkBaseGood (φ₀ j))
      ν' ν hReg' hReg hConv' hConv₀
    rw [hEq] at hConv'
    obtain ⟨j, hj⟩ := (hConv' ε hε ρ hρ).exists
    obtain ⟨n, hkn, hRatio, hNoE⟩ := hkBadSpec (ψ j)
    exact hNoE (hj n hkn hRatio)
  · -- Irrational (or finite) `GoodK`: linear interpolation `(1 - t) μ₀ + t μ₁` works vacuously!
    let μ₀ := tallRankProfileMeasure G M
    let μ₁ := tallRankProfileMeasure H M
    have hGM := measurable_tallRankProfile_of_continuousOn hM0.le hG.1
    have hHM := measurable_tallRankProfile_of_continuousOn hM0.le hH.1
    have hμ₀Tot : μ₀ univ = ENNReal.ofReal M := by
      have hFin : μ₀ univ ≠ ∞ := by
        unfold μ₀ tallRankProfileMeasure
        rw [Measure.map_apply hGM MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hFin]; exact congrArg ENNReal.ofReal (tallRankProfileMeasure_total hM0.le hGM)
    have hμ₁Tot : μ₁ univ = ENNReal.ofReal M := by
      have hFin : μ₁ univ ≠ ∞ := by
        unfold μ₁ tallRankProfileMeasure
        rw [Measure.map_apply hHM MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hFin]; exact congrArg ENNReal.ofReal (tallRankProfileMeasure_total hM0.le hHM)
    let ν (t : UnitTime) : Measure ℝ :=
      ENNReal.ofReal (1 - (t : ℝ)) • μ₀ + ENNReal.ofReal (t : ℝ) • μ₁
    refine ⟨ν, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro t
      dsimp only [ν]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        hμ₀Tot, hμ₁Tot, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr t.property.2) t.property.1,
        sub_add_cancel, ENNReal.ofReal_one, one_mul]
    · dsimp only [ν]
      change ENNReal.ofReal (1 - 0) • μ₀ + ENNReal.ofReal 0 • μ₁ = μ₀
      simp
    · dsimp only [ν]
      change ENNReal.ofReal (1 - 1) • μ₀ + ENNReal.ofReal 1 • μ₁ = μ₁
      simp
    · intro f
      haveI : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀Tot]; exact ENNReal.ofReal_lt_top⟩
      haveI : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁Tot]; exact ENNReal.ofReal_lt_top⟩
      have hEq (t : UnitTime) : (∫ z, f z ∂ν t) =
          (1 - (t : ℝ)) * (∫ z, f z ∂μ₀) + (t : ℝ) * (∫ z, f z ∂μ₁) := by
        dsimp only [ν]
        have hf0 : Integrable f (ENNReal.ofReal (1 - (t : ℝ)) • μ₀) :=
          (f.integrable μ₀).smul_measure ENNReal.ofReal_ne_top
        have hf1 : Integrable f (ENNReal.ofReal (t : ℝ) • μ₁) :=
          (f.integrable μ₁).smul_measure ENNReal.ofReal_ne_top
        rw [integral_add_measure hf0 hf1, integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2),
          ENNReal.toReal_ofReal t.property.1, smul_eq_mul, smul_eq_mul]
      simp_rw [hEq]
      exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    · intro ε hε ρ hρ
      have hFin : GoodK.Finite := Set.not_infinite.mp hInf
      obtain ⟨K, hK⟩ := hFin.bddAbove
      filter_upwards [eventually_gt_atTop K] with k hk n hkn hRatio
      exact absurd (hK ⟨n, hkn, hRatio⟩) (not_le.mpr hk)

end

end AggarwalHuang




