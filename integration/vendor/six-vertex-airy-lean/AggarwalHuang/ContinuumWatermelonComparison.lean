import AHMeasureCompat
import AggarwalHuang.ContinuumSemicircleAndCoarse
import AggarwalHuang.StrictSlopeInverseHeightPDE
import AggarwalHuang.InverseHeightHigherRegularity
import AggarwalHuang.TopBridgeResampling
import AggarwalHuang.UnitBridgeHeightCoupling
import AggarwalHuang.TopBridgeLowerGibbsReference
import AggarwalHuang.TallBridgeHydrodynamicLimit

/-!
# Continuum Subinterval Watermelon Comparison & Proposition 9.6 Part 1

This module establishes:
1. Universal subinterval + top-rank conditioning (`exists_cutTopBridge_good_slice`,
   `exists_topBridge_good_slice`) and empirical-rank-to-invertedHeight extraction
   (`tallEmpiricalRank_near_invertedHeight_of_tailApprox`).
2. All-time uniform pinched-watermelon concentration
   (`eventually_pinchedBridge_allTime_watermelon_tailApprox`), obtained via
   `hasTallFixedBridgeLimits` on the tiny profile `G_δ(r) = -δ r^(2/3)` transferred
   by `freeBridge_uniform_upperTail_transfer` / `freeBridge_uniform_lowerTail_transfer`.
3. **Lemma 8.6 Part 2** (`continuum_watermelon_convexWall_gap_comparison`):
   if `G_inv(t, w) - G_wat(t, w)` is midpoint convex on `[a, b]` (with `G_inv` continuous
   on `[a, b] × [w - δ₀, w + δ₀]`), then
   `G_wat(t, y) - G_wat(t, y') ≤ G_inv(t, y) - G_inv(t, y')` on `(a, b) × (0, w]`.
4. **Proposition 9.6 Part 1** (`tallLimit_prop96_part1`):
   uniform two-sided `y^(-1/3)` bounds on `-∂_y G_inv(t, y)` on `[3 B⁻¹, 1 - 3 B⁻¹] × (0, B⁵]`,
   combining Propositions 9.3–9.5 (`ContinuumSemicircleAndCoarse`), the interior inverse-height
   PDE (`StrictSlopeInverseHeightPDE`), Pillar 1 higher regularity
   (`inverseHeight_interior_higher_regularity`), and Lemma 8.6 Part 2.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology Interval

noncomputable section

/-! ### Part 1: Empirical Rank Extraction & Subinterval/Top-Rank Conditioning -/

/-- Exact extraction of empirical particle height from `TallTailApprox η` against a
compactly supported measure `μ` of total mass `M`:
- If `0 < y_lo` and `i / k ≤ y_lo - 2 η` (with `y_lo ≤ M`), then `invertedHeight μ y_lo - 2 η ≤ v i`.
- If `y_hi + 2 η ≤ (i + 1) / k` (with `0 < y_hi ≤ M`), then `v i ≤ invertedHeight μ y_hi + 2 η`. -/
theorem tallEmpiricalRank_bounds_of_tailApprox {n k : ℕ} {M R η : ℝ} {μ : Measure ℝ}
    {v : Fin n → ℝ} (_hk : 0 < k) (hM : 0 < M) (hη : 0 < η)
    (hTot : μ univ = ENNReal.ofReal M) (hSupp : μ (Icc (-R) R)ᶜ = 0)
    (hvAnti : Antitone v)
    (hApp : TallTailApprox η (tallEmpiricalTail k v) (fun z => μ.real (Ici z))) :
    (∀ (i : Fin n) (y_lo : ℝ), 0 < y_lo → y_lo ≤ M →
      (i.val : ℝ) / (k : ℝ) ≤ y_lo - 2 * η →
      invertedHeight μ y_lo - 2 * η ≤ v i) ∧
    (∀ (i : Fin n) (y_hi : ℝ), 0 < y_hi → y_hi ≤ M →
      y_hi + 2 * η ≤ ((i.val : ℝ) + 1) / (k : ℝ) →
      v i ≤ invertedHeight μ y_hi + 2 * η) := by
  haveI : IsFiniteMeasure μ := ⟨by rw [hTot]; exact ENNReal.ofReal_lt_top⟩
  have hRealUniv : μ.real univ = M := by
    rw [measureReal_def, hTot, ENNReal.toReal_ofReal hM.le]
  constructor
  · intro i y_lo hy0 hyM hiLe
    let z₁ := invertedHeight μ y_lo - η
    have hTailGe : y_lo ≤ μ.real (Ici z₁) := by
      have hNE := (upperTailQuantile_levels_of_compact_support hSupp hy0 (hRealUniv ▸ hyM)).1
      have hLt : z₁ < sSup {x : ℝ | y_lo ≤ μ.real (Ici x)} := by
        change z₁ < upperTailQuantile (fun x => μ.real (Ici x)) y_lo
        rw [← invertedHeight_of_pos μ hy0]; dsimp only [z₁]; linarith only [hη]
      obtain ⟨w, hw, hzw⟩ := exists_lt_of_lt_csSup hNE hLt
      exact hw.trans (measureReal_mono (Ici_subset_Ici.mpr hzw.le) (measure_ne_top _ _))
    have hEmpGe : y_lo - η ≤ tallEmpiricalTail k v (z₁ - η) := by
      have h1 := (hApp (z₁ - η)).1
      rw [sub_add_cancel] at h1; linarith only [h1, hTailGe]
    by_contra! hLt
    have hUp := tallEmpiricalTail_upper (k := k) (z := z₁ - η) hvAnti i
      (by dsimp only [z₁]; linarith only [hLt])
    linarith only [hEmpGe, hUp, hiLe, hη]
  · intro i y_hi hy0 hyM hiGe
    let z₂ := invertedHeight μ y_hi + 2 * η
    have hTailLt : μ.real (Ici (z₂ - η)) < y_hi := by
      by_contra! hGe
      have hBdd := (upperTailQuantile_levels_of_compact_support hSupp hy0 (hRealUniv ▸ hyM)).2
      have hLe : z₂ - η ≤ invertedHeight μ y_hi := by
        rw [invertedHeight_of_pos μ hy0]; exact le_csSup hBdd hGe
      dsimp only [z₂] at hLe; linarith only [hLe, hη]
    have hEmpLt : tallEmpiricalTail k v z₂ < y_hi + η := by
      have h1 := (hApp z₂).2; linarith only [h1, hTailLt]
    by_contra! hGt
    have hLo := tallEmpiricalTail_lower (k := k) hvAnti i hGt.le
    linarith only [hEmpLt, hLo, hiGe, hη]

/-- Top-rank resampling extraction: given a free ordered bridge `Q = freeOrderedBridgeMeasure x y`
on `BridgeFamily n` (`m_top + 1 < n`) and a measurable event `S` with `Q S > 7/8`, there exists
a single ordered path `p₀ ∈ S` matching endpoints `(x, y)` such that the conditional law of the
top `m_top + 1` curves above `p₀ (topBridgeLowerIndex hTop)` has acceptance mass `> 0` and
assigns probability `> 3/4` to `replaceBridgeSubset (topBridgePick hTop) p₀ ⁻¹' S`. -/
theorem exists_topBridge_good_slice {m_top n : ℕ} (hTop : m_top + 1 < n)
    {x y : Fin n → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    {S : Set (BridgeFamily n)} (hSM : MeasurableSet S)
    (hSProb : ENNReal.ofReal (7 / 8 : ℝ) < freeOrderedBridgeMeasure x y S) :
    ∃ p₀ : BridgeFamily n,
      p₀ ∈ S ∧ p₀ ∈ freeBridgeOrdered n ∧
      (fun j => p₀ j unitTimeZero) = x ∧ (fun j => p₀ j unitTimeOne) = y ∧
      0 < independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i))
        (unitBridgeAvoidanceEvent (fun t => (p₀ (topBridgeLowerIndex hTop) t : EReal)) (fun _ => ⊤)) ∧
      ENNReal.ofReal (3 / 4 : ℝ) <
        normalizedRestriction
          (independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i)))
          (unitBridgeAvoidanceEvent (fun t => (p₀ (topBridgeLowerIndex hTop) t : EReal)) (fun _ => ⊤))
          (replaceBridgeSubset (topBridgePick hTop) p₀ ⁻¹' S) := by
  let Q := freeOrderedBridgeMeasure x y
  haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability hx hy
  let E := unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤)
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent continuous_const continuous_const
  have hQEq : Q = normalizedRestriction (independentUnitBridges x y) E :=
    freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance x y
  let K := bridgeSubsetResamplingKernel (topBridgePick hTop)
    (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE
  have hInv : K ∘ₘ Q = Q := by
    rw [hQEq]; exact bridgeSubsetResamplingKernel_invariant _ _ hE
  have hAE : ∀ᵐ p ∂Q, p ∈ E ∧
      (fun j => p j unitTimeZero) = x ∧ (fun j => p j unitTimeOne) = y := by
    rw [hQEq]
    exact (ae_cond_mem hE).and (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y))
  -- Markov inequality on `p ↦ K p S`: if `K p S ≤ 3/4` for all `p ∈ S` (a.e.), then `Q S ≤ 3/4 * Q S + Q Sᶜ`,
  -- contradicting `Q S > 7/8`!
  by_contra! hNone
  have hBound : ∀ᵐ p ∂Q, K p S ≤
      S.indicator (fun _ => ENNReal.ofReal (3 / 4 : ℝ)) p + Sᶜ.indicator (fun _ => (1 : ℝ≥0∞)) p := by
    filter_upwards [hAE] with p hp
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS, indicator_of_notMem (not_not.mpr hpS), add_zero]
      have hOrd : p ∈ freeBridgeOrdered n := by
        have h1 : p ∈ unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤) := hp.1
        rwa [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered] at h1
      have hPos := topBridge_resampling_acceptance_pos hTop x y hp.1 hp.2
      have hFormula := bridgeSubsetResamplingKernel_top_formula hTop x y (fun _ => ⊥)
        continuous_const hp.1 hPos
      have hReplace : Measurable (replaceBridgeSubset (topBridgePick hTop) p) :=
        (measurable_replaceBridgeSubset (topBridgePick hTop)).comp
          (measurable_const.prodMk measurable_id)
      change bridgeSubsetResamplingKernel _ _ _ p S ≤ _
      rw [hFormula, Measure.map_apply hReplace hSM]
      exact hNone p hpS hOrd hp.2.1 hp.2.2 hPos
    · rw [indicator_of_notMem hpS, indicator_of_mem hpS, zero_add]
      exact prob_le_one (μ := K p)
  have hIntLe := lintegral_mono_ae hBound
  rw [invariantKernel_event_integral Q K hInv hSM,
    lintegral_add_left (measurable_const.indicator hSM),
    lintegral_indicator hSM, lintegral_indicator hSM.compl,
    lintegral_const, lintegral_const,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, one_mul] at hIntLe
  have hQSReal : (7 / 8 : ℝ) < Q.real S := by
    rw [measureReal_def]
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top Q S)).mpr hSProb
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
  have hAdd := measureReal_add_measureReal_compl (μ := Q) hSM
  rw [measureReal_univ_eq_one] at hAdd
  have hToReal : Q.real S ≤ (3 / 4 : ℝ) * Q.real S + Q.real Sᶜ := by
    have hRHSNeTop : ENNReal.ofReal (3 / 4 : ℝ) * Q S + Q Sᶜ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), measure_ne_top _ _⟩
    have h1 := ENNReal.toReal_mono hRHSNeTop hIntLe
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1
  linarith only [hQSReal, hAdd, hToReal]

/-- Combined time-cut and top-rank resampling extraction on `[a, b] ⊆ [0, 1]`. -/
theorem exists_cutTopBridge_good_slice {m_top n : ℕ} (hTop : m_top + 1 < n)
    {x y : Fin n → ℝ} (_hx : StrictAnti x) (_hy : StrictAnti y)
    {a b : UnitTime} (hab : a < b)
    {E_int : Set (BridgeFamily n)} (hEintM : MeasurableSet E_int)
    (hProb : ENNReal.ofReal (7 / 8 : ℝ) <
      freeOrderedBridgeMeasure x y (bridgeFamilyInterior a b hab.le ⁻¹' E_int)) :
    let c_d := Real.sqrt ((b : ℝ) - (a : ℝ))
    ∃ (a_o b_o : Fin n → ℝ) (p₀ : BridgeFamily n),
      StrictAnti a_o ∧ StrictAnti b_o ∧
      scaleBridgeFamily c_d p₀ ∈ E_int ∧ p₀ ∈ freeBridgeOrdered n ∧
      (fun j => p₀ j unitTimeZero) = a_o ∧ (fun j => p₀ j unitTimeOne) = b_o ∧
      0 < independentUnitBridges (fun i => a_o (topBridgePick hTop i)) (fun i => b_o (topBridgePick hTop i))
        (unitBridgeAvoidanceEvent (fun t => (p₀ (topBridgeLowerIndex hTop) t : EReal)) (fun _ => ⊤)) ∧
      ENNReal.ofReal (3 / 4 : ℝ) <
        normalizedRestriction
          (independentUnitBridges (fun i => a_o (topBridgePick hTop i)) (fun i => b_o (topBridgePick hTop i)))
          (unitBridgeAvoidanceEvent (fun t => (p₀ (topBridgeLowerIndex hTop) t : EReal)) (fun _ => ⊤))
          (replaceBridgeSubset (topBridgePick hTop) p₀ ⁻¹' (scaleBridgeFamily c_d ⁻¹' E_int)) := by
  intro c_d
  have hcdPos : 0 < c_d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  -- Step 1: Time-cut `[a, b]` via `avoidingUnitBridge_cut_event_le_of_ae`!
  have hExistsO : ∃ o : ExteriorBridgeFamily n,
      StrictAnti (exteriorLeftEndpoint o) ∧ StrictAnti (exteriorRightEndpoint o) ∧
      ENNReal.ofReal (7 / 8 : ℝ) <
        freeOrderedBridgeMeasure (segmentEndpointNormalizer c_d o) (segmentRightEndpointNormalizer c_d o)
          (scaleBridgeFamily c_d ⁻¹' E_int) := by
    by_contra! hNone
    have hCutLe := avoidingUnitBridge_cut_event_le_of_ae x y hab (l := fun _ => ⊥) continuous_const
      (MeasurableSet.univ.prod hEintM) (q := ENNReal.ofReal (7 / 8 : ℝ))
      (Eventually.of_forall fun o hoExt _ => by
        have hSec : {p | (o, p) ∈ (univ : Set (ExteriorBridgeFamily n)) ×ˢ E_int} = E_int := by
          ext p; simp
        rw [hSec]
        have hOrdL : StrictAnti (exteriorLeftEndpoint o) := fun i j hij => (hoExt.1 unitTimeOne).1 i j hij
        have hOrdR : StrictAnti (exteriorRightEndpoint o) := fun i j hij => (hoExt.2 unitTimeZero).1 i j hij
        have hWallBot : bridgeCutWall a b hab.le (fun _ => ⊥) = fun _ => ⊥ := by ext s; rfl
        rw [hWallBot, freeSegmentBridge_map_scale (sub_pos.mpr hab) o,
          Measure.map_apply (continuous_scaleBridgeFamily c_d).measurable hEintM]
        exact hNone o hOrdL hOrdR)
    dsimp only at hCutLe
    rw [← freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance] at hCutLe
    have hPre : {p | (bridgeFamilyExterior a b p, bridgeFamilyInterior a b hab.le p) ∈
        (univ : Set (ExteriorBridgeFamily n)) ×ˢ E_int} =
        bridgeFamilyInterior a b hab.le ⁻¹' E_int := by ext p; simp
    rw [hPre] at hCutLe
    exact not_le_of_gt hProb hCutLe
  obtain ⟨o, hoLA, hoRA, hProbO⟩ := hExistsO
  let a_o := segmentEndpointNormalizer c_d o
  let b_o := segmentRightEndpointNormalizer c_d o
  have haoA : StrictAnti a_o := fun i j hij => div_lt_div_of_pos_right (hoLA hij) hcdPos
  have hboA : StrictAnti b_o := fun i j hij => div_lt_div_of_pos_right (hoRA hij) hcdPos
  -- Step 2: Top-rank resampling via `exists_topBridge_good_slice`!
  obtain ⟨p₀, hp0S, hp0Ord, hp0Z, hp0O, hp0Pos, hp0Prob⟩ :=
    exists_topBridge_good_slice hTop haoA hboA
      (hEintM.preimage (continuous_scaleBridgeFamily c_d).measurable) hProbO
  exact ⟨a_o, b_o, p₀, haoA, hboA, hp0S, hp0Ord, hp0Z, hp0O, hp0Pos, hp0Prob⟩

/-! ### Part 2: All-Time Uniform Pinched-Watermelon Concentration -/

/-- Auxiliary `TallRectangleEndpointProfile` for the tiny negative profile `G_δ(r) = -δ * r^(2/3)`. -/
private theorem negRpowProfile_tallRectangleEndpointProfile {A : ℕ} (hA : 1 ≤ A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := ((A : ℝ)) ^ (2 / 3 : ℝ)
    let U := max 10 (δ ^ (-(3 / 2 : ℝ)) + 2)
    1 ≤ L ∧ 0 ≤ U ∧ L ^ (3 / 2 : ℝ) = (A : ℝ) ∧
    TallRectangleEndpointProfile L U (fun r => -δ * r ^ (2 / 3 : ℝ)) := by
  intro L U
  have hAPos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hL1 : 1 ≤ L := Real.one_le_rpow hA1 (by norm_num)
  have hLPos : 0 < L := zero_lt_one.trans_le hL1
  have hU10 : 10 ≤ U := le_max_left _ _
  have hU0 : 0 ≤ U := by linarith only [hU10]
  have hL32 : L ^ (3 / 2 : ℝ) = (A : ℝ) := by
    dsimp only [L]; rw [← Real.rpow_mul hAPos.le]; norm_num
  refine ⟨hL1, hU0, hL32, ?_⟩
  let H : ℝ → ℝ := fun r => -δ * r ^ (2 / 3 : ℝ)
  have hCont : ContinuousOn H (Icc 0 (L ^ (3 / 2 : ℝ))) :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3))).continuousOn
  have hAnti : AntitoneOn H (Icc 0 (L ^ (3 / 2 : ℝ))) := fun r hr s hs hrs => by
    dsimp only [H]
    have hPow := Real.rpow_le_rpow hr.1 hrs (by norm_num : (0 : ℝ) ≤ 2 / 3)
    nlinarith only [hPow, hδ0]
  have hBnd : ∀ r ∈ Icc 0 (L ^ (3 / 2 : ℝ)), H r ∈ Icc (-U * L) U := fun r hr => by
    dsimp only [H]
    have hPowLe : r ^ (2 / 3 : ℝ) ≤ L := by
      rw [hL32] at hr
      calc r ^ (2 / 3 : ℝ) ≤ (A : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hr.1 hr.2 (by norm_num)
        _ = L := rfl
    have hPow0 : 0 ≤ r ^ (2 / 3 : ℝ) := Real.rpow_nonneg hr.1 _
    exact ⟨by nlinarith only [hPowLe, hδ0, hδ1, hU10, hLPos], by nlinarith only [hPow0, hδ0, hU10]⟩
  have hGap : ∀ r ∈ Icc 0 (L ^ (3 / 2 : ℝ)), ∀ s ∈ Icc 0 (L ^ (3 / 2 : ℝ)), r ≤ s →
      H r - H s ≤ U * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) := fun r hr s hs hrs => by
    dsimp only [H]
    have hDiff0 : 0 ≤ s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hr.1 hrs (by norm_num))
    nlinarith only [hDiff0, hδ1, hU10]
  refine ⟨hCont, hAnti, hBnd, hGap, ?_⟩
  -- Verify `TallRectangleLimitClass L U 0 (tallRankProfileMeasure H (L^(3/2)))`:
  let M := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := by dsimp only [M]; rw [hL32]; exact hAPos
  have hMeas := measurable_tallRankProfile_of_continuousOn hM0.le hCont
  have hTot := tallRankProfileMeasure_total hM0.le hMeas
  have hSupp := tallRankProfileMeasure_supported hMeas hBnd
  have hTail (x : ℝ) (hx : x ≤ -1) : (tallRankProfileMeasure H M).real (Ici x) ≤ U * |x| ^ (3 / 2 : ℝ) := by
    rw [tallRankProfileMeasure_tail hMeas]
    have hxNeg : x < 0 := by linarith only [hx]
    have hAbs : |x| = -x := abs_of_neg hxNeg
    have hSub : {r : ℝ | r ∈ Ioc 0 M ∧ x ≤ H r} ⊆ Ioc 0 ((-x / δ) ^ (3 / 2 : ℝ)) := by
      intro r hr
      refine ⟨hr.1.1, ?_⟩
      dsimp only [H] at hr
      have h1 : r ^ (2 / 3 : ℝ) ≤ -x / δ := (le_div_iff₀ hδ0).mpr (by linarith only [hr.2])
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hr.1.1.le _) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rwa [← Real.rpow_mul hr.1.1.le, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one] at h2
    have hMono := measureReal_mono (μ := volume) hSub measure_Ioc_lt_top.ne
    rw [Real.volume_real_Ioc_of_le (Real.rpow_nonneg (div_nonneg (by linarith only [hx]) hδ0.le) _), sub_zero] at hMono
    have hSplit : (-x / δ) ^ (3 / 2 : ℝ) = δ ^ (-(3 / 2 : ℝ)) * |x| ^ (3 / 2 : ℝ) := by
      rw [hAbs, Real.div_rpow (by linarith only [hx]) hδ0.le, Real.rpow_neg hδ0.le, div_eq_inv_mul, mul_comm]
    have hUge : δ ^ (-(3 / 2 : ℝ)) ≤ U := by
      have := le_max_right (10 : ℝ) (δ ^ (-(3 / 2 : ℝ)) + 2); linarith only [this]
    exact hMono.trans (hSplit ▸ mul_le_mul_of_nonneg_right hUge (Real.rpow_nonneg (abs_nonneg x) _))
  refine ⟨hTot, hSupp, hTail, ?_⟩
  intro r s hr0 hrs hsM
  rw [add_zero, invertedHeight_tallRankProfileMeasure hM0 hCont hAnti ⟨hr0, hrs.trans hsM⟩,
    invertedHeight_tallRankProfileMeasure hM0 hCont hAnti ⟨hr0.trans hrs, hsM⟩]
  exact hGap r ⟨hr0, hrs.trans hsM⟩ s ⟨hr0.trans hrs, hsM⟩ hrs

private lemma freeOrderedBridgeMeasure_real_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (a b : Fin n₂ → ℝ) (S : Set (BridgeFamily n₂)) :
    (freeOrderedBridgeMeasure (a ∘ Fin.cast h) (b ∘ Fin.cast h)).real
      ((fun p : BridgeFamily n₁ => fun i : Fin n₂ => p (i.cast h.symm)) ⁻¹' S) =
      (freeOrderedBridgeMeasure a b).real S := by
  subst h; rfl

/-- **All-Time Uniform Pinched-Watermelon Concentration**:
For any positive integer `A` (`1 ≤ A`) and `ε > 0`, for all sufficiently large `k : ℕ`,
and EVERY strictly decreasing endpoint vector `z_w : Fin (A * k) → ℝ` lying in
`[0, (ε / 16) * √k]`, the free ordered bridge `freeOrderedBridgeMeasure z_w z_w`
assigns probability `≥ 7 / 8` to the event that `p ∈ freeBridgeOrdered (A * k)` AND
at EVERY interior time `u ∈ (0, 1)`, `emp_k(p, u)` is within `TallTailApprox ε` of
`z ↦ A * semicircleSurvival (z / √(A * u * (1 - u)))`. -/
theorem eventually_pinchedBridge_allTime_watermelon_tailApprox {A : ℕ} (hA : 1 ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      ∀ (z_w : Fin (A * k) → ℝ), StrictAnti z_w →
        (∀ i : Fin (A * k), z_w i ∈ Icc 0 ((ε / 16) * tallBridgeHeightScale k)) →
        let tail_wat (u : UnitTime) (z : ℝ) : ℝ :=
          (A : ℝ) * semicircleSurvival (z / Real.sqrt ((A : ℝ) * ((u : ℝ) * (1 - (u : ℝ)))))
        ∃ E : Set (BridgeFamily (A * k)),
          MeasurableSet E ∧
          (freeOrderedBridgeMeasure z_w z_w).real Eᶜ ≤ 1 / 16 ∧
          ∀ p ∈ E, p ∈ freeBridgeOrdered (A * k) ∧
            ∀ u : UnitTime, 0 < (u : ℝ) → (u : ℝ) < 1 →
              TallTailApprox ε (tallEmpiricalTail k (fun i => p i u / tallBridgeHeightScale k)) (tail_wat u) := by
  have hAPos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  let L : ℝ := ((A : ℝ)) ^ (2 / 3 : ℝ)
  have hL1 : 1 ≤ L := Real.one_le_rpow (by exact_mod_cast hA) (by norm_num)
  have hLPos : 0 < L := zero_lt_one.trans_le hL1
  let δ : ℝ := min 1 (ε / (16 * L))
  have hδPos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδL : δ * L ≤ ε / 16 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (16 * L))) hLPos.le
    have h2 : ε / (16 * L) * L = ε / 16 := by field_simp [hLPos.ne']
    linarith only [h1, h2]
  obtain ⟨_, hU0, hL32, hProf⟩ := negRpowProfile_tallRectangleEndpointProfile hA hδPos hδ1
  let G_δ : ℝ → ℝ := fun r => -δ * r ^ (2 / 3 : ℝ)
  -- Obtain the all-time hydrodynamic limit `ν_δ` for `G_δ, G_δ` from `hasTallFixedBridgeLimits`!
  obtain ⟨ν_δ, hLimδ⟩ := hasTallFixedBridgeLimits L hL1 _ hU0 G_δ G_δ hProf hProf
  -- Step 1: Show at EVERY interior time `u ∈ (0, 1)`, `TallTailApprox (ε / 2)` holds between
  -- `ν_δ u` and `tail_wat u` by comparing `x_δ` against `closedWatermelonLaw` at time `u`!
  let tail_wat (u : UnitTime) (z : ℝ) : ℝ :=
    (A : ℝ) * semicircleSurvival (z / Real.sqrt ((A : ℝ) * ((u : ℝ) * (1 - (u : ℝ)))))
  have hSAnti : Antitone semicircleSurvival := fun u v huv => by
    have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
    unfold semicircleSurvival; apply div_le_div_of_nonneg_right _ (by positivity)
    have hSp := intervalIntegral.integral_add_adjacent_intervals
      (hC.intervalIntegrable (μ := volume) u v) (hC.intervalIntegrable (μ := volume) v 2)
    have hNN : 0 ≤ ∫ w in u..v, semicircleRoot w :=
      intervalIntegral.integral_nonneg huv fun _ _ => Real.sqrt_nonneg _
    linarith only [hSp, hNN]
  have hTailWatBounds (u : UnitTime) (z : ℝ) : tail_wat u z ∈ Icc (0 : ℝ) (A : ℝ) := by
    have hS01 : semicircleSurvival (z / Real.sqrt ((A : ℝ) * ((u : ℝ) * (1 - (u : ℝ))))) ∈ Icc (0 : ℝ) 1 := by
      have hGe2 (w : ℝ) (hw : 2 ≤ w) : semicircleSurvival w = 0 := by
        unfold semicircleSurvival; rw [intervalIntegral.integral_symm]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => by
          rw [Set.uIcc_of_le hw] at hr; unfold semicircleRoot; exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hr.1]),
          intervalIntegral.integral_zero, neg_zero, zero_div]
      have hLeN2 (w : ℝ) (hw : w ≤ -2) : semicircleSurvival w = 1 := by
        have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
        have hZ : ∫ r in w..(-2), semicircleRoot r = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => by
            rw [Set.uIcc_of_le hw] at hr; unfold semicircleRoot; exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hr.2]),
            intervalIntegral.integral_zero]
        have hSp := intervalIntegral.integral_add_adjacent_intervals
          (hC.intervalIntegrable (μ := volume) w (-2)) (hC.intervalIntegrable (μ := volume) (-2) 2)
        rw [hZ, zero_add] at hSp
        simpa only [semicircleSurvival, hSp] using semicircleSurvival_neg_two
      by_cases h1 : 2 ≤ z / Real.sqrt ((A : ℝ) * ((u : ℝ) * (1 - (u : ℝ))))
      · rw [hGe2 _ h1]; norm_num
      · by_cases h2 : z / Real.sqrt ((A : ℝ) * ((u : ℝ) * (1 - (u : ℝ)))) ≤ -2
        · rw [hLeN2 _ h2]; norm_num
        · exact ⟨semicircleSurvival_two.symm.trans_le (hSAnti (le_of_not_ge h1)),
            (hSAnti (le_of_not_ge h2)).trans_eq semicircleSurvival_neg_two⟩
    exact ⟨mul_nonneg hAPos.le hS01.1, by nlinarith only [hAPos, hS01.2]⟩
  have hNuCloseToWat (u : UnitTime) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
      TallTailApprox (ε / 2) (fun z => (ν_δ u).real (Ici z)) (tail_wat u) := by
    -- Pick a single large `k` where both `ν_δ` convergence AND `closedWatermelonLaw` at time `u` hold!
    let η : ℝ := min (ε / 32) (1 / 4)
    have hηPos : 0 < η := lt_min (by positivity) (by norm_num)
    have hConv := hLimδ.converges η hηPos (1 / 16) (by norm_num)
    have hWat := eventually_closedWatermelon_fixedTime_tailApprox hu0 hu1 hAPos hηPos
    obtain ⟨k, hk0, h1k, hConvK, hWatK⟩ :=
      ((eventually_gt_atTop (0 : ℕ)).and
        (((tendsto_const_div_atTop_nhds_zero_nat ((A : ℝ))).eventually (gt_mem_nhds (show 0 < ε / 16 by positivity))).and
          (hConv.and hWat))).exists
    let n := A * k
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hnPos : 0 < n := Nat.mul_pos hA hk0
    have hkn : k ≤ n := Nat.le_mul_of_pos_left k hA
    have hnEq : (n : ℝ) = L ^ (3 / 2 : ℝ) * (k : ℝ) := by rw [hL32]; simp [n]
    have hMass : (n : ℝ) / (k : ℝ) = (A : ℝ) := by
      rw [div_eq_iff hkPos.ne']; simp [n]
    obtain ⟨E_c, hEcM, hEcP, hEcGood⟩ := hConvK n hkn hnEq
    -- Build open thickening of the closed watermelon good set at time `u`!
    let G_cl : Set (Block (n - 1)) :=
      {p | TallTailApprox η (tallEmpiricalTail k (fun i => p i u / tallBridgeHeightScale k)) (tail_wat u)}
    have hWaterOpen : ENNReal.ofReal (7 / 8 : ℝ) <
        (closedWatermelonLaw (n - 1) : Measure (Block (n - 1)))
          (Metric.thickening (η * tallBridgeHeightScale k / 2) G_cl) := by
      let G_op := Metric.thickening (η * tallBridgeHeightScale k / 2) G_cl
      have hSubC : G_opᶜ ⊆ G_clᶜ := compl_subset_compl.mpr
        (Metric.self_subset_thickening (by have := tallBridgeHeightScale_pos hk0; positivity) G_cl)
      have hCompLe : (closedWatermelonLaw (n - 1) : Measure (Block (n - 1))) G_opᶜ ≤ ENNReal.ofReal (η / 8) :=
        (measure_mono hSubC).trans (hWatK n hnPos (by simp [n]))
      have hSmall : η / 8 < 1 / 8 := by have : η ≤ 1 / 4 := min_le_right _ _; linarith only [this]
      have hCompLt : (closedWatermelonLaw (n - 1) : Measure (Block (n - 1))) G_opᶜ < ENNReal.ofReal (1 / 8) :=
        hCompLe.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hSmall)
      have hAdd := measure_add_measure_compl (μ := (closedWatermelonLaw (n - 1) : Measure (Block (n - 1))))
        (s := G_op) Metric.isOpen_thickening.measurableSet
      rw [measure_univ] at hAdd
      by_contra! hLe
      have hSum := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hLe hCompLt
      rw [hAdd, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, ENNReal.ofReal_one] at hSum
      exact lt_irrefl 1 hSum
    obtain ⟨y_w, hywA, hywMem, hywProb⟩ :=
      exists_smallPositiveReferenceEndpoints_of_closedWatermelonOpen
        (show 0 < (ε / 16) * tallBridgeHeightScale k by have := tallBridgeHeightScale_pos hk0; positivity)
        Metric.isOpen_thickening hWaterOpen
    have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hnPos
    let x_δ : Fin (n - 1 + 1) → ℝ := tallFixedBridgeEndpoint G_δ k n ∘ Fin.cast hnSub
    have hxδA : StrictAnti x_δ := fun _ _ h =>
      mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 (by rwa [hL32]) hProf.2.1 (by simpa using h))
        (tallBridgeHeightScale_pos hk0)
    -- Endpoint sandwich: `x_δ i ≤ y_w i ≤ x_δ i + (3 * ε / 16) * √k`!
    have hxδBounds (i : Fin (n - 1 + 1)) :
        -((ε / 8) * tallBridgeHeightScale k) ≤ x_δ i ∧ x_δ i ≤ 0 := by
      dsimp only [x_δ, Function.comp_apply, tallFixedBridgeEndpoint, tallRankReferenceSample, G_δ]
      have hMem := tallRectangleRank_mem (k := k) (i.cast hnSub); rw [hMass] at hMem
      have hPow : (tallRectangleRank k (i.cast hnSub).val) ^ (2 / 3 : ℝ) ≤ L :=
        Real.rpow_le_rpow hMem.1 hMem.2 (by norm_num)
      have hRk : tallRectangleRank k (i.cast hnSub).val / (k : ℝ) ≤ (A : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hMem.2 hkPos.le
      have hRkNN : 0 ≤ tallRectangleRank k (i.cast hnSub).val / (k : ℝ) := by
        unfold tallRectangleRank; positivity
      have hS := tallBridgeHeightScale_pos hk0
      constructor
      · have hLow : -(ε / 8) ≤ -δ * (tallRectangleRank k (i.cast hnSub).val) ^ (2 / 3 : ℝ) -
            tallRectangleRank k (i.cast hnSub).val / (k : ℝ) := by
          have h1 : δ * (tallRectangleRank k (i.cast hnSub).val) ^ (2 / 3 : ℝ) ≤ δ * L :=
            mul_le_mul_of_nonneg_left hPow hδPos.le
          linarith only [h1, hδL, hRk, h1k]
        have hMul := mul_le_mul_of_nonneg_left hLow hS.le
        linarith only [hMul]
      · refine mul_nonpos_of_nonneg_of_nonpos hS.le ?_
        have hPow0 : 0 ≤ (tallRectangleRank k (i.cast hnSub).val) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hMem.1 _
        nlinarith only [hδPos, hPow0, hRkNN]
    have hLeXY (i : Fin (n - 1 + 1)) : x_δ i ≤ y_w i := (hxδBounds i).2.trans (hywMem i).1
    have hLeYX (i : Fin (n - 1 + 1)) : y_w i ≤ x_δ i + tallBridgeHeightScale k * (3 * ε / 16) := by
      linarith only [(hxδBounds i).1, (hywMem i).2]
    -- Transfer `G_op` from `y_w` to `x_δ` (lower bound) and `E_c'` from `x_δ` to `y_w` (upper bound) via single-time trick!
    -- Even cleaner: transfer `G_op` BOTH ways to `x_δ` so `x_δ` satisfies `TallTailApprox (7 * ε / 16)` with `tail_wat u`!
    let G_op := Metric.thickening (η * tallBridgeHeightScale k / 2) G_cl
    let E_w0 := G_op ∩ freeBridgeOrdered (n - 1 + 1)
    have hEw0M : MeasurableSet E_w0 := Metric.isOpen_thickening.measurableSet.inter (measurableSet_freeBridgeOrdered _)
    have hGopTail (p : Block (n - 1)) (hp : p ∈ G_op) :
        TallTailApprox (2 * η) (tallEmpiricalTail k (fun i => p i u / tallBridgeHeightScale k)) (tail_wat u) := by
      rw [Metric.mem_thickening_iff] at hp; obtain ⟨q, hq, hDist⟩ := hp
      have hClose (i : Fin (n - 1 + 1)) :
          |p i u / tallBridgeHeightScale k - q i u / tallBridgeHeightScale k| ≤ η / 2 := by
        rw [← sub_div, abs_div, abs_of_pos (tallBridgeHeightScale_pos hk0), div_le_iff₀ (tallBridgeHeightScale_pos hk0)]
        have h1 : |p i u - q i u| ≤ ‖p - q‖ :=
          (show |p i u - q i u| ≤ ‖p i - q i‖ from by
            simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (p i - q i) u).trans
            (norm_le_pi_norm (p - q) i)
        rw [dist_eq_norm] at hDist; linarith only [h1, hDist]
      intro z
      have hE1 : tallEmpiricalTail k (fun i => q i u / tallBridgeHeightScale k) (z + η) ≤
          tallEmpiricalTail k (fun i => p i u / tallBridgeHeightScale k) z := by
        classical
        unfold tallEmpiricalTail; apply div_le_div_of_nonneg_right _ hkPos.le
        exact_mod_cast Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          linarith only [hi, (abs_le.mp (hClose i)).1, hηPos]
      have hE2 : tallEmpiricalTail k (fun i => p i u / tallBridgeHeightScale k) z ≤
          tallEmpiricalTail k (fun i => q i u / tallBridgeHeightScale k) (z - η) := by
        classical
        unfold tallEmpiricalTail; apply div_le_div_of_nonneg_right _ hkPos.le
        exact_mod_cast Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          linarith only [hi, (abs_le.mp (hClose i)).2, hηPos]
      have h1 := (hq (z + η)).1; have h2 := (hq (z - η)).2
      rw [show z + η + η = z + 2 * η by ring] at h1
      rw [show z - η - η = z - 2 * η by ring] at h2
      exact ⟨by linarith only [h1, hE1, hηPos], by linarith only [h2, hE2, hηPos]⟩
    have hMassCast : ((n - 1 + 1 : ℕ) : ℝ) / (k : ℝ) = (A : ℝ) := by rw [hnSub, hMass]
    have hEmpLeA (p : Block (n - 1)) (s : UnitTime) (z : ℝ) :
        tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k) z ≤ (A : ℝ) := by
      classical
      unfold tallEmpiricalTail; rw [← hMassCast]
      apply div_le_div_of_nonneg_right _ hkPos.le
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
    let tail_up (s : UnitTime) (z : ℝ) : ℝ := if s = u then tail_wat u z else (A : ℝ)
    let tail_lo (s : UnitTime) (z : ℝ) : ℝ := if s = u then tail_wat u z else 0
    have hTailAnti : Antitone (tail_wat u) := fun z₁ z₂ hz =>
      mul_le_mul_of_nonneg_left (hSAnti (div_le_div_of_nonneg_right hz (Real.sqrt_nonneg _))) hAPos.le
    -- Upper tail transfer (`x_δ ≤ y_w` with `α = 0`!):
    obtain ⟨G₁, hG1M, hG1Pr, hG1Bnd⟩ := freeBridge_uniform_upperTail_transfer (n := n - 1 + 1)
      (a := x_δ) (b := x_δ) (a' := y_w) (b' := y_w) (η := (0 : ℝ)) (tail := tail_up)
      hk0 (tallBridgeHeightScale_pos hk0) le_rfl (by positivity : (0 : ℝ) ≤ 2 * η)
      (by have : η ≤ ε / 32 := min_le_left _ _; linarith only [this, hε] : 0 + 2 * η < 3 * ε / 8)
      (fun i _ => by
        have hEq : shiftedBridgeRank ⌊(0 : ℝ) * (k : ℝ)⌋₊ i = i := Fin.ext (by simp [shiftedBridgeRank])
        rw [hEq, mul_zero, add_zero]; exact hLeXY i)
      (fun i _ => by
        have hEq : shiftedBridgeRank ⌊(0 : ℝ) * (k : ℝ)⌋₊ i = i := Fin.ext (by simp [shiftedBridgeRank])
        rw [hEq, mul_zero, add_zero]; exact hLeXY i)
      (fun s => by dsimp only [tail_up]; split_ifs; exact hTailAnti; exact fun _ _ _ => le_rfl)
      (fun s z => by dsimp only [tail_up]; split_ifs; exact (hTailWatBounds u z).1; exact hAPos.le)
      (E := E_w0) (fun p hp => ⟨hp.2, fun s z => by
        dsimp only [tail_up]; split_ifs with hsu
        · subst hsu; exact (hGopTail p hp.1 z).2
        · linarith only [hEmpLeA p s z, hηPos]⟩)
    -- Lower tail transfer (`y_w ≤ x_δ + (3ε/16) √k`):
    obtain ⟨G₂, hG2M, hG2Pr, hG2Bnd⟩ := freeBridge_uniform_lowerTail_transfer (n := n - 1 + 1)
      (a := x_δ) (b := x_δ) (a' := y_w) (b' := y_w) (tail := tail_lo)
      hk0 (tallBridgeHeightScale_pos hk0) (by positivity : (0 : ℝ) ≤ 3 * ε / 16) (by positivity : (0 : ℝ) ≤ 2 * η)
      (by have : η ≤ ε / 32 := min_le_left _ _; linarith only [this, hε] : 3 * ε / 16 + 2 * η < 3 * ε / 8)
      (fun i hi => (hywA.antitone (show i ≤ ⟨i.val + ⌊(3 * ε / 16) * (k : ℝ)⌋₊, hi⟩ from Nat.le_add_right _ _)).trans (hLeYX i))
      (fun i hi => (hywA.antitone (show i ≤ ⟨i.val + ⌊(3 * ε / 16) * (k : ℝ)⌋₊, hi⟩ from Nat.le_add_right _ _)).trans (hLeYX i))
      (fun s => by dsimp only [tail_lo]; split_ifs; exact hTailAnti; exact fun _ _ _ => le_rfl)
      (fun s z => by rw [hMassCast]; dsimp only [tail_lo]; split_ifs; exact (hTailWatBounds u z).2; exact hAPos.le)
      hEw0M (fun p hp => ⟨hp.2, fun s z => by
        dsimp only [tail_lo]; split_ifs with hsu
        · subst hsu; exact (hGopTail p hp.1 z).1
        · have h0 : 0 ≤ tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k) z := by
            unfold tallEmpiricalTail; positivity
          linarith only [h0, hηPos]⟩)
    -- Intersect `(G₁ ∩ G₂ ∩ freeBridgeOrdered)` with `E_c'` under `freeOrderedBridgeMeasure x_δ x_δ`!
    let Q_δ := freeOrderedBridgeMeasure x_δ x_δ
    haveI : IsProbabilityMeasure Q_δ := freeOrderedBridgeMeasure_isProbability hxδA hxδA
    haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure y_w y_w) := freeOrderedBridgeMeasure_isProbability hywA hywA
    let E_c' : Set (Block (n - 1)) := (fun p : Block (n - 1) => fun i : Fin n => p (i.cast hnSub.symm)) ⁻¹' E_c
    have hEc'Comp : Q_δ.real E_c'ᶜ ≤ 1 / 16 := by
      have hEq : Q_δ.real E_c'ᶜ = (freeOrderedBridgeMeasure (tallFixedBridgeEndpoint G_δ k n) (tallFixedBridgeEndpoint G_δ k n)).real E_cᶜ :=
        freeOrderedBridgeMeasure_real_cast hnSub _ _ E_cᶜ
      rw [hEq]; exact hEcP
    have hEw0Comp : (freeOrderedBridgeMeasure y_w y_w).real E_w0ᶜ < 1 / 8 := by
      rw [freeOrderedBridgeMeasure_real_compl_ordered y_w y_w Metric.isOpen_thickening.measurableSet]
      have hAdd := measureReal_add_measureReal_compl (μ := freeOrderedBridgeMeasure y_w y_w)
        (s := G_op) Metric.isOpen_thickening.measurableSet
      rw [measureReal_univ_eq_one] at hAdd
      rw [← freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hywA hywA] at hywProb
      have hGt : (7 / 8 : ℝ) < (freeOrderedBridgeMeasure y_w y_w).real G_op := by
        rw [measureReal_def]
        have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hywProb
        rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
      linarith only [hAdd, hGt]
    let G_12 := (G₁ ∩ G₂) ∩ freeBridgeOrdered (n - 1 + 1)
    have hG12Comp : Q_δ.real G_12ᶜ < 1 / 4 := by
      let μ := (independentUnitBridges x_δ x_δ).restrict (freeBridgeOrdered (n - 1 + 1))
      let ν_w := (independentUnitBridges y_w y_w).restrict (freeBridgeOrdered (n - 1 + 1))
      have hMpos : 0 < μ.real univ := by
        rw [measureReal_restrict_apply_univ]
        exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hxδA hxδA).ne' (measure_ne_top _ _)
      have hNpos : 0 < ν_w.real univ := by
        rw [measureReal_restrict_apply_univ]
        exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hywA hywA).ne' (measure_ne_top _ _)
      have hBnd : Q_δ.real G_12ᶜ ≤ 2 * (freeOrderedBridgeMeasure y_w y_w).real E_w0ᶜ := by
        rw [freeOrderedBridgeMeasure_real_compl_ordered x_δ x_δ (hG1M.inter hG2M),
          freeOrderedBridgeMeasure_real_apply, freeOrderedBridgeMeasure_real_apply, compl_inter]
        change μ.real (G₁ᶜ ∪ G₂ᶜ) / μ.real univ ≤ 2 * (ν_w.real E_w0ᶜ / ν_w.real univ)
        have hC1 : μ.real G₁ᶜ / μ.real univ ≤ ν_w.real E_w0ᶜ / ν_w.real univ :=
          (div_le_div_iff₀ hMpos hNpos).mpr (by simpa only [mul_comm (ν_w.real E_w0ᶜ)] using hG1Pr)
        have hC2 : μ.real G₂ᶜ / μ.real univ ≤ ν_w.real E_w0ᶜ / ν_w.real univ :=
          (div_le_div_iff₀ hMpos hNpos).mpr (by simpa only [mul_comm (ν_w.real E_w0ᶜ)] using hG2Pr)
        refine (div_le_div_of_nonneg_right (measureReal_union_le _ _) hMpos.le).trans ?_
        rw [add_div]; linarith only [hC1, hC2]
      linarith only [hBnd, hEw0Comp]
    have hInterNE : (E_c' ∩ G_12).Nonempty := by
      by_contra hEmp
      have hP : Q_δ.real (E_c' ∩ G_12)ᶜ < 1 / 2 := by
        rw [compl_inter]; exact (measureReal_union_le _ _).trans_lt (by linarith only [hEc'Comp, hG12Comp])
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP
      linarith only [hP]
    obtain ⟨p, hpC, hp12⟩ := hInterNE
    have hAppNu : TallTailApprox η (tallEmpiricalTail k (fun i => p i u / tallBridgeHeightScale k))
        (fun z => (ν_δ u).real (Ici z)) := by
      have hG := (hEcGood (fun i => p (i.cast hnSub.symm)) hpC).2 u
      have hEmpEq : tallEmpiricalTail k (fun i : Fin (n - 1 + 1) => p i u / tallBridgeHeightScale k) =
          tallEmpiricalTail k (fun i : Fin n => p (i.cast hnSub.symm) u / tallBridgeHeightScale k) := by
        classical
        unfold tallEmpiricalTail; funext z; congr 2
        refine Finset.card_bij (fun i _ => i.cast hnSub) (fun i hi => by simpa using hi)
          (fun a _ b _ h => by simpa using congrArg Fin.val h |> Fin.ext)
          (fun j hj => ⟨j.cast hnSub.symm, by simpa using hj, by simp⟩)
      rwa [hEmpEq]
    have hAppWat : TallTailApprox (3 * ε / 8) (tallEmpiricalTail k (fun i => p i u / tallBridgeHeightScale k))
        (tail_wat u) := fun z =>
      ⟨by simpa only [tail_lo, ↓reduceIte] using hG2Bnd p ⟨hp12.1.2, hp12.2⟩ u z,
       by simpa only [tail_up, ↓reduceIte] using hG1Bnd p ⟨hp12.1.1, hp12.2⟩ u z⟩
    have hTrans := hAppNu.swap.trans hAppWat
    intro z
    have hηLe : η ≤ ε / 32 := min_le_left _ _
    have h1 := (hTrans z).1; have h2 := (hTrans z).2
    have hS1 := hTailAnti (show z + (η + 3 * ε / 8) ≤ z + ε / 2 by linarith only [hηLe, hε])
    have hS2 := hTailAnti (show z - ε / 2 ≤ z - (η + 3 * ε / 8) by linarith only [hηLe, hε])
    exact ⟨by linarith only [h1, hS1, hηLe, hε], by linarith only [h2, hS2, hηLe, hε]⟩
  -- Step 2: Now transfer ALL-TIME `TallTailApprox (ε / 16)` of `x_δ` (around `ν_δ`) directly
  -- to ANY pinched `z_w ∈ [0, (ε / 16) * √k]` via `freeBridge_uniform_upperTail_transfer` / `lowerTail_transfer`!
  have hConv := hLimδ.converges (ε / 16) (by positivity) (1 / 32) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (A : ℝ)).eventually (gt_mem_nhds (show 0 < ε / 16 by positivity)),
    hConv] with k hk0 h1k hConvK
  intro z_w hzwA hzwMem tail_wat
  let n := A * k
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hnPos : 0 < n := Nat.mul_pos hA hk0
  have hkn : k ≤ n := Nat.le_mul_of_pos_left k hA
  have hnEq : (n : ℝ) = L ^ (3 / 2 : ℝ) * (k : ℝ) := by rw [hL32]; simp [n]
  have hMass : (n : ℝ) / (k : ℝ) = (A : ℝ) := by rw [div_eq_iff hkPos.ne']; simp [n]
  obtain ⟨E_c, hEcM, hEcP, hEcGood⟩ := hConvK n hkn hnEq
  let x_δ : Fin n → ℝ := tallFixedBridgeEndpoint G_δ k n
  have hxδA : StrictAnti x_δ := fun _ _ h =>
    mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 (by rwa [hL32]) hProf.2.1 h)
      (tallBridgeHeightScale_pos hk0)
  have hxδBounds (i : Fin n) : -((ε / 8) * tallBridgeHeightScale k) ≤ x_δ i ∧ x_δ i ≤ 0 := by
    dsimp only [x_δ, tallFixedBridgeEndpoint, tallRankReferenceSample, G_δ]
    have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
    have hPow : (tallRectangleRank k i.val) ^ (2 / 3 : ℝ) ≤ L :=
      Real.rpow_le_rpow hMem.1 hMem.2 (by norm_num)
    have hRk : tallRectangleRank k i.val / (k : ℝ) ≤ (A : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right hMem.2 hkPos.le
    have hRkNN : 0 ≤ tallRectangleRank k i.val / (k : ℝ) := by unfold tallRectangleRank; positivity
    have hS := tallBridgeHeightScale_pos hk0
    constructor
    · have hLow : -(ε / 8) ≤ -δ * (tallRectangleRank k i.val) ^ (2 / 3 : ℝ) -
          tallRectangleRank k i.val / (k : ℝ) := by
        have h1 : δ * (tallRectangleRank k i.val) ^ (2 / 3 : ℝ) ≤ δ * L :=
          mul_le_mul_of_nonneg_left hPow hδPos.le
        linarith only [h1, hδL, hRk, h1k]
      have hMul := mul_le_mul_of_nonneg_left hLow hS.le
      linarith only [hMul]
    · refine mul_nonpos_of_nonneg_of_nonpos hS.le ?_
      have hPow0 : 0 ≤ (tallRectangleRank k i.val) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hMem.1 _
      nlinarith only [hδPos, hPow0, hRkNN]
  have hLeXZ (i : Fin n) : x_δ i ≤ z_w i := (hxδBounds i).2.trans (hzwMem i).1
  have hLeZX (i : Fin n) : z_w i ≤ x_δ i + tallBridgeHeightScale k * (3 * ε / 16) := by
    linarith only [(hxδBounds i).1, (hzwMem i).2]
  have hNuOrd (s : UnitTime) : Antitone (fun z => (ν_δ s).real (Ici z)) := fun _ _ h => by
    haveI : IsFiniteMeasure (ν_δ s) := ⟨by rw [hLimδ.total]; exact ENNReal.ofReal_lt_top⟩
    exact measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
  have hNuLeM (s : UnitTime) (z : ℝ) : (ν_δ s).real (Ici z) ≤ (n : ℝ) / (k : ℝ) := by
    rw [hMass]
    haveI : IsFiniteMeasure (ν_δ s) := ⟨by rw [hLimδ.total]; exact ENNReal.ofReal_lt_top⟩
    calc (ν_δ s).real (Ici z) ≤ (ν_δ s).real univ := measureReal_mono (subset_univ _) (measure_ne_top _ _)
      _ = (A : ℝ) := by rw [measureReal_def, hLimδ.total, hL32, ENNReal.toReal_ofReal hAPos.le]
  let E_c0 := E_c ∩ freeBridgeOrdered n
  have hEc0M : MeasurableSet E_c0 := hEcM.inter (measurableSet_freeBridgeOrdered n)
  obtain ⟨G₁, hG1M, hG1Pr, hG1Bnd⟩ := freeBridge_uniform_upperTail_transfer (n := n)
    (a := z_w) (b := z_w) (a' := x_δ) (b' := x_δ)
    hk0 (tallBridgeHeightScale_pos hk0) (by positivity : (0 : ℝ) ≤ 3 * ε / 16) (by positivity : (0 : ℝ) ≤ ε / 16)
    (by linarith only [hε] : 3 * ε / 16 + ε / 16 < ε / 2)
    (fun i _ => (hLeZX i).trans (add_le_add_left (hxδA.antitone (Nat.sub_le _ _)) _))
    (fun i _ => (hLeZX i).trans (add_le_add_left (hxδA.antitone (Nat.sub_le _ _)) _))
    hNuOrd (fun _ _ => measureReal_nonneg)
    (E := E_c0) (fun p hp => ⟨hp.2, fun s z => ((hEcGood p hp.1).2 s z).2⟩)
  obtain ⟨G₂, hG2M, hG2Pr, hG2Bnd⟩ := freeBridge_uniform_lowerTail_transfer (n := n)
    (a := z_w) (b := z_w) (a' := x_δ) (b' := x_δ) (η := (0 : ℝ))
    hk0 (tallBridgeHeightScale_pos hk0) le_rfl (by positivity : (0 : ℝ) ≤ ε / 16)
    (by linarith only [hε] : 0 + ε / 16 < ε / 2)
    (fun i hi => by
      have hEq : (⟨i.val + ⌊(0 : ℝ) * (k : ℝ)⌋₊, hi⟩ : Fin n) = i := Fin.ext (by simp)
      rw [hEq, mul_zero, add_zero]; exact hLeXZ i)
    (fun i hi => by
      have hEq : (⟨i.val + ⌊(0 : ℝ) * (k : ℝ)⌋₊, hi⟩ : Fin n) = i := Fin.ext (by simp)
      rw [hEq, mul_zero, add_zero]; exact hLeXZ i)
    hNuOrd hNuLeM hEc0M (fun p hp => ⟨hp.2, fun s z => ((hEcGood p hp.1).2 s z).1⟩)
  let E_out : Set (BridgeFamily n) := (G₁ ∩ G₂) ∩ freeBridgeOrdered n
  have hEoutM : MeasurableSet E_out := (hG1M.inter hG2M).inter (measurableSet_freeBridgeOrdered n)
  refine ⟨E_out, hEoutM, ?_, fun p hp => ⟨hp.2, fun u hu0 hu1 => ?_⟩⟩
  · let μ := (independentUnitBridges z_w z_w).restrict (freeBridgeOrdered n)
    let ν_x := (independentUnitBridges x_δ x_δ).restrict (freeBridgeOrdered n)
    have hMpos : 0 < μ.real univ := by
      rw [measureReal_restrict_apply_univ]
      exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hzwA hzwA).ne' (measure_ne_top _ _)
    have hNpos : 0 < ν_x.real univ := by
      rw [measureReal_restrict_apply_univ]
      exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hxδA hxδA).ne' (measure_ne_top _ _)
    have hBnd : (freeOrderedBridgeMeasure z_w z_w).real E_outᶜ ≤
        2 * (freeOrderedBridgeMeasure x_δ x_δ).real E_c0ᶜ := by
      rw [freeOrderedBridgeMeasure_real_compl_ordered z_w z_w (hG1M.inter hG2M),
        freeOrderedBridgeMeasure_real_apply, freeOrderedBridgeMeasure_real_apply, compl_inter]
      change μ.real (G₁ᶜ ∪ G₂ᶜ) / μ.real univ ≤ 2 * (ν_x.real E_c0ᶜ / ν_x.real univ)
      have hC1 : μ.real G₁ᶜ / μ.real univ ≤ ν_x.real E_c0ᶜ / ν_x.real univ :=
        (div_le_div_iff₀ hMpos hNpos).mpr (by simpa only [mul_comm (ν_x.real E_c0ᶜ)] using hG1Pr)
      have hC2 : μ.real G₂ᶜ / μ.real univ ≤ ν_x.real E_c0ᶜ / ν_x.real univ :=
        (div_le_div_iff₀ hMpos hNpos).mpr (by simpa only [mul_comm (ν_x.real E_c0ᶜ)] using hG2Pr)
      refine (div_le_div_of_nonneg_right (measureReal_union_le _ _) hMpos.le).trans ?_
      rw [add_div]; linarith only [hC1, hC2]
    have hEc0Eq : (freeOrderedBridgeMeasure x_δ x_δ).real E_c0ᶜ = (freeOrderedBridgeMeasure x_δ x_δ).real E_cᶜ :=
      freeOrderedBridgeMeasure_real_compl_ordered x_δ x_δ hEcM
    linarith only [hBnd, hEc0Eq, hEcP]
  · have hAppNu : TallTailApprox (ε / 2)
        (tallEmpiricalTail k (fun i => p i u / tallBridgeHeightScale k)) (fun z => (ν_δ u).real (Ici z)) :=
      fun z => ⟨hG2Bnd p ⟨hp.1.2, hp.2⟩ u z, hG1Bnd p ⟨hp.1.1, hp.2⟩ u z⟩
    have hTrans := hAppNu.trans (hNuCloseToWat u hu0 hu1)
    rwa [add_halves] at hTrans

/-! ### Part 3: Lemma 8.6 Part 2 (Continuum Convex-Wall Watermelon Gap Comparison) -/

set_option maxHeartbeats 1600000 in
/-- **Lemma 8.6 Part 2 (`continuum_watermelon_convexWall_gap_comparison`)**:
Let `ν` be a tall fixed-bridge limit of mass `M = L^(3/2) = m`, `0 < a < b < 1`,
`0 < w < M`, and `A : ℕ` with `w < A`. Let
`G_wat(t, y) := √(A * (b - t) * (t - a) / (b - a)) * semicircleLocation (y / A)`.
Suppose `G_inv(t, y) := invertedHeight (ν (clampUnitTime t)) y` is continuous on
`[a, b] × [w - δ₀, w + δ₀]` (for some `0 < δ₀ < min w (M - w)`) and
`t ↦ G_inv(t, w) - G_wat(t, w)` is midpoint convex on `[a, b]`.
Then for every `t ∈ (a, b)` and `0 < y ≤ y' ≤ w`:
`G_wat(t, y) - G_wat(t, y') ≤ invertedHeight (ν (clampUnitTime t)) y - invertedHeight (ν (clampUnitTime t)) y'`. -/
theorem continuum_watermelon_convexWall_gap_comparison
    {L : ℝ} {m A : ℕ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hGAnti : AntitoneOn G (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hHAnti : AntitoneOn H (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hLim : IsTallFixedBridgeLimit L G H ν)
    (hSupp : ∃ R > 0, ∀ t : UnitTime, (ν t) (Icc (-R) R)ᶜ = 0)
    {a b w δ₀ : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hw0 : 0 < w) (hwM : w < L ^ (3 / 2 : ℝ)) (hA1 : 1 ≤ A) (hwA : w < (A : ℝ))
    (hδ0Pos : 0 < δ₀) (hδ0Lo : δ₀ < w) (hδ0Hi : w + δ₀ < L ^ (3 / 2 : ℝ))
    (hContW : ContinuousOn (fun p : ℝ × ℝ => invertedHeight (ν (clampUnitTime p.1)) p.2)
      (Icc a b ×ˢ Icc (w - δ₀) (w + δ₀)))
    (hConv : ∀ s₁ s₂ s : ℝ, s₁ ∈ Icc a b → s₂ ∈ Icc a b → s = (s₁ + s₂) / 2 →
      let G_wat (t y : ℝ) := Real.sqrt ((A : ℝ) * (b - t) * (t - a) / (b - a)) * semicircleLocation (y / (A : ℝ))
      (invertedHeight (ν (clampUnitTime s)) w - G_wat s w) ≤
        ((invertedHeight (ν (clampUnitTime s₁)) w - G_wat s₁ w) +
         (invertedHeight (ν (clampUnitTime s₂)) w - G_wat s₂ w)) / 2) :
    let G_wat (t y : ℝ) := Real.sqrt ((A : ℝ) * (b - t) * (t - a) / (b - a)) * semicircleLocation (y / (A : ℝ))
    ∀ t : ℝ, a < t → t < b → ∀ y y' : ℝ, 0 < y → y ≤ y' → y' ≤ w →
      G_wat t y - G_wat t y' ≤
        invertedHeight (ν (clampUnitTime t)) y - invertedHeight (ν (clampUnitTime t)) y' := by
  intro G_wat t hta htb y y' hy0 hyy' hy'w
  let M := L ^ (3 / 2 : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hAPos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
  have hbaPos : 0 < b - a := sub_pos.mpr hab
  let c_d : ℝ := Real.sqrt (b - a)
  have hcdPos : 0 < c_d := Real.sqrt_pos.mpr hbaPos
  let aU : UnitTime := ⟨a, ha0.le, (hab.trans hb1).le⟩
  let bU : UnitTime := ⟨b, (ha0.trans hab).le, hb1.le⟩
  have habU : aU < bU := hab
  let u_t : UnitTime := ⟨(t - a) / (b - a), div_nonneg (sub_nonneg.mpr hta.le) hbaPos.le,
    (div_le_one hbaPos).mpr (by linarith only [htb])⟩
  have hut0 : 0 < (u_t : ℝ) := div_pos (sub_pos.mpr hta) hbaPos
  have hut1 : (u_t : ℝ) < 1 := (div_lt_one hbaPos).mpr (by linarith only [htb])
  have hCutUt : (bridgeCutTime aU bU habU.le u_t : ℝ) = t := by
    rw [bridgeCutTime_coe]
    change a + (b - a) * ((t - a) / (b - a)) = t
    rw [mul_div_cancel₀ _ hbaPos.ne']; ring
  have hClampCut (u : UnitTime) : clampUnitTime (bridgeCutTime aU bU habU.le u : ℝ) =
      bridgeCutTime aU bU habU.le u :=
    Subtype.ext (clampUnitTime_eq (bridgeCutTime aU bU habU.le u).2)
  have hClampT : clampUnitTime t = bridgeCutTime aU bU habU.le u_t := by
    rw [← hCutUt]; exact hClampCut u_t
  obtain ⟨R_s, hRsPos, hSuppAll⟩ := hSupp
  have hNuFin (s : UnitTime) : ν s univ ≠ ∞ := by rw [hLim.total]; exact ENNReal.ofReal_ne_top
  -- First handle `y' < w`; then extend to `y' = w` by lower semicontinuity/continuity at `w`!
  suffices hStrict : ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ y₂ → y₂ < w →
      G_wat t y₁ - G_wat t y₂ ≤
        invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ by
    rcases eq_or_lt_of_le hy'w with hy'Eq | hLtW
    · rw [hy'Eq]
      rw [hy'Eq] at hyy'
      rcases eq_or_lt_of_le hyy' with rfl | hLt
      · simp
      · let seq (j : ℕ) : ℝ := w - (w - y) / ((j : ℝ) + 2)
        have hSeqLim : Tendsto seq atTop (𝓝 w) := by
          have hDiv0 : Tendsto (fun j : ℕ => (w - y) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
            ((tendsto_const_div_atTop_nhds_zero_nat (w - y)).comp (tendsto_add_atTop_nat 2)).congr
              fun j => by simp
          simpa only [sub_zero] using tendsto_const_nhds.sub hDiv0
        have hLHS : Tendsto (fun j => G_wat t y - G_wat t (seq j)) atTop (𝓝 (G_wat t y - G_wat t w)) := by
          refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
          have hDiv : Tendsto (fun j => seq j / (A : ℝ)) atTop (𝓝 (w / (A : ℝ))) := hSeqLim.div_const _
          exact (semicircleLocation_continuousOn.continuousAt
            (Icc_mem_nhds (div_pos hw0 hAPos) ((div_lt_one hAPos).mpr hwA))).tendsto.comp hDiv
        have hRHS : Tendsto (fun j => invertedHeight (ν (clampUnitTime t)) y -
            invertedHeight (ν (clampUnitTime t)) (seq j)) atTop
            (𝓝 (invertedHeight (ν (clampUnitTime t)) y - invertedHeight (ν (clampUnitTime t)) w)) := by
          refine tendsto_const_nhds.sub ?_
          have hIn : (t, w) ∈ Ioo a b ×ˢ Ioo (w - δ₀) (w + δ₀) :=
            ⟨⟨hta, htb⟩, ⟨by linarith only [hδ0Pos], by linarith only [hδ0Pos]⟩⟩
          have hCAt : ContinuousAt (fun p : ℝ × ℝ => invertedHeight (ν (clampUnitTime p.1)) p.2) (t, w) :=
            hContW.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hIn |> fun h =>
              Filter.mem_of_superset h (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
          exact hCAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hSeqLim)
        refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun j => ?_)
        have hjPos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        have hFrac : (w - y) / ((j : ℝ) + 2) < w - y := by rw [div_lt_iff₀ hjPos]; nlinarith only [hLt]
        exact hStrict y (seq j) hy0 (by dsimp only [seq]; linarith only [hFrac])
          (by dsimp only [seq]; linarith only [div_pos (sub_pos.mpr hLt) hjPos])
    · exact hStrict y y' hy0 hyy' hLtW
  intro y₁ y₂ hy1Pos hy12 hy2W
  rcases eq_or_lt_of_le hy12 with rfl | hy12Lt
  · simp
  -- Suffices to show for every `ε > 0`:
  -- `G_wat t y₁ - G_wat t y₂ ≤ G_inv(t, y₁) - G_inv(t, y₂) + 20 * c_d * ε`!
  suffices hEps : ∀ ε > (0 : ℝ),
      G_wat t y₁ - G_wat t y₂ ≤
        invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ + 20 * c_d * ε by
    let seq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have hRHS : Tendsto (fun j => invertedHeight (ν (clampUnitTime t)) y₁ -
        invertedHeight (ν (clampUnitTime t)) y₂ + 20 * c_d * seq j) atTop
        (𝓝 (invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂)) := by
      have hDiv0 : Tendsto seq atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun j => by simp [seq]
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hDiv0.const_mul (20 * c_d))
    exact ge_of_tendsto hRHS (Eventually.of_forall fun j => hEps (seq j) (by positivity))
  intro ε hε
  -- Choose `η > 0` small enough using uniform continuity of `G_inv` on `[a, b] × [w - δ₀, w + δ₀]`
  -- AND uniform continuity of `r ↦ √A * γ_sc(r / A)` on `[0, A]`!
  have hUC_inv := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hContW
  rw [Metric.uniformContinuousOn_iff] at hUC_inv
  obtain ⟨δ_inv, hδinvPos, hδinv⟩ := hUC_inv (c_d * ε / 2) (by positivity)
  have hContSc : ContinuousOn (fun r => Real.sqrt (A : ℝ) * semicircleLocation (r / (A : ℝ))) (Icc 0 (A : ℝ)) :=
    continuousOn_const.mul (semicircleLocation_continuousOn.comp (continuousOn_id.div_const _)
      fun r hr => ⟨div_nonneg hr.1 hAPos.le, (div_le_one hAPos).mpr hr.2⟩)
  have hUC_sc := isCompact_Icc.uniformContinuousOn_of_continuous hContSc
  rw [Metric.uniformContinuousOn_iff] at hUC_sc
  obtain ⟨δ_sc, hδscPos, hδsc⟩ := hUC_sc (ε / 4) (by positivity)
  let η : ℝ := min (min (ε / 4) (c_d * ε / 4))
    (min (min (δ_inv / 8) (δ_sc / 8))
      (min (min (y₁ / 8) ((y₂ - y₁) / 16)) (min (min ((w - y₂) / 8) (δ₀ / 8)) ((A - w) / 8))))
  have hηPos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (div_pos (sub_pos.mpr hy12Lt) (by norm_num)))
        (lt_min (lt_min (div_pos (sub_pos.mpr hy2W) (by norm_num)) (by positivity))
          (div_pos (sub_pos.mpr hwA) (by norm_num)))))
  have hη_ε : η ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_cε : η ≤ c_d * ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_dinv : 8 * η ≤ δ_inv := by
    have h : η ≤ δ_inv / 8 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _); linarith only [h]
  have hη_dsc : 8 * η ≤ δ_sc := by
    have h : η ≤ δ_sc / 8 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _); linarith only [h]
  have hη_y1 : 8 * η ≤ y₁ := by
    have h : η ≤ y₁ / 8 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith only [h]
  have hη_gap12 : 16 * η ≤ y₂ - y₁ := by
    have h : η ≤ (y₂ - y₁) / 16 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith only [h]
  have hη_wy2 : 8 * η ≤ w - y₂ := by
    have h : η ≤ (w - y₂) / 8 := ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith only [h]
  have hη_d0 : 8 * η ≤ δ₀ := by
    have h : η ≤ δ₀ / 8 := ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith only [h]
  have hη_Aw : 8 * η ≤ (A : ℝ) - w := by
    have h : η ≤ ((A : ℝ) - w) / 8 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [h]
  -- Pick a single large `k` where both `hLim.converges` AND `eventually_pinchedBridge_allTime_watermelon_tailApprox` hold!
  have hConvNu := hLim.converges η hηPos (1 / 16) (by norm_num)
  have hConvWat := eventually_pinchedBridge_allTime_watermelon_tailApprox hA1 hηPos
  obtain ⟨k, hk0, h1k, hConvNuK, hConvWatK⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually (gt_mem_nhds hηPos)).and
        (hConvNu.and hConvWat))).exists
  let n := m * k
  let N_wat := A * k
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hSqKPos : 0 < tallBridgeHeightScale k := tallBridgeHeightScale_pos hk0
  have hnPos : 0 < n := Nat.mul_pos hm hk0
  have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
  have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
  have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkPos.ne').mpr hnEq
  have h4k : 4 < η * (k : ℝ) := (div_lt_iff₀ hkPos).mp h1k
  -- Common top block size `m_top := ⌊w * k⌋₊`!
  let m_top : ℕ := ⌊w * (k : ℝ)⌋₊
  have hmTopLtN : m_top + 1 < n := by
    have h1 : (m_top : ℝ) ≤ w * (k : ℝ) := Nat.floor_le (mul_nonneg hw0.le hkPos.le)
    have h2 : w * (k : ℝ) + 1 < M * (k : ℝ) := by
      have : 8 * η < M - w := by linarith only [hη_d0, hδ0Hi]
      nlinarith only [h4k, this, hkPos, hηPos]
    exact_mod_cast (show (m_top : ℝ) + 1 < (n : ℝ) by linarith only [h1, h2, hnEq])
  have hmTopLtWat : m_top + 1 < N_wat := by
    have h1 : (m_top : ℝ) ≤ w * (k : ℝ) := Nat.floor_le (mul_nonneg hw0.le hkPos.le)
    have h2 : w * (k : ℝ) + 1 < (A : ℝ) * (k : ℝ) := by nlinarith only [h4k, hη_Aw, hkPos, hηPos]
    have hN : (N_wat : ℝ) = (A : ℝ) * (k : ℝ) := by simp [N_wat]
    exact_mod_cast (show (m_top : ℝ) + 1 < (N_wat : ℝ) by linarith only [h1, h2, hN])
  -- Probe indices `idx1 = ⌊(y₁ + 3η) k⌋₊ < idx2 = ⌈(y₂ - 3η) k⌉₊` in `Fin (m_top + 1)`:
  let idx1 : ℕ := ⌊(y₁ + 3 * η) * (k : ℝ)⌋₊
  let idx2 : ℕ := ⌈(y₂ - 3 * η) * (k : ℝ)⌉₊
  have hIdx1Lt2 : idx1 < idx2 := by
    have h1 : (idx1 : ℝ) ≤ (y₁ + 3 * η) * (k : ℝ) := Nat.floor_le (mul_nonneg (by positivity) hkPos.le)
    have h2 : (y₂ - 3 * η) * (k : ℝ) ≤ (idx2 : ℝ) := Nat.le_ceil _
    have h3 : (y₁ + 3 * η) * (k : ℝ) < (y₂ - 3 * η) * (k : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith only [hη_gap12, hηPos]) hkPos
    exact_mod_cast h1.trans_lt (h3.trans_le h2)
  have hIdx2Le : idx2 < m_top + 1 := by
    have h1 : (idx2 : ℝ) < (y₂ - 3 * η) * (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith only [hy1Pos, hη_gap12, hηPos]) hkPos.le)
    have h2 : w * (k : ℝ) < (m_top : ℝ) + 1 := Nat.lt_floor_add_one (w * (k : ℝ))
    have h3 : (y₂ - 3 * η) * (k : ℝ) + 1 < w * (k : ℝ) := by nlinarith only [h4k, hη_wy2, hkPos, hηPos]
    exact_mod_cast h1.trans (h3.trans h2)
  let i1 : Fin (m_top + 1) := ⟨idx1, hIdx1Lt2.trans hIdx2Le⟩
  let i2 : Fin (m_top + 1) := ⟨idx2, hIdx2Le⟩
  -- Step 1: Cut & top-resample `ν` on `[aU, bU]` to get deterministic `(a_top, b_top, wall_bot)`!
  obtain ⟨E_c, hEcM, hEcP, hEcGood⟩ := hConvNuK n hkn hnEq
  let x_nu := tallFixedBridgeEndpoint G k n
  let y_nu := tallFixedBridgeEndpoint H k n
  have hxNuA : StrictAnti x_nu := fun _ _ h =>
    mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hGAnti h) hSqKPos
  have hyNuA : StrictAnti y_nu := fun _ _ h =>
    mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hHAnti h) hSqKPos
  let E_int : Set (BridgeFamily n) :=
    freeBridgeOrdered n ∩
    ⋂ u : UnitTime, {q : BridgeFamily n |
      TallTailApprox η (tallEmpiricalTail k (fun i => q i u / tallBridgeHeightScale k))
        (fun z => (ν (bridgeCutTime aU bU habU.le u)).real (Ici z))}
  have hEintM : MeasurableSet E_int := by
    refine (measurableSet_freeBridgeOrdered n).inter (isClosed_iInter fun u => ?_).measurableSet
    exact (isClosed_tallEmpiricalTailApprox k η _ (hNuFin _)).preimage
      (continuous_pi fun i => ((continuous_eval_const u).comp (continuous_apply i)).div_const _)
  have hEcSubInt : E_c ⊆ bridgeFamilyInterior aU bU habU.le ⁻¹' E_int := fun p hp => by
    have hG := hEcGood p hp
    refine ⟨?_, ?_⟩
    · rw [mem_freeBridgeOrdered] at hG ⊢
      intro u i j hij; exact hG.1 (bridgeCutTime aU bU habU.le u) i j hij
    · simp only [mem_iInter, mem_setOf_eq]
      intro u; exact hG.2 (bridgeCutTime aU bU habU.le u)
  have hIntProb : ENNReal.ofReal (7 / 8 : ℝ) <
      freeOrderedBridgeMeasure x_nu y_nu (bridgeFamilyInterior aU bU habU.le ⁻¹' E_int) := by
    haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure x_nu y_nu) :=
      freeOrderedBridgeMeasure_isProbability hxNuA hyNuA
    have hAdd := measureReal_add_measureReal_compl (μ := freeOrderedBridgeMeasure x_nu y_nu) hEcM
    rw [measureReal_univ_eq_one] at hAdd
    have hGe : (7 / 8 : ℝ) < (freeOrderedBridgeMeasure x_nu y_nu).real E_c := by linarith only [hAdd, hEcP]
    refine ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hGe])).mpr hGe).trans_le ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact measure_mono hEcSubInt
  obtain ⟨a_o, b_o, p₀, haoA, hboA, hp0Int, hp0Ord, hp0Z, hp0O, hp0Pos, hp0Prob⟩ :=
    exists_cutTopBridge_good_slice hmTopLtN hxNuA hyNuA habU hEintM hIntProb
  -- Define deterministic normalized wall `g_det_path(u) := (G_inv(a + (b-a)u, w) / c_d - 3ε) * √k`!
  have hGinvContU : Continuous (fun u : UnitTime => invertedHeight (ν (bridgeCutTime aU bU habU.le u)) w) := by
    have hMap : Continuous (fun u : UnitTime => ((bridgeCutTime aU bU habU.le u : ℝ), w)) :=
      (continuous_subtype_val.comp (bridgeCutTime aU bU habU.le).continuous).prodMk continuous_const
    have hIn : ∀ u : UnitTime, ((bridgeCutTime aU bU habU.le u : ℝ), w) ∈ Icc a b ×ˢ Icc (w - δ₀) (w + δ₀) := fun u => by
      refine ⟨⟨?_, ?_⟩, ⟨by linarith only [hδ0Pos], by linarith only [hδ0Pos]⟩⟩
      · rw [bridgeCutTime_coe]; change a + (b - a) * (u : ℝ) ≥ a; nlinarith only [hbaPos, u.2.1]
      · rw [bridgeCutTime_coe]; change a + (b - a) * (u : ℝ) ≤ b; nlinarith only [hbaPos, u.2.2]
    exact (hContW.comp_continuous hMap hIn).congr fun u => by dsimp only [Function.comp_apply]; rw [hClampCut u]
  let g_det_path : UnitPath :=
    ⟨fun u => (invertedHeight (ν (bridgeCutTime aU bU habU.le u)) w / c_d - 3 * ε) * tallBridgeHeightScale k,
      by fun_prop⟩
  have hp0WallClose (u : UnitTime) :
      |p₀ (topBridgeLowerIndex hmTopLtN) u / tallBridgeHeightScale k -
        invertedHeight (ν (bridgeCutTime aU bU habU.le u)) w / c_d| ≤ ε := by
    have hAppU : TallTailApprox η (tallEmpiricalTail k (fun i => scaleBridgeFamily c_d p₀ i u / tallBridgeHeightScale k))
        (fun z => (ν (bridgeCutTime aU bU habU.le u)).real (Ici z)) :=
      (mem_iInter.mp hp0Int.2) u
    have hvAnti : Antitone (fun i => scaleBridgeFamily c_d p₀ i u / tallBridgeHeightScale k) := fun i j hij => by
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hp0Int.1 u i j hlt).le) hSqKPos.le
    have hRank := tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppU
    have hLow : invertedHeight (ν (bridgeCutTime aU bU habU.le u)) (w + 3 * η) - 2 * η ≤
        c_d * (p₀ (topBridgeLowerIndex hmTopLtN) u / tallBridgeHeightScale k) := by
      have h1 := hRank.1 (topBridgeLowerIndex hmTopLtN) (w + 3 * η) (by positivity)
        (by dsimp only [M]; linarith only [hη_d0, hδ0Hi, hηPos]) (by
          rw [div_le_iff₀ hkPos]
          have hmLe : (m_top : ℝ) ≤ w * (k : ℝ) := Nat.floor_le (mul_nonneg hw0.le hkPos.le)
          simp only [topBridgeLowerIndex, Nat.cast_add, Nat.cast_one]
          nlinarith only [hmLe, h4k, hkPos, hηPos])
      simpa only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc] using h1
    have hHigh : c_d * (p₀ (topBridgeLowerIndex hmTopLtN) u / tallBridgeHeightScale k) ≤
        invertedHeight (ν (bridgeCutTime aU bU habU.le u)) (w - 3 * η) + 2 * η := by
      have h1 := hRank.2 (topBridgeLowerIndex hmTopLtN) (w - 3 * η) (by linarith only [hη_d0, hδ0Lo, hηPos])
        (by dsimp only [M]; linarith only [hwM, hηPos]) (by
          rw [le_div_iff₀ hkPos]
          have hmGt : w * (k : ℝ) < (m_top : ℝ) + 1 := Nat.lt_floor_add_one (w * (k : ℝ))
          simp only [topBridgeLowerIndex, Nat.cast_add, Nat.cast_one]
          nlinarith only [hmGt, h4k, hkPos, hηPos])
      simpa only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc] using h1
    have hCutIn : (bridgeCutTime aU bU habU.le u : ℝ) ∈ Icc a b := by
      rw [bridgeCutTime_coe]; constructor
      · change a ≤ a + (b - a) * (u : ℝ); nlinarith only [hbaPos, u.2.1]
      · change a + (b - a) * (u : ℝ) ≤ b; nlinarith only [hbaPos, u.2.2]
    have hOsc (w' : ℝ) (hw' : |w' - w| ≤ 3 * η) :
        |invertedHeight (ν (bridgeCutTime aU bU habU.le u)) w' -
         invertedHeight (ν (bridgeCutTime aU bU habU.le u)) w| < c_d * ε / 2 := by
      have hMem1 : ((bridgeCutTime aU bU habU.le u : ℝ), w') ∈ Icc a b ×ˢ Icc (w - δ₀) (w + δ₀) :=
        ⟨hCutIn, ⟨by linarith only [(abs_le.mp hw').1, hη_d0, hηPos], by linarith only [(abs_le.mp hw').2, hη_d0, hηPos]⟩⟩
      have hMem2 : ((bridgeCutTime aU bU habU.le u : ℝ), w) ∈ Icc a b ×ˢ Icc (w - δ₀) (w + δ₀) :=
        ⟨hCutIn, ⟨by linarith only [hδ0Pos], by linarith only [hδ0Pos]⟩⟩
      have hDist : dist ((bridgeCutTime aU bU habU.le u : ℝ), w') ((bridgeCutTime aU bU habU.le u : ℝ), w) < δ_inv := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        linarith only [hw', hη_dinv, hηPos]
      have h := hδinv _ hMem1 _ hMem2 hDist
      rwa [Real.dist_eq, hClampCut u] at h
    have hOsc1 := abs_lt.mp (hOsc (w + 3 * η) (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]))
    have hOsc2 := abs_lt.mp (hOsc (w - 3 * η) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]))
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, ← mul_le_mul_iff_right₀ hcdPos, mul_add, mul_div_cancel₀ _ hcdPos.ne']
      linarith only [hLow, hOsc1.1, hη_cε]
    · rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hcdPos, mul_add, mul_div_cancel₀ _ hcdPos.ne']
      linarith only [hHigh, hOsc2.2, hη_cε]
  let a_top : Fin (m_top + 1) → ℝ := fun i => a_o (topBridgePick hmTopLtN i)
  let b_top : Fin (m_top + 1) → ℝ := fun i => b_o (topBridgePick hmTopLtN i)
  have haTopA : StrictAnti a_top := fun _ _ h => haoA h
  have hbTopA : StrictAnti b_top := fun _ _ h => hboA h
  let wall_nu : UnitPath := p₀ (topBridgeLowerIndex hmTopLtN)
  have hWallGe : ∀ u, g_det_path u ≤ wall_nu u := fun u => by
    have h1 := (abs_le.mp (hp0WallClose u)).1
    have h2 := mul_le_mul_of_nonneg_right h1 hSqKPos.le
    rw [sub_mul, div_mul_cancel₀ _ hSqKPos.ne'] at h2
    change (invertedHeight (ν (bridgeCutTime aU bU habU.le u)) w / c_d - 3 * ε) * tallBridgeHeightScale k ≤ wall_nu u
    linarith only [h2, mul_pos hε hSqKPos]
  let sh_nu := 4 * ε * tallBridgeHeightScale k
  have hWallLe : ∀ u, wall_nu u ≤ (g_det_path + unitChord sh_nu sh_nu) u := fun u => by
    have h1 := (abs_le.mp (hp0WallClose u)).2
    have h2 := mul_le_mul_of_nonneg_right h1 hSqKPos.le
    rw [sub_mul, div_mul_cancel₀ _ hSqKPos.ne'] at h2
    simp only [ContinuousMap.add_apply, unitChord_apply]
    change wall_nu u ≤ (invertedHeight (ν (bridgeCutTime aU bU habU.le u)) w / c_d - 3 * ε) * tallBridgeHeightScale k + _
    have hCh : (1 - (u : ℝ)) * sh_nu + (u : ℝ) * sh_nu = sh_nu := by ring
    linarith only [h2, hCh]
  have hAccLoNu : 0 < independentUnitBridges a_top b_top
      (unitBridgeAvoidanceEvent (fun u => (g_det_path u : EReal)) (fun _ => ⊤)) :=
    hp0Pos.trans_le (measure_mono fun p hp u => ⟨(hp u).1, fun i =>
      ⟨(EReal.coe_le_coe_iff.mpr (hWallGe u)).trans_lt ((hp u).2 i).1, EReal.coe_lt_top _⟩⟩)
  have hAccHiNu : 0 < independentUnitBridges (fun i => a_top i + sh_nu) (fun i => b_top i + sh_nu)
      (unitBridgeAvoidanceEvent (fun u => ((g_det_path + unitChord sh_nu sh_nu) u : EReal)) (fun _ => ⊤)) := by
    have hEvM : MeasurableSet (unitBridgeAvoidanceEvent (n := m_top + 1)
        (fun u => ((g_det_path + unitChord sh_nu sh_nu) u : EReal)) (fun _ => ⊤)) :=
      measurableSet_unitBridgeAvoidanceEvent
        (continuous_coe_real_ereal.comp (g_det_path + unitChord sh_nu sh_nu).continuous) continuous_const
    rw [← independentUnitBridges_map_chordShift a_top b_top sh_nu sh_nu,
      Measure.map_apply (continuous_unitBlockChordShift _).measurable hEvM]
    have hPre : unitBlockChordShift (n := m_top + 1) (unitChord sh_nu sh_nu) ⁻¹'
        unitBridgeAvoidanceEvent (n := m_top + 1) (fun u => ((g_det_path + unitChord sh_nu sh_nu) u : EReal)) (fun _ => ⊤) =
        unitBridgeAvoidanceEvent (n := m_top + 1) (fun u => (g_det_path u : EReal)) (fun _ => ⊤) := by
      ext p; simp only [mem_preimage, unitBridgeAvoidanceEvent, unitBlockChordShift, mem_setOf_eq,
        ContinuousMap.add_apply, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true, add_lt_add_iff_right]
    rwa [hPre]
  let Q_lo_nu := normalizedRestriction (independentUnitBridges a_top b_top)
    (unitBridgeAvoidanceEvent (fun u => (g_det_path u : EReal)) (fun _ => ⊤))
  let Q_top_nu := normalizedRestriction (independentUnitBridges a_top b_top)
    (unitBridgeAvoidanceEvent (fun u => (wall_nu u : EReal)) (fun _ => ⊤))
  haveI : IsProbabilityMeasure Q_lo_nu := normalizedRestriction_isProbability _ hAccLoNu
  haveI : IsProbabilityMeasure Q_top_nu := normalizedRestriction_isProbability _ hp0Pos
  -- For `Q_lo_nu`: UPPER bound on `z i1 u_t` (`≤ hi1_nu`) and LOWER bound on `z i2 u_t` (`≥ lo2_nu - sh_nu`)!
  let hi1_nu := (invertedHeight (ν (clampUnitTime t)) y₁ + 2 * η) / c_d * tallBridgeHeightScale k
  let lo2_nu := (invertedHeight (ν (clampUnitTime t)) y₂ - 2 * η) / c_d * tallBridgeHeightScale k
  have hQtopSub1 : replaceBridgeSubset (topBridgePick hmTopLtN) p₀ ⁻¹' (scaleBridgeFamily c_d ⁻¹' E_int) ⊆
      {z : Block m_top | z i1 u_t ≤ hi1_nu} := fun z hz => by
    have hAppU := (mem_iInter.mp hz.2) u_t
    have hvAnti : Antitone (fun i => scaleBridgeFamily c_d (replaceBridgeSubset (topBridgePick hmTopLtN) p₀ z) i u_t / tallBridgeHeightScale k) :=
      fun i j hij => by
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hz.1 u_t i j hlt).le) hSqKPos.le
    have hRank := (tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppU).2
      (topBridgePick hmTopLtN i1) y₁ hy1Pos (hy12Lt.le.trans (hy2W.trans hwM).le) (by
        rw [le_div_iff₀ hkPos]
        change (y₁ + 2 * η) * (k : ℝ) ≤ (idx1 : ℝ) + 1
        have h1 : (y₁ + 3 * η) * (k : ℝ) < (idx1 : ℝ) + 1 := Nat.lt_floor_add_one _
        nlinarith only [h1, hkPos, hηPos])
    rw [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, replaceBridgeSubset_at_pick, ← hClampT] at hRank
    change z i1 u_t ≤ hi1_nu
    dsimp only [hi1_nu]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcdPos, mul_comm (z i1 u_t)]
    have := mul_le_mul_of_nonneg_right hRank hSqKPos.le
    rwa [div_mul_cancel₀ _ hSqKPos.ne'] at this
  have hQtopSub2 : replaceBridgeSubset (topBridgePick hmTopLtN) p₀ ⁻¹' (scaleBridgeFamily c_d ⁻¹' E_int) ⊆
      {z : Block m_top | lo2_nu ≤ z i2 u_t} := fun z hz => by
    have hAppU := (mem_iInter.mp hz.2) u_t
    have hvAnti : Antitone (fun i => scaleBridgeFamily c_d (replaceBridgeSubset (topBridgePick hmTopLtN) p₀ z) i u_t / tallBridgeHeightScale k) :=
      fun i j hij => by
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hz.1 u_t i j hlt).le) hSqKPos.le
    have hRank := (tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppU).1
      (topBridgePick hmTopLtN i2) y₂ (hy1Pos.trans hy12Lt) (hy2W.trans hwM).le (by
        rw [div_le_iff₀ hkPos]
        change (idx2 : ℝ) ≤ (y₂ - 2 * η) * (k : ℝ)
        have h1 : (idx2 : ℝ) < (y₂ - 3 * η) * (k : ℝ) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg (by linarith only [hy1Pos, hη_gap12, hηPos]) hkPos.le)
        nlinarith only [h1, h4k, hkPos, hηPos])
    rw [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, replaceBridgeSubset_at_pick, ← hClampT] at hRank
    change lo2_nu ≤ z i2 u_t
    dsimp only [lo2_nu]
    rw [div_mul_eq_mul_div, div_le_iff₀ hcdPos, mul_comm (z i2 u_t)]
    have := mul_le_mul_of_nonneg_right hRank hSqKPos.le
    rwa [div_mul_cancel₀ _ hSqKPos.ne'] at this
  let Good_nu : Set (Block m_top) := {z | z i1 u_t ≤ hi1_nu ∧ lo2_nu - sh_nu ≤ z i2 u_t}
  have hGoodNuM : MeasurableSet Good_nu :=
    ((isClosed_le ((continuous_eval_const u_t).comp (continuous_apply i1)) (continuous_const (y := hi1_nu))).inter
     (isClosed_le (continuous_const (y := lo2_nu - sh_nu)) ((continuous_eval_const u_t).comp (continuous_apply i2)))).measurableSet
  have hGoodNuProb : Q_lo_nu.real Good_nuᶜ < 1 / 2 := by
    obtain ⟨π_lo, hπlo1, hπlo2, hπlo⟩ := exists_unitBridgeHeightCoupling haTopA hbTopA haTopA hbTopA
      le_rfl le_rfl g_det_path wall_nu hWallGe hAccLoNu hp0Pos
    obtain ⟨π_hi, hπhi1, hπhi2, hπhi⟩ := exists_unitBridgeHeightCoupling haTopA hbTopA
      (fun _ _ h => add_lt_add_left (haTopA h) sh_nu) (fun _ _ h => add_lt_add_left (hbTopA h) sh_nu)
      (fun i => by dsimp only; linarith only [mul_pos hε hSqKPos])
      (fun i => by dsimp only; linarith only [mul_pos hε hSqKPos])
      wall_nu (g_det_path + unitChord sh_nu sh_nu) hWallLe hp0Pos hAccHiNu
    let A1 : Set (Block m_top) := {z | z i1 u_t ≤ hi1_nu}
    let A2 : Set (Block m_top) := {z | lo2_nu - sh_nu ≤ z i2 u_t}
    have hA1M : MeasurableSet A1 := (isClosed_le ((continuous_eval_const u_t).comp (continuous_apply i1)) continuous_const).measurableSet
    have hA2M : MeasurableSet A2 := (isClosed_le continuous_const ((continuous_eval_const u_t).comp (continuous_apply i2))).measurableSet
    have hP1 : ENNReal.ofReal (3 / 4 : ℝ) < Q_lo_nu A1 := by
      have h1 : Q_top_nu A1 ≤ Q_lo_nu A1 := by
        dsimp only [Q_top_nu, Q_lo_nu]
        rw [← hπlo1, ← hπlo2, Measure.fst_apply hA1M, Measure.snd_apply hA1M]
        exact measure_mono_ae (hπlo.mono fun q hq hMem => (hq i1 u_t).trans hMem)
      exact (hp0Prob.trans_le (measure_mono hQtopSub1)).trans_le h1
    have hP2 : ENNReal.ofReal (3 / 4 : ℝ) < Q_lo_nu A2 := by
      let B2 : Set (Block m_top) := {z | lo2_nu ≤ z i2 u_t}
      have hB2M : MeasurableSet B2 := (isClosed_le continuous_const ((continuous_eval_const u_t).comp (continuous_apply i2))).measurableSet
      have hShift : Q_lo_nu.map (unitBlockChordShift (unitChord sh_nu sh_nu)) =
          normalizedRestriction (independentUnitBridges (fun i => a_top i + sh_nu) (fun i => b_top i + sh_nu))
            (unitBridgeAvoidanceEvent (fun u => ((g_det_path + unitChord sh_nu sh_nu) u : EReal)) (fun _ => ⊤)) :=
        avoidingUnitBridge_map_chordShift a_top b_top g_det_path sh_nu sh_nu
      have h1 : Q_top_nu B2 ≤ Q_lo_nu A2 := by
        have hPre : unitBlockChordShift (unitChord sh_nu sh_nu) ⁻¹' B2 = A2 := by
          ext z; simp only [mem_preimage, B2, A2, mem_setOf_eq, unitBlockChordShift, ContinuousMap.add_apply, unitChord_apply]
          have hCh : (1 - (u_t : ℝ)) * sh_nu + (u_t : ℝ) * sh_nu = sh_nu := by ring
          constructor <;> intro h <;> linarith only [h, hCh]
        rw [← hPre, ← Measure.map_apply (continuous_unitBlockChordShift _).measurable hB2M, hShift]
        dsimp only [Q_top_nu]
        rw [← hπhi1, ← hπhi2, Measure.fst_apply hB2M, Measure.snd_apply hB2M]
        exact measure_mono_ae (hπhi.mono fun q hq hMem => hMem.trans (hq i2 u_t))
      exact (hp0Prob.trans_le (measure_mono hQtopSub2)).trans_le h1
    have hA1c : Q_lo_nu.real A1ᶜ < 1 / 4 := by
      have hAdd := measureReal_add_measureReal_compl (μ := Q_lo_nu) hA1M; rw [measureReal_univ_eq_one] at hAdd
      have hGt : (3 / 4 : ℝ) < Q_lo_nu.real A1 := by
        rw [measureReal_def]
        have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hP1
        rwa [ENNReal.toReal_ofReal (by norm_num)] at this
      linarith only [hAdd, hGt]
    have hA2c : Q_lo_nu.real A2ᶜ < 1 / 4 := by
      have hAdd := measureReal_add_measureReal_compl (μ := Q_lo_nu) hA2M; rw [measureReal_univ_eq_one] at hAdd
      have hGt : (3 / 4 : ℝ) < Q_lo_nu.real A2 := by
        rw [measureReal_def]
        have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hP2
        rwa [ENNReal.toReal_ofReal (by norm_num)] at this
      linarith only [hAdd, hGt]
    have hEq : Good_nuᶜ = A1ᶜ ∪ A2ᶜ := by
      ext z; simp only [mem_compl_iff, mem_union, Good_nu, A1, A2, mem_setOf_eq, not_and_or]
    rw [hEq]; exact (measureReal_union_le _ _).trans_lt (by linarith only [hA1c, hA2c])
  -- Step 2: Construct pinched watermelon endpoints `z_w` with endpoint gaps `< min_i (endpointGap a_top/b_top i)`!
  have hMinGapPos : 0 < min (ε * tallBridgeHeightScale k / 16)
      (if h : 0 < m_top then
        min ((Finset.univ : Finset (Fin m_top)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (endpointGap a_top))
            ((Finset.univ : Finset (Fin m_top)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (endpointGap b_top))
       else 1) := by
    refine lt_min (by positivity) ?_
    split_ifs with h
    · refine lt_min ?_ ?_
      · rw [Finset.lt_inf'_iff]; intro j _; exact sub_pos.mpr (haTopA (Fin.castSucc_lt_succ (i := j)))
      · rw [Finset.lt_inf'_iff]; intro j _; exact sub_pos.mpr (hbTopA (Fin.castSucc_lt_succ (i := j)))
    · exact zero_lt_one
  let δ_gap := min (ε * tallBridgeHeightScale k / 16)
    (if h : 0 < m_top then
      min ((Finset.univ : Finset (Fin m_top)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (endpointGap a_top))
          ((Finset.univ : Finset (Fin m_top)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (endpointGap b_top))
     else 1)
  let δ_tiny := min (δ_gap / 2) ((η / 16) * tallBridgeHeightScale k)
  have hδTinyPos : 0 < δ_tiny := lt_min (half_pos hMinGapPos) (by positivity)
  let z_w : Fin N_wat → ℝ := fun i => δ_tiny * ((N_wat - 1 - i.val : ℕ) : ℝ) / (N_wat : ℝ)
  have hNwatPos : (0 : ℝ) < (N_wat : ℝ) := by exact_mod_cast (Nat.mul_pos hA1 hk0)
  have hzwA : StrictAnti z_w := fun i j hij => by
    dsimp only [z_w]
    apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_left _ hδTinyPos) hNwatPos
    have hi : i.val < N_wat := i.isLt; have hj : j.val < N_wat := j.isLt; have hlt : i.val < j.val := hij
    exact_mod_cast (by omega : N_wat - 1 - j.val < N_wat - 1 - i.val)
  have hzwMem : ∀ i : Fin N_wat, z_w i ∈ Icc 0 ((η / 16) * tallBridgeHeightScale k) := fun i => by
    dsimp only [z_w]
    have hLe : ((N_wat - 1 - i.val : ℕ) : ℝ) ≤ (N_wat : ℝ) := by exact_mod_cast (by omega : N_wat - 1 - i.val ≤ N_wat)
    refine ⟨by positivity, ?_⟩
    have h1 : δ_tiny * ((N_wat - 1 - i.val : ℕ) : ℝ) / (N_wat : ℝ) ≤ δ_tiny :=
      (div_le_iff₀ hNwatPos).mpr (mul_le_mul_of_nonneg_left hLe hδTinyPos.le)
    exact h1.trans (min_le_right _ _)
  obtain ⟨E_wat, hEwatM, hEwatP, hEwatGood⟩ := hConvWatK z_w hzwA hzwMem
  have hEwatProb : ENNReal.ofReal (7 / 8 : ℝ) < freeOrderedBridgeMeasure z_w z_w E_wat := by
    haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure z_w z_w) :=
      freeOrderedBridgeMeasure_isProbability hzwA hzwA
    have hAdd := measureReal_add_measureReal_compl (μ := freeOrderedBridgeMeasure z_w z_w) hEwatM
    rw [measureReal_univ_eq_one] at hAdd
    have hGe : (7 / 8 : ℝ) < (freeOrderedBridgeMeasure z_w z_w).real E_wat := by linarith only [hAdd, hEwatP]
    rw [measureReal_def] at hGe
    rw [← ENNReal.ofReal_toReal (measure_ne_top (freeOrderedBridgeMeasure z_w z_w) E_wat)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hGe])).mpr hGe
  obtain ⟨q₀, hq0S, hq0Ord, hq0Z, hq0O, hq0Pos, hq0Prob⟩ :=
    exists_topBridge_good_slice hmTopLtWat hzwA hzwA hEwatM hEwatProb
  let z_top : Fin (m_top + 1) → ℝ := fun i => z_w (topBridgePick hmTopLtWat i)
  have hzTopA : StrictAnti z_top := fun _ _ h => hzwA h
  let G_wat_norm (u : UnitTime) (r : ℝ) : ℝ :=
    Real.sqrt ((A : ℝ) * ((u : ℝ) * (1 - (u : ℝ)))) * semicircleLocation (r / (A : ℝ))
  let f_det_path : UnitPath :=
    ⟨fun u => (G_wat_norm u w - ε) * tallBridgeHeightScale k, by dsimp only [G_wat_norm]; fun_prop⟩
  have hWatRankBnd (u : UnitTime) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1)
      {v : Fin N_wat → ℝ} (hvAnti : Antitone v)
      (hApp : TallTailApprox η (tallEmpiricalTail k v)
        (fun z => (A : ℝ) * semicircleSurvival (z / Real.sqrt ((A : ℝ) * ((u : ℝ) * (1 - (u : ℝ))))))) :
      (∀ (i : Fin N_wat) (r : ℝ), 0 < r → r < (A : ℝ) → (i.val : ℝ) / (k : ℝ) ≤ r - 2 * η →
        G_wat_norm u r - 2 * η ≤ v i) ∧
      (∀ (i : Fin N_wat) (r : ℝ), 0 < r → r < (A : ℝ) → r + 2 * η ≤ ((i.val : ℝ) + 1) / (k : ℝ) →
        v i ≤ G_wat_norm u r + 2 * η) := by
    let R_u := Real.sqrt ((A : ℝ) * ((u : ℝ) * (1 - (u : ℝ))))
    have hRuPos : 0 < R_u := Real.sqrt_pos.mpr (mul_pos hAPos (mul_pos hu0 (sub_pos.mpr hu1)))
    have hSAnti : Antitone semicircleSurvival := fun z₁ z₂ hz => by
      have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
      unfold semicircleSurvival; apply div_le_div_of_nonneg_right _ (by positivity)
      have hSp := intervalIntegral.integral_add_adjacent_intervals
        (hC.intervalIntegrable (μ := volume) z₁ z₂) (hC.intervalIntegrable (μ := volume) z₂ 2)
      have hNN : 0 ≤ ∫ s in z₁..z₂, semicircleRoot s :=
        intervalIntegral.integral_nonneg hz fun _ _ => Real.sqrt_nonneg _
      linarith only [hSp, hNN]
    constructor
    · intro i r hr0 hrA hiLe
      let z₁ := G_wat_norm u r - η
      have hrIn : r / (A : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr0.le hAPos.le, (div_le_one hAPos).mpr hrA.le⟩
      have hTailEq : (A : ℝ) * semicircleSurvival (G_wat_norm u r / R_u) = r := by
        dsimp only [G_wat_norm, R_u]
        rw [mul_div_cancel_left₀ _ hRuPos.ne', (semicircleLocation_spec hrIn).2, mul_div_cancel₀ _ hAPos.ne']
      have hTailGe : r ≤ (A : ℝ) * semicircleSurvival ((z₁ + η) / R_u) := by
        dsimp only [z₁]; rw [sub_add_cancel, hTailEq]
      have hEmpGe : r - η ≤ tallEmpiricalTail k v z₁ := by
        have h1 := (hApp z₁).1; linarith only [h1, hTailGe]
      by_contra! hLt
      have hUp := tallEmpiricalTail_upper (k := k) (z := z₁) hvAnti i (by dsimp only [z₁]; linarith only [hLt, hηPos])
      linarith only [hEmpGe, hUp, hiLe, hηPos]
    · intro i r hr0 hrA hiGe
      let z₂ := G_wat_norm u r + 2 * η
      have hrIn : r / (A : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr0.le hAPos.le, (div_le_one hAPos).mpr hrA.le⟩
      have hTailEq : (A : ℝ) * semicircleSurvival (G_wat_norm u r / R_u) = r := by
        dsimp only [G_wat_norm, R_u]
        rw [mul_div_cancel_left₀ _ hRuPos.ne', (semicircleLocation_spec hrIn).2, mul_div_cancel₀ _ hAPos.ne']
      have hTailLe : (A : ℝ) * semicircleSurvival ((z₂ - η) / R_u) ≤ r := by
        rw [← hTailEq]
        refine mul_le_mul_of_nonneg_left (hSAnti (div_le_div_of_nonneg_right ?_ hRuPos.le)) hAPos.le
        dsimp only [z₂]; linarith only [hηPos]
      have hEmpLe : tallEmpiricalTail k v z₂ ≤ r + η := by
        have h1 := (hApp z₂).2; linarith only [h1, hTailLe]
      by_contra! hGt
      have hLo := tallEmpiricalTail_lower (k := k) hvAnti i hGt.le
      linarith only [hEmpLe, hLo, hiGe, hηPos]
  have hWatOsc (u : UnitTime) (r₁ r₂ : ℝ) (hr1 : r₁ ∈ Icc 0 (A : ℝ)) (hr2 : r₂ ∈ Icc 0 (A : ℝ))
      (hDist : |r₁ - r₂| ≤ 6 * η) : |G_wat_norm u r₁ - G_wat_norm u r₂| ≤ ε / 4 := by
    have huLe : Real.sqrt ((u : ℝ) * (1 - (u : ℝ))) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith only [sq_nonneg ((u : ℝ) - 1 / 2)]
    have hSplit (r : ℝ) : G_wat_norm u r =
        Real.sqrt ((u : ℝ) * (1 - (u : ℝ))) * (Real.sqrt (A : ℝ) * semicircleLocation (r / (A : ℝ))) := by
      dsimp only [G_wat_norm]
      rw [Real.sqrt_mul hAPos.le, mul_assoc, mul_left_comm (Real.sqrt (A : ℝ))]
    rw [hSplit r₁, hSplit r₂, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hSc := hδsc r₁ hr1 r₂ hr2 (by rw [Real.dist_eq]; linarith only [hDist, hη_dsc, hηPos])
    rw [Real.dist_eq] at hSc
    exact (mul_le_of_le_one_left (abs_nonneg _) huLe).trans hSc.le
  let wall_wat : UnitPath := q₀ (topBridgeLowerIndex hmTopLtWat)
  have hq0WallClose (u : UnitTime) :
      |wall_wat u / tallBridgeHeightScale k - G_wat_norm u w| ≤ ε := by
    rcases eq_or_lt_of_le u.2.1 with hu0Eq | hu0
    · have hU : u = unitTimeZero := Subtype.ext hu0Eq.symm
      rw [hU]
      have hG0 : G_wat_norm unitTimeZero w = 0 := by dsimp only [G_wat_norm, unitTimeZero]; simp
      have hW0 : wall_wat unitTimeZero = z_w (topBridgeLowerIndex hmTopLtWat) := congrFun hq0Z _
      rw [hG0, sub_zero, hW0, abs_of_nonneg (div_nonneg (hzwMem _).1 hSqKPos.le), div_le_iff₀ hSqKPos]
      have := (hzwMem (topBridgeLowerIndex hmTopLtWat)).2
      nlinarith only [this, hη_ε, hSqKPos, hε]
    · rcases eq_or_lt_of_le u.2.2 with hu1Eq | hu1
      · have hU : u = unitTimeOne := Subtype.ext hu1Eq
        rw [hU]
        have hG1 : G_wat_norm unitTimeOne w = 0 := by dsimp only [G_wat_norm, unitTimeOne]; simp
        have hW1 : wall_wat unitTimeOne = z_w (topBridgeLowerIndex hmTopLtWat) := congrFun hq0O _
        rw [hG1, sub_zero, hW1, abs_of_nonneg (div_nonneg (hzwMem _).1 hSqKPos.le), div_le_iff₀ hSqKPos]
        have := (hzwMem (topBridgeLowerIndex hmTopLtWat)).2
        nlinarith only [this, hη_ε, hSqKPos, hε]
      · have hAppU := (hEwatGood q₀ hq0S).2 u hu0 hu1
        have hvAnti : Antitone (fun i => q₀ i u / tallBridgeHeightScale k) := fun i j hij => by
          rcases hij.eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hq0Ord u i j hlt).le) hSqKPos.le
        have hRank := hWatRankBnd u hu0 hu1 hvAnti hAppU
        have hLo := hRank.1 (topBridgeLowerIndex hmTopLtWat) (w + 3 * η) (by positivity)
          (by linarith only [hη_Aw, hηPos]) (by
            rw [div_le_iff₀ hkPos]
            have hmLe : (m_top : ℝ) ≤ w * (k : ℝ) := Nat.floor_le (mul_nonneg hw0.le hkPos.le)
            simp only [topBridgeLowerIndex, Nat.cast_add, Nat.cast_one]
            nlinarith only [hmLe, h4k, hkPos, hηPos])
        have hHi := hRank.2 (topBridgeLowerIndex hmTopLtWat) (w - 3 * η) (by linarith only [hη_d0, hδ0Lo, hηPos])
          (by linarith only [hwA, hηPos]) (by
            rw [le_div_iff₀ hkPos]
            have hmGt : w * (k : ℝ) < (m_top : ℝ) + 1 := Nat.lt_floor_add_one (w * (k : ℝ))
            simp only [topBridgeLowerIndex, Nat.cast_add, Nat.cast_one]
            nlinarith only [hmGt, h4k, hkPos, hηPos])
        have hO1 := abs_le.mp (hWatOsc u (w + 3 * η) w ⟨by positivity, by linarith only [hη_Aw, hηPos]⟩
          ⟨hw0.le, hwA.le⟩ (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith only [hηPos]))
        have hO2 := abs_le.mp (hWatOsc u (w - 3 * η) w ⟨by linarith only [hη_d0, hδ0Lo, hηPos], by linarith only [hwA, hηPos]⟩
          ⟨hw0.le, hwA.le⟩ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith only [hηPos]))
        rw [abs_le]; exact ⟨by linarith only [hLo, hO1.1, hη_ε, hηPos], by linarith only [hHi, hO2.2, hη_ε, hηPos]⟩
  have hWallWatGe : ∀ u, f_det_path u ≤ wall_wat u := fun u => by
    have h1 := (abs_le.mp (hq0WallClose u)).1
    have h2 := mul_le_mul_of_nonneg_right h1 hSqKPos.le
    rw [sub_mul, div_mul_cancel₀ _ hSqKPos.ne'] at h2
    exact by change (G_wat_norm u w - ε) * tallBridgeHeightScale k ≤ wall_wat u; linarith only [h2]
  let sh_wat := 2 * ε * tallBridgeHeightScale k
  have hWallWatLe : ∀ u, wall_wat u ≤ (f_det_path + unitChord sh_wat sh_wat) u := fun u => by
    have h1 := (abs_le.mp (hq0WallClose u)).2
    have h2 := mul_le_mul_of_nonneg_right h1 hSqKPos.le
    rw [sub_mul, div_mul_cancel₀ _ hSqKPos.ne'] at h2
    simp only [ContinuousMap.add_apply, unitChord_apply]
    have hCh : (1 - (u : ℝ)) * sh_wat + (u : ℝ) * sh_wat = sh_wat := by ring
    change wall_wat u ≤ (G_wat_norm u w - ε) * tallBridgeHeightScale k + _
    linarith only [h2, hCh]
  have hAccLoWat : 0 < independentUnitBridges z_top z_top
      (unitBridgeAvoidanceEvent (fun u => (f_det_path u : EReal)) (fun _ => ⊤)) :=
    hq0Pos.trans_le (measure_mono fun p hp u => ⟨(hp u).1, fun i =>
      ⟨(EReal.coe_le_coe_iff.mpr (hWallWatGe u)).trans_lt ((hp u).2 i).1, EReal.coe_lt_top _⟩⟩)
  have hAccHiWat : 0 < independentUnitBridges (fun i => z_top i + sh_wat) (fun i => z_top i + sh_wat)
      (unitBridgeAvoidanceEvent (fun u => ((f_det_path + unitChord sh_wat sh_wat) u : EReal)) (fun _ => ⊤)) := by
    have hEvM : MeasurableSet (unitBridgeAvoidanceEvent (n := m_top + 1)
        (fun u => ((f_det_path + unitChord sh_wat sh_wat) u : EReal)) (fun _ => ⊤)) :=
      measurableSet_unitBridgeAvoidanceEvent
        (continuous_coe_real_ereal.comp (f_det_path + unitChord sh_wat sh_wat).continuous) continuous_const
    rw [← independentUnitBridges_map_chordShift z_top z_top sh_wat sh_wat,
      Measure.map_apply (continuous_unitBlockChordShift _).measurable hEvM]
    have hPre : unitBlockChordShift (n := m_top + 1) (unitChord sh_wat sh_wat) ⁻¹'
        unitBridgeAvoidanceEvent (n := m_top + 1) (fun u => ((f_det_path + unitChord sh_wat sh_wat) u : EReal)) (fun _ => ⊤) =
        unitBridgeAvoidanceEvent (n := m_top + 1) (fun u => (f_det_path u : EReal)) (fun _ => ⊤) := by
      ext p; simp only [mem_preimage, unitBridgeAvoidanceEvent, unitBlockChordShift, mem_setOf_eq,
        ContinuousMap.add_apply, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true, add_lt_add_iff_right]
    rwa [hPre]
  let Q_lo_wat := normalizedRestriction (independentUnitBridges z_top z_top)
    (unitBridgeAvoidanceEvent (fun u => (f_det_path u : EReal)) (fun _ => ⊤))
  let Q_top_wat := normalizedRestriction (independentUnitBridges z_top z_top)
    (unitBridgeAvoidanceEvent (fun u => (wall_wat u : EReal)) (fun _ => ⊤))
  haveI : IsProbabilityMeasure Q_lo_wat := normalizedRestriction_isProbability _ hAccLoWat
  haveI : IsProbabilityMeasure Q_top_wat := normalizedRestriction_isProbability _ hq0Pos
  -- For `Q_lo_wat`: LOWER bound on `z i1 u_t` (`≥ lo1_wat - sh_wat`) and UPPER bound on `z i2 u_t` (`≤ hi2_wat`)!
  let lo1_wat := (G_wat_norm u_t (y₁ + 6 * η) - 2 * η) * tallBridgeHeightScale k
  let hi2_wat := (G_wat_norm u_t (y₂ - 6 * η) + 2 * η) * tallBridgeHeightScale k
  have hQwatSub1 : replaceBridgeSubset (topBridgePick hmTopLtWat) q₀ ⁻¹' E_wat ⊆
      {z : Block m_top | lo1_wat ≤ z i1 u_t} := fun z hz => by
    have hG := hEwatGood _ hz
    have hvAnti : Antitone (fun i => replaceBridgeSubset (topBridgePick hmTopLtWat) q₀ z i u_t / tallBridgeHeightScale k) :=
      fun i j hij => by
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hG.1 u_t i j hlt).le) hSqKPos.le
    have hRank := (hWatRankBnd u_t hut0 hut1 hvAnti (hG.2 u_t hut0 hut1)).1
      (topBridgePick hmTopLtWat i1) (y₁ + 6 * η) (by positivity)
      (by linarith only [hη_gap12, hy2W, hwA, hηPos]) (by
        rw [div_le_iff₀ hkPos]
        change (idx1 : ℝ) ≤ (y₁ + 6 * η - 2 * η) * (k : ℝ)
        have h1 : (idx1 : ℝ) ≤ (y₁ + 3 * η) * (k : ℝ) := Nat.floor_le (mul_nonneg (by positivity) hkPos.le)
        nlinarith only [h1, hkPos, hηPos])
    rw [replaceBridgeSubset_at_pick] at hRank
    exact (le_div_iff₀ hSqKPos).mp hRank
  have hQwatSub2 : replaceBridgeSubset (topBridgePick hmTopLtWat) q₀ ⁻¹' E_wat ⊆
      {z : Block m_top | z i2 u_t ≤ hi2_wat} := fun z hz => by
    have hG := hEwatGood _ hz
    have hvAnti : Antitone (fun i => replaceBridgeSubset (topBridgePick hmTopLtWat) q₀ z i u_t / tallBridgeHeightScale k) :=
      fun i j hij => by
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hG.1 u_t i j hlt).le) hSqKPos.le
    have hRank := (hWatRankBnd u_t hut0 hut1 hvAnti (hG.2 u_t hut0 hut1)).2
      (topBridgePick hmTopLtWat i2) (y₂ - 6 * η) (by linarith only [hy1Pos, hη_gap12, hηPos])
      (by linarith only [hy2W, hwA, hηPos]) (by
        rw [le_div_iff₀ hkPos]
        change (y₂ - 6 * η + 2 * η) * (k : ℝ) ≤ (idx2 : ℝ) + 1
        have h1 : (y₂ - 3 * η) * (k : ℝ) ≤ (idx2 : ℝ) := Nat.le_ceil _
        nlinarith only [h1, hkPos, hηPos])
    rw [replaceBridgeSubset_at_pick] at hRank
    exact (div_le_iff₀ hSqKPos).mp hRank
  let Good_wat : Set (Block m_top) := {z | lo1_wat - sh_wat ≤ z i1 u_t ∧ z i2 u_t ≤ hi2_wat}
  have hGoodWatM : MeasurableSet Good_wat :=
    ((isClosed_le (continuous_const (y := lo1_wat - sh_wat)) ((continuous_eval_const u_t).comp (continuous_apply i1))).inter
     (isClosed_le ((continuous_eval_const u_t).comp (continuous_apply i2)) (continuous_const (y := hi2_wat)))).measurableSet
  have hGoodWatProb : Q_lo_wat.real Good_watᶜ < 1 / 2 := by
    obtain ⟨π_lo, hπlo1, hπlo2, hπlo⟩ := exists_unitBridgeHeightCoupling hzTopA hzTopA hzTopA hzTopA
      le_rfl le_rfl f_det_path wall_wat hWallWatGe hAccLoWat hq0Pos
    obtain ⟨π_hi, hπhi1, hπhi2, hπhi⟩ := exists_unitBridgeHeightCoupling hzTopA hzTopA
      (fun _ _ h => add_lt_add_left (hzTopA h) sh_wat) (fun _ _ h => add_lt_add_left (hzTopA h) sh_wat)
      (fun i => by dsimp only; linarith only [mul_pos hε hSqKPos])
      (fun i => by dsimp only; linarith only [mul_pos hε hSqKPos])
      wall_wat (f_det_path + unitChord sh_wat sh_wat) hWallWatLe hq0Pos hAccHiWat
    let A1 : Set (Block m_top) := {z | lo1_wat - sh_wat ≤ z i1 u_t}
    let A2 : Set (Block m_top) := {z | z i2 u_t ≤ hi2_wat}
    have hA1M : MeasurableSet A1 := (isClosed_le continuous_const ((continuous_eval_const u_t).comp (continuous_apply i1))).measurableSet
    have hA2M : MeasurableSet A2 := (isClosed_le ((continuous_eval_const u_t).comp (continuous_apply i2)) continuous_const).measurableSet
    have hP2 : ENNReal.ofReal (3 / 4 : ℝ) < Q_lo_wat A2 := by
      have h1 : Q_top_wat A2 ≤ Q_lo_wat A2 := by
        dsimp only [Q_top_wat, Q_lo_wat]
        rw [← hπlo1, ← hπlo2, Measure.fst_apply hA2M, Measure.snd_apply hA2M]
        exact measure_mono_ae (hπlo.mono fun q hq hMem => (hq i2 u_t).trans hMem)
      exact (hq0Prob.trans_le (measure_mono hQwatSub2)).trans_le h1
    have hP1 : ENNReal.ofReal (3 / 4 : ℝ) < Q_lo_wat A1 := by
      let B1 : Set (Block m_top) := {z | lo1_wat ≤ z i1 u_t}
      have hB1M : MeasurableSet B1 := (isClosed_le continuous_const ((continuous_eval_const u_t).comp (continuous_apply i1))).measurableSet
      have hShift : Q_lo_wat.map (unitBlockChordShift (unitChord sh_wat sh_wat)) =
          normalizedRestriction (independentUnitBridges (fun i => z_top i + sh_wat) (fun i => z_top i + sh_wat))
            (unitBridgeAvoidanceEvent (fun u => ((f_det_path + unitChord sh_wat sh_wat) u : EReal)) (fun _ => ⊤)) :=
        avoidingUnitBridge_map_chordShift z_top z_top f_det_path sh_wat sh_wat
      have h1 : Q_top_wat B1 ≤ Q_lo_wat A1 := by
        have hPre : unitBlockChordShift (unitChord sh_wat sh_wat) ⁻¹' B1 = A1 := by
          ext z; simp only [mem_preimage, B1, A1, mem_setOf_eq, unitBlockChordShift, ContinuousMap.add_apply, unitChord_apply]
          have hCh : (1 - (u_t : ℝ)) * sh_wat + (u_t : ℝ) * sh_wat = sh_wat := by ring
          constructor <;> intro h <;> linarith only [h, hCh]
        rw [← hPre, ← Measure.map_apply (continuous_unitBlockChordShift _).measurable hB1M, hShift]
        dsimp only [Q_top_wat]
        rw [← hπhi1, ← hπhi2, Measure.fst_apply hB1M, Measure.snd_apply hB1M]
        exact measure_mono_ae (hπhi.mono fun q hq hMem => hMem.trans (hq i1 u_t))
      exact (hq0Prob.trans_le (measure_mono hQwatSub1)).trans_le h1
    have hA1c : Q_lo_wat.real A1ᶜ < 1 / 4 := by
      have hAdd := measureReal_add_measureReal_compl (μ := Q_lo_wat) hA1M; rw [measureReal_univ_eq_one] at hAdd
      have hGt : (3 / 4 : ℝ) < Q_lo_wat.real A1 := by
        rw [measureReal_def]
        have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hP1
        rwa [ENNReal.toReal_ofReal (by norm_num)] at this
      linarith only [hAdd, hGt]
    have hA2c : Q_lo_wat.real A2ᶜ < 1 / 4 := by
      have hAdd := measureReal_add_measureReal_compl (μ := Q_lo_wat) hA2M; rw [measureReal_univ_eq_one] at hAdd
      have hGt : (3 / 4 : ℝ) < Q_lo_wat.real A2 := by
        rw [measureReal_def]
        have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hP2
        rwa [ENNReal.toReal_ofReal (by norm_num)] at this
      linarith only [hAdd, hGt]
    have hEq : Good_watᶜ = A1ᶜ ∪ A2ᶜ := by
      ext z; simp only [mem_compl_iff, mem_union, Good_wat, A1, A2, mem_setOf_eq, not_and_or]
    rw [hEq]; exact (measureReal_union_le _ _).trans_lt (by linarith only [hA1c, hA2c])
  -- Step 3: Gap-couple `(Q_lo_wat, Q_lo_nu)` via `exists_unitBridge_gapCoupling_of_convexWallDifference`!
  have hGapLeA (j : Fin m_top) : endpointGap z_top j ≤ endpointGap a_top j := by
    have hmPos : 0 < m_top := Fin.pos j
    have hzGap : endpointGap z_top j ≤ δ_tiny := by
      unfold endpointGap z_top z_w
      have hPos1 : 0 ≤ δ_tiny * ((N_wat - 1 - (topBridgePick hmTopLtWat j.succ).val : ℕ) : ℝ) / (N_wat : ℝ) := by positivity
      have hLe1 : δ_tiny * ((N_wat - 1 - (topBridgePick hmTopLtWat j.castSucc).val : ℕ) : ℝ) / (N_wat : ℝ) ≤ δ_tiny :=
        (div_le_iff₀ hNwatPos).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : N_wat - 1 - _ ≤ N_wat)) hδTinyPos.le)
      linarith only [hPos1, hLe1]
    have hInfLe : δ_gap ≤ endpointGap a_top j := by
      have h1 : δ_gap ≤ min ((Finset.univ : Finset (Fin m_top)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hmPos⟩⟩) (endpointGap a_top))
          ((Finset.univ : Finset (Fin m_top)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hmPos⟩⟩) (endpointGap b_top)) := by
        dsimp only [δ_gap]; rw [dif_pos hmPos]; exact min_le_right _ _
      exact h1.trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
    have hTinyLe : δ_tiny ≤ δ_gap / 2 := min_le_left _ _
    linarith only [hzGap, hTinyLe, hInfLe, hMinGapPos]
  have hGapLeB (j : Fin m_top) : endpointGap z_top j ≤ endpointGap b_top j := by
    have hmPos : 0 < m_top := Fin.pos j
    have hzGap : endpointGap z_top j ≤ δ_tiny := by
      unfold endpointGap z_top z_w
      have hPos1 : 0 ≤ δ_tiny * ((N_wat - 1 - (topBridgePick hmTopLtWat j.succ).val : ℕ) : ℝ) / (N_wat : ℝ) := by positivity
      have hLe1 : δ_tiny * ((N_wat - 1 - (topBridgePick hmTopLtWat j.castSucc).val : ℕ) : ℝ) / (N_wat : ℝ) ≤ δ_tiny :=
        (div_le_iff₀ hNwatPos).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : N_wat - 1 - _ ≤ N_wat)) hδTinyPos.le)
      linarith only [hPos1, hLe1]
    have hInfLe : δ_gap ≤ endpointGap b_top j := by
      have h1 : δ_gap ≤ min ((Finset.univ : Finset (Fin m_top)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hmPos⟩⟩) (endpointGap a_top))
          ((Finset.univ : Finset (Fin m_top)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hmPos⟩⟩) (endpointGap b_top)) := by
        dsimp only [δ_gap]; rw [dif_pos hmPos]; exact min_le_right _ _
      exact h1.trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
    have hTinyLe : δ_tiny ≤ δ_gap / 2 := min_le_left _ _
    linarith only [hzGap, hTinyLe, hInfLe, hMinGapPos]
  have hClear0 : z_top (Fin.last m_top) - f_det_path unitTimeZero ≤
      a_top (Fin.last m_top) - g_det_path unitTimeZero := by
    have hFz : f_det_path unitTimeZero = -ε * tallBridgeHeightScale k := by
      change (G_wat_norm unitTimeZero w - ε) * tallBridgeHeightScale k = _
      dsimp only [G_wat_norm, unitTimeZero]; simp
    have hzLe : z_top (Fin.last m_top) ≤ (ε / 16) * tallBridgeHeightScale k := by
      have h1 := (hzwMem (topBridgePick hmTopLtWat (Fin.last m_top))).2
      have h2 : (η / 16) * tallBridgeHeightScale k ≤ (ε / 16) * tallBridgeHeightScale k :=
        mul_le_mul_of_nonneg_right (by linarith only [hη_ε, hε]) hSqKPos.le
      exact h1.trans h2
    have haGt : wall_nu unitTimeZero < a_top (Fin.last m_top) := by
      have hOrd := mem_freeBridgeOrdered.mp hp0Ord unitTimeZero
        (topBridgePick hmTopLtN (Fin.last m_top)) (topBridgeLowerIndex hmTopLtN) (by
          change m_top < m_top + 1
          omega)
      rw [show p₀ (topBridgePick hmTopLtN (Fin.last m_top)) unitTimeZero = a_top (Fin.last m_top) from congrFun hp0Z _] at hOrd
      exact hOrd
    have hWallGe0 : (invertedHeight (ν (bridgeCutTime aU bU habU.le unitTimeZero)) w / c_d - ε) * tallBridgeHeightScale k ≤
        wall_nu unitTimeZero := by
      have h1 := (abs_le.mp (hp0WallClose unitTimeZero)).1
      have h2 := mul_le_mul_of_nonneg_right h1 hSqKPos.le
      rw [sub_mul, div_mul_cancel₀ _ hSqKPos.ne'] at h2; linarith only [h2]
    have hGz : g_det_path unitTimeZero =
        (invertedHeight (ν (bridgeCutTime aU bU habU.le unitTimeZero)) w / c_d - 3 * ε) * tallBridgeHeightScale k := rfl
    rw [hFz, hGz]; nlinarith only [hzLe, haGt, hWallGe0, hε, hSqKPos]
  have hClear1 : z_top (Fin.last m_top) - f_det_path unitTimeOne ≤
      b_top (Fin.last m_top) - g_det_path unitTimeOne := by
    have hFo : f_det_path unitTimeOne = -ε * tallBridgeHeightScale k := by
      change (G_wat_norm unitTimeOne w - ε) * tallBridgeHeightScale k = _
      dsimp only [G_wat_norm, unitTimeOne]; simp
    have hzLe : z_top (Fin.last m_top) ≤ (ε / 16) * tallBridgeHeightScale k := by
      have h1 := (hzwMem (topBridgePick hmTopLtWat (Fin.last m_top))).2
      have h2 : (η / 16) * tallBridgeHeightScale k ≤ (ε / 16) * tallBridgeHeightScale k :=
        mul_le_mul_of_nonneg_right (by linarith only [hη_ε, hε]) hSqKPos.le
      exact h1.trans h2
    have hbGt : wall_nu unitTimeOne < b_top (Fin.last m_top) := by
      have hOrd := mem_freeBridgeOrdered.mp hp0Ord unitTimeOne
        (topBridgePick hmTopLtN (Fin.last m_top)) (topBridgeLowerIndex hmTopLtN) (by
          change m_top < m_top + 1
          omega)
      rw [show p₀ (topBridgePick hmTopLtN (Fin.last m_top)) unitTimeOne = b_top (Fin.last m_top) from congrFun hp0O _] at hOrd
      exact hOrd
    have hWallGe1 : (invertedHeight (ν (bridgeCutTime aU bU habU.le unitTimeOne)) w / c_d - ε) * tallBridgeHeightScale k ≤
        wall_nu unitTimeOne := by
      have h1 := (abs_le.mp (hp0WallClose unitTimeOne)).1
      have h2 := mul_le_mul_of_nonneg_right h1 hSqKPos.le
      rw [sub_mul, div_mul_cancel₀ _ hSqKPos.ne'] at h2; linarith only [h2]
    have hGo : g_det_path unitTimeOne =
        (invertedHeight (ν (bridgeCutTime aU bU habU.le unitTimeOne)) w / c_d - 3 * ε) * tallBridgeHeightScale k := rfl
    rw [hFo, hGo]; nlinarith only [hzLe, hbGt, hWallGe1, hε, hSqKPos]
  have hConvPaths : ∀ u₁ u₂ u : UnitTime, (u : ℝ) = ((u₁ : ℝ) + (u₂ : ℝ)) / 2 →
      g_det_path u - f_det_path u ≤ ((g_det_path u₁ - f_det_path u₁) + (g_det_path u₂ - f_det_path u₂)) / 2 := by
    intro u₁ u₂ u huMid
    have hGwatEq (v : UnitTime) : G_wat (bridgeCutTime aU bU habU.le v : ℝ) w / c_d = G_wat_norm v w := by
      dsimp only [G_wat, G_wat_norm, c_d]
      rw [bridgeCutTime_coe]
      have hProd : (b - (a + (b - a) * (v : ℝ))) * ((a + (b - a) * (v : ℝ)) - a) / (b - a) =
          (b - a) * ((v : ℝ) * (1 - (v : ℝ))) := by field_simp [hbaPos.ne']; ring
      have hMul : (A : ℝ) * (b - (a + (b - a) * (v : ℝ))) * ((a + (b - a) * (v : ℝ)) - a) / (b - a) =
          (b - a) * ((A : ℝ) * ((v : ℝ) * (1 - (v : ℝ)))) := by
        rw [mul_assoc (A : ℝ), mul_div_assoc (A : ℝ), hProd]; ring
      change Real.sqrt ((A : ℝ) * (b - (a + (b - a) * (v : ℝ))) * ((a + (b - a) * (v : ℝ)) - a) / (b - a)) * _ / _ = _
      rw [hMul, Real.sqrt_mul hbaPos.le, mul_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hbaPos).ne']
    have hIn (v : UnitTime) : (bridgeCutTime aU bU habU.le v : ℝ) ∈ Icc a b := by
      rw [bridgeCutTime_coe]; constructor
      · change a ≤ a + (b - a) * (v : ℝ); nlinarith only [hbaPos, v.2.1]
      · change a + (b - a) * (v : ℝ) ≤ b; nlinarith only [hbaPos, v.2.2]
    have hMid : (bridgeCutTime aU bU habU.le u : ℝ) =
        ((bridgeCutTime aU bU habU.le u₁ : ℝ) + (bridgeCutTime aU bU habU.le u₂ : ℝ)) / 2 := by
      rw [bridgeCutTime_coe, bridgeCutTime_coe, bridgeCutTime_coe, huMid]
      change a + (b - a) * (((u₁ : ℝ) + (u₂ : ℝ)) / 2) = ((a + (b - a) * (u₁ : ℝ)) + (a + (b - a) * (u₂ : ℝ))) / 2
      ring
    have hC := hConv _ _ _ (hIn u₁) (hIn u₂) hMid
    rw [hClampCut u, hClampCut u₁, hClampCut u₂] at hC
    have hDiv := div_le_div_of_nonneg_right hC hcdPos.le
    have hSubDiv (v : UnitTime) :
        (invertedHeight (ν (bridgeCutTime aU bU habU.le v)) w - G_wat (bridgeCutTime aU bU habU.le v : ℝ) w) / c_d =
        invertedHeight (ν (bridgeCutTime aU bU habU.le v)) w / c_d - G_wat_norm v w := by
      rw [sub_div, hGwatEq v]
    have hDiv2 : ((invertedHeight (ν (bridgeCutTime aU bU habU.le u₁)) w - G_wat (bridgeCutTime aU bU habU.le u₁ : ℝ) w) +
        (invertedHeight (ν (bridgeCutTime aU bU habU.le u₂)) w - G_wat (bridgeCutTime aU bU habU.le u₂ : ℝ) w)) / 2 / c_d =
        ((invertedHeight (ν (bridgeCutTime aU bU habU.le u₁)) w / c_d - G_wat_norm u₁ w) +
         (invertedHeight (ν (bridgeCutTime aU bU habU.le u₂)) w / c_d - G_wat_norm u₂ w)) / 2 := by
      rw [div_right_comm, add_div, hSubDiv u₁, hSubDiv u₂]
    rw [hSubDiv u, hDiv2] at hDiv
    have hMul := mul_le_mul_of_nonneg_right hDiv hSqKPos.le
    have hDiffEq (v : UnitTime) : g_det_path v - f_det_path v =
        (invertedHeight (ν (bridgeCutTime aU bU habU.le v)) w / c_d - G_wat_norm v w) * tallBridgeHeightScale k -
        2 * ε * tallBridgeHeightScale k := by
      change (invertedHeight (ν (bridgeCutTime aU bU habU.le v)) w / c_d - 3 * ε) * tallBridgeHeightScale k -
        (G_wat_norm v w - ε) * tallBridgeHeightScale k = _
      ring
    rw [hDiffEq u, hDiffEq u₁, hDiffEq u₂]
    linarith only [hMul]
  obtain ⟨π_gap, hπg1, hπg2, hπg⟩ := exists_unitBridge_gapCoupling_of_convexWallDifference
    hzTopA hzTopA haTopA hbTopA hGapLeA hGapLeB f_det_path g_det_path
    hAccLoWat hAccLoNu hClear0 hClear1 hConvPaths
  have hPair : ∃ q : Block m_top × Block m_top, q.1 ∈ Good_wat ∧ q.2 ∈ Good_nu ∧ blockGapsLe q.1 q.2 := by
    by_contra! hNone
    have hCov : (univ : Set (Block m_top × Block m_top)) ⊆
        (Prod.fst ⁻¹' Good_watᶜ ∪ Prod.snd ⁻¹' Good_nuᶜ) ∪ {q | ¬ blockGapsLe q.1 q.2} := by
      intro q _
      by_cases h1 : q.1 ∈ Good_wat
      · by_cases h2 : q.2 ∈ Good_nu
        · exact Or.inr (hNone q h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    have hZero : π_gap.toMeasure {q | ¬ blockGapsLe q.1 q.2} = 0 :=
      ae_iff.mp (hπg.mono fun _ h => h.1)
    have h1 : π_gap.toMeasure.real (Prod.fst ⁻¹' Good_watᶜ) < 1 / 2 := by
      rw [measureReal_def, ← Measure.map_apply measurable_fst hGoodWatM.compl, ← Measure.fst, hπg1, ← measureReal_def]
      exact hGoodWatProb
    have h2 : π_gap.toMeasure.real (Prod.snd ⁻¹' Good_nuᶜ) < 1 / 2 := by
      rw [measureReal_def, ← Measure.map_apply measurable_snd hGoodNuM.compl, ← Measure.snd, hπg2, ← measureReal_def]
      exact hGoodNuProb
    have h3 : π_gap.toMeasure.real {q | ¬ blockGapsLe q.1 q.2} = 0 := by
      rw [measureReal_def, hZero, ENNReal.toReal_zero]
    have hTot : (1 : ℝ) ≤ π_gap.toMeasure.real (Prod.fst ⁻¹' Good_watᶜ) +
        π_gap.toMeasure.real (Prod.snd ⁻¹' Good_nuᶜ) + π_gap.toMeasure.real {q | ¬ blockGapsLe q.1 q.2} := by
      calc (1 : ℝ) = π_gap.toMeasure.real univ := measureReal_univ_eq_one.symm
        _ ≤ π_gap.toMeasure.real ((Prod.fst ⁻¹' Good_watᶜ ∪ Prod.snd ⁻¹' Good_nuᶜ) ∪ {q | ¬ blockGapsLe q.1 q.2}) :=
            measureReal_mono hCov (measure_ne_top _ _)
        _ ≤ π_gap.toMeasure.real (Prod.fst ⁻¹' Good_watᶜ ∪ Prod.snd ⁻¹' Good_nuᶜ) +
            π_gap.toMeasure.real {q | ¬ blockGapsLe q.1 q.2} := measureReal_union_le _ _
        _ ≤ _ := add_le_add_left (measureReal_union_le _ _) _
    linarith only [hTot, h1, h2, h3]
  obtain ⟨⟨p₁, p₂⟩, hp1, hp2, hGap12⟩ := hPair
  have hGapAt := hGap12 i1 i2 hIdx1Lt2 u_t
  have hComb : lo1_wat - sh_wat - hi2_wat ≤ hi1_nu - (lo2_nu - sh_nu) := by
    linarith only [hp1.1, hp1.2, hp2.1, hp2.2, hGapAt]
  -- Divide by `tallBridgeHeightScale k` and multiply by `c_d`!
  have hDiv := div_le_div_of_nonneg_right hComb hSqKPos.le
  have hLhsEq : (lo1_wat - sh_wat - hi2_wat) / tallBridgeHeightScale k =
      G_wat_norm u_t (y₁ + 6 * η) - G_wat_norm u_t (y₂ - 6 * η) - 4 * η - 2 * ε := by
    dsimp only [lo1_wat, sh_wat, hi2_wat]; field_simp [hSqKPos.ne']; ring
  have hRhsEq : (hi1_nu - (lo2_nu - sh_nu)) / tallBridgeHeightScale k =
      (invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ + 4 * η) / c_d + 4 * ε := by
    dsimp only [hi1_nu, lo2_nu, sh_nu]; field_simp [hSqKPos.ne', hcdPos.ne']; ring
  rw [hLhsEq, hRhsEq] at hDiv
  have hO1 := abs_le.mp (hWatOsc u_t (y₁ + 6 * η) y₁ ⟨by positivity, by linarith only [hη_gap12, hy2W, hwA, hηPos]⟩
    ⟨hy1Pos.le, (hy12Lt.le.trans (hy2W.trans hwA).le)⟩
    (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]))
  have hO2 := abs_le.mp (hWatOsc u_t (y₂ - 6 * η) y₂ ⟨by linarith only [hy1Pos, hη_gap12, hηPos], by linarith only [hy2W, hwA, hηPos]⟩
    ⟨(hy1Pos.trans hy12Lt).le, (hy2W.trans hwA).le⟩
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]))
  have hGwatAt (r : ℝ) : c_d * G_wat_norm u_t r = G_wat t r := by
    dsimp only [c_d, G_wat_norm, G_wat]
    rw [← mul_assoc, ← Real.sqrt_mul hbaPos.le]
    congr 2
    change (b - a) * ((A : ℝ) * (((t - a) / (b - a)) * (1 - (t - a) / (b - a)))) = _
    field_simp [hbaPos.ne']; ring
  have hMul := mul_le_mul_of_nonneg_left hDiv hcdPos.le
  rw [mul_add, mul_div_cancel₀ _ hcdPos.ne'] at hMul
  have hMulO1 := mul_le_mul_of_nonneg_left hO1.1 hcdPos.le
  have hMulO2 := mul_le_mul_of_nonneg_left hO2.2 hcdPos.le
  have hL1 : c_d * G_wat_norm u_t y₁ = G_wat t y₁ := hGwatAt y₁
  have hL2 : c_d * G_wat_norm u_t y₂ = G_wat t y₂ := hGwatAt y₂
  nlinarith only [hMul, hMulO1, hMulO2, hL1, hL2, hη_ε, hη_cε, hcdPos, hε]

/-! ### Part 4: Proposition 9.6 Part 1 (Uniform Two-Sided `y^(-1/3)` Slope Bounds) -/

set_option maxHeartbeats 1200000 in
/-- **Proposition 9.6 Part 1 (`tallLimit_prop96_part1`)**:
For any `B ≥ 10`, there exists a constant `c_lo = c_lo(B) > 0` such that for every
`L ≥ 2 * B^4` (so `M = L^(3/2) ≥ 2 * B^6`), `1 ≤ m` with `L^(3/2) = m`, `0 < δ ≤ (2/3) * (B/2) / L^(1/2)`,
`TallRectangleEndpointProfile L (B / 2) G₀, H₀` with `G₀ 0 = H₀ 0 = 0`, and
`IsTallFixedBridgeLimit L (strictSlopeProfile δ G₀) (strictSlopeProfile δ H₀) ν`:
letting `G_inv (t, y) := invertedHeight (ν (clampUnitTime t)) y`,
1. For every `t ∈ [3 B⁻¹, 1 - 3 B⁻¹]` and `0 ≤ y ≤ y' ≤ B^5`:
   `(3 / 2) * c_lo * (y' ^ (2 / 3) - y ^ (2 / 3)) ≤ G_inv (t, y) - G_inv (t, y') ∧
    G_inv (t, y) - G_inv (t, y') ≤ 10 * B * (y' ^ (2 / 3) - y ^ (2 / 3))`,
2. On the open rectangle `Ω_edge := Ioo (2 * B⁻¹) (1 - 2 * B⁻¹) ×ˢ Ioo 0 (B ^ 5)`:
   `ContDiffOn ℝ 2 G_inv Ω_edge`, `∀ p ∈ Ω_edge, SatisfiesInverseHeightEquation G_inv p`, AND
   for every `t ∈ [3 B⁻¹, 1 - 3 B⁻¹]` and `y ∈ (0, B^5)`:
   `c_lo * y ^ (-(1 / 3)) ≤ -inverseHeightPartialY G_inv (t, y) ≤ (20 * B / 3) * y ^ (-(1 / 3))`. -/
theorem tallLimit_prop96_part1 {B : ℝ} (hB : 10 ≤ B) :
    ∃ c_lo : ℝ, 0 < c_lo ∧ c_lo ≤ 20 * B / 3 ∧
      ∀ {L δ : ℝ} {m : ℕ} {G₀ H₀ : ℝ → ℝ} {ν : UnitTime → Measure ℝ},
        2 * B ^ 4 ≤ L → 1 ≤ m → L ^ (3 / 2 : ℝ) = (m : ℝ) →
        0 < δ → δ ≤ (2 / 3 : ℝ) * (B / 2) / L ^ (1 / 2 : ℝ) →
        TallRectangleEndpointProfile L (B / 2) G₀ →
        TallRectangleEndpointProfile L (B / 2) H₀ →
        G₀ 0 = 0 → H₀ 0 = 0 →
        IsTallFixedBridgeLimit L (strictSlopeProfile δ G₀) (strictSlopeProfile δ H₀) ν →
        let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
        (∀ t ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹), ∀ y y' : ℝ, 0 ≤ y → y ≤ y' → y' ≤ B ^ 5 →
          (3 / 2 : ℝ) * c_lo * (y' ^ (2 / 3 : ℝ) - y ^ (2 / 3 : ℝ)) ≤ G_inv (t, y) - G_inv (t, y') ∧
          G_inv (t, y) - G_inv (t, y') ≤ 10 * B * (y' ^ (2 / 3 : ℝ) - y ^ (2 / 3 : ℝ))) ∧
        (let Ω_edge := Ioo (3 * B⁻¹) (1 - 3 * B⁻¹) ×ˢ Ioo 0 (B ^ 5);
          ContDiffOn ℝ 2 G_inv Ω_edge ∧
          (∀ p ∈ Ω_edge, SatisfiesInverseHeightEquation G_inv p) ∧
          (∀ t ∈ Ioo (3 * B⁻¹) (1 - 3 * B⁻¹), ∀ y ∈ Ioo 0 (B ^ 5),
            c_lo * y ^ (-(1 / 3 : ℝ)) ≤ -inverseHeightPartialY G_inv (t, y) ∧
            -inverseHeightPartialY G_inv (t, y) ≤ (20 * B / 3) * y ^ (-(1 / 3 : ℝ)))) := by
  have hB0 : 0 < B := by linarith only [hB]
  -- Extract the universal density upper bound `R(B)` from Prop 9.4 (`tallLimit_density_upper_bound`)
  -- and the universal coarse lower constant `C_low(B)` from Prop 9.5 Part 1 (`tallLimit_coarse_lower_bound`)!
  obtain ⟨R_B, hRB2, hDensUp⟩ := tallLimit_density_upper_bound hB
  let C_low : ℝ := coarseLowerAiryConstant 1 B
  have hClowPos : 0 < C_low := coarseLowerAiryConstant_pos hB0.le
  -- Ellipticity constants on `Ω_rect := (B⁻¹, 1 - B⁻¹) × (12 B⁴, B⁶)`:
  -- On `Ω_rect`, `-G_inv(t, y) ≤ C_low * (B⁶)^(2/3) = C_low * B⁴` so `max 1 (-G_inv) ≤ max 1 (C_low * B⁴)`
  -- and density `≤ R_B * (max 1 (C_low * B⁴))^(3/4)`, hence `-∂_y G_inv ≥ c_rect_lo`!
  -- And by Prop 9.5 Part 2, `-∂_y G_inv ≤ (20 B / 3) * (12 B⁴)^(-1/3) ≤ 20 B / 3 =: c_rect_hi`!
  let c_rect_lo : ℝ := (R_B * (max 1 (C_low * B ^ 4)) ^ (3 / 4 : ℝ))⁻¹
  let c_rect_hi : ℝ := max (20 * B / 3) c_rect_lo
  have hCrectLoPos : 0 < c_rect_lo := by
    dsimp only [c_rect_lo]; positivity
  have hCrectLe : c_rect_lo ≤ c_rect_hi := le_max_right _ _
  -- Apply Pillar 1 `inverseHeight_interior_higher_regularity` at `k = 2`!
  obtain ⟨C₂, hC2Pos, hIntReg2⟩ := inverseHeight_interior_higher_regularity hCrectLoPos hCrectLe 2 le_rfl
  -- Radius `r_ball := min (B⁻¹ / 2) (B ^ 5 / 4)` fits `closedBall (t, B⁵) r_ball ⊆ Ω_rect` for all `t ∈ [2 B⁻¹, 1 - 2 B⁻¹]`!
  let r_ball : ℝ := min (B⁻¹ / 2) (B ^ 5 / 4)
  have hrBallPos : 0 < r_ball := lt_min (by positivity) (by positivity)
  let M_tt : ℝ := C₂ * r_ball⁻¹
  have hMttPos : 0 < M_tt := by dsimp only [M_tt]; positivity
  -- Choose integer `N_A` with `N_A ≥ max (5 * B^(5/2)) (M_tt / 2) + 1`, so `A_nat := N_A ^ 2` satisfies:
  -- `A ≥ 25 * B^5` AND `2 * √A = 2 * N_A ≥ M_tt`!
  let N_A : ℕ := ⌈max (5 * B ^ (5 / 2 : ℝ)) (M_tt / 2)⌉₊ + 1
  have hNA1 : 1 ≤ N_A := Nat.le_add_left 1 _
  let A_nat : ℕ := N_A ^ 2
  have hA1 : 1 ≤ A_nat := Nat.one_le_pow 2 N_A hNA1
  have hAR : (A_nat : ℝ) = (N_A : ℝ) ^ 2 := by simp [A_nat]
  have hNAPos : (0 : ℝ) < (N_A : ℝ) := by exact_mod_cast hNA1
  have hSqrtA : Real.sqrt (A_nat : ℝ) = (N_A : ℝ) := by rw [hAR, Real.sqrt_sq hNAPos.le]
  have hA25 : 25 * B ^ 5 ≤ (A_nat : ℝ) := by
    have h1 : 5 * B ^ (5 / 2 : ℝ) ≤ (N_A : ℝ) := by
      have hC := Nat.le_ceil (max (5 * B ^ (5 / 2 : ℝ)) (M_tt / 2))
      have hN : (⌈max (5 * B ^ (5 / 2 : ℝ)) (M_tt / 2)⌉₊ : ℝ) ≤ (N_A : ℝ) := by dsimp only [N_A]; push_cast; linarith
      exact (le_max_left _ _).trans (hC.trans hN)
    have hSq := mul_self_le_mul_self (by positivity) h1
    have hPow : (5 * B ^ (5 / 2 : ℝ)) * (5 * B ^ (5 / 2 : ℝ)) = 25 * B ^ 5 := by
      rw [show (5 * B ^ (5 / 2 : ℝ)) * (5 * B ^ (5 / 2 : ℝ)) = 25 * (B ^ (5 / 2 : ℝ) * B ^ (5 / 2 : ℝ)) by ring,
        ← Real.rpow_add hB0, show (5 / 2 : ℝ) + 5 / 2 = (5 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hPow, ← sq, ← hAR] at hSq; exact hSq
  have h2SqrtA : M_tt ≤ 2 * Real.sqrt (A_nat : ℝ) := by
    rw [hSqrtA]
    have h1 : M_tt / 2 ≤ (N_A : ℝ) := by
      have hC := Nat.le_ceil (max (5 * B ^ (5 / 2 : ℝ)) (M_tt / 2))
      have hN : (⌈max (5 * B ^ (5 / 2 : ℝ)) (M_tt / 2)⌉₊ : ℝ) ≤ (N_A : ℝ) := by dsimp only [N_A]; push_cast; linarith
      exact (le_max_right _ _).trans (hC.trans hN)
    linarith only [h1]
  -- Explicit uniform lower constant `c_lo(B)` from `Main1.tex` Eq. (5071)!
  let a_w : ℝ := 2 * B⁻¹
  let b_w : ℝ := 1 - 2 * B⁻¹
  have hbaPos : 0 < b_w - a_w := by
    dsimp only [a_w, b_w]
    have hBinv : B⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ hB0 (by norm_num)]; linarith only [hB]
    linarith only [hBinv]
  let c_raw : ℝ :=
    Real.sqrt ((A_nat : ℝ) * (B⁻¹ * (1 - 5 * B⁻¹)) / (b_w - a_w)) *
      (Real.pi / (2 * Real.sqrt 2)) * (A_nat : ℝ) ^ (-(2 / 3 : ℝ))
  let c_lo : ℝ := min c_raw (20 * B / 3)
  have hcRawPos : 0 < c_raw := by
    have hBinv : B⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ hB0 (by norm_num)]; linarith only [hB]
    have h15 : 0 < 1 - 5 * B⁻¹ := by linarith only [hBinv]
    have hAPos : (0 : ℝ) < (A_nat : ℝ) := by exact_mod_cast hA1
    dsimp only [c_raw]; positivity
  have hcLoPos : 0 < c_lo := lt_min hcRawPos (by positivity)
  refine ⟨c_lo, hcLoPos, min_le_right _ _, ?_⟩
  intro L δ m G₀ H₀ ν hL2B hm hLm hδPos hδLe hG₀ hH₀ hG₀0 hH₀0 hLim G_inv
  have hL1 : 1 ≤ L := by
    have hB4 : 1 ≤ B ^ 4 := by
      have hB2 : 1 ≤ B ^ 2 := by nlinarith only [hB]
      nlinarith only [hB2]
    linarith only [hL2B, hB4]
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  let M := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  -- `M = L^(3/2) ≥ (2 B^4)^(3/2) ≥ 2 B^6`!
  have hMGe : 2 * B ^ 6 ≤ M := by
    have h1 : (2 * B ^ 4) ^ (3 / 2 : ℝ) ≤ M := Real.rpow_le_rpow (by positivity) hL2B (by norm_num)
    have h2 : (2 * B ^ 4) ^ (3 / 2 : ℝ) = 2 ^ (3 / 2 : ℝ) * B ^ 6 := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 4,
        ← Real.rpow_mul hB0.le, show (4 : ℕ) * (3 / 2 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    have h23 : (2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [h2] at h1; nlinarith only [h1, h23, pow_pos hB0 6]
  have hB5Half : B ^ 5 ≤ M / 2 := by
    have hPow := pow_pos hB0 5
    have hB56 : 4 * B ^ 5 ≤ 2 * B ^ 6 := by
      have hEq6 : B ^ 6 = B * B ^ 5 := by ring
      nlinarith only [hB, hPow, hEq6]
    linarith only [hB56, hMGe, hPow]
  -- Strict-slope profile inherits `TallRectangleEndpointProfile L B` (`2 * (B / 2) = B`)!
  have hGProf := strictSlopeProfile_tallRectangleEndpointProfile hL1 (by positivity : 0 < B / 2) hδPos hδLe hG₀ hG₀0
  have hHProf := strictSlopeProfile_tallRectangleEndpointProfile hL1 (by positivity : 0 < B / 2) hδPos hδLe hH₀ hH₀0
  rw [show 2 * (B / 2) = B by ring] at hGProf hHProf
  -- Extract Propositions 9.3, 9.4, 9.5 Part 1 & Part 2!
  have hUpAll := tallLimit_coarse_upper_bound hL1 hB hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim
  have hLowAll := tallLimit_coarse_lower_bound hL1 hB hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim
  have hDensLow := tallLimit_density_lower_bound hL1 hB hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim
  have hSupp : ∃ R > 0, ∀ t : UnitTime, (ν t) (Icc (-R) R)ᶜ = 0 := by
    refine ⟨max (2 * B * L) (4 * B ^ 2), by positivity, fun t => ?_⟩
    refine measure_mono_null (t := (Icc (-(2 * B * L)) (4 * B ^ 2))ᶜ) ?_ (hUpAll.2 t)
    intro x hx hIn
    exact hx ⟨by linarith only [le_max_left (2 * B * L) (4 * B ^ 2), hIn.1],
      by linarith only [le_max_right (2 * B * L) (4 * B ^ 2), hIn.2]⟩
  -- Step 1: Verify bi-Lipschitz bounds `[c_rect_lo, c_rect_hi]` on `Ω_rect := (B⁻¹, 1 - B⁻¹) × (B⁵ / 2, B⁶)`!
  let Ω_rect : Set (ℝ × ℝ) := Ioo B⁻¹ (1 - B⁻¹) ×ˢ Ioo (B ^ 5 / 2) (B ^ 6)
  have hΩrectOpen : IsOpen Ω_rect := isOpen_Ioo.prod isOpen_Ioo
  have hΩrectSub : Ω_rect ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M := fun p hp =>
    ⟨⟨(inv_pos.mpr hB0).trans hp.1.1, hp.1.2.trans (by linarith only [inv_pos.mpr hB0])⟩,
     ⟨(by positivity : (0 : ℝ) < B ^ 5 / 2).trans hp.2.1, hp.2.2.trans_le (by linarith only [hMGe, pow_pos hB0 6])⟩⟩
  have hBiLipRect : ∀ t y₁ y₂ : ℝ, (t, y₁) ∈ Ω_rect → (t, y₂) ∈ Ω_rect → y₁ ≤ y₂ →
      c_rect_lo * (y₂ - y₁) ≤ invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ∧
      invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ≤ c_rect_hi * (y₂ - y₁) := by
    intro t y₁ y₂ h1 h2 hy12
    let tU := clampUnitTime t
    have htUVal : (tU : ℝ) = t := clampUnitTime_eq
      ⟨(inv_pos.mpr hB0).le.trans h1.1.1.le, h1.1.2.le.trans (by linarith only [inv_pos.mpr hB0])⟩
    have ht0 : 0 < (tU : ℝ) := by rw [htUVal]; exact (inv_pos.mpr hB0).trans h1.1.1
    have ht1 : (tU : ℝ) < 1 := by rw [htUVal]; exact h1.1.2.trans (by linarith only [inv_pos.mpr hB0])
    have hLip := (hDensUp hL1 hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim tU
      (by rw [htUVal]; exact h1.1.1.le) (by rw [htUVal]; exact h1.1.2.le)).1
    haveI : IsFiniteMeasure (ν tU) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
    have hRealUniv : (ν tU).real univ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
    obtain ⟨R_s, _, hSuppRs⟩ := hSupp
    have hTailCont : Continuous (fun z => (ν tU).real (Ici z)) := by
      rw [Metric.continuous_iff]; intro z₀ ε₀ hε₀
      let L_loc := R_B * (max 1 (-(z₀ - 1))) ^ (3 / 4 : ℝ) + 1
      have hLlocPos : 0 < L_loc := by dsimp only [L_loc]; positivity
      refine ⟨min 1 (ε₀ / L_loc), lt_min zero_lt_one (div_pos hε₀ hLlocPos), fun z hz => ?_⟩
      rw [Real.dist_eq] at hz ⊢
      have hz1 : |z - z₀| < 1 := hz.trans_le (min_le_left _ _)
      have hz2 : |z - z₀| < ε₀ / L_loc := hz.trans_le (min_le_right _ _)
      rcases le_total z z₀ with hle | hle
      · have hNN : 0 ≤ (ν tU).real (Ici z) - (ν tU).real (Ici z₀) :=
          sub_nonneg.mpr (measureReal_mono (Ici_subset_Ici.mpr hle) (measure_ne_top _ _))
        rw [abs_of_nonneg hNN]
        have hB1 := hLip z z₀ hle
        have hMaxLe : max 1 (-z) ≤ max 1 (-(z₀ - 1)) := max_le_max_left 1 (by linarith only [(abs_lt.mp hz1).1])
        have hPowLe := Real.rpow_le_rpow (by positivity) hMaxLe (by norm_num : (0 : ℝ) ≤ 3 / 4)
        have h1' : R_B * (max 1 (-z)) ^ (3 / 4 : ℝ) * (z₀ - z) ≤ L_loc * |z - z₀| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          have hC : R_B * (max 1 (-z)) ^ (3 / 4 : ℝ) ≤ L_loc := by
            dsimp only [L_loc]; nlinarith only [hPowLe, hRB2]
          exact mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hle)
        have h2' : L_loc * |z - z₀| < ε₀ := (lt_div_iff₀' hLlocPos).mp hz2
        linarith only [hB1, h1', h2']
      · have hNP : (ν tU).real (Ici z) - (ν tU).real (Ici z₀) ≤ 0 :=
          sub_nonpos.mpr (measureReal_mono (Ici_subset_Ici.mpr hle) (measure_ne_top _ _))
        rw [abs_of_nonpos hNP, neg_sub]
        have hB1 := hLip z₀ z hle
        have hMaxLe : max 1 (-z₀) ≤ max 1 (-(z₀ - 1)) := max_le_max_left 1 (by linarith)
        have hPowLe := Real.rpow_le_rpow (by positivity) hMaxLe (by norm_num : (0 : ℝ) ≤ 3 / 4)
        have h1' : R_B * (max 1 (-z₀)) ^ (3 / 4 : ℝ) * (z - z₀) ≤ L_loc * |z - z₀| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          have hC : R_B * (max 1 (-z₀)) ^ (3 / 4 : ℝ) ≤ L_loc := by
            dsimp only [L_loc]; nlinarith only [hPowLe, hRB2]
          exact mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hle)
        have h2' : L_loc * |z - z₀| < ε₀ := (lt_div_iff₀' hLlocPos).mp hz2
        linarith only [hB1, h1', h2']
    have hEvalInv (r : ℝ) (hr : r ∈ Ioo 0 M) : (ν tU).real (Ici (invertedHeight (ν tU) r)) = r := by
      have hNE := (upperTailQuantile_levels_of_compact_support (hSuppRs tU) hr.1 (hRealUniv ▸ hr.2.le)).1
      have hBdd := (upperTailQuantile_levels_of_compact_support (hSuppRs tU) hr.1 (hRealUniv ▸ hr.2.le)).2
      rw [invertedHeight_of_pos _ hr.1]
      have hGe : r ≤ (ν tU).real (Ici (sSup {x : ℝ | r ≤ (ν tU).real (Ici x)})) :=
        (isClosed_le continuous_const hTailCont).csSup_mem hNE hBdd
      have hLe : (ν tU).real (Ici (sSup {x : ℝ | r ≤ (ν tU).real (Ici x)})) ≤ r := by
        have hLimT : Tendsto (fun j : ℕ => (ν tU).real (Ici (sSup {x : ℝ | r ≤ (ν tU).real (Ici x)} + 1 / ((j : ℝ) + 1))))
            atTop (𝓝 ((ν tU).real (Ici (sSup {x : ℝ | r ≤ (ν tU).real (Ici x)})))) := by
          have hDiv0 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
            ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
              fun j => by simp
          exact hTailCont.continuousAt.tendsto.comp (by simpa only [add_zero] using tendsto_const_nhds.add hDiv0)
        refine le_of_tendsto hLimT (Eventually.of_forall fun j => ?_)
        by_contra! hGt
        have hMem := le_csSup hBdd hGt.le
        linarith only [hMem, show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
      exact le_antisymm hLe hGe
    constructor
    · have hxLe : invertedHeight (ν tU) y₂ ≤ invertedHeight (ν tU) y₁ := by
        rw [invertedHeight_of_pos _ (hΩrectSub h2).2.1, invertedHeight_of_pos _ (hΩrectSub h1).2.1]
        have hNE := (upperTailQuantile_levels_of_compact_support (hSuppRs tU) (hΩrectSub h2).2.1
          (hRealUniv ▸ (hΩrectSub h2).2.2.le)).1
        have hBdd := (upperTailQuantile_levels_of_compact_support (hSuppRs tU) (hΩrectSub h1).2.1
          (hRealUniv ▸ (hΩrectSub h1).2.2.le)).2
        exact csSup_le_csSup hBdd hNE fun w hw => hy12.trans hw
      have hL1 := hLip (invertedHeight (ν tU) y₂) (invertedHeight (ν tU) y₁) hxLe
      rw [hEvalInv y₂ (hΩrectSub h2).2, hEvalInv y₁ (hΩrectSub h1).2] at hL1
      have hLowY2 := (hLowAll.2 tU y₂ ⟨(hΩrectSub h2).2.1.le, (hΩrectSub h2).2.2.le⟩)
      have hY2Pow : y₂ ^ (2 / 3 : ℝ) ≤ B ^ 4 := by
        have h1' := Real.rpow_le_rpow (hΩrectSub h2).2.1.le h2.2.2.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rwa [← Real.rpow_natCast B 6, ← Real.rpow_mul hB0.le,
          show (6 : ℕ) * (2 / 3 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at h1'
      have hNegLe : -invertedHeight (ν tU) y₂ ≤ C_low * B ^ 4 := by nlinarith only [hLowY2, hY2Pow, hClowPos]
      have hMaxLe : max 1 (-invertedHeight (ν tU) y₂) ≤ max 1 (C_low * B ^ 4) := max_le_max_left 1 hNegLe
      have hCoeffLe : R_B * (max 1 (-invertedHeight (ν tU) y₂)) ^ (3 / 4 : ℝ) ≤ c_rect_lo⁻¹ := by
        dsimp only [c_rect_lo]; rw [inv_inv]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hMaxLe (by norm_num)) (by linarith only [hRB2])
      have hProd := (mul_le_mul_of_nonneg_right hCoeffLe (sub_nonneg.mpr hxLe))
      have hStep : y₂ - y₁ ≤ c_rect_lo⁻¹ * (invertedHeight (ν tU) y₁ - invertedHeight (ν tU) y₂) := hL1.trans hProd
      have hMul := mul_le_mul_of_nonneg_left hStep hCrectLoPos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hCrectLoPos.ne', one_mul] at hMul
    · have hB6Half : y₂ ≤ M / 2 := h2.2.2.le.trans (by linarith only [hMGe])
      have hD2 := hDensLow.2 tU ht0 ht1 y₁ y₂ (hΩrectSub h1).2.1 hy12 hB6Half
      have hy1Ge1 : (1 : ℝ) ≤ y₁ := by
        have hB5 : 2 ≤ B ^ 5 := by
          have hB2 : 100 ≤ B ^ 2 := by nlinarith only [hB]
          have hB4 : 10000 ≤ B ^ 4 := by nlinarith only [hB2]
          nlinarith only [hB, hB4]
        linarith only [h1.2.1, hB5]
      have hy1PowLe : y₁ ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1Ge1 (by norm_num)
      have hLe1 : (20 * B / 3) * y₁ ^ (-(1 / 3 : ℝ)) ≤ c_rect_hi :=
        (mul_le_of_le_one_right (by positivity) hy1PowLe).trans (le_max_left _ _)
      exact hD2.trans (mul_le_mul_of_nonneg_right hLe1 (sub_nonneg.mpr hy12))
  -- Step 2: Apply `strictSlope_limit_solves_inverseHeight_PDE` on `Ω_rect`, then Pillar 1 at `k = 2`!
  obtain ⟨hCD2Rect, hPDERect, hDyRect⟩ := strictSlope_limit_solves_inverseHeight_PDE
    hL1 (by positivity : 0 ≤ B / 2) hδPos hm hLm hG₀ hH₀ hLim hΩrectOpen hΩrectSub hCrectLoPos hCrectLe hBiLipRect
  -- Uniform `|∂_t² G_inv(t, B⁵)| ≤ M_tt` for all `t ∈ [a_w, b_w]`:
  have hD2tBound (t : ℝ) (ht : t ∈ Icc a_w b_w) :
      ContDiffAt ℝ 2 (fun s => G_inv (s, B ^ 5)) t ∧
      |deriv (deriv (fun s => G_inv (s, B ^ 5))) t| ≤ M_tt := by
    have hBallSub : Metric.closedBall (t, B ^ 5) r_ball ⊆ Ω_rect := fun p hp => by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
      have hp1 : |p.1 - t| ≤ B⁻¹ / 2 := (le_max_left _ _).trans (hp.trans (min_le_left _ _))
      have hp2 : |p.2 - B ^ 5| ≤ B ^ 5 / 4 := (le_max_right _ _).trans (hp.trans (min_le_right _ _))
      have hB5Pos : 0 < B ^ 5 := pow_pos hB0 5
      have hB56 : (5 / 4 : ℝ) * B ^ 5 < B ^ 6 := by nlinarith only [hB, hB5Pos]
      refine ⟨⟨by linarith only [(abs_le.mp hp1).1, ht.1, inv_pos.mpr hB0],
               by linarith only [(abs_le.mp hp1).2, ht.2, inv_pos.mpr hB0]⟩,
              ⟨by linarith only [(abs_le.mp hp2).1, hB5Pos],
               by linarith only [(abs_le.mp hp2).2, hB56]⟩⟩
    have hReg := (hIntReg2 hΩrectOpen hrBallPos hBallSub hCD2Rect hPDERect hDyRect).2
      (t, B ^ 5) (Metric.mem_ball_self (half_pos hrBallPos))
    have hNorm : ‖iteratedFDeriv ℝ 2 G_inv (t, B ^ 5)‖ ≤ M_tt := by
      have hPow : r_ball ^ (1 - ((2 : ℕ) : ℤ)) = r_ball⁻¹ := by
        rw [show (1 - ((2 : ℕ) : ℤ)) = -1 by norm_num, zpow_neg_one]
      rwa [hPow] at hReg
    have hCDAt : ContDiffAt ℝ 2 G_inv (t, B ^ 5) :=
      hCD2Rect.contDiffAt (hΩrectOpen.mem_nhds (hBallSub (Metric.mem_closedBall_self hrBallPos.le)))
    let ι : ℝ → ℝ × ℝ := fun s => (s, B ^ 5)
    have hιCD : ContDiff ℝ 2 ι := contDiff_id.prodMk contDiff_const
    have hCompCD : ContDiffAt ℝ 2 (fun s => G_inv (s, B ^ 5)) t := by
      change ContDiffAt ℝ 2 (G_inv ∘ ι) t
      exact hCDAt.comp t hιCD.contDiffAt
    refine ⟨hCompCD, ?_⟩
    -- Express `deriv (deriv (G_inv ∘ ι)) t` as `iteratedFDeriv ℝ 2 G_inv (t, B^5) ![(1, 0), (1, 0)]`!
    have hD1 : ∀ᶠ s in 𝓝 t, deriv (fun r => G_inv (r, B ^ 5)) s = fderiv ℝ G_inv (s, B ^ 5) (1, 0) := by
      filter_upwards [hιCD.continuous.continuousAt.eventually
        (hΩrectOpen.mem_nhds (hBallSub (Metric.mem_closedBall_self hrBallPos.le)))] with s hs
      have hDiffS : DifferentiableAt ℝ G_inv (s, B ^ 5) :=
        (hCD2Rect.contDiffAt (hΩrectOpen.mem_nhds hs)).differentiableAt (by norm_num)
      have hιD : HasDerivAt ι (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s (B ^ 5))
      exact (hDiffS.hasFDerivAt.comp_hasDerivAt s hιD).deriv
    have hD2Eq : deriv (deriv (fun s => G_inv (s, B ^ 5))) t =
        fderiv ℝ (fun p => fderiv ℝ G_inv p (1, 0)) (t, B ^ 5) (1, 0) := by
      rw [Filter.EventuallyEq.deriv_eq hD1]
      have hDiffF : DifferentiableAt ℝ (fun p => fderiv ℝ G_inv p (1, 0)) (t, B ^ 5) := by
        have hF1 : ContDiffAt ℝ 1 (fderiv ℝ G_inv) (t, B ^ 5) :=
          hCDAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp _ hF1).differentiableAt one_ne_zero
      have hιD : HasDerivAt ι (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t (B ^ 5))
      exact (hDiffF.hasFDerivAt.comp_hasDerivAt t hιD).deriv
    rw [hD2Eq]
    -- Bound `|fderiv (fderiv G_inv · (1, 0)) (t, B^5) (1, 0)| ≤ ‖iteratedFDeriv ℝ 2 G_inv (t, B^5)‖`!
    have hNormEq : ‖fderiv ℝ (fun p => fderiv ℝ G_inv p (1, 0)) (t, B ^ 5) (1, 0)‖ =
        ‖iteratedFDeriv ℝ 2 G_inv (t, B ^ 5) ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))]‖ := by
      have hF1 : DifferentiableAt ℝ (fderiv ℝ G_inv) (t, B ^ 5) :=
        (hCDAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
      have hApply : fderiv ℝ (fun p => fderiv ℝ G_inv p (1, 0)) (t, B ^ 5) (1, 0) =
          (fderiv ℝ (fderiv ℝ G_inv) (t, B ^ 5) (1, 0)) (1, 0) := by
        have hCLM := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, B ^ 5) hF1.hasFDerivAt
        change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ G_inv) (t, B ^ 5) (1, 0) = _
        rw [hCLM.fderiv]; rfl
      rw [hApply, iteratedFDeriv_two_apply]; simp
    have hUnit : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [← Real.norm_eq_abs, hNormEq]
    calc ‖iteratedFDeriv ℝ 2 G_inv (t, B ^ 5) ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))]‖
        ≤ ‖iteratedFDeriv ℝ 2 G_inv (t, B ^ 5)‖ * ∏ i : Fin 2, ‖(![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))] : Fin 2 → ℝ × ℝ) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 G_inv (t, B ^ 5)‖ := by simp [Fin.prod_univ_two, hUnit]
      _ ≤ M_tt := hNorm
  -- Step 3: Verify midpoint convexity of `s ↦ G_inv(s, B^5) - G_wat(s, B^5)` on `[a_w, b_w]`!
  let G_wat (t y : ℝ) : ℝ :=
    Real.sqrt ((A_nat : ℝ) * (b_w - t) * (t - a_w) / (b_w - a_w)) * semicircleLocation (y / (A_nat : ℝ))
  have hConvWall : ∀ s₁ s₂ s : ℝ, s₁ ∈ Icc a_w b_w → s₂ ∈ Icc a_w b_w → s = (s₁ + s₂) / 2 →
      (G_inv (s, B ^ 5) - G_wat s (B ^ 5)) ≤
        ((G_inv (s₁, B ^ 5) - G_wat s₁ (B ^ 5)) + (G_inv (s₂, B ^ 5) - G_wat s₂ (B ^ 5))) / 2 := by
    -- Split into `h₁(s) := G_inv(s, B⁵) + (M_tt / 2) * s²` and `h₂(s) := -(M_tt / 2) * s² - G_wat(s, B⁵)`, both convex on `[a_w, b_w]`!
    let h₁ (s : ℝ) : ℝ := G_inv (s, B ^ 5) + (M_tt / 2) * s ^ 2
    let h₂ (s : ℝ) : ℝ := -(M_tt / 2) * s ^ 2 - G_wat s (B ^ 5)
    have h₁Conv : ConvexOn ℝ (Icc a_w b_w) h₁ := by
      have h1Diff (s : ℝ) (hs : s ∈ Icc a_w b_w) :
          DifferentiableAt ℝ (deriv (fun r => G_inv (r, B ^ 5))) s := by
        have hF1 : ContDiffAt ℝ 1 (fderiv ℝ (fun r => G_inv (r, B ^ 5))) s :=
          (hD2tBound s hs).1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        have hEqD : deriv (fun r => G_inv (r, B ^ 5)) =
            (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ (fun r => G_inv (r, B ^ 5)) :=
          funext fun r => by change deriv _ r = fderiv ℝ _ r 1; rw [fderiv_apply_one_eq_deriv]
        rw [hEqD]
        exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s hF1).differentiableAt one_ne_zero
      refine convexOn_of_deriv2_nonneg (convex_Icc a_w b_w) ?_ ?_ ?_ ?_
      · exact fun s hs => ((hD2tBound s hs).1.continuousAt.add (by fun_prop)).continuousWithinAt
      · exact fun s hs => by
          have hsIcc : s ∈ Icc a_w b_w := interior_subset hs
          exact (((hD2tBound s hsIcc).1.differentiableAt (by norm_num)).add (by fun_prop)).differentiableWithinAt
      · exact fun s hs => by
          have hsIoo : s ∈ Ioo a_w b_w := by rwa [interior_Icc] at hs
          have hsIcc : s ∈ Icc a_w b_w := Ioo_subset_Icc_self hsIoo
          have hEq : deriv h₁ =ᶠ[𝓝 s] fun r => deriv (fun u => G_inv (u, B ^ 5)) r + M_tt * r := by
            filter_upwards [isOpen_Ioo.mem_nhds hsIoo] with r hr
            have hD := ((hD2tBound r (Ioo_subset_Icc_self hr)).1.differentiableAt (by norm_num)).hasDerivAt
            have hQ : HasDerivAt (fun u => (M_tt / 2) * u ^ 2) (M_tt * r) r := by
              convert (hasDerivAt_pow 2 r).const_mul (M_tt / 2) using 1; ring
            exact (hD.add hQ).deriv
          exact (hEq.differentiableAt_iff.mpr ((h1Diff s hsIcc).add (by fun_prop))).differentiableWithinAt
      · intro s hs
        have hsIoo : s ∈ Ioo a_w b_w := by rwa [interior_Icc] at hs
        have hsIcc : s ∈ Icc a_w b_w := Ioo_subset_Icc_self hsIoo
        have hEq : deriv h₁ =ᶠ[𝓝 s] fun r => deriv (fun u => G_inv (u, B ^ 5)) r + M_tt * r := by
          filter_upwards [isOpen_Ioo.mem_nhds hsIoo] with r hr
          have hD := ((hD2tBound r (Ioo_subset_Icc_self hr)).1.differentiableAt (by norm_num)).hasDerivAt
          have hQ : HasDerivAt (fun u => (M_tt / 2) * u ^ 2) (M_tt * r) r := by
            convert (hasDerivAt_pow 2 r).const_mul (M_tt / 2) using 1; ring
          exact (hD.add hQ).deriv
        change 0 ≤ deriv (deriv h₁) s
        rw [hEq.deriv_eq]
        have hL : HasDerivAt (fun r => M_tt * r) M_tt s := by simpa using (hasDerivAt_id s).const_mul M_tt
        have hAddD := (h1Diff s hsIcc).hasDerivAt.add hL
        change 0 ≤ deriv ((deriv fun u => G_inv (u, B ^ 5)) + fun r => M_tt * r) s
        rw [hAddD.deriv]
        linarith only [(abs_le.mp (hD2tBound s hsIcc).2).1]
    have h₂Conv : ConvexOn ℝ (Icc a_w b_w) h₂ := by
      let K_w : ℝ := Real.sqrt ((A_nat : ℝ) / (b_w - a_w)) * semicircleLocation (B ^ 5 / (A_nat : ℝ))
      have hScGe1 : 1 ≤ semicircleLocation (B ^ 5 / (A_nat : ℝ)) := by
        have hAPos : (0 : ℝ) < (A_nat : ℝ) := by exact_mod_cast hA1
        have hLe : B ^ 5 / (A_nat : ℝ) ≤ 1 / 25 := by rw [div_le_div_iff₀ hAPos (by norm_num)]; linarith only [hA25]
        have hAnti := semicircleLocation_strictAntiOn.antitoneOn
          ⟨div_nonneg (by positivity) hAPos.le, hLe.trans (by norm_num)⟩ (by norm_num : (1 / 25 : ℝ) ∈ Icc 0 1) hLe
        exact semicircleLocation_one_div_25_ge_one.trans hAnti
      have hKwPos : 0 < K_w := mul_pos (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hA1) hbaPos)) (by linarith only [hScGe1])
      have hh2Eq (s : ℝ) (hs : s ∈ Icc a_w b_w) : h₂ s = -(M_tt / 2) * s ^ 2 - K_w * Real.sqrt ((b_w - s) * (s - a_w)) := by
        dsimp only [h₂, G_wat, K_w]
        have hEq : (A_nat : ℝ) * (b_w - s) * (s - a_w) / (b_w - a_w) = ((A_nat : ℝ) / (b_w - a_w)) * ((b_w - s) * (s - a_w)) := by ring
        rw [hEq, Real.sqrt_mul (div_nonneg (by positivity) hbaPos.le)]; ring
      have hDeriv1 (s : ℝ) (hs : s ∈ Ioo a_w b_w) :
          HasDerivAt (fun r => -(M_tt / 2) * r ^ 2 - K_w * Real.sqrt ((b_w - r) * (r - a_w)))
            (-M_tt * s - K_w * ((a_w + b_w - 2 * s) / (2 * Real.sqrt ((b_w - s) * (s - a_w))))) s := by
        have hP : 0 < (b_w - s) * (s - a_w) := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)
        have hQ : HasDerivAt (fun r => (b_w - r) * (r - a_w)) (a_w + b_w - 2 * s) s := by
          have h1 : HasDerivAt (fun r => b_w - r) (-1) s := by
            simpa only [Pi.sub_def, id_eq, zero_sub] using!
              (hasDerivAt_const s b_w).sub (hasDerivAt_id s)
          have h2 : HasDerivAt (fun r => r - a_w) 1 s := by
            simpa only [Pi.sub_def, id_eq, sub_zero] using!
              (hasDerivAt_id s).sub (hasDerivAt_const s a_w)
          convert h1.mul h2 using 1; ring
        have hSq := (Real.hasDerivAt_sqrt hP.ne').comp s hQ
        have hQuad : HasDerivAt (fun r => -(M_tt / 2) * r ^ 2) (-M_tt * s) s := by
          convert (hasDerivAt_pow 2 s).const_mul (-(M_tt / 2)) using 1; ring
        convert hQuad.sub (hSq.const_mul K_w) using 1
        · funext r
          simp only [Pi.sub_def, Function.comp_def]
        · field_simp [(Real.sqrt_pos.mpr hP).ne'] <;> ring
      have hDeriv2 (s : ℝ) (hs : s ∈ Ioo a_w b_w) :
          HasDerivAt (fun r => -M_tt * r - K_w * ((a_w + b_w - 2 * r) / (2 * Real.sqrt ((b_w - r) * (r - a_w)))))
            (-M_tt + K_w * ((b_w - a_w) ^ 2 / (4 * ((b_w - s) * (s - a_w)) * Real.sqrt ((b_w - s) * (s - a_w))))) s := by
        have hP : 0 < (b_w - s) * (s - a_w) := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)
        have hSqP : 0 < Real.sqrt ((b_w - s) * (s - a_w)) := Real.sqrt_pos.mpr hP
        have hNum : HasDerivAt (fun r => a_w + b_w - 2 * r) (-2) s := by
          simpa only [Pi.sub_def, id_eq, zero_sub, mul_one] using!
            (hasDerivAt_const s (a_w + b_w)).sub ((hasDerivAt_id s).const_mul 2)
        have hQ : HasDerivAt (fun r => (b_w - r) * (r - a_w)) (a_w + b_w - 2 * s) s := by
          have h1 : HasDerivAt (fun r => b_w - r) (-1) s := by
            simpa only [Pi.sub_def, id_eq, zero_sub] using!
              (hasDerivAt_const s b_w).sub (hasDerivAt_id s)
          have h2 : HasDerivAt (fun r => r - a_w) 1 s := by
            simpa only [Pi.sub_def, id_eq, sub_zero] using!
              (hasDerivAt_id s).sub (hasDerivAt_const s a_w)
          convert h1.mul h2 using 1; ring
        have hDen : HasDerivAt (fun r => 2 * Real.sqrt ((b_w - r) * (r - a_w)))
            ((a_w + b_w - 2 * s) / Real.sqrt ((b_w - s) * (s - a_w))) s := by
          convert ((Real.hasDerivAt_sqrt hP.ne').comp s hQ).const_mul 2 using 1
          · rfl
          · field_simp [hSqP.ne'] <;> ring
        have hDiv := hNum.div hDen (by positivity)
        have hLin : HasDerivAt (fun r => -M_tt * r) (-M_tt) s := by simpa using (hasDerivAt_id s).const_mul (-M_tt)
        convert hLin.sub (hDiv.const_mul K_w) using 1
        have hSqEq : Real.sqrt ((b_w - s) * (s - a_w)) ^ 2 = (b_w - s) * (s - a_w) := Real.sq_sqrt hP.le
        have hDenSq : (2 * Real.sqrt ((b_w - s) * (s - a_w))) ^ 2 = 4 * ((b_w - s) * (s - a_w)) := by
          rw [mul_pow, hSqEq]; ring
        rw [hDenSq]
        generalize hq : Real.sqrt ((b_w - s) * (s - a_w)) = q at hSqEq hSqP ⊢
        field_simp [hP.ne', hSqP.ne']
        ring_nf
        rw [hSqEq]
        ring
      -- Replace `h₂Conv` cleanly by proving convexity of `h₂_alt(s) := -(M_tt/2)*s² - K_w * √((b_w - s)*(s - a_w))`!
      have h₂AltConv : ConvexOn ℝ (Icc a_w b_w) (fun s => -(M_tt / 2) * s ^ 2 - K_w * Real.sqrt ((b_w - s) * (s - a_w))) := by
        refine convexOn_of_deriv2_nonneg (convex_Icc a_w b_w) (by fun_prop) ?_ ?_ ?_
        · intro s hs
          have hsIoo : s ∈ Ioo a_w b_w := by rwa [interior_Icc] at hs
          exact (hDeriv1 s hsIoo).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsIoo : s ∈ Ioo a_w b_w := by rwa [interior_Icc] at hs
          have hEq : deriv (fun r => -(M_tt / 2) * r ^ 2 - K_w * Real.sqrt ((b_w - r) * (r - a_w))) =ᶠ[𝓝 s]
              fun r => -M_tt * r - K_w * ((a_w + b_w - 2 * r) / (2 * Real.sqrt ((b_w - r) * (r - a_w)))) := by
            filter_upwards [isOpen_Ioo.mem_nhds hsIoo] with r hr; exact (hDeriv1 r hr).deriv
          exact (hEq.differentiableAt_iff.mpr (hDeriv2 s hsIoo).differentiableAt).differentiableWithinAt
        · intro s hs
          have hsIoo : s ∈ Ioo a_w b_w := by rwa [interior_Icc] at hs
          have hEq : deriv (fun r => -(M_tt / 2) * r ^ 2 - K_w * Real.sqrt ((b_w - r) * (r - a_w))) =ᶠ[𝓝 s]
              fun r => -M_tt * r - K_w * ((a_w + b_w - 2 * r) / (2 * Real.sqrt ((b_w - r) * (r - a_w)))) := by
            filter_upwards [isOpen_Ioo.mem_nhds hsIoo] with r hr; exact (hDeriv1 r hr).deriv
          change 0 ≤ deriv (deriv (fun r => -(M_tt / 2) * r ^ 2 - K_w * Real.sqrt ((b_w - r) * (r - a_w)))) s
          rw [hEq.deriv_eq, (hDeriv2 s hsIoo).deriv]
          have hP : 0 < (b_w - s) * (s - a_w) := mul_pos (sub_pos.mpr hsIoo.2) (sub_pos.mpr hsIoo.1)
          have hPLe : (b_w - s) * (s - a_w) ≤ (b_w - a_w) ^ 2 / 4 := by
            have : 0 ≤ ((b_w - s) - (s - a_w)) ^ 2 := sq_nonneg _
            nlinarith only [this]
          have hSqLe : Real.sqrt ((b_w - s) * (s - a_w)) ≤ (b_w - a_w) / 2 := by
            calc Real.sqrt ((b_w - s) * (s - a_w)) ≤ Real.sqrt (((b_w - a_w) / 2) ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith only [hPLe])
              _ = (b_w - a_w) / 2 := Real.sqrt_sq (by positivity)
          have hDenLe : 4 * ((b_w - s) * (s - a_w)) * Real.sqrt ((b_w - s) * (s - a_w)) ≤ (b_w - a_w) ^ 3 / 2 := by
            have h1 := mul_le_mul hPLe hSqLe (Real.sqrt_nonneg _) (by positivity)
            nlinarith only [h1]
          have hFracGe : 2 / (b_w - a_w) ≤
              (b_w - a_w) ^ 2 / (4 * ((b_w - s) * (s - a_w)) * Real.sqrt ((b_w - s) * (s - a_w))) := by
            rw [div_le_div_iff₀ hbaPos (by positivity)]
            have hEq3 : 2 * ((b_w - a_w) ^ 3 / 2) = (b_w - a_w) ^ 2 * (b_w - a_w) := by ring
            nlinarith only [hDenLe, hEq3]
          have hbaLt1 : b_w - a_w ≤ 1 := by
            dsimp only [a_w, b_w]; linarith only [inv_pos.mpr hB0]
          have hKwGe : Real.sqrt (A_nat : ℝ) ≤ K_w := by
            dsimp only [K_w]
            have h1 : Real.sqrt (A_nat : ℝ) ≤ Real.sqrt ((A_nat : ℝ) / (b_w - a_w)) :=
              Real.sqrt_le_sqrt (le_div_iff₀ hbaPos |>.mpr (mul_le_of_le_one_right (by positivity) hbaLt1))
            nlinarith only [h1, hScGe1, Real.sqrt_nonneg (A_nat : ℝ)]
          have hProdGe : 2 * Real.sqrt (A_nat : ℝ) ≤
              K_w * ((b_w - a_w) ^ 2 / (4 * ((b_w - s) * (s - a_w)) * Real.sqrt ((b_w - s) * (s - a_w)))) := by
            have h2Ge : 2 ≤ 2 / (b_w - a_w) := by rw [le_div_iff₀ hbaPos]; linarith only [hbaLt1]
            have h1 := mul_le_mul hKwGe (h2Ge.trans hFracGe) (by norm_num) hKwPos.le
            linarith only [h1]
          linarith only [h2SqrtA, hProdGe]
      refine ⟨convex_Icc a_w b_w, fun x hx y hy u v hu hv huv => ?_⟩
      have hMem : u • x + v • y ∈ Icc a_w b_w := convex_Icc a_w b_w hx hy hu hv huv
      rw [hh2Eq _ hMem, hh2Eq _ hx, hh2Eq _ hy]
      exact h₂AltConv.2 hx hy hu hv huv
    intro s₁ s₂ s hs1 hs2 hsMid
    have hSum := h₁Conv.add h₂Conv
    have hMid := hSum.2 hs1 hs2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hEq (r : ℝ) : (h₁ + h₂) r = G_inv (r, B ^ 5) - G_wat r (B ^ 5) := by
      simp only [Pi.add_apply, h₁, h₂]; ring
    simp only [smul_eq_mul] at hMid
    have hsEq : (1 / 2 : ℝ) * s₁ + (1 / 2) * s₂ = s := by linarith only [hsMid]
    rw [hsEq, hEq s, hEq s₁, hEq s₂] at hMid
    linarith only [hMid]
  -- Step 4: Apply `continuum_watermelon_convexWall_gap_comparison` on `[a_w, b_w]` at `w = B⁵`!
  have ha0 : 0 < a_w := by dsimp only [a_w]; positivity
  have habW : a_w < b_w := by linarith only [hbaPos]
  have hb1 : b_w < 1 := by dsimp only [b_w]; linarith only [inv_pos.mpr hB0]
  have hB5Pos : 0 < B ^ 5 := pow_pos hB0 5
  have hB5M : B ^ 5 < M := hB5Half.trans_lt (half_lt_self hM0)
  have hB5A : B ^ 5 < (A_nat : ℝ) := by nlinarith only [hA25, hB5Pos]
  have hδ0Pos : 0 < B ^ 5 / 4 := by positivity
  have hδ0Hi : B ^ 5 + B ^ 5 / 4 < M := by
    have h1 : (5 / 4 : ℝ) * B ^ 5 < B ^ 6 := by nlinarith only [hB, hB5Pos]
    linarith only [h1, hMGe, pow_pos hB0 6]
  have hSubRect : Icc a_w b_w ×ˢ Icc (B ^ 5 - B ^ 5 / 4) (B ^ 5 + B ^ 5 / 4) ⊆ Ω_rect := fun p hp => by
    have h1 : (5 / 4 : ℝ) * B ^ 5 < B ^ 6 := by nlinarith only [hB, hB5Pos]
    exact ⟨⟨by linarith only [hp.1.1, inv_pos.mpr hB0], by linarith only [hp.1.2, inv_pos.mpr hB0]⟩,
           ⟨by linarith only [hp.2.1, hB5Pos], by linarith only [hp.2.2, h1]⟩⟩
  have hGapWat := continuum_watermelon_convexWall_gap_comparison hL1 hm hLm hGProf.1.2.1 hHProf.1.2.1 hLim hSupp
    ha0 habW hb1 hB5Pos hB5M hA1 hB5A hδ0Pos (by linarith only [hB5Pos]) hδ0Hi
    (hCD2Rect.continuousOn.mono hSubRect) hConvWall
  -- Deduce part (1) on `[3 B⁻¹, 1 - 3 B⁻¹] × [0, B⁵]`:
  have hGapInt : ∀ t ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹), ∀ y y' : ℝ, 0 ≤ y → y ≤ y' → y' ≤ B ^ 5 →
      (3 / 2 : ℝ) * c_lo * (y' ^ (2 / 3 : ℝ) - y ^ (2 / 3 : ℝ)) ≤ G_inv (t, y) - G_inv (t, y') ∧
      G_inv (t, y) - G_inv (t, y') ≤ 10 * B * (y' ^ (2 / 3 : ℝ) - y ^ (2 / 3 : ℝ)) := by
    intro t ht y y' hy0 hyy' hy'B5
    have hta : a_w < t := by dsimp only [a_w]; linarith only [ht.1, inv_pos.mpr hB0]
    have htb : t < b_w := by dsimp only [b_w]; linarith only [ht.2, inv_pos.mpr hB0]
    have ht0 : 0 < t := ha0.trans hta
    have ht1 : t < 1 := htb.trans hb1
    have htUVal : (clampUnitTime t : ℝ) = t := clampUnitTime_eq ⟨ht0.le, ht1.le⟩
    have hUpper := hDensLow.1 (clampUnitTime t) (by rw [htUVal]; exact ht0) (by rw [htUVal]; exact ht1)
      y y' hy0 hyy' (hy'B5.trans hB5Half)
    refine ⟨?_, hUpper⟩
    have hPosCase (u : ℝ) (hu0 : 0 < u) (huy' : u ≤ y') :
        (3 / 2 : ℝ) * c_lo * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) ≤ G_inv (t, u) - G_inv (t, y') := by
      have hCmp := hGapWat t hta htb u y' hu0 huy' hy'B5
      have hAPos : (0 : ℝ) < (A_nat : ℝ) := by exact_mod_cast hA1
      have hScGe := semicircleLocation_diff_ge (div_nonneg hu0.le hAPos.le)
        (div_le_div_of_nonneg_right huy' hAPos.le) ((div_le_one hAPos).mpr (hy'B5.trans hB5A.le))
      have hProdGe : B⁻¹ * (1 - 5 * B⁻¹) ≤ (b_w - t) * (t - a_w) := by
        have h1 : B⁻¹ ≤ t - a_w := by dsimp only [a_w]; linarith only [ht.1]
        have h2 : B⁻¹ ≤ b_w - t := by dsimp only [b_w]; linarith only [ht.2]
        have hSum : (b_w - t) + (t - a_w) = 1 - 4 * B⁻¹ := by dsimp only [a_w, b_w]; ring
        have hFact : (b_w - t) * (t - a_w) - B⁻¹ * (1 - 5 * B⁻¹) = ((b_w - t) - B⁻¹) * ((t - a_w) - B⁻¹) := by
          dsimp only [a_w, b_w]; ring
        have hNN : 0 ≤ ((b_w - t) - B⁻¹) * ((t - a_w) - B⁻¹) := mul_nonneg (by linarith only [h2]) (by linarith only [h1])
        linarith only [hFact, hNN]
      have hSqrtGe : Real.sqrt ((A_nat : ℝ) * (B⁻¹ * (1 - 5 * B⁻¹)) / (b_w - a_w)) ≤
          Real.sqrt ((A_nat : ℝ) * (b_w - t) * (t - a_w) / (b_w - a_w)) := by
        apply Real.sqrt_le_sqrt
        rw [mul_assoc (A_nat : ℝ)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hProdGe hAPos.le) hbaPos.le
      have hDiffPow : (y' / (A_nat : ℝ)) ^ (2 / 3 : ℝ) - (u / (A_nat : ℝ)) ^ (2 / 3 : ℝ) =
          (A_nat : ℝ) ^ (-(2 / 3 : ℝ)) * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) := by
        rw [Real.div_rpow (hu0.le.trans huy') hAPos.le, Real.div_rpow hu0.le hAPos.le,
          Real.rpow_neg hAPos.le, ← sub_div, div_eq_inv_mul]
      rw [hDiffPow] at hScGe
      have hDiffNN : 0 ≤ y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ) :=
        sub_nonneg.mpr (Real.rpow_le_rpow hu0.le huy' (by norm_num))
      have hRawLe : (3 / 2 : ℝ) * c_raw * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) ≤ G_wat t u - G_wat t y' := by
        dsimp only [G_wat, c_raw]
        rw [← mul_sub]
        calc (3 / 2 : ℝ) * (Real.sqrt ((A_nat : ℝ) * (B⁻¹ * (1 - 5 * B⁻¹)) / (b_w - a_w)) *
                (Real.pi / (2 * Real.sqrt 2)) * (A_nat : ℝ) ^ (-(2 / 3 : ℝ))) * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ))
            = Real.sqrt ((A_nat : ℝ) * (B⁻¹ * (1 - 5 * B⁻¹)) / (b_w - a_w)) *
                ((3 * Real.pi / (4 * Real.sqrt 2)) * ((A_nat : ℝ) ^ (-(2 / 3 : ℝ)) * (y' ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)))) := by ring
          _ ≤ Real.sqrt ((A_nat : ℝ) * (b_w - t) * (t - a_w) / (b_w - a_w)) *
                (semicircleLocation (u / (A_nat : ℝ)) - semicircleLocation (y' / (A_nat : ℝ))) :=
              mul_le_mul hSqrtGe hScGe (by positivity) (Real.sqrt_nonneg _)
      have hcLoLeRaw : c_lo ≤ c_raw := min_le_left _ _
      have hStep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcLoLeRaw (by norm_num : (0 : ℝ) ≤ 3 / 2)) hDiffNN
      exact hStep.trans (hRawLe.trans hCmp)
    rcases eq_or_lt_of_le hy0 with rfl | hyPos
    · simp only [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), sub_zero]
      rcases eq_or_lt_of_le hyy' with rfl | hy'Pos
      · simp
      · obtain ⟨R_s, _, hSuppRs⟩ := hSupp
        have h0 (u : ℝ) (hu : u ∈ Ioo 0 M) : invertedHeight (ν (clampUnitTime t)) u ≤ invertedHeight (ν (clampUnitTime t)) 0 := by
          haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
          have hRealU : (ν (clampUnitTime t)).real univ = M := by
            rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
          have hNE := (upperTailQuantile_levels_of_compact_support (hSuppRs (clampUnitTime t)) hu.1 (hRealU ▸ hu.2.le)).1
          have hNE0 : {x : ℝ | (ν (clampUnitTime t)).real (Ici x) = 0}.Nonempty := by
            refine ⟨R_s + 1, ?_⟩
            have hZero : (ν (clampUnitTime t)) (Ici (R_s + 1)) = 0 :=
              measure_mono_null (t := (Icc (-R_s) R_s)ᶜ)
                (fun w (hw : R_s + 1 ≤ w) (hIn : w ∈ Icc (-R_s) R_s) => by linarith only [hw, hIn.2])
                (hSuppRs (clampUnitTime t))
            show (ν (clampUnitTime t)).real (Ici (R_s + 1)) = 0
            rw [measureReal_def, hZero, ENNReal.toReal_zero]
          rw [invertedHeight_of_pos _ hu.1,
            show invertedHeight (ν (clampUnitTime t)) 0 = sInf {x : ℝ | (ν (clampUnitTime t)).real (Ici x) = 0} from by
              unfold invertedHeight; exact if_pos rfl]
          refine le_csInf hNE0 fun z hz => csSup_le hNE fun w hw => ?_
          change (ν (clampUnitTime t)).real (Ici z) = 0 at hz
          change u ≤ (ν (clampUnitTime t)).real (Ici w) at hw
          by_contra! hGt
          have hLe : (ν (clampUnitTime t)).real (Ici w) ≤ (ν (clampUnitTime t)).real (Ici z) :=
            measureReal_mono (Ici_subset_Ici.mpr hGt.le) (measure_ne_top _ _)
          rw [hz] at hLe
          exact not_le_of_gt hu.1 (hw.trans hLe)
        let seq (j : ℕ) : ℝ := min (y' / 2) (1 / ((j : ℝ) + 2))
        have hSeq0 : Tendsto seq atTop (𝓝 0) :=
          squeeze_zero (fun j => (lt_min (half_pos hy'Pos) (by positivity)).le) (fun j => min_le_right _ _)
            (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)).congr
              fun j => by simp)
        have hLhsLim : Tendsto (fun j => (3 / 2 : ℝ) * c_lo * (y' ^ (2 / 3 : ℝ) - (seq j) ^ (2 / 3 : ℝ)))
            atTop (𝓝 ((3 / 2 : ℝ) * c_lo * y' ^ (2 / 3 : ℝ))) := by
          have hP := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hSeq0
          rw [Real.zero_rpow (by norm_num)] at hP
          simpa only [Function.comp_def, sub_zero] using!
            tendsto_const_nhds.mul (tendsto_const_nhds.sub hP)
        refine le_of_tendsto hLhsLim (Eventually.of_forall fun j => ?_)
        have hSjPos : 0 < seq j := lt_min (half_pos hy'Pos) (by positivity)
        have hSjLe : seq j ≤ y' := (min_le_left _ _).trans (by linarith only [hy'Pos])
        have hGe := hPosCase (seq j) hSjPos hSjLe
        have hTop := h0 (seq j) ⟨hSjPos, hSjLe.trans_lt (hy'B5.trans_lt hB5M)⟩
        dsimp only [G_inv] at hGe ⊢; linarith only [hGe, hTop]
    · exact hPosCase y hyPos hyy'
  -- Step 5: Deduce `ContDiffOn ℝ 2 G_inv Ω_edge`, PDE, and pointwise `-∂_y G_inv` bounds!
  refine ⟨hGapInt, ?_⟩
  let Ω_edge : Set (ℝ × ℝ) := Ioo (3 * B⁻¹) (1 - 3 * B⁻¹) ×ˢ Ioo 0 (B ^ 5)
  have hSubPDE (y_min : ℝ) (hyMinPos : 0 < y_min) (hyMinLt : y_min < B ^ 5) :
      let Ω_sub := Ioo (3 * B⁻¹) (1 - 3 * B⁻¹) ×ˢ Ioo y_min (B ^ 5)
      ContDiffOn ℝ 2 G_inv Ω_sub ∧ (∀ p ∈ Ω_sub, SatisfiesInverseHeightEquation G_inv p) := by
    intro Ω_sub
    have hOpen : IsOpen Ω_sub := isOpen_Ioo.prod isOpen_Ioo
    have hSub : Ω_sub ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M := fun p hp =>
      ⟨⟨(by positivity : (0 : ℝ) < 3 * B⁻¹).trans hp.1.1, hp.1.2.trans (by linarith only [inv_pos.mpr hB0])⟩,
       ⟨hyMinPos.trans hp.2.1, hp.2.2.trans hB5M⟩⟩
    let c1 : ℝ := c_lo * (B ^ 5) ^ (-(1 / 3 : ℝ))
    let c2 : ℝ := max ((20 * B / 3) * y_min ^ (-(1 / 3 : ℝ))) c1
    have hc1Pos : 0 < c1 := mul_pos hcLoPos (Real.rpow_pos_of_pos hB5Pos _)
    have hBi : ∀ t y₁ y₂ : ℝ, (t, y₁) ∈ Ω_sub → (t, y₂) ∈ Ω_sub → y₁ ≤ y₂ →
        c1 * (y₂ - y₁) ≤ G_inv (t, y₁) - G_inv (t, y₂) ∧ G_inv (t, y₁) - G_inv (t, y₂) ≤ c2 * (y₂ - y₁) := by
      intro t y₁ y₂ h1 h2 hy12
      have hG := hGapInt t ⟨h1.1.1.le, h1.1.2.le⟩ y₁ y₂ (hyMinPos.trans h1.2.1).le hy12 h2.2.2.le
      -- Elementary concavity: `(2/3) * y₂^(-1/3) * (y₂ - y₁) ≤ y₂^(2/3) - y₁^(2/3) ≤ (2/3) * y₁^(-1/3) * (y₂ - y₁)`!
      let u := y₁ ^ (1 / 3 : ℝ); let v := y₂ ^ (1 / 3 : ℝ)
      have hy1P : 0 < y₁ := hyMinPos.trans h1.2.1
      have hy2P : 0 < y₂ := hy1P.trans_le hy12
      have hu0 : 0 < u := Real.rpow_pos_of_pos hy1P _
      have hv0 : 0 < v := Real.rpow_pos_of_pos hy2P _
      have huv : u ≤ v := Real.rpow_le_rpow hy1P.le hy12 (by norm_num)
      have hu3 : u ^ 3 = y₁ := by dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy1P.le]; norm_num
      have hv3 : v ^ 3 = y₂ := by dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy2P.le]; norm_num
      have hu2 : u ^ 2 = y₁ ^ (2 / 3 : ℝ) := by dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy1P.le]; norm_num
      have hv2 : v ^ 2 = y₂ ^ (2 / 3 : ℝ) := by dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy2P.le]; norm_num
      have hLoAlg : 2 * (v ^ 3 - u ^ 3) ≤ 3 * v * (v ^ 2 - u ^ 2) := by
        have hId : 3 * v * (v ^ 2 - u ^ 2) - 2 * (v ^ 3 - u ^ 3) = (v - u) ^ 2 * (v + 2 * u) := by ring
        nlinarith only [hId, mul_nonneg (sq_nonneg (v - u)) (by linarith only [hu0, hv0] : 0 ≤ v + 2 * u)]
      have hHiAlg : 3 * u * (v ^ 2 - u ^ 2) ≤ 2 * (v ^ 3 - u ^ 3) := by
        have hId : 2 * (v ^ 3 - u ^ 3) - 3 * u * (v ^ 2 - u ^ 2) = (v - u) ^ 2 * (2 * v + u) := by ring
        nlinarith only [hId, mul_nonneg (sq_nonneg (v - u)) (by linarith only [hu0, hv0] : 0 ≤ 2 * v + u)]
      have hConcLo : (2 / 3 : ℝ) * y₂ ^ (-(1 / 3 : ℝ)) * (y₂ - y₁) ≤ y₂ ^ (2 / 3 : ℝ) - y₁ ^ (2 / 3 : ℝ) := by
        rw [Real.rpow_neg hy2P.le, show y₂ ^ (1 / 3 : ℝ) = v from rfl, ← hu2, ← hv2, ← hu3, ← hv3]
        have hD := div_le_div_of_nonneg_right hLoAlg (by positivity : (0 : ℝ) ≤ 3 * v)
        have hL : 2 * (v ^ 3 - u ^ 3) / (3 * v) = (2 / 3) * v⁻¹ * (v ^ 3 - u ^ 3) := by field_simp [hv0.ne']
        have hR : 3 * v * (v ^ 2 - u ^ 2) / (3 * v) = v ^ 2 - u ^ 2 := by field_simp [hv0.ne']
        linarith only [hD, hL, hR]
      have hConcHi : y₂ ^ (2 / 3 : ℝ) - y₁ ^ (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * y₁ ^ (-(1 / 3 : ℝ)) * (y₂ - y₁) := by
        rw [Real.rpow_neg hy1P.le, show y₁ ^ (1 / 3 : ℝ) = u from rfl, ← hu2, ← hv2, ← hu3, ← hv3]
        have hD := div_le_div_of_nonneg_right hHiAlg (by positivity : (0 : ℝ) ≤ 3 * u)
        have hL : 3 * u * (v ^ 2 - u ^ 2) / (3 * u) = v ^ 2 - u ^ 2 := by field_simp [hu0.ne']
        have hR : 2 * (v ^ 3 - u ^ 3) / (3 * u) = (2 / 3) * u⁻¹ * (v ^ 3 - u ^ 3) := by field_simp [hu0.ne']
        linarith only [hD, hL, hR]
      have hy2PowGe : (B ^ 5) ^ (-(1 / 3 : ℝ)) ≤ y₂ ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hy2P h2.2.2.le (by norm_num)
      have hy1PowLe : y₁ ^ (-(1 / 3 : ℝ)) ≤ y_min ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hyMinPos h1.2.1.le (by norm_num)
      constructor
      · have h1' := mul_le_mul_of_nonneg_left hConcLo (by positivity : (0 : ℝ) ≤ (3 / 2) * c_lo)
        have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy2PowGe hcLoPos.le) (sub_nonneg.mpr hy12)
        dsimp only [c1]; linarith only [hG.1, h1', h2']
      · have h1' := mul_le_mul_of_nonneg_left hConcHi (by positivity : (0 : ℝ) ≤ 10 * B)
        have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy1PowLe (by positivity : (0 : ℝ) ≤ 20 * B / 3))
          (sub_nonneg.mpr hy12)
        have h3' := mul_le_mul_of_nonneg_right (le_max_left ((20 * B / 3) * y_min ^ (-(1 / 3 : ℝ))) c1) (sub_nonneg.mpr hy12)
        dsimp only [c2]; linarith only [hG.2, h1', h2', h3']
    have hRes := strictSlope_limit_solves_inverseHeight_PDE hL1 (by positivity : 0 ≤ B / 2) hδPos hm hLm
      hG₀ hH₀ hLim hOpen hSub hc1Pos (le_max_right _ _) hBi
    exact ⟨hRes.1, hRes.2.1⟩
  have hCD2Edge : ContDiffOn ℝ 2 G_inv Ω_edge := by
    intro p hp
    have hSub := (hSubPDE (p.2 / 2) (half_pos hp.2.1) ((half_lt_self hp.2.1).trans hp.2.2)).1
    have hMem : p ∈ Ioo (3 * B⁻¹) (1 - 3 * B⁻¹) ×ˢ Ioo (p.2 / 2) (B ^ 5) :=
      ⟨hp.1, ⟨half_lt_self hp.2.1, hp.2.2⟩⟩
    exact (hSub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hMem)).contDiffWithinAt
  have hPDEEdge : ∀ p ∈ Ω_edge, SatisfiesInverseHeightEquation G_inv p := fun p hp =>
    (hSubPDE (p.2 / 2) (half_pos hp.2.1) ((half_lt_self hp.2.1).trans hp.2.2)).2 p
      ⟨hp.1, ⟨half_lt_self hp.2.1, hp.2.2⟩⟩
  refine ⟨hCD2Edge, hPDEEdge, fun t ht y hy => ?_⟩
  -- Differentiate the integrated inequality `(3/2) c_lo (y'^(2/3) - y^(2/3)) ≤ G_inv(t, y) - G_inv(t, y') ≤ 10 B (y'^(2/3) - y^(2/3))`!
  have hDiffAt : DifferentiableAt ℝ G_inv (t, y) :=
    (hCD2Edge.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht, hy⟩)).differentiableAt (by norm_num)
  have hVertDeriv : HasDerivAt (fun r => G_inv (t, r)) (inverseHeightPartialY G_inv (t, y)) y := by
    have hι : HasDerivAt (fun r : ℝ => (t, r)) (0, 1) y := (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    exact hasDerivAt_deriv_iff.mpr (hDiffAt.hasFDerivAt.comp_hasDerivAt y hι).differentiableAt
  have hPowDeriv : HasDerivAt (fun r : ℝ => r ^ (2 / 3 : ℝ)) ((2 / 3 : ℝ) * y ^ (-(1 / 3 : ℝ))) y := by
    convert Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hy.1.ne') using 1
    norm_num
  let seq (j : ℕ) : ℝ := min ((B ^ 5 - y) / 2) (1 / ((j : ℝ) + 2))
  have hSeq0 : Tendsto seq atTop (𝓝 0) :=
    squeeze_zero (fun j => (lt_min (half_pos (sub_pos.mpr hy.2)) (by positivity)).le)
      (fun j => min_le_right _ _)
      (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)).congr
        fun j => by simp)
  have hSeqPos (j : ℕ) : 0 < seq j := lt_min (half_pos (sub_pos.mpr hy.2)) (by positivity)
  have hSeqLim : Tendsto (fun j => y + seq j) atTop (𝓝[≠] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [add_zero] using tendsto_const_nhds.add hSeq0)
      (Eventually.of_forall fun j => ne_of_gt (by linarith only [hSeqPos j]))
  have hLimG : Tendsto (fun j => (G_inv (t, y) - G_inv (t, y + seq j)) / seq j) atTop
      (𝓝 (-inverseHeightPartialY G_inv (t, y))) := by
    have hS := (hasDerivAt_iff_tendsto_slope.mp hVertDeriv).comp hSeqLim
    have hNeg := hS.neg
    refine hNeg.congr fun j => ?_
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]; ring
  have hLimP : Tendsto (fun j => ((y + seq j) ^ (2 / 3 : ℝ) - y ^ (2 / 3 : ℝ)) / seq j) atTop
      (𝓝 ((2 / 3 : ℝ) * y ^ (-(1 / 3 : ℝ)))) := by
    have hS := (hasDerivAt_iff_tendsto_slope.mp hPowDeriv).comp hSeqLim
    refine hS.congr fun j => ?_
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
  constructor
  · have hL := hLimP.const_mul ((3 / 2 : ℝ) * c_lo)
    rw [show (3 / 2 : ℝ) * c_lo * ((2 / 3 : ℝ) * y ^ (-(1 / 3 : ℝ))) = c_lo * y ^ (-(1 / 3 : ℝ)) by ring] at hL
    refine le_of_tendsto_of_tendsto hL hLimG (Eventually.of_forall fun j => ?_)
    have hBnd := (hGapInt t ⟨ht.1.le, ht.2.le⟩ y (y + seq j) hy.1.le (by linarith only [hSeqPos j])
      (by have := min_le_left ((B ^ 5 - y) / 2) (1 / ((j : ℝ) + 2)); linarith only [this, hy.2])).1
    have hD := div_le_div_of_nonneg_right hBnd (hSeqPos j).le
    rwa [mul_div_assoc] at hD
  · have hR := hLimP.const_mul (10 * B)
    rw [show 10 * B * ((2 / 3 : ℝ) * y ^ (-(1 / 3 : ℝ))) = (20 * B / 3) * y ^ (-(1 / 3 : ℝ)) by ring] at hR
    refine le_of_tendsto_of_tendsto hLimG hR (Eventually.of_forall fun j => ?_)
    have hBnd := (hGapInt t ⟨ht.1.le, ht.2.le⟩ y (y + seq j) hy.1.le (by linarith only [hSeqPos j])
      (by have := min_le_left ((B ^ 5 - y) / 2) (1 / ((j : ℝ) + 2)); linarith only [this, hy.2])).2
    have hD := div_le_div_of_nonneg_right hBnd (hSeqPos j).le
    rwa [mul_div_assoc] at hD

end

end AggarwalHuang

