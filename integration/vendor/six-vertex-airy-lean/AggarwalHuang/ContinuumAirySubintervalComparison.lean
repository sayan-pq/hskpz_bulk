import AHMeasureCompat
import AHPortCompat
import AggarwalHuang.ContinuumWatermelonComparison
import AggarwalHuang.AiryCoarseExteriorEnvelope
import AggarwalHuang.TallAiryReferenceBand

/-!
# Continuum Subinterval Airy Comparison (Lemma 8.7) & Proposition 9.6 Part 2

This module establishes:
1. Middle-block resampling upper-crossing comparison against a diffusion-one Brownian Gibbs
   reference law (`midBridge_upperCrossing_le_gibbsReference`), removing the upper wall by
   monotonicity so top outliers outside the empirical tail approximation cannot pollute
   the upper comparison.
2. **Lemma 8.7 Part 2a** (`continuum_airy_subinterval_upper`): subinterval upper comparison
   against any Airy profile `A(t, y) = α + β t + c (b - t)(t - a) - (3π / (4 √c))^(2/3) y^(2/3)`.
3. **Lemma 8.7 Part 2b** (`continuum_airy_subinterval_lower`): subinterval lower comparison
   against any Airy profile using `topBridge_lowerCrossing_le_gibbsReference` at an interior
   probe rank `⌊3 η k⌋₊`.
4. **Proposition 9.6 Part 2** (`tallLimit_prop96_part2`): uniform two-sided concavity and
   Lipschitz bound on the upper edge `γ(t) = G_inv(t, 0)` on `[3 B⁻¹, 1 - 3 B⁻¹]`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology Interval

noncomputable section

/-! ### Part 1: Middle-Block Resampling Upper-Crossing Comparison & Cut-Exterior Helper -/

def midBridgePick {r_shift m' n : ℕ} (h : r_shift + m' + 1 < n) : Fin (m' + 1) ↪ Fin n where
  toFun i := ⟨r_shift + i.val, by omega⟩
  inj' _ _ hij := Fin.ext (by have := congrArg Fin.val hij; dsimp only at this; omega)

def midBridgeLowerIndex {r_shift m' n : ℕ} (h : r_shift + m' + 1 < n) : Fin n :=
  ⟨r_shift + m' + 1, h⟩

def midBridgeUpperIndex {r_shift m' n : ℕ} (hr : 0 < r_shift) (h : r_shift + m' + 1 < n) : Fin n :=
  ⟨r_shift - 1, by omega⟩

private theorem replaceMidBridge_at {r_shift m' n : ℕ} (h : r_shift + m' + 1 < n)
    (p : BridgeFamily n) (z : Block m') {i : Fin n}
    (hlo : r_shift ≤ i.val) (hhi : i.val < r_shift + m' + 1) :
    replaceBridgeSubset (midBridgePick h) p z i = z ⟨i.val - r_shift, by omega⟩ := by
  have hEq : i = midBridgePick h ⟨i.val - r_shift, by omega⟩ := by
    apply Fin.ext
    change i.val = r_shift + (i.val - r_shift)
    omega
  exact (congrArg (replaceBridgeSubset (midBridgePick h) p z) hEq).trans
    (replaceBridgeSubset_at_pick (midBridgePick h) p z ⟨i.val - r_shift, by omega⟩)

private theorem replaceMidBridge_off {r_shift m' n : ℕ} (h : r_shift + m' + 1 < n)
    (p : BridgeFamily n) (z : Block m') {i : Fin n}
    (hoff : i.val < r_shift ∨ r_shift + m' + 1 ≤ i.val) :
    replaceBridgeSubset (midBridgePick h) p z i = p i := by
  apply replaceBridgeSubset_off_pick
  rintro ⟨j, hj⟩
  have hVal : r_shift + j.val = i.val := congrArg Fin.val hj
  have hjLt : j.val < m' + 1 := j.isLt
  omega

private theorem isOpen_unitBridgeAvoidanceEvent_twoWalls {m' : ℕ} (f g : UnitPath) :
    IsOpen (unitBridgeAvoidanceEvent (n := m' + 1) (fun t => (f t : EReal)) (fun t => (g t : EReal))) := by
  have hEq : unitBridgeAvoidanceEvent (n := m' + 1) (fun t => (f t : EReal)) (fun t => (g t : EReal)) =
      (freeBlockOrdered m' ∩ (fun p : Block m' => p (Fin.last m') - f) ⁻¹' {q : UnitPath | ∀ t, 0 < q t}) ∩
        (fun p : Block m' => g - p 0) ⁻¹' {q : UnitPath | ∀ t, 0 < q t} := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨mem_freeBlockOrdered.mpr fun i t => (hp t).1 _ _ (Fin.castSucc_lt_succ (i := i)),
        fun t => sub_pos.mpr (EReal.coe_lt_coe_iff.mp ((hp t).2 (Fin.last m')).1)⟩,
        fun t => sub_pos.mpr (EReal.coe_lt_coe_iff.mp ((hp t).2 0).2)⟩
    · rintro ⟨⟨hO, hL⟩, hU⟩ t
      have hA : StrictAnti (fun i => p i t) :=
        Fin.strictAnti_iff_succ_lt.mpr fun i => mem_freeBlockOrdered.mp hO i t
      refine ⟨fun _ _ hij => hA hij, fun i => ⟨?_, ?_⟩⟩
      · exact EReal.coe_lt_coe_iff.mpr ((sub_pos.mp (hL t)).trans_le (hA.antitone (Fin.le_last i)))
      · exact EReal.coe_lt_coe_iff.mpr ((hA.antitone (Fin.zero_le i)).trans_lt (sub_pos.mp (hU t)))
  rw [hEq]
  exact ((isOpen_freeBlockOrdered m').inter
    (isOpen_positiveUnitPaths.preimage ((continuous_apply (Fin.last m')).sub continuous_const))).inter
    (isOpen_positiveUnitPaths.preimage (continuous_const.sub (continuous_apply 0)))

private theorem replaceMidBridge_avoidance_iff {r_shift m' n : ℕ}
    (hr : 0 < r_shift) (h : r_shift + m' + 1 < n) {p : BridgeFamily n}
    (hp : p ∈ unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) (z : Block m') :
    replaceBridgeSubset (midBridgePick h) p z ∈ unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤) ↔
      z ∈ unitBridgeAvoidanceEvent
        (fun t => (p (midBridgeLowerIndex h) t : EReal))
        (fun t => (p (midBridgeUpperIndex hr h) t : EReal)) := by
  constructor
  · intro hz t
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hlt : midBridgePick h i < midBridgePick h j := by
        change r_shift + i.val < r_shift + j.val
        have : i.val < j.val := hij; omega
      have hh := (hz t).1 (midBridgePick h i) (midBridgePick h j) hlt
      simpa only [replaceBridgeSubset_at_pick] using hh
    · have hlt1 : midBridgePick h i < midBridgeLowerIndex h := by
        change r_shift + i.val < r_shift + m' + 1
        have := i.isLt; omega
      have hlt2 : midBridgeUpperIndex hr h < midBridgePick h i := by
        change r_shift - 1 < r_shift + i.val; omega
      have hLo := (hz t).1 (midBridgePick h i) (midBridgeLowerIndex h) hlt1
      have hHi := (hz t).1 (midBridgeUpperIndex hr h) (midBridgePick h i) hlt2
      rw [replaceBridgeSubset_at_pick, replaceMidBridge_off h p z (Or.inr le_rfl)] at hLo
      rw [replaceBridgeSubset_at_pick, replaceMidBridge_off h p z (Or.inl (by dsimp [midBridgeUpperIndex]; omega))] at hHi
      exact ⟨EReal.coe_lt_coe_iff.mpr hLo, EReal.coe_lt_coe_iff.mpr hHi⟩
  · intro hz t
    refine ⟨fun i j hij => ?_, fun _ => ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩⟩
    by_cases hiLo : r_shift ≤ i.val
    · by_cases hiHi : i.val < r_shift + m' + 1
      · by_cases hjHi : j.val < r_shift + m' + 1
        · rw [replaceMidBridge_at h p z hiLo hiHi,
            replaceMidBridge_at h p z (hiLo.trans hij.le) hjHi]
          exact (hz t).1 ⟨i.val - r_shift, by omega⟩ ⟨j.val - r_shift, by omega⟩
            (by show i.val - r_shift < j.val - r_shift; have : i.val < j.val := hij; omega)
        · rw [replaceMidBridge_at h p z hiLo hiHi,
            replaceMidBridge_off h p z (Or.inr (not_lt.mp hjHi))]
          have hGap : p (midBridgeLowerIndex h) t < z ⟨i.val - r_shift, by omega⟩ t :=
            EReal.coe_lt_coe_iff.mp ((hz t).2 ⟨i.val - r_shift, by omega⟩).1
          by_cases hEq : j.val = r_shift + m' + 1
          · exact (Fin.ext hEq : j = midBridgeLowerIndex h) ▸ hGap
          · have hlt : midBridgeLowerIndex h < j := by
              show (midBridgeLowerIndex h).val < j.val; dsimp only [midBridgeLowerIndex]; omega
            exact ((hp t).1 (midBridgeLowerIndex h) j hlt).trans hGap
      · rw [replaceMidBridge_off h p z (Or.inr (not_lt.mp hiHi)),
          replaceMidBridge_off h p z (Or.inr ((not_lt.mp hiHi).trans hij.le))]
        exact (hp t).1 i j hij
    · have hiLt : i.val < r_shift := not_le.mp hiLo
      by_cases hjLo : r_shift ≤ j.val
      · by_cases hjHi : j.val < r_shift + m' + 1
        · rw [replaceMidBridge_off h p z (Or.inl hiLt), replaceMidBridge_at h p z hjLo hjHi]
          have hGap : z ⟨j.val - r_shift, by omega⟩ t < p (midBridgeUpperIndex hr h) t :=
            EReal.coe_lt_coe_iff.mp ((hz t).2 ⟨j.val - r_shift, by omega⟩).2
          by_cases hEq : i.val = r_shift - 1
          · exact (Fin.ext hEq : i = midBridgeUpperIndex hr h) ▸ hGap
          · have hlt : i < midBridgeUpperIndex hr h := by
              show i.val < (midBridgeUpperIndex hr h).val; dsimp only [midBridgeUpperIndex]; omega
            exact hGap.trans ((hp t).1 i (midBridgeUpperIndex hr h) hlt)
        · rw [replaceMidBridge_off h p z (Or.inl hiLt),
            replaceMidBridge_off h p z (Or.inr (not_lt.mp hjHi))]
          exact (hp t).1 i j hij
      · rw [replaceMidBridge_off h p z (Or.inl hiLt),
          replaceMidBridge_off h p z (Or.inl (not_le.mp hjLo))]
        exact (hp t).1 i j hij

set_option maxHeartbeats 1600000 in
/-- Middle-block upper-crossing comparison against a diffusion-one Brownian Gibbs reference law:
resamples curves `r_shift, ..., r_shift + m'` (`0 < r_shift`, `r_shift + m' + 1 < n`), drops the
upper wall `p (r_shift - 1)` by monotonicity (`normalized_unitBridgeAvoidance_upperCrossing_compare`),
and applies `fixedBridge_upperCrossing_le_gibbsReference`. -/
theorem midBridge_upperCrossing_le_gibbsReference
    {r_shift m' n : ℕ} (hr : 0 < r_shift) (hMid : r_shift + m' + 1 < n)
    {x y : Fin n → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    {ν : Measure Ensemble} (hν : HasBrownianGibbs 1 ν) {a b : ℝ} (hab : a < b)
    {D : Set Ensemble} (hD : MeasurableSet[exteriorSigma 0 m' a b] D)
    (hHalf : (1 : ℝ≥0∞) / 2 ≤ ν D)
    (hX : ∀ Y ∈ D, (fun i => x (midBridgePick hMid i)) ≤ normalizedEndpoint a b 0 a m' Y)
    (hY : ∀ Y ∈ D, (fun i => y (midBridgePick hMid i)) ≤ normalizedEndpoint a b 0 b m' Y)
    {G : Set (BridgeFamily n)} (hG : MeasurableSet G)
    (hWall : ∀ p ∈ G, ∀ Y ∈ D,
      (fun t => (p (midBridgeLowerIndex hMid) t : EReal)) ≤ normalizedFloor a b 0 m' Y)
    (i : Fin (m' + 1)) (g : UnitPath) :
    let P := freeOrderedBridgeMeasure x y
    P {p | ∃ t : UnitTime, g t < p (midBridgePick hMid i) t} ≤ P Gᶜ +
      2 * ν (extractBlock a b 0 m' ⁻¹'
        (normalizeTopBlock a b 0 ⁻¹' (bridgeProfile false i g)ᶜ)) := by
  intro P
  let E := unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤)
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent continuous_const continuous_const
  have hPEq : P = normalizedRestriction (independentUnitBridges x y) E :=
    freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance x y
  haveI : IsProbabilityMeasure P := freeOrderedBridgeMeasure_isProbability hx hy
  let F : Set (BridgeFamily n) := {p | ∃ t : UnitTime, g t < p (midBridgePick hMid i) t}
  have hF : MeasurableSet F := by
    have hEq : F = ⋃ t : UnitTime, {p : BridgeFamily n | g t < p (midBridgePick hMid i) t} := by
      ext p; simp only [F, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun t => isOpen_lt continuous_const
      ((continuous_eval_const t).comp (continuous_apply (midBridgePick hMid i)))).measurableSet
  let K := bridgeSubsetResamplingKernel (midBridgePick hMid)
    (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE
  have hInv : K ∘ₘ P = P := by
    rw [hPEq]; exact bridgeSubsetResamplingKernel_invariant _ _ hE
  let c := 2 * ν (extractBlock a b 0 m' ⁻¹'
    (normalizeTopBlock a b 0 ⁻¹' (bridgeProfile false i g)ᶜ))
  have hAE : ∀ᵐ p ∂P, p ∈ E ∧
      (fun j => p j unitTimeZero) = x ∧ (fun j => p j unitTimeOne) = y := by
    rw [hPEq]
    exact (ae_cond_mem hE).and (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y))
  have hBound : ∀ᵐ p ∂P, K p F ≤ Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) p + c := by
    filter_upwards [hAE] with p hp
    by_cases hpG : p ∈ G
    · rw [indicator_of_notMem (show p ∉ Gᶜ from fun h => h hpG), zero_add]
      let x_m := fun j => x (midBridgePick hMid j)
      let y_m := fun j => y (midBridgePick hMid j)
      let l_p : UnitTime → EReal := fun t => (p (midBridgeLowerIndex hMid) t : EReal)
      let u_p : UnitTime → EReal := fun t => (p (midBridgeUpperIndex hr hMid) t : EReal)
      have hPreE : replaceBridgeSubset (midBridgePick hMid) p ⁻¹' E =
          unitBridgeAvoidanceEvent l_p u_p := Set.ext fun z => replaceMidBridge_avoidance_iff hr hMid hp.1 z
      have hPosTwo : 0 < independentUnitBridges x_m y_m (unitBridgeAvoidanceEvent l_p u_p) := by
        let q : Block m' := fun j => p (midBridgePick hMid j)
        have hQ : q ∈ unitBridgeAvoidanceEvent l_p u_p := by
          intro t
          refine ⟨fun j₁ j₂ hj => (hp.1 t).1 _ _ ?_, fun j => ?_⟩
          · change r_shift + j₁.val < r_shift + j₂.val
            exact Nat.add_lt_add_left hj r_shift
          · refine ⟨EReal.coe_lt_coe_iff.mpr ((hp.1 t).1 _ _ ?_),
              EReal.coe_lt_coe_iff.mpr ((hp.1 t).1 _ _ ?_)⟩
            · change r_shift + j.val < r_shift + m' + 1
              have hj := j.isLt
              omega
            · change r_shift - 1 < r_shift + j.val
              omega
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp
          (isOpen_unitBridgeAvoidanceEvent_twoWalls (p (midBridgeLowerIndex hMid)) (p (midBridgeUpperIndex hr hMid))) q hQ
        have hTube := independentUnitBridges_tube_pos x_m y_m q
          (fun j => congrFun hp.2.1 (midBridgePick hMid j))
          (fun j => congrFun hp.2.2 (midBridgePick hMid j)) hε
        exact hTube.trans_le (measure_mono hBall)
      have hPosTop : 0 < independentUnitBridges x_m y_m (unitBridgeAvoidanceEvent l_p (fun _ => ⊤)) :=
        hPosTwo.trans_le (measure_mono fun z hz t => ⟨(hz t).1, fun j => ⟨((hz t).2 j).1, EReal.coe_lt_top _⟩⟩)
      have hReplace : Measurable (replaceBridgeSubset (midBridgePick hMid) p) :=
        (measurable_replaceBridgeSubset (midBridgePick hMid)).comp
          (measurable_const.prodMk measurable_id)
      have hPreF : replaceBridgeSubset (midBridgePick hMid) p ⁻¹' F = (bridgeProfile false i g)ᶜ := by
        ext z
        simp only [mem_preimage, F, mem_setOf_eq, replaceBridgeSubset_at_pick,
          mem_compl_iff, bridgeProfile, Bool.false_eq_true, ↓reduceIte, not_forall, not_le]
      have hPosNE : (Measure.pi fun j => brownianUnitBridgeFromTo (x_m j) (y_m j))
          (replaceBridgeSubset (midBridgePick hMid) p ⁻¹' E) ≠ 0 :=
        hPreE.symm ▸ hPosTwo.ne'
      change bridgeSubsetResamplingKernel (midBridgePick hMid)
        (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE p F ≤ c
      have hK := bridgeSubsetResamplingKernel_apply (midBridgePick hMid)
        (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE p hPosNE
      rw [hK, hPreE, Measure.map_apply hReplace hF, hPreF]
      have hDropTop := normalized_unitBridgeAvoidance_upperCrossing_compare
        (a := x_m) (a' := x_m) (b := y_m) (b' := y_m) le_rfl le_rfl
        (continuous_coe_real_ereal.comp (p (midBridgeLowerIndex hMid)).continuous)
        (continuous_coe_real_ereal.comp (p (midBridgeLowerIndex hMid)).continuous)
        (continuous_coe_real_ereal.comp (p (midBridgeUpperIndex hr hMid)).continuous)
        continuous_const le_rfl (fun _ => le_top) hPosTwo hPosTop i g
      have hGibbs := fixedBridge_upperCrossing_le_gibbsReference hν hab m' x_m y_m l_p
        (continuous_coe_real_ereal.comp (p (midBridgeLowerIndex hMid)).continuous)
        hPosTop hD hHalf hX hY (fun Y hYD => hWall p hpG Y hYD) i g
      exact hDropTop.trans hGibbs
    · rw [indicator_of_mem (show p ∈ Gᶜ from hpG)]
      exact (prob_le_one (μ := K p)).trans le_self_add
  rw [← invariantKernel_event_integral P K hInv hF]
  refine (lintegral_mono_ae hBound).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator hG.compl),
    lintegral_indicator hG.compl, lintegral_const, lintegral_const,
    Measure.restrict_apply_univ, measure_univ, mul_one, one_mul]

/-- Time-cut extraction on `[a, b] ⊆ [0, 1]`: produces deterministic strictly decreasing
endpoints `(a_o, b_o)` whose rescaled bridge puts probability `> 7/8` on `scaleBridgeFamily c_d ⁻¹' E_int`,
and certifies that `scaleBridgeFamily c_d` applied to `(a_o, b_o)` belongs to the endpoint slice of `E_int`. -/
private theorem exists_cutBridge_good_exterior {n : ℕ}
    {x y : Fin n → ℝ} {a b : UnitTime} (hab : a < b)
    {E_int : Set (BridgeFamily n)} (hEintM : MeasurableSet E_int)
    (hProb : ENNReal.ofReal (7 / 8 : ℝ) <
      freeOrderedBridgeMeasure x y (bridgeFamilyInterior a b hab.le ⁻¹' E_int)) :
    let c_d := Real.sqrt ((b : ℝ) - (a : ℝ))
    ∃ (a_o b_o : Fin n → ℝ) (p_end : BridgeFamily n),
      StrictAnti a_o ∧ StrictAnti b_o ∧
      scaleBridgeFamily c_d p_end ∈ E_int ∧
      (fun j => p_end j unitTimeZero) = a_o ∧ (fun j => p_end j unitTimeOne) = b_o ∧
      ENNReal.ofReal (7 / 8 : ℝ) <
        freeOrderedBridgeMeasure a_o b_o (scaleBridgeFamily c_d ⁻¹' E_int) := by
  intro c_d
  have hcdPos : 0 < c_d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hExistsO : ∃ o : ExteriorBridgeFamily n,
      StrictAnti (exteriorLeftEndpoint o) ∧ StrictAnti (exteriorRightEndpoint o) ∧
      ENNReal.ofReal (7 / 8 : ℝ) <
        freeOrderedBridgeMeasure (segmentEndpointNormalizer c_d o) (segmentRightEndpointNormalizer c_d o)
          (scaleBridgeFamily c_d ⁻¹' E_int) := by
    by_contra! hNone
    have hCutLe := avoidingUnitBridge_cut_event_le_of_ae x y hab (l := fun _ => ⊥) continuous_const
      (MeasurableSet.univ.prod hEintM) (q := ENNReal.ofReal (7 / 8 : ℝ))
      (Eventually.of_forall fun o hoExt _ => by
        have hSec : {p | (o, p) ∈ (univ : Set (ExteriorBridgeFamily n)) ×ˢ E_int} = E_int := by ext p; simp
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
  -- Extract a single `p_end ∈ scaleBridgeFamily c_d ⁻¹' E_int` matching `(a_o, b_o)`!
  let Q := freeOrderedBridgeMeasure a_o b_o
  let T_end : Set (BridgeFamily n) := {p | (fun j => p j unitTimeZero) = a_o ∧ (fun j => p j unitTimeOne) = b_o}
  have hAE : ∀ᵐ p ∂Q, p ∈ T_end := by
    dsimp only [Q]
    rw [freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance]
    exact cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae a_o b_o)
  have hPos : 0 < Q (scaleBridgeFamily c_d ⁻¹' E_int) :=
    (ENNReal.ofReal_pos.mpr (by norm_num)).trans hProbO
  have hPosInter : 0 < Q ((scaleBridgeFamily c_d ⁻¹' E_int) ∩ T_end) := by
    have hZero : Q T_endᶜ = 0 := ae_iff.mp hAE
    have hSub : scaleBridgeFamily c_d ⁻¹' E_int ⊆ ((scaleBridgeFamily c_d ⁻¹' E_int) ∩ T_end) ∪ T_endᶜ := fun p hp =>
      if hpT : p ∈ T_end then Or.inl ⟨hp, hpT⟩ else Or.inr hpT
    have hLe : Q (scaleBridgeFamily c_d ⁻¹' E_int) ≤ Q ((scaleBridgeFamily c_d ⁻¹' E_int) ∩ T_end) + Q T_endᶜ :=
      (measure_mono hSub).trans (measure_union_le _ _)
    rw [hZero, add_zero] at hLe
    exact hPos.trans_le hLe
  obtain ⟨p_end, hpS, hpZ, hpO⟩ := nonempty_of_measure_ne_zero hPosInter.ne'
  exact ⟨a_o, b_o, p_end, haoA, hboA, hpS, hpZ, hpO, hProbO⟩

/-! ### Part 2: Exact Subinterval Airy Profile & Reference Scaling Identity -/

/-- The limiting Airy profile on `[a, b]` with curvature `c > 0` and affine part `α + β t`:
`A(t, y) = α + β t + c (b - t)(t - a) - (3π / (4 √c))^(2/3) y^(2/3)`. -/
def airySubintervalProfile (a b α β c t y : ℝ) : ℝ :=
  α + β * t + c * (b - t) * (t - a) -
    (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ) * y ^ (2 / 3 : ℝ)

/-- Exact subadditivity `(u + v)^(2/3) - u^(2/3) ≤ v^(2/3)` for `u, v ≥ 0`. -/
private lemma rpow_two_thirds_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ (2 / 3 : ℝ) - u ^ (2 / 3 : ℝ) ≤ v ^ (2 / 3 : ℝ) := by
  suffices h : (u + v) ^ (2 / 3 : ℝ) ≤ u ^ (2 / 3 : ℝ) + v ^ (2 / 3 : ℝ) by linarith only [h]
  have hNN : 0 ≤ u ^ (2 / 3 : ℝ) + v ^ (2 / 3 : ℝ) :=
    add_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _)
  have hCub : ((u + v) ^ (2 / 3 : ℝ)) ^ 3 ≤ (u ^ (2 / 3 : ℝ) + v ^ (2 / 3 : ℝ)) ^ 3 := by
    have hL : ((u + v) ^ (2 / 3 : ℝ)) ^ 3 = (u + v) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg hu hv),
        show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    let a := u ^ (1 / 3 : ℝ); let b := v ^ (1 / 3 : ℝ)
    have ha0 : 0 ≤ a := Real.rpow_nonneg hu _
    have hb0 : 0 ≤ b := Real.rpow_nonneg hv _
    have ha2 : a ^ 2 = u ^ (2 / 3 : ℝ) := by dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
    have hb2 : b ^ 2 = v ^ (2 / 3 : ℝ) := by dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
    have ha3 : a ^ 3 = u := by dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
    have hb3 : b ^ 3 = v := by dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
    rw [hL, ← ha2, ← hb2, ← ha3, ← hb3]
    have hDiff : (a ^ 2 + b ^ 2) ^ 3 - (a ^ 3 + b ^ 3) ^ 2 =
        a ^ 2 * b ^ 2 * (3 * (a - b) ^ 2 + 4 * a * b) := by ring
    have hPos : 0 ≤ a ^ 2 * b ^ 2 * (3 * (a - b) ^ 2 + 4 * a * b) := by positivity
    linarith only [hDiff, hPos]
  by_contra! hGt
  have h1 := pow_lt_pow_left₀ hGt hNN (by norm_num : 3 ≠ 0)
  linarith only [h1, hCub]

/-- Exact algebraic matching between an affine-shifted diffusion-one Airy reference height on
`[-L_Ai / 2, L_Ai / 2]` (with `L_Ai = (√2 * c)^(2/3) * (b - a) * k^(1/3)`) and the normalized
subinterval Airy profile `airySubintervalProfile a b α β c (a + (b - a) u) ((j + 1) / k)`. -/
private lemma airyReferenceHeight_subinterval_eq {a b α β c sh : ℝ} {k : ℕ}
    (hab : a < b) (hc : 0 < c) (hk : 0 < k) (j : ℕ) (u : UnitTime) :
    let d := b - a
    let L_Ai := (Real.sqrt 2 * c) ^ (2 / 3 : ℝ) * d * onScaleTime k
    let a_Ai := -(L_Ai / 2)
    let b_Ai := L_Ai / 2
    let slope := β * tallBridgeHeightScale k * Real.sqrt d / Real.sqrt L_Ai
    let intercept := Real.sqrt L_Ai * (tallBridgeHeightScale k / Real.sqrt d) *
      (α + β * ((a + b) / 2) + c * (d / 2) ^ 2 + sh)
    let s := physicalTime a_Ai b_Ai u
    (airyReferenceHeight j s + (slope * s + intercept)) / Real.sqrt L_Ai =
      (airySubintervalProfile a b α β c (a + d * (u : ℝ)) (((j : ℝ) + 1) / (k : ℝ)) + sh) /
        Real.sqrt d * tallBridgeHeightScale k := by
  intro d L_Ai a_Ai b_Ai slope intercept s
  have hd : 0 < d := sub_pos.mpr hab
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hOnPos : 0 < onScaleTime k := Real.rpow_pos_of_pos hkPos _
  have hLpos : 0 < L_Ai := by dsimp only [L_Ai]; positivity
  have hSqL : 0 < Real.sqrt L_Ai := Real.sqrt_pos.mpr hLpos
  have hSqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hSq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsEq : s = L_Ai * ((u : ℝ) - 1 / 2) := by
    dsimp only [s, a_Ai, b_Ai]; rw [physicalTime_apply]; ring
  have hSqK : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hk
  -- 1. Quadratic term identity: `L_Ai^2 / (√2 * √L_Ai) = c * d^2 / √d * √k`!
  have hL32 : L_Ai ^ (3 / 2 : ℝ) = Real.sqrt 2 * c * (d * Real.sqrt d) * tallBridgeHeightScale k := by
    rw [hSqK]
    have hOn0 : (0 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hkPos.le _
    dsimp only [L_Ai, onScaleTime]
    rw [Real.mul_rpow (by positivity) hOn0, Real.mul_rpow (by positivity) hd.le,
      ← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_mul hkPos.le, show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hd32 : d ^ (3 / 2 : ℝ) = d * d ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add hd, Real.rpow_one]
    rw [hd32, Real.sqrt_eq_rpow d, Real.sqrt_eq_rpow (k : ℝ)]
  have hQuad : -(s ^ 2 / Real.sqrt 2) / Real.sqrt L_Ai =
      -(c * d ^ 2 * ((u : ℝ) - 1 / 2) ^ 2) / Real.sqrt d * tallBridgeHeightScale k := by
    have hLPow : L_Ai ^ 2 / Real.sqrt L_Ai = L_Ai ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show L_Ai ^ 2 = L_Ai ^ (3 / 2 : ℝ) * L_Ai ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_add hLpos, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast],
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hLpos _).ne']
    have hDsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
    rw [hsEq, mul_pow]
    calc -(L_Ai ^ 2 * ((u : ℝ) - 1 / 2) ^ 2 / Real.sqrt 2) / Real.sqrt L_Ai
        = -(L_Ai ^ 2 / Real.sqrt L_Ai) / Real.sqrt 2 * ((u : ℝ) - 1 / 2) ^ 2 := by ring
      _ = -(Real.sqrt 2 * c * (d * Real.sqrt d) * tallBridgeHeightScale k) / Real.sqrt 2 * ((u : ℝ) - 1 / 2) ^ 2 := by
            rw [hLPow, hL32]
      _ = -(c * (d * (Real.sqrt d * Real.sqrt d)) * ((u : ℝ) - 1 / 2) ^ 2) / Real.sqrt d * tallBridgeHeightScale k := by
            field_simp [hSq2.ne', hSqd.ne']
      _ = -(c * d ^ 2 * ((u : ℝ) - 1 / 2) ^ 2) / Real.sqrt d * tallBridgeHeightScale k := by
            rw [hDsq]; ring
  -- 2. Rank `(j + 1)^(2/3)` term identity:
  have hRank : (2 : ℝ) ^ (-(7 / 6 : ℝ)) * (3 * Real.pi) ^ (2 / 3 : ℝ) * ((j : ℝ) + 1) ^ (2 / 3 : ℝ) / Real.sqrt L_Ai =
      (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ) * (((j : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) /
        Real.sqrt d * tallBridgeHeightScale k := by
    have hSqLEq : Real.sqrt L_Ai = (2 : ℝ) ^ (1 / 6 : ℝ) * c ^ (1 / 3 : ℝ) * Real.sqrt d * (k : ℝ) ^ (1 / 6 : ℝ) := by
      have hOn0 : (0 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hkPos.le _
      dsimp only [L_Ai, onScaleTime]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hOn0, Real.mul_rpow (by positivity) hd.le,
        ← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num,
        Real.mul_rpow hSq2.le hc.le, Real.sqrt_eq_rpow (2 : ℝ), ← Real.rpow_mul two_pos.le,
        show (1 / 2 : ℝ) * (1 / 3) = 1 / 6 by norm_num,
        ← Real.rpow_mul hkPos.le, show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num, Real.sqrt_eq_rpow]
    have h4c : (4 * Real.sqrt c) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg c), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hc.le, show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      norm_num
    have h2Exp : (2 : ℝ) ^ (-(7 / 6 : ℝ)) / (2 : ℝ) ^ (1 / 6 : ℝ) = ((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub two_pos, ← Real.rpow_neg two_pos.le]; norm_num
    have hkExp : tallBridgeHeightScale k / (k : ℝ) ^ (2 / 3 : ℝ) = ((k : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
      rw [hSqK, Real.sqrt_eq_rpow, ← Real.rpow_sub hkPos, ← Real.rpow_neg hkPos.le]; norm_num
    rw [Real.div_rpow (by positivity) (by positivity), h4c,
      Real.div_rpow (by positivity) hkPos.le, hSqLEq]
    have h1 : (2 : ℝ) ^ (-(7 / 6 : ℝ)) * (3 * Real.pi) ^ (2 / 3 : ℝ) * ((j : ℝ) + 1) ^ (2 / 3 : ℝ) /
        ((2 : ℝ) ^ (1 / 6 : ℝ) * c ^ (1 / 3 : ℝ) * Real.sqrt d * (k : ℝ) ^ (1 / 6 : ℝ)) =
        ((2 : ℝ) ^ (-(7 / 6 : ℝ)) / (2 : ℝ) ^ (1 / 6 : ℝ)) * ((k : ℝ) ^ (1 / 6 : ℝ))⁻¹ *
        ((3 * Real.pi) ^ (2 / 3 : ℝ) * ((j : ℝ) + 1) ^ (2 / 3 : ℝ) / (c ^ (1 / 3 : ℝ) * Real.sqrt d)) := by
      field_simp [hSqd.ne', (Real.rpow_pos_of_pos two_pos (1 / 6 : ℝ)).ne',
        (Real.rpow_pos_of_pos hc (1 / 3 : ℝ)).ne', (Real.rpow_pos_of_pos hkPos (1 / 6 : ℝ)).ne']
    have h2 : (3 * Real.pi) ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (4 / 3 : ℝ) * c ^ (1 / 3 : ℝ)) *
        (((j : ℝ) + 1) ^ (2 / 3 : ℝ) / (k : ℝ) ^ (2 / 3 : ℝ)) / Real.sqrt d * tallBridgeHeightScale k =
        ((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹ * (tallBridgeHeightScale k / (k : ℝ) ^ (2 / 3 : ℝ)) *
        ((3 * Real.pi) ^ (2 / 3 : ℝ) * ((j : ℝ) + 1) ^ (2 / 3 : ℝ) / (c ^ (1 / 3 : ℝ) * Real.sqrt d)) := by
      field_simp [hSqd.ne', (Real.rpow_pos_of_pos two_pos (4 / 3 : ℝ)).ne',
        (Real.rpow_pos_of_pos hc (1 / 3 : ℝ)).ne', (Real.rpow_pos_of_pos hkPos (2 / 3 : ℝ)).ne']
    rw [h1, h2, h2Exp, hkExp]
  -- 3. Combine affine + quadratic + rank parts!
  have hAff : (slope * s + intercept) / Real.sqrt L_Ai =
      (α + β * (a + d * (u : ℝ)) + c * (d / 2) ^ 2 + sh) / Real.sqrt d * tallBridgeHeightScale k := by
    have hSqL2 : Real.sqrt L_Ai * Real.sqrt L_Ai = L_Ai := Real.mul_self_sqrt hLpos.le
    have hSqd2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
    dsimp only [slope, intercept]
    rw [hsEq]
    have hT1 : β * tallBridgeHeightScale k * Real.sqrt d / Real.sqrt L_Ai * (L_Ai * ((u : ℝ) - 1 / 2)) / Real.sqrt L_Ai =
        β * d * ((u : ℝ) - 1 / 2) / Real.sqrt d * tallBridgeHeightScale k := by
      have hStep : β * tallBridgeHeightScale k * Real.sqrt d / Real.sqrt L_Ai * (L_Ai * ((u : ℝ) - 1 / 2)) / Real.sqrt L_Ai =
          β * tallBridgeHeightScale k * (Real.sqrt d * Real.sqrt d) * ((u : ℝ) - 1 / 2) * (L_Ai / (Real.sqrt L_Ai * Real.sqrt L_Ai)) / Real.sqrt d := by
        field_simp [hSqL.ne', hSqd.ne']
      rw [hStep, hSqL2, hSqd2, div_self hLpos.ne']; ring
    have hT2 : Real.sqrt L_Ai * (tallBridgeHeightScale k / Real.sqrt d) *
        (α + β * ((a + b) / 2) + c * (d / 2) ^ 2 + sh) / Real.sqrt L_Ai =
        (α + β * ((a + b) / 2) + c * (d / 2) ^ 2 + sh) / Real.sqrt d * tallBridgeHeightScale k := by
      field_simp [hSqL.ne', hSqd.ne']
    rw [add_div, hT1, hT2]
    dsimp only [d]; ring
  have hParab : c * (d / 2) ^ 2 - c * d ^ 2 * ((u : ℝ) - 1 / 2) ^ 2 =
      c * (b - (a + d * (u : ℝ))) * ((a + d * (u : ℝ)) - a) := by
    dsimp only [d]; ring
  unfold airyReferenceHeight airySubintervalProfile
  rw [add_div, sub_div, hQuad, hRank, hAff]
  rw [show -(c * d ^ 2 * ((u : ℝ) - 1 / 2) ^ 2) / Real.sqrt d * tallBridgeHeightScale k -
      (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ) * (((j : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) /
        Real.sqrt d * tallBridgeHeightScale k +
      (α + β * (a + d * (u : ℝ)) + c * (d / 2) ^ 2 + sh) / Real.sqrt d * tallBridgeHeightScale k =
      (α + β * (a + d * (u : ℝ)) + (c * (d / 2) ^ 2 - c * d ^ 2 * ((u : ℝ) - 1 / 2) ^ 2) -
        (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ) * (((j : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) + sh) /
        Real.sqrt d * tallBridgeHeightScale k by ring, hParab]

/-- Helper: `(log k)^2 / (C_sc * k^(2/3)) → 0` as `k → ∞`. -/
private lemma tendsto_log_sq_div_airyScale (C_sc : ℝ) :
    Tendsto (fun k : ℕ => (Real.log (k : ℝ)) ^ 2 / (C_sc * (k : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 0) := by
  have hLog : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3) |>.tendsto_div_nhds_zero
  have hSq : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 3 : ℝ)) ^ 2 / C_sc) atTop (𝓝 0) := by
    simpa only [sq, zero_mul, zero_div] using (hLog.pow 2).div_const C_sc
  refine (hSq.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [Function.comp_apply, div_pow, div_div, mul_comm C_sc]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hkPos.le]; norm_num

/-! ### Part 3: Lemma 8.7 Part 2a & Part 2b (Continuum Airy Subinterval Comparisons) -/

set_option maxHeartbeats 1200000 in
/-- **Lemma 8.7 Part 2a (`continuum_airy_subinterval_upper`)**:
Let `ν` be a tall fixed-bridge limit of mass `M = L^(3/2) = m` with compact support and
`2/3`-Hölder vertical modulus `G_inv(s, y₁) - G_inv(s, y₂) ≤ K_m * (y₂^(2/3) - y₁^(2/3))`
on `[a, b] × [0, w]`. If `G_inv(t, y) ≤ A(t, y)` on `{a, b} × [0, w]` and `[a, b] × {w}`,
then `G_inv(t, 0) ≤ A(t, 0)` for every `t ∈ [a, b]`. -/
theorem continuum_airy_subinterval_upper
    {L K_m : ℝ} {m : ℕ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hGAnti : AntitoneOn G (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hHAnti : AntitoneOn H (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hLim : IsTallFixedBridgeLimit L G H ν)
    (hSupp : ∃ R > 0, ∀ t : UnitTime, (ν t) (Icc (-R) R)ᶜ = 0)
    {a b w α β c : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hw0 : 0 < w) (hwM : w < L ^ (3 / 2 : ℝ)) (hc : 0 < c) (hKm : 0 ≤ K_m)
    (hMod : ∀ s ∈ Icc a b, ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ w →
      invertedHeight (ν (clampUnitTime s)) y₁ - invertedHeight (ν (clampUnitTime s)) y₂ ≤
        K_m * (y₂ ^ (2 / 3 : ℝ) - y₁ ^ (2 / 3 : ℝ)))
    (hLeft : ∀ y ∈ Icc 0 w,
      invertedHeight (ν (clampUnitTime a)) y ≤ airySubintervalProfile a b α β c a y)
    (hRight : ∀ y ∈ Icc 0 w,
      invertedHeight (ν (clampUnitTime b)) y ≤ airySubintervalProfile a b α β c b y)
    (hFloor : ∀ s ∈ Icc a b,
      invertedHeight (ν (clampUnitTime s)) w ≤ airySubintervalProfile a b α β c s w) :
    ∀ t ∈ Icc a b,
      invertedHeight (ν (clampUnitTime t)) 0 ≤ airySubintervalProfile a b α β c t 0 := by
  intro t htIcc
  rcases eq_or_lt_of_le htIcc.1 with rfl | hta
  · exact hLeft 0 ⟨le_rfl, hw0.le⟩
  rcases eq_or_lt_of_le htIcc.2 with rfl | htb
  · exact hRight 0 ⟨le_rfl, hw0.le⟩
  let M := L ^ (3 / 2 : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let c_d := Real.sqrt d
  have hcdPos : 0 < c_d := Real.sqrt_pos.mpr hd
  let aU : UnitTime := ⟨a, ha0.le, (hab.trans hb1).le⟩
  let bU : UnitTime := ⟨b, (ha0.trans hab).le, hb1.le⟩
  have habU : aU < bU := hab
  let u_t : UnitTime := ⟨(t - a) / d, div_nonneg (sub_nonneg.mpr hta.le) hd.le,
    (div_le_one hd).mpr (by dsimp only [d]; linarith only [htb])⟩
  have hCutUt : (bridgeCutTime aU bU habU.le u_t : ℝ) = t := by
    rw [bridgeCutTime_coe]; change a + d * ((t - a) / d) = t; rw [mul_div_cancel₀ _ hd.ne']; ring
  have hClampCut (u : UnitTime) : clampUnitTime (bridgeCutTime aU bU habU.le u : ℝ) =
      bridgeCutTime aU bU habU.le u :=
    Subtype.ext (clampUnitTime_eq (bridgeCutTime aU bU habU.le u).2)
  have hClampT : clampUnitTime t = bridgeCutTime aU bU habU.le u_t := by rw [← hCutUt]; exact hClampCut u_t
  have hCutIn (u : UnitTime) : (bridgeCutTime aU bU habU.le u : ℝ) ∈ Icc a b := by
    rw [bridgeCutTime_coe]; exact ⟨by change a ≤ a + d * (u : ℝ); nlinarith only [hd, u.2.1],
      by change a + d * (u : ℝ) ≤ b; dsimp only [d]; nlinarith only [hd, u.2.2]⟩
  obtain ⟨R_s, _, hSuppAll⟩ := hSupp
  have hNuFin (s : UnitTime) : ν s univ ≠ ∞ := by rw [hLim.total]; exact ENNReal.ofReal_ne_top
  obtain ⟨A_law, hA_stat, hA_gibbs⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  obtain ⟨c_ai, hcAiPos, hBandExp⟩ := eventually_tallAiryReferenceBand_exponential hA_stat hA_gibbs
  -- Suffices to show `G_inv(t, 0) ≤ A(t, 0) + 4 * ε` for every `ε > 0`!
  suffices hEps : ∀ ε > (0 : ℝ),
      invertedHeight (ν (clampUnitTime t)) 0 ≤ airySubintervalProfile a b α β c t 0 + 4 * ε by
    let seq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have hLimR : Tendsto (fun j => airySubintervalProfile a b α β c t 0 + 4 * seq j) atTop
        (𝓝 (airySubintervalProfile a b α β c t 0)) := by
      have hDiv0 : Tendsto seq atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun j => by simp [seq]
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hDiv0.const_mul 4)
    exact ge_of_tendsto hLimR (Eventually.of_forall fun j => hEps (seq j) (by positivity))
  intro ε hε
  let η : ℝ := min (min (ε / 16) (w / 16))
    (min ((ε / (8 * (K_m + 1))) ^ (3 / 2 : ℝ) / 8) ((M - w) / 8))
  have hηPos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (div_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num)) (div_pos (sub_pos.mpr hwM) (by norm_num)))
  have hη_ε : η ≤ ε / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_w : η ≤ w / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_M : η ≤ (M - w) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hMod6η : K_m * (6 * η) ^ (2 / 3 : ℝ) ≤ ε / 4 := by
    have h1 : 6 * η ≤ (ε / (8 * (K_m + 1))) ^ (3 / 2 : ℝ) := by
      have h2 : η ≤ (ε / (8 * (K_m + 1))) ^ (3 / 2 : ℝ) / 8 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith only [h2, hηPos]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at h2
    have h3 : K_m * (ε / (8 * (K_m + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hε, hKm]
    exact (mul_le_mul_of_nonneg_left h2 hKm).trans (by linarith only [h3, hε])
  let P_nat : ℕ := m + 2
  let D_ai : ℝ := (Real.sqrt 2 * c) ^ (2 / 3 : ℝ) * d / 2
  have hDaiPos : 0 < D_ai := by dsimp only [D_ai]; positivity
  let C_sc : ℝ := (Real.sqrt 2 * c) ^ (1 / 3 : ℝ) * c_d
  have hCscPos : 0 < C_sc := by dsimp only [C_sc]; positivity
  have hConvNu := hLim.converges η hηPos (1 / 16) (by norm_num)
  have hBandEv := hBandExp P_nat hDaiPos.le
  have hExpSmall : Tendsto (fun k : ℕ => Real.exp (-c_ai * (Real.log (k : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => -c_ai * (Real.log (k : ℝ)) ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcAiPos)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact Real.tendsto_exp_atBot.comp h1
  obtain ⟨k, hk0, h4kRaw, hErrSmall, hBandSmall, hConvK, hBandK⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually (gt_mem_nhds hηPos)).and
        (((tendsto_log_sq_div_airyScale C_sc).eventually (gt_mem_nhds (show 0 < ε / (8 * c_d) by positivity))).and
          ((hExpSmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))).and
            (hConvNu.and hBandEv))))).exists
  let n := m * k
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hSqKPos : 0 < tallBridgeHeightScale k := tallBridgeHeightScale_pos hk0
  have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
  have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
  have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkPos.ne').mpr hnEq
  have h4k : 4 < η * (k : ℝ) := (div_lt_iff₀ hkPos).mp h4kRaw
  let r_shift : ℕ := ⌊2 * η * (k : ℝ)⌋₊ + 1
  let m_top : ℕ := ⌊w * (k : ℝ)⌋₊
  have hrPos : 0 < r_shift := Nat.succ_pos _
  have hmTopLtN : m_top < n := by
    have h1 : (m_top : ℝ) ≤ w * (k : ℝ) := Nat.floor_le (mul_nonneg hw0.le hkPos.le)
    have h2 : w * (k : ℝ) < M * (k : ℝ) := mul_lt_mul_of_pos_right hwM hkPos
    exact_mod_cast (h1.trans_lt h2).trans_eq hnEq.symm
  have hrLtMtop : r_shift + 1 < m_top := by
    have h1 : (r_shift : ℝ) ≤ 2 * η * (k : ℝ) + 1 := by
      dsimp only [r_shift]; push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * η * (k : ℝ))]
    have h2 : w * (k : ℝ) < (m_top : ℝ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast (show (r_shift : ℝ) + 1 < (m_top : ℝ) by nlinarith only [h1, h2, hη_w, h4k, hkPos, hηPos])
  let m' : ℕ := m_top - r_shift - 1
  have hMidEq : r_shift + m' + 1 = m_top := by omega
  have hMidLtN : r_shift + m' + 1 < n := by omega
  -- Cut time to `[aU, bU]` via `exists_cutBridge_good_exterior`!
  obtain ⟨E_c, hEcM, hEcP, hEcGood⟩ := hConvK n hkn hnEq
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
    · rw [mem_freeBridgeOrdered] at hG ⊢; intro u i j hij; exact hG.1 (bridgeCutTime aU bU habU.le u) i j hij
    · simp only [mem_iInter, mem_setOf_eq]; intro u; exact hG.2 (bridgeCutTime aU bU habU.le u)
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
  obtain ⟨a_o, b_o, p_end, haoA, hboA, hpEndInt, hpEndZ, hpEndO, hProbO⟩ :=
    exists_cutBridge_good_exterior habU hEintM hIntProb
  -- Set up the shifted diffusion-one Airy reference law `μ_ai` on `[a_Ai, b_Ai]` with shift `+ε`!
  let L_Ai : ℝ := (Real.sqrt 2 * c) ^ (2 / 3 : ℝ) * d * onScaleTime k
  let a_Ai : ℝ := -(L_Ai / 2)
  let b_Ai : ℝ := L_Ai / 2
  have hLpos : 0 < L_Ai := by dsimp only [L_Ai, onScaleTime]; positivity
  have habAi : a_Ai < b_Ai := by dsimp only [a_Ai, b_Ai]; linarith only [hLpos]
  have hbaAi : b_Ai - a_Ai = L_Ai := by dsimp only [a_Ai, b_Ai]; ring
  have hSqLAi : Real.sqrt L_Ai * tallBridgeHeightScale k = C_sc * (k : ℝ) ^ (2 / 3 : ℝ) := by
    rw [tallBridgeHeightScale_eq_sqrt hk0]
    dsimp only [L_Ai, onScaleTime, C_sc, c_d]
    have hOn0 : (0 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hkPos.le _
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ((Real.sqrt 2 * c) ^ (2 / 3 : ℝ)), ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num,
      Real.sqrt_eq_rpow ((k : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hkPos.le,
      show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num, Real.sqrt_eq_rpow (k : ℝ)]
    have hK : (k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hkPos]; norm_num
    rw [show (Real.sqrt 2 * c) ^ (1 / 3 : ℝ) * Real.sqrt d * (k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) =
      (Real.sqrt 2 * c) ^ (1 / 3 : ℝ) * Real.sqrt d * ((k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) by ring, hK]
  have hErrLog : (Real.log (k : ℝ)) ^ 2 / Real.sqrt L_Ai < ε / (8 * c_d) * tallBridgeHeightScale k := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hLpos)]
    have h1 := (div_lt_iff₀ (mul_pos hCscPos (Real.rpow_pos_of_pos hkPos _))).mp hErrSmall
    rw [← hSqLAi] at h1
    linarith only [h1]
  let slope : ℝ := β * tallBridgeHeightScale k * c_d / Real.sqrt L_Ai
  let intercept : ℝ := Real.sqrt L_Ai * (tallBridgeHeightScale k / c_d) *
    (α + β * ((a + b) / 2) + c * (d / 2) ^ 2 + ε)
  let μ_raw : Measure Ensemble := (A_law : Measure Ensemble).map scaledParabolicAiry
  let μ_ai : Measure Ensemble := μ_raw.map (affineShift slope intercept)
  haveI : IsProbabilityMeasure μ_raw := Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  haveI : IsProbabilityMeasure μ_ai := Measure.isProbabilityMeasure_map (measurable_affineShift _ _).aemeasurable
  have hGibbsAi : HasBrownianGibbs 1 μ_ai := hA_gibbs.add_affine slope intercept
  let e_log : ℝ := (Real.log (k : ℝ)) ^ 2
  -- Define `exteriorSigma 0 m' a_Ai b_Ai`-measurable good exterior `D_ext` for `μ_ai`!
  let D_ext : Set Ensemble :=
    {Y | (∀ j : Fin (m' + 1),
          airyReferenceHeight j.val a_Ai + (slope * a_Ai + intercept) - e_log ≤ Y j.val a_Ai ∧
          airyReferenceHeight j.val b_Ai + (slope * b_Ai + intercept) - e_log ≤ Y j.val b_Ai) ∧
         ∀ s ∈ Icc a_Ai b_Ai,
          airyReferenceHeight (m' + 1) s + (slope * s + intercept) - e_log ≤ Y (m' + 1) s}
  have hDextM : MeasurableSet[exteriorSigma 0 m' a_Ai b_Ai] D_ext := by
    letI : MeasurableSpace Ensemble := exteriorSigma 0 m' a_Ai b_Ai
    have hEnd : MeasurableSet {Y : Ensemble | ∀ j : Fin (m' + 1),
        airyReferenceHeight j.val a_Ai + (slope * a_Ai + intercept) - e_log ≤ Y j.val a_Ai ∧
        airyReferenceHeight j.val b_Ai + (slope * b_Ai + intercept) - e_log ≤ Y j.val b_Ai} := by
      have hEq : {Y : Ensemble | ∀ j : Fin (m' + 1),
          airyReferenceHeight j.val a_Ai + (slope * a_Ai + intercept) - e_log ≤ Y j.val a_Ai ∧
          airyReferenceHeight j.val b_Ai + (slope * b_Ai + intercept) - e_log ≤ Y j.val b_Ai} =
          ⋂ j : Fin (m' + 1), {Y : Ensemble |
            airyReferenceHeight j.val a_Ai + (slope * a_Ai + intercept) - e_log ≤ Y j.val a_Ai ∧
            airyReferenceHeight j.val b_Ai + (slope * b_Ai + intercept) - e_log ≤ Y j.val b_Ai} := by ext Y; simp
      rw [hEq]
      exact MeasurableSet.iInter fun j =>
        (measurableSet_le measurable_const (measurable_eval_exterior 0 m' j.val a_Ai b_Ai a_Ai (by simp))).inter
        (measurableSet_le measurable_const (measurable_eval_exterior 0 m' j.val a_Ai b_Ai b_Ai (by simp)))
    let F_fl (Y : Ensemble) (s : ℝ) : ℝ :=
      airyReferenceHeight (m' + 1) s + (slope * s + intercept) - e_log - Y (m' + 1) s
    have hFl : MeasurableSet {Y : Ensemble | ∀ s ∈ Icc a_Ai b_Ai,
        airyReferenceHeight (m' + 1) s + (slope * s + intercept) - e_log ≤ Y (m' + 1) s} := by
      have hEq : {Y : Ensemble | ∀ s ∈ Icc a_Ai b_Ai,
          airyReferenceHeight (m' + 1) s + (slope * s + intercept) - e_log ≤ Y (m' + 1) s} =
          {Y : Ensemble | ∀ s ∈ Icc a_Ai b_Ai, F_fl Y s ≤ 0} := by ext Y; simp only [mem_setOf_eq, F_fl, sub_nonpos]
      rw [hEq]
      exact measurableSet_forall_continuous_nonpos_on (Icc a_Ai b_Ai) F_fl
        (fun Y => by dsimp only [F_fl, airyReferenceHeight]; fun_prop)
        (fun s => measurable_const.sub (measurable_eval_exterior 0 m' (m' + 1) a_Ai b_Ai s (by simp)))
    exact hEnd.inter hFl
  let Band := tallAiryReferenceBand (P_nat * k + 1) (max 1 (D_ai * onScaleTime k)) e_log
  have hBandSubD : affineShift slope intercept '' Band ⊆ D_ext := by
    rintro _ ⟨X, hX, rfl⟩
    have hm'Lt : m' + 1 < P_nat * k + 1 := by
      have h1 : m_top < m * k := hmTopLtN
      have h2 : m * k ≤ (m + 2) * k := Nat.mul_le_mul_right k (by omega)
      dsimp only [P_nat]; omega
    have hTle : L_Ai / 2 ≤ max 1 (D_ai * onScaleTime k) := by
      refine le_trans (le_of_eq ?_) (le_max_right 1 _)
      dsimp only [L_Ai, D_ai]; ring
    have hInT (s : ℝ) (hs : s ∈ Icc a_Ai b_Ai) : s ∈ Icc (-(max 1 (D_ai * onScaleTime k))) (max 1 (D_ai * onScaleTime k)) :=
      ⟨by dsimp only [a_Ai] at hs; linarith only [hs.1, hTle], by dsimp only [b_Ai] at hs; linarith only [hs.2, hTle]⟩
    refine ⟨fun j => ⟨?_, ?_⟩, fun s hs => ?_⟩
    · have h1 := (abs_le.mp (hX j.val (lt_of_lt_of_le j.isLt hm'Lt.le) a_Ai (hInT a_Ai ⟨le_rfl, habAi.le⟩))).1
      simp only [affineShift_apply]; linarith only [h1]
    · have h1 := (abs_le.mp (hX j.val (lt_of_lt_of_le j.isLt hm'Lt.le) b_Ai (hInT b_Ai ⟨habAi.le, le_rfl⟩))).1
      simp only [affineShift_apply]; linarith only [h1]
    · have h1 := (abs_le.mp (hX (m' + 1) hm'Lt s (hInT s hs))).1
      simp only [affineShift_apply]; linarith only [h1]
  have hBandCompLt : μ_raw Bandᶜ < ENNReal.ofReal (1 / 16 : ℝ) :=
    hBandK.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hBandSmall)
  have hDextHalf : (1 : ℝ≥0∞) / 2 ≤ μ_ai D_ext := by
    have hPre : Band ⊆ affineShift slope intercept ⁻¹' D_ext := fun X hX => hBandSubD ⟨X, hX, rfl⟩
    have hMeasD : MeasurableSet D_ext := exteriorSigma_le 0 m' a_Ai b_Ai D_ext hDextM
    rw [Measure.map_apply (measurable_affineShift _ _) hMeasD]
    have hAdd := measure_add_measure_compl (μ := μ_raw) (s := Band) (isClosed_tallAiryReferenceBand _ _ _).measurableSet
    rw [measure_univ] at hAdd
    have hGe : (1 : ℝ≥0∞) / 2 ≤ μ_raw Band := by
      by_contra! hLt
      have hSum := ENNReal.add_lt_add hLt hBandCompLt
      rw [hAdd] at hSum
      have hRhs : (1 : ℝ≥0∞) / 2 + ENNReal.ofReal (1 / 16 : ℝ) < 1 := by
        rw [show (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (1 / 2 : ℝ) by
              rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      exact lt_irrefl 1 (hSum.trans hRhs)
    exact hGe.trans (measure_mono hPre)
  -- Verify endpoint domination (`a_o ∘ midBridgePick ≤ normalizedEndpoint ... Y` and `b_o ∘ midBridgePick ≤ ...`)!
  have hEndRank (u_e : UnitTime) (v : Fin n → ℝ)
      (hvEq : ∀ i, p_end i u_e = v i) :
      ∀ j : Fin (m' + 1),
        c_d * (v (midBridgePick hMidLtN j) / tallBridgeHeightScale k) ≤
          invertedHeight (ν (bridgeCutTime aU bU habU.le u_e)) (((j.val : ℝ) + 1) / (k : ℝ)) + 2 * η := by
    intro j
    have hAppU := (mem_iInter.mp hpEndInt.2) u_e
    have hvAnti : Antitone (fun i => scaleBridgeFamily c_d p_end i u_e / tallBridgeHeightScale k) := fun i₁ i₂ hij => by
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hpEndInt.1 u_e i₁ i₂ hlt).le) hSqKPos.le
    have hyjPos : 0 < ((j.val : ℝ) + 1) / (k : ℝ) := by positivity
    have hyjLeW : ((j.val : ℝ) + 1) / (k : ℝ) ≤ w := by
      rw [div_le_iff₀ hkPos]
      have h1 : (j.val : ℝ) + 1 ≤ (m_top : ℝ) := by exact_mod_cast (show j.val + 1 ≤ m_top by have := j.isLt; omega)
      exact h1.trans (Nat.floor_le (mul_nonneg hw0.le hkPos.le))
    have hRank := (tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppU).2
      (midBridgePick hMidLtN j) (((j.val : ℝ) + 1) / (k : ℝ)) hyjPos (hyjLeW.trans hwM.le) (by
        rw [le_div_iff₀ hkPos, add_mul, div_mul_cancel₀ _ hkPos.ne']
        change (j.val : ℝ) + 1 + 2 * η * (k : ℝ) ≤ ((r_shift + j.val : ℕ) : ℝ) + 1
        push_cast
        have hrGe : 2 * η * (k : ℝ) < (r_shift : ℝ) := by
          dsimp only [r_shift]; push_cast; exact Nat.lt_floor_add_one _
        linarith only [hrGe])
    simpa only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, hvEq, mul_div_assoc] using hRank
  have hDomX : ∀ Y ∈ D_ext, (fun j => a_o (midBridgePick hMidLtN j)) ≤ normalizedEndpoint a_Ai b_Ai 0 a_Ai m' Y := by
    intro Y hYD j
    have hCut0 : bridgeCutTime aU bU habU.le unitTimeZero = aU := Subtype.ext (by rw [bridgeCutTime_coe]; simp [unitTimeZero, aU])
    have hClampA : clampUnitTime a = aU := Subtype.ext (clampUnitTime_eq aU.2)
    have hRank := hEndRank unitTimeZero a_o (fun i => congrFun hpEndZ i) j
    rw [hCut0, ← hClampA] at hRank
    have hyjLeW : ((j.val : ℝ) + 1) / (k : ℝ) ≤ w := by
      rw [div_le_iff₀ hkPos]
      have h1 : (j.val : ℝ) + 1 ≤ (m_top : ℝ) := by exact_mod_cast (show j.val + 1 ≤ m_top by have := j.isLt; omega)
      exact h1.trans (Nat.floor_le (mul_nonneg hw0.le hkPos.le))
    have hA0 := hLeft (((j.val : ℝ) + 1) / (k : ℝ)) ⟨by positivity, hyjLeW⟩
    have hY := (hYD.1 j).1
    have hPhys0 : physicalTime a_Ai b_Ai unitTimeZero = a_Ai := by rw [physicalTime_apply]; simp [unitTimeZero]
    have hAiEq := airyReferenceHeight_subinterval_eq (α := α) (β := β) (sh := ε) hab hc hk0 j.val unitTimeZero
    dsimp only at hAiEq
    rw [hPhys0] at hAiEq
    simp only [unitTimeZero, Subtype.coe_mk, mul_zero, add_zero] at hAiEq
    have hYdiv : (airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) + ε) / c_d * tallBridgeHeightScale k -
        e_log / Real.sqrt L_Ai ≤ normalizedEndpoint a_Ai b_Ai 0 a_Ai m' Y j := by
      unfold normalizedEndpoint
      rw [sub_zero, hbaAi]
      have hDiv := div_le_div_of_nonneg_right hY (Real.sqrt_pos.mpr hLpos).le
      rw [sub_div] at hDiv
      exact (by rw [hAiEq] at hDiv; exact hDiv)
    have hAoLe : a_o (midBridgePick hMidLtN j) ≤
        (airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) + 2 * η) / c_d * tallBridgeHeightScale k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcdPos, mul_comm (a_o _)]
      have h1 := mul_le_mul_of_nonneg_right (hRank.trans (add_le_add_left hA0 _)) hSqKPos.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hSqKPos.ne'] at h1
    have hGap : (2 * η) / c_d * tallBridgeHeightScale k + e_log / Real.sqrt L_Ai ≤
        ε / c_d * tallBridgeHeightScale k := by
      have h1 : 2 * η / c_d * tallBridgeHeightScale k ≤ ε / (8 * c_d) * tallBridgeHeightScale k := by
        apply mul_le_mul_of_nonneg_right _ hSqKPos.le
        rw [div_le_div_iff₀ hcdPos (by positivity)]; nlinarith only [hη_ε, hcdPos, hε]
      have h2 : ε / (8 * c_d) * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k ≤
          ε / c_d * tallBridgeHeightScale k := by
        have hEq : ε / (8 * c_d) * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k =
            (1 / 4 : ℝ) * (ε / c_d * tallBridgeHeightScale k) := by ring
        rw [hEq]; nlinarith only [show 0 < ε / c_d * tallBridgeHeightScale k by positivity]
      linarith only [h1, hErrLog, h2]
    have hSplit : (airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) + ε) / c_d * tallBridgeHeightScale k -
        (airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) + 2 * η) / c_d * tallBridgeHeightScale k =
        ε / c_d * tallBridgeHeightScale k - 2 * η / c_d * tallBridgeHeightScale k := by ring
    linarith only [hAoLe, hYdiv, hGap, hSplit]
  have hDomY : ∀ Y ∈ D_ext, (fun j => b_o (midBridgePick hMidLtN j)) ≤ normalizedEndpoint a_Ai b_Ai 0 b_Ai m' Y := by
    intro Y hYD j
    have hCut1 : bridgeCutTime aU bU habU.le unitTimeOne = bU := Subtype.ext (by rw [bridgeCutTime_coe]; simp [unitTimeOne, bU])
    have hClampB : clampUnitTime b = bU := Subtype.ext (clampUnitTime_eq bU.2)
    have hRank := hEndRank unitTimeOne b_o (fun i => congrFun hpEndO i) j
    rw [hCut1, ← hClampB] at hRank
    have hyjLeW : ((j.val : ℝ) + 1) / (k : ℝ) ≤ w := by
      rw [div_le_iff₀ hkPos]
      have h1 : (j.val : ℝ) + 1 ≤ (m_top : ℝ) := by exact_mod_cast (show j.val + 1 ≤ m_top by have := j.isLt; omega)
      exact h1.trans (Nat.floor_le (mul_nonneg hw0.le hkPos.le))
    have hB0 := hRight (((j.val : ℝ) + 1) / (k : ℝ)) ⟨by positivity, hyjLeW⟩
    have hY := (hYD.1 j).2
    have hPhys1 : physicalTime a_Ai b_Ai unitTimeOne = b_Ai := by rw [physicalTime_apply]; simp [unitTimeOne]
    have hAiEq := airyReferenceHeight_subinterval_eq (α := α) (β := β) (sh := ε) hab hc hk0 j.val unitTimeOne
    dsimp only at hAiEq
    rw [hPhys1] at hAiEq
    have habEq : a + d * (unitTimeOne : ℝ) = b := by dsimp only [d, unitTimeOne]; ring
    rw [habEq] at hAiEq
    have hYdiv : (airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) + ε) / c_d * tallBridgeHeightScale k -
        e_log / Real.sqrt L_Ai ≤ normalizedEndpoint a_Ai b_Ai 0 b_Ai m' Y j := by
      unfold normalizedEndpoint
      rw [sub_zero, hbaAi]
      have hDiv := div_le_div_of_nonneg_right hY (Real.sqrt_pos.mpr hLpos).le
      rw [sub_div] at hDiv
      exact (by rw [hAiEq] at hDiv; exact hDiv)
    have hBoLe : b_o (midBridgePick hMidLtN j) ≤
        (airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) + 2 * η) / c_d * tallBridgeHeightScale k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcdPos, mul_comm (b_o _)]
      have h1 := mul_le_mul_of_nonneg_right (hRank.trans (add_le_add_left hB0 _)) hSqKPos.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hSqKPos.ne'] at h1
    have hGap : (2 * η) / c_d * tallBridgeHeightScale k + e_log / Real.sqrt L_Ai ≤
        ε / c_d * tallBridgeHeightScale k := by
      have h1 : 2 * η / c_d * tallBridgeHeightScale k ≤ ε / (8 * c_d) * tallBridgeHeightScale k := by
        apply mul_le_mul_of_nonneg_right _ hSqKPos.le
        rw [div_le_div_iff₀ hcdPos (by positivity)]; nlinarith only [hη_ε, hcdPos, hε]
      have h2 : ε / (8 * c_d) * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k ≤
          ε / c_d * tallBridgeHeightScale k := by
        have hEq : ε / (8 * c_d) * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k =
            (1 / 4 : ℝ) * (ε / c_d * tallBridgeHeightScale k) := by ring
        rw [hEq]; nlinarith only [show 0 < ε / c_d * tallBridgeHeightScale k by positivity]
      linarith only [h1, hErrLog, h2]
    have hSplit : (airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) + ε) / c_d * tallBridgeHeightScale k -
        (airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) + 2 * η) / c_d * tallBridgeHeightScale k =
        ε / c_d * tallBridgeHeightScale k - 2 * η / c_d * tallBridgeHeightScale k := by ring
    linarith only [hBoLe, hYdiv, hGap, hSplit]
  -- Verify lower-wall domination on `G_cut := scaleBridgeFamily c_d ⁻¹' E_int`!
  let G_cut : Set (BridgeFamily n) := scaleBridgeFamily c_d ⁻¹' E_int
  have hGcutM : MeasurableSet G_cut := hEintM.preimage (continuous_scaleBridgeFamily c_d).measurable
  have hWallDom : ∀ p ∈ G_cut, ∀ Y ∈ D_ext,
      (fun u => (p (midBridgeLowerIndex hMidLtN) u : EReal)) ≤ normalizedFloor a_Ai b_Ai 0 m' Y := by
    intro p hp Y hYD u
    apply EReal.coe_le_coe_iff.mpr
    have hAppU := (mem_iInter.mp hp.2) u
    have hvAnti : Antitone (fun i => scaleBridgeFamily c_d p i u / tallBridgeHeightScale k) := fun i₁ i₂ hij => by
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hp.1 u i₁ i₂ hlt).le) hSqKPos.le
    have hwSubPos : 0 < w - 2 * η := by linarith only [hη_w, hw0]
    have hRank := (tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppU).2
      (midBridgeLowerIndex hMidLtN) (w - 2 * η) hwSubPos (by linarith only [hwM, hηPos]) (by
        rw [le_div_iff₀ hkPos]
        simp only [midBridgeLowerIndex, hMidEq]
        have h1 : w * (k : ℝ) < (m_top : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith only [h1])
    rw [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc] at hRank
    let t_u : ℝ := (bridgeCutTime aU bU habU.le u : ℝ)
    have htuEq : t_u = a + d * (u : ℝ) := by dsimp only [t_u, d]; rw [bridgeCutTime_coe]
    have htuIn : t_u ∈ Icc a b := hCutIn u
    have hModW := hMod t_u htuIn (w - 2 * η) w hwSubPos.le (by linarith only [hηPos]) le_rfl
    rw [hClampCut u] at hModW
    have hDiffW : w ^ (2 / 3 : ℝ) - (w - 2 * η) ^ (2 / 3 : ℝ) ≤ (6 * η) ^ (2 / 3 : ℝ) := by
      have h1 := rpow_two_thirds_sub_le hwSubPos.le (by positivity : 0 ≤ 2 * η)
      rw [sub_add_cancel] at h1
      exact h1.trans (Real.rpow_le_rpow (by positivity) (by linarith only [hηPos]) (by norm_num))
    have hGinvLe : invertedHeight (ν (bridgeCutTime aU bU habU.le u)) (w - 2 * η) ≤
        airySubintervalProfile a b α β c t_u w + ε / 4 := by
      have hFl := hFloor t_u htuIn; rw [hClampCut u] at hFl
      have hMul := mul_le_mul_of_nonneg_left hDiffW hKm
      linarith only [hModW, hMul, hMod6η, hFl]
    have hAiMono : airySubintervalProfile a b α β c t_u w ≤
        airySubintervalProfile a b α β c t_u ((((m' + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) := by
      unfold airySubintervalProfile
      have hm'LeW : (((m' + 1 : ℕ) : ℝ) + 1) / (k : ℝ) ≤ w := by
        rw [div_le_iff₀ hkPos]
        have h1 : (((m' + 1 : ℕ) : ℝ) + 1) ≤ (m_top : ℝ) := by exact_mod_cast (show m' + 1 + 1 ≤ m_top by omega)
        exact h1.trans (Nat.floor_le (mul_nonneg hw0.le hkPos.le))
      have hPow := Real.rpow_le_rpow (by positivity) hm'LeW (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hCoef : 0 ≤ (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
      nlinarith only [hPow, hCoef]
    have hPuLe : p (midBridgeLowerIndex hMidLtN) u ≤
        (airySubintervalProfile a b α β c t_u ((((m' + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) + (ε / 4 + 2 * η)) /
          c_d * tallBridgeHeightScale k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcdPos, mul_comm (p _ u)]
      have h1 := mul_le_mul_of_nonneg_right (hRank.trans (show _ ≤
        airySubintervalProfile a b α β c t_u ((((m' + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) + (ε / 4 + 2 * η) by
          linarith only [hGinvLe, hAiMono])) hSqKPos.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hSqKPos.ne'] at h1
    have hPhysIn : physicalTime a_Ai b_Ai u ∈ Icc a_Ai b_Ai := by
      rw [physicalTime_apply]; exact ⟨by nlinarith only [habAi, u.2.1, u.2.2], by nlinarith only [habAi, u.2.1, u.2.2]⟩
    have hYfl := hYD.2 (physicalTime a_Ai b_Ai u) hPhysIn
    have hAiEq := airyReferenceHeight_subinterval_eq (α := α) (β := β) (sh := ε) hab hc hk0 (m' + 1) u
    dsimp only at hAiEq
    rw [← htuEq] at hAiEq
    have hYdiv : (airySubintervalProfile a b α β c t_u ((((m' + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) + ε) /
        c_d * tallBridgeHeightScale k - e_log / Real.sqrt L_Ai ≤
        (Y (m' + 1) (physicalTime a_Ai b_Ai u) - 0) / Real.sqrt (b_Ai - a_Ai) := by
      rw [sub_zero, hbaAi]
      have hDiv := div_le_div_of_nonneg_right hYfl (Real.sqrt_pos.mpr hLpos).le
      rw [sub_div] at hDiv
      rwa [hAiEq] at hDiv
    have hGap : (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k + e_log / Real.sqrt L_Ai ≤
        ε / c_d * tallBridgeHeightScale k := by
      have h1 : (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k ≤ (3 * ε / 8) / c_d * tallBridgeHeightScale k := by
        apply mul_le_mul_of_nonneg_right _ hSqKPos.le
        exact div_le_div_of_nonneg_right (by linarith only [hη_ε]) hcdPos.le
      have h2 : (3 * ε / 8) / c_d * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k ≤
          ε / c_d * tallBridgeHeightScale k := by
        have hEq : (3 * ε / 8) / c_d * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k =
            (1 / 2 : ℝ) * (ε / c_d * tallBridgeHeightScale k) := by ring
        rw [hEq]; nlinarith only [show 0 < ε / c_d * tallBridgeHeightScale k by positivity]
      linarith only [h1, hErrLog, h2]
    have hSplit : (airySubintervalProfile a b α β c t_u ((((m' + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) + ε) / c_d * tallBridgeHeightScale k -
        (airySubintervalProfile a b α β c t_u ((((m' + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) + (ε / 4 + 2 * η)) / c_d * tallBridgeHeightScale k =
        ε / c_d * tallBridgeHeightScale k - (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k := by ring
    linarith only [hPuLe, hYdiv, hGap, hSplit]
  -- Apply `midBridge_upperCrossing_le_gibbsReference` at index `0` with barrier `g_bar`!
  let g_bar : UnitPath :=
    ⟨fun u => (airySubintervalProfile a b α β c (a + d * (u : ℝ)) 0 + 2 * ε) / c_d * tallBridgeHeightScale k,
      by unfold airySubintervalProfile; fun_prop⟩
  have hUpCross := midBridge_upperCrossing_le_gibbsReference hrPos hMidLtN haoA hboA
    hGibbsAi habAi hDextM hDextHalf hDomX hDomY hGcutM hWallDom 0 g_bar
  -- Bound the Airy upper-crossing probability by `μ_raw Bandᶜ < 1/16`!
  have hAiCrossLe : μ_ai (extractBlock a_Ai b_Ai 0 m' ⁻¹'
      (normalizeTopBlock a_Ai b_Ai 0 ⁻¹' (bridgeProfile false 0 g_bar)ᶜ)) ≤ μ_raw Bandᶜ := by
    have hMeasEv : MeasurableSet (extractBlock a_Ai b_Ai 0 m' ⁻¹'
        (normalizeTopBlock a_Ai b_Ai 0 ⁻¹' (bridgeProfile false 0 g_bar)ᶜ)) :=
      (measurable_extractBlock a_Ai b_Ai 0 m')
        ((continuous_normalizeTopBlock a_Ai b_Ai 0 m').measurable (measurableSet_bridgeProfile false 0 g_bar).compl)
    rw [Measure.map_apply (measurable_affineShift _ _) hMeasEv]
    refine measure_mono fun X hX hInBand => hX ?_
    intro u
    simp only [Bool.false_eq_true, ↓reduceIte, normalizeTopBlock_apply, extractBlock, zero_add,
      Fin.val_zero, ContinuousMap.comp_apply, sub_zero, hbaAi, affineShift_apply]
    have hTle : L_Ai / 2 ≤ max 1 (D_ai * onScaleTime k) := by
      refine le_trans (le_of_eq ?_) (le_max_right 1 _); dsimp only [L_Ai, D_ai]; ring
    have hPhysIn : physicalTime a_Ai b_Ai u ∈ Icc (-(max 1 (D_ai * onScaleTime k))) (max 1 (D_ai * onScaleTime k)) := by
      rw [physicalTime_apply]; dsimp only [a_Ai, b_Ai]
      exact ⟨by nlinarith only [hLpos, hTle, u.2.1, u.2.2], by nlinarith only [hLpos, hTle, u.2.1, u.2.2]⟩
    have hX0 := (abs_le.mp (hInBand 0 (Nat.succ_pos _) (physicalTime a_Ai b_Ai u) hPhysIn)).2
    have hAiEq := airyReferenceHeight_subinterval_eq (α := α) (β := β) (sh := ε) hab hc hk0 0 u
    dsimp only at hAiEq
    have hDiv := div_le_div_of_nonneg_right (show X 0 (physicalTime a_Ai b_Ai u) +
        (slope * physicalTime a_Ai b_Ai u + intercept) ≤
        (airyReferenceHeight 0 (physicalTime a_Ai b_Ai u) + (slope * physicalTime a_Ai b_Ai u + intercept)) + e_log by
      linarith only [hX0]) (Real.sqrt_pos.mpr hLpos).le
    rw [add_div _ e_log, hAiEq] at hDiv
    have hMono0 : airySubintervalProfile a b α β c (a + d * (u : ℝ)) ((((0 : ℕ) : ℝ) + 1) / (k : ℝ)) ≤
        airySubintervalProfile a b α β c (a + d * (u : ℝ)) 0 := by
      unfold airySubintervalProfile
      have h0 : (0 : ℝ) ^ (2 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      have hPos : 0 ≤ (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ) * ((((0 : ℕ) : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) := by positivity
      rw [h0, mul_zero]; linarith only [hPos]
    have hStep1 : (airySubintervalProfile a b α β c (a + d * (u : ℝ)) ((((0 : ℕ) : ℝ) + 1) / (k : ℝ)) + ε) /
        c_d * tallBridgeHeightScale k ≤
        (airySubintervalProfile a b α β c (a + d * (u : ℝ)) 0 + ε) / c_d * tallBridgeHeightScale k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add_left hMono0 ε) hcdPos.le) hSqKPos.le
    have hStep2 : e_log / Real.sqrt L_Ai ≤ ε / c_d * tallBridgeHeightScale k := by
      have h1 : ε / (8 * c_d) * tallBridgeHeightScale k ≤ ε / c_d * tallBridgeHeightScale k := by
        have hEq : ε / (8 * c_d) * tallBridgeHeightScale k = (1 / 8 : ℝ) * (ε / c_d * tallBridgeHeightScale k) := by ring
        rw [hEq]; nlinarith only [show 0 < ε / c_d * tallBridgeHeightScale k by positivity]
      exact hErrLog.le.trans h1
    change (X 0 (physicalTime a_Ai b_Ai u) + (slope * physicalTime a_Ai b_Ai u + intercept)) / Real.sqrt L_Ai ≤
      (airySubintervalProfile a b α β c (a + d * (u : ℝ)) 0 + 2 * ε) / c_d * tallBridgeHeightScale k
    have hSplit : (airySubintervalProfile a b α β c (a + d * (u : ℝ)) 0 + 2 * ε) / c_d * tallBridgeHeightScale k =
        (airySubintervalProfile a b α β c (a + d * (u : ℝ)) 0 + ε) / c_d * tallBridgeHeightScale k +
        ε / c_d * tallBridgeHeightScale k := by ring
    linarith only [hDiv, hStep1, hStep2, hSplit]
  -- Intersect `G_cut` with `{p | ∀ u, p (midBridgePick hMidLtN 0) u ≤ g_bar u}`!
  let Q := freeOrderedBridgeMeasure a_o b_o
  haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability haoA hboA
  have hGcutC : Q G_cutᶜ < ENNReal.ofReal (1 / 8 : ℝ) := by
    have hAdd := measure_add_measure_compl (μ := Q) hGcutM
    rw [measure_univ] at hAdd
    by_contra! hGe
    have hSum := ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hProbO hGe
    rw [hAdd, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, ENNReal.ofReal_one] at hSum
    exact lt_irrefl 1 hSum
  let F_bad : Set (BridgeFamily n) := {p | ∃ u : UnitTime, g_bar u < p (midBridgePick hMidLtN 0) u}
  have hFbadLt : Q F_bad < ENNReal.ofReal (1 / 4 : ℝ) := by
    have h2 : 2 * μ_raw Bandᶜ < ENNReal.ofReal (1 / 8 : ℝ) := by
      have h1 := ENNReal.mul_lt_mul_right (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hBandCompLt
      rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 16 : ℝ) = ENNReal.ofReal (1 / 8 : ℝ) by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num] at h1
      exact h1
    refine hUpCross.trans_lt ?_
    have h1 := ENNReal.add_lt_add hGcutC ((mul_le_mul_right hAiCrossLe 2).trans_lt h2)
    rwa [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] at h1
  have hNE : (G_cut ∩ F_badᶜ).Nonempty := by
    by_contra hEmp
    have hCov : (univ : Set (BridgeFamily n)) ⊆ G_cutᶜ ∪ F_bad := fun p _ => by
      by_cases hpG : p ∈ G_cut
      · by_cases hpF : p ∈ F_bad
        · exact Or.inr hpF
        · exact False.elim (hEmp ⟨p, hpG, hpF⟩)
      · exact Or.inl hpG
    have h1 : (1 : ℝ≥0∞) ≤ Q G_cutᶜ + Q F_bad := by
      calc (1 : ℝ≥0∞) = Q univ := measure_univ.symm
        _ ≤ Q (G_cutᶜ ∪ F_bad) := measure_mono hCov
        _ ≤ Q G_cutᶜ + Q F_bad := measure_union_le _ _
    have h2 : Q G_cutᶜ + Q F_bad < ENNReal.ofReal (3 / 8 : ℝ) := by
      have h := ENNReal.add_lt_add hGcutC hFbadLt
      rwa [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 8 : ℝ) + 1 / 4 = 3 / 8 by norm_num] at h
    have h3 : ENNReal.ofReal (3 / 8 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact lt_irrefl 1 (h1.trans_lt (h2.trans h3))
  obtain ⟨p, hpG, hpGood⟩ := hNE
  have hpLe : p (midBridgePick hMidLtN 0) u_t ≤ g_bar u_t := by
    by_contra! hGt; exact hpGood ⟨u_t, hGt⟩
  -- Extract `G_inv(t, 6 η) ≤ A(t, 0) + 2 ε + 2 η`, then use `hMod` to reach `G_inv(t, 0)`!
  have hAppUt := (mem_iInter.mp hpG.2) u_t
  have hvAnti : Antitone (fun i => scaleBridgeFamily c_d p i u_t / tallBridgeHeightScale k) := fun i₁ i₂ hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hpG.1 u_t i₁ i₂ hlt).le) hSqKPos.le
  have hRank := (tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppUt).1
    (midBridgePick hMidLtN 0) (6 * η) (by positivity) (by dsimp only [M]; linarith only [hη_w, hwM, hηPos]) (by
      rw [div_le_iff₀ hkPos]
      change ((r_shift + 0 : ℕ) : ℝ) ≤ (6 * η - 2 * η) * (k : ℝ)
      rw [add_zero]
      have h1 : (r_shift : ℝ) ≤ 2 * η * (k : ℝ) + 1 := by
        dsimp only [r_shift]; push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * η * (k : ℝ))]
      nlinarith only [h1, h4k, hkPos, hηPos])
  rw [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc, ← hClampT] at hRank
  have hPtBnd : c_d * (p (midBridgePick hMidLtN 0) u_t / tallBridgeHeightScale k) ≤
      airySubintervalProfile a b α β c t 0 + 2 * ε := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpLe hSqKPos.le) hcdPos.le
    change c_d * (p (midBridgePick hMidLtN 0) u_t / tallBridgeHeightScale k) ≤
      c_d * ((airySubintervalProfile a b α β c (a + d * (u_t : ℝ)) 0 + 2 * ε) / c_d * tallBridgeHeightScale k /
        tallBridgeHeightScale k) at h1
    have hAtEq : a + d * (u_t : ℝ) = t := by
      dsimp only [u_t, d]; rw [mul_div_cancel₀ _ hd.ne']; ring
    rw [hAtEq, mul_div_cancel_right₀ _ hSqKPos.ne', mul_div_cancel₀ _ hcdPos.ne'] at h1
    exact h1
  have hMod0 := hMod t htIcc 0 (6 * η) le_rfl (by positivity) (by linarith only [hη_w, hw0])
  rw [Real.zero_rpow (by norm_num), sub_zero] at hMod0
  linarith only [hMod0, hMod6η, hRank, hPtBnd, hη_ε, hε]

set_option maxHeartbeats 1200000 in
/-- **Lemma 8.7 Part 2b (`continuum_airy_subinterval_lower`)**:
Let `ν` be a tall fixed-bridge limit of mass `M = L^(3/2) = m` with compact support and
`2/3`-Hölder vertical modulus `G_inv(s, y₁) - G_inv(s, y₂) ≤ K_m * (y₂^(2/3) - y₁^(2/3))`
on `[a, b] × [0, w]`. If `A(t, y) ≤ G_inv(t, y)` on `{a, b} × [0, w]` and `[a, b] × {w}`,
then `A(t, 0) ≤ G_inv(t, 0)` for every `t ∈ [a, b]`. -/
theorem continuum_airy_subinterval_lower
    {L K_m : ℝ} {m : ℕ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hGAnti : AntitoneOn G (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hHAnti : AntitoneOn H (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hLim : IsTallFixedBridgeLimit L G H ν)
    (hSupp : ∃ R > 0, ∀ t : UnitTime, (ν t) (Icc (-R) R)ᶜ = 0)
    {a b w α β c : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hw0 : 0 < w) (hwM : w < L ^ (3 / 2 : ℝ)) (hc : 0 < c) (hKm : 0 ≤ K_m)
    (hMod : ∀ s ∈ Icc a b, ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ w →
      invertedHeight (ν (clampUnitTime s)) y₁ - invertedHeight (ν (clampUnitTime s)) y₂ ≤
        K_m * (y₂ ^ (2 / 3 : ℝ) - y₁ ^ (2 / 3 : ℝ)))
    (hLeft : ∀ y ∈ Icc 0 w,
      airySubintervalProfile a b α β c a y ≤ invertedHeight (ν (clampUnitTime a)) y)
    (hRight : ∀ y ∈ Icc 0 w,
      airySubintervalProfile a b α β c b y ≤ invertedHeight (ν (clampUnitTime b)) y)
    (hFloor : ∀ s ∈ Icc a b,
      airySubintervalProfile a b α β c s w ≤ invertedHeight (ν (clampUnitTime s)) w) :
    ∀ t ∈ Icc a b,
      airySubintervalProfile a b α β c t 0 ≤ invertedHeight (ν (clampUnitTime t)) 0 := by
  intro t htIcc
  rcases eq_or_lt_of_le htIcc.1 with rfl | hta
  · exact hLeft 0 ⟨le_rfl, hw0.le⟩
  rcases eq_or_lt_of_le htIcc.2 with rfl | htb
  · exact hRight 0 ⟨le_rfl, hw0.le⟩
  let M := L ^ (3 / 2 : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let c_d := Real.sqrt d
  have hcdPos : 0 < c_d := Real.sqrt_pos.mpr hd
  let aU : UnitTime := ⟨a, ha0.le, (hab.trans hb1).le⟩
  let bU : UnitTime := ⟨b, (ha0.trans hab).le, hb1.le⟩
  have habU : aU < bU := hab
  let u_t : UnitTime := ⟨(t - a) / d, div_nonneg (sub_nonneg.mpr hta.le) hd.le,
    (div_le_one hd).mpr (by dsimp only [d]; linarith only [htb])⟩
  have hCutUt : (bridgeCutTime aU bU habU.le u_t : ℝ) = t := by
    rw [bridgeCutTime_coe]; change a + d * ((t - a) / d) = t; rw [mul_div_cancel₀ _ hd.ne']; ring
  have hClampCut (u : UnitTime) : clampUnitTime (bridgeCutTime aU bU habU.le u : ℝ) =
      bridgeCutTime aU bU habU.le u :=
    Subtype.ext (clampUnitTime_eq (bridgeCutTime aU bU habU.le u).2)
  have hClampT : clampUnitTime t = bridgeCutTime aU bU habU.le u_t := by rw [← hCutUt]; exact hClampCut u_t
  have hCutIn (u : UnitTime) : (bridgeCutTime aU bU habU.le u : ℝ) ∈ Icc a b := by
    rw [bridgeCutTime_coe]; exact ⟨by change a ≤ a + d * (u : ℝ); nlinarith only [hd, u.2.1],
      by change a + d * (u : ℝ) ≤ b; dsimp only [d]; nlinarith only [hd, u.2.2]⟩
  obtain ⟨R_s, _, hSuppAll⟩ := hSupp
  have hNuFin (s : UnitTime) : ν s univ ≠ ∞ := by rw [hLim.total]; exact ENNReal.ofReal_ne_top
  obtain ⟨A_law, hA_stat, hA_gibbs⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  obtain ⟨c_ai, hcAiPos, hBandExp⟩ := eventually_tallAiryReferenceBand_exponential hA_stat hA_gibbs
  let K_ai : ℝ := (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ)
  have hKai0 : 0 < K_ai := Real.rpow_pos_of_pos (by positivity) _
  let K_tot : ℝ := K_m + K_ai + 1
  have hKtotPos : 0 < K_tot := by dsimp only [K_tot]; linarith only [hKm, hKai0]
  -- Suffices to show `A(t, 0) - 4 * ε ≤ G_inv(t, 0)` for every `ε > 0`!
  suffices hEps : ∀ ε > (0 : ℝ),
      airySubintervalProfile a b α β c t 0 - 4 * ε ≤ invertedHeight (ν (clampUnitTime t)) 0 by
    let seq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have hLimL : Tendsto (fun j => airySubintervalProfile a b α β c t 0 - 4 * seq j) atTop
        (𝓝 (airySubintervalProfile a b α β c t 0)) := by
      have hDiv0 : Tendsto seq atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun j => by simp [seq]
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hDiv0.const_mul 4)
    exact le_of_tendsto hLimL (Eventually.of_forall fun j => hEps (seq j) (by positivity))
  intro ε hε
  let η : ℝ := min (min (ε / 16) (w / 16)) ((ε / (8 * K_tot)) ^ (3 / 2 : ℝ) / 8)
  have hηPos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num))
  have hη_ε : η ≤ ε / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_w : η ≤ w / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hMod6η : K_tot * (6 * η) ^ (2 / 3 : ℝ) ≤ ε / 4 := by
    have h1 : 6 * η ≤ (ε / (8 * K_tot)) ^ (3 / 2 : ℝ) := by
      have h2 : η ≤ (ε / (8 * K_tot)) ^ (3 / 2 : ℝ) / 8 := min_le_right _ _
      linarith only [h2, hηPos]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at h2
    calc K_tot * (6 * η) ^ (2 / 3 : ℝ) ≤ K_tot * (ε / (8 * K_tot)) := mul_le_mul_of_nonneg_left h2 hKtotPos.le
      _ = ε / 8 := by field_simp [hKtotPos.ne']
      _ ≤ ε / 4 := by linarith only [hε]
  let P_nat : ℕ := m + 2
  let D_ai : ℝ := (Real.sqrt 2 * c) ^ (2 / 3 : ℝ) * d / 2
  have hDaiPos : 0 < D_ai := by dsimp only [D_ai]; positivity
  let C_sc : ℝ := (Real.sqrt 2 * c) ^ (1 / 3 : ℝ) * c_d
  have hCscPos : 0 < C_sc := by dsimp only [C_sc]; positivity
  have hConvNu := hLim.converges η hηPos (1 / 16) (by norm_num)
  have hBandEv := hBandExp P_nat hDaiPos.le
  have hExpSmall : Tendsto (fun k : ℕ => Real.exp (-c_ai * (Real.log (k : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => -c_ai * (Real.log (k : ℝ)) ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcAiPos)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact Real.tendsto_exp_atBot.comp h1
  obtain ⟨k, hk0, h4kRaw, hErrSmall, hBandSmall, hConvK, hBandK⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually (gt_mem_nhds hηPos)).and
        (((tendsto_log_sq_div_airyScale C_sc).eventually (gt_mem_nhds (show 0 < ε / (8 * c_d) by positivity))).and
          ((hExpSmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))).and
            (hConvNu.and hBandEv))))).exists
  let n := m * k
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hSqKPos : 0 < tallBridgeHeightScale k := tallBridgeHeightScale_pos hk0
  have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
  have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
  have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkPos.ne').mpr hnEq
  have h4k : 4 < η * (k : ℝ) := (div_lt_iff₀ hkPos).mp h4kRaw
  let m_top : ℕ := ⌊(w - 3 * η) * (k : ℝ)⌋₊
  have hmTopLtN : m_top + 1 < n := by
    have h1 : (m_top : ℝ) ≤ (w - 3 * η) * (k : ℝ) := Nat.floor_le (by nlinarith only [hη_w, hw0, hkPos])
    have h2 : (w - 3 * η) * (k : ℝ) + 1 < M * (k : ℝ) := by nlinarith only [h4k, hwM, hkPos, hηPos]
    exact_mod_cast (show (m_top : ℝ) + 1 < (n : ℝ) by linarith only [h1, h2, hnEq])
  let idx_p : ℕ := ⌊3 * η * (k : ℝ)⌋₊
  have hIdxLt : idx_p < m_top + 1 := by
    have h1 : (idx_p : ℝ) ≤ 3 * η * (k : ℝ) := Nat.floor_le (by positivity)
    have h2 : (w - 3 * η) * (k : ℝ) < (m_top : ℝ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast (show (idx_p : ℝ) < (m_top : ℝ) + 1 by nlinarith only [h1, h2, hη_w, hkPos, hηPos])
  let i_probe : Fin (m_top + 1) := ⟨idx_p, hIdxLt⟩
  -- Cut time to `[aU, bU]` via `exists_cutBridge_good_exterior`!
  obtain ⟨E_c, hEcM, hEcP, hEcGood⟩ := hConvK n hkn hnEq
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
    · rw [mem_freeBridgeOrdered] at hG ⊢; intro u i j hij; exact hG.1 (bridgeCutTime aU bU habU.le u) i j hij
    · simp only [mem_iInter, mem_setOf_eq]; intro u; exact hG.2 (bridgeCutTime aU bU habU.le u)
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
  obtain ⟨a_o, b_o, p_end, haoA, hboA, hpEndInt, hpEndZ, hpEndO, hProbO⟩ :=
    exists_cutBridge_good_exterior habU hEintM hIntProb
  -- Set up the shifted diffusion-one Airy reference law `μ_ai` on `[a_Ai, b_Ai]` with shift `-ε`!
  let L_Ai : ℝ := (Real.sqrt 2 * c) ^ (2 / 3 : ℝ) * d * onScaleTime k
  let a_Ai : ℝ := -(L_Ai / 2)
  let b_Ai : ℝ := L_Ai / 2
  have hLpos : 0 < L_Ai := by dsimp only [L_Ai, onScaleTime]; positivity
  have habAi : a_Ai < b_Ai := by dsimp only [a_Ai, b_Ai]; linarith only [hLpos]
  have hbaAi : b_Ai - a_Ai = L_Ai := by dsimp only [a_Ai, b_Ai]; ring
  have hSqLAi : Real.sqrt L_Ai * tallBridgeHeightScale k = C_sc * (k : ℝ) ^ (2 / 3 : ℝ) := by
    rw [tallBridgeHeightScale_eq_sqrt hk0]
    dsimp only [L_Ai, onScaleTime, C_sc, c_d]
    have hOn0 : (0 : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hkPos.le _
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ((Real.sqrt 2 * c) ^ (2 / 3 : ℝ)), ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num,
      Real.sqrt_eq_rpow ((k : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hkPos.le,
      show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num, Real.sqrt_eq_rpow (k : ℝ)]
    have hK : (k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hkPos]; norm_num
    rw [show (Real.sqrt 2 * c) ^ (1 / 3 : ℝ) * Real.sqrt d * (k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) =
      (Real.sqrt 2 * c) ^ (1 / 3 : ℝ) * Real.sqrt d * ((k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) by ring, hK]
  have hErrLog : (Real.log (k : ℝ)) ^ 2 / Real.sqrt L_Ai < ε / (8 * c_d) * tallBridgeHeightScale k := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hLpos)]
    have h1 := (div_lt_iff₀ (mul_pos hCscPos (Real.rpow_pos_of_pos hkPos _))).mp hErrSmall
    rw [← hSqLAi] at h1
    linarith only [h1]
  let slope : ℝ := β * tallBridgeHeightScale k * c_d / Real.sqrt L_Ai
  let intercept : ℝ := Real.sqrt L_Ai * (tallBridgeHeightScale k / c_d) *
    (α + β * ((a + b) / 2) + c * (d / 2) ^ 2 + (-ε))
  let μ_raw : Measure Ensemble := (A_law : Measure Ensemble).map scaledParabolicAiry
  let μ_ai : Measure Ensemble := μ_raw.map (affineShift slope intercept)
  haveI : IsProbabilityMeasure μ_raw := Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  haveI : IsProbabilityMeasure μ_ai := Measure.isProbabilityMeasure_map (measurable_affineShift _ _).aemeasurable
  have hGibbsAi : HasBrownianGibbs 1 μ_ai := hA_gibbs.add_affine slope intercept
  let e_log : ℝ := (Real.log (k : ℝ)) ^ 2
  -- Define `exteriorSigma 0 m_top a_Ai b_Ai`-measurable upper-bounded exterior `D_ext` for `μ_ai`!
  let D_ext : Set Ensemble :=
    {Y | (∀ j : Fin (m_top + 1),
          Y j.val a_Ai ≤ airyReferenceHeight j.val a_Ai + (slope * a_Ai + intercept) + e_log ∧
          Y j.val b_Ai ≤ airyReferenceHeight j.val b_Ai + (slope * b_Ai + intercept) + e_log) ∧
         ∀ s ∈ Icc a_Ai b_Ai,
          Y (m_top + 1) s ≤ airyReferenceHeight (m_top + 1) s + (slope * s + intercept) + e_log}
  have hDextM : MeasurableSet[exteriorSigma 0 m_top a_Ai b_Ai] D_ext := by
    letI : MeasurableSpace Ensemble := exteriorSigma 0 m_top a_Ai b_Ai
    have hEnd : MeasurableSet {Y : Ensemble | ∀ j : Fin (m_top + 1),
        Y j.val a_Ai ≤ airyReferenceHeight j.val a_Ai + (slope * a_Ai + intercept) + e_log ∧
        Y j.val b_Ai ≤ airyReferenceHeight j.val b_Ai + (slope * b_Ai + intercept) + e_log} := by
      have hEq : {Y : Ensemble | ∀ j : Fin (m_top + 1),
          Y j.val a_Ai ≤ airyReferenceHeight j.val a_Ai + (slope * a_Ai + intercept) + e_log ∧
          Y j.val b_Ai ≤ airyReferenceHeight j.val b_Ai + (slope * b_Ai + intercept) + e_log} =
          ⋂ j : Fin (m_top + 1), {Y : Ensemble |
            Y j.val a_Ai ≤ airyReferenceHeight j.val a_Ai + (slope * a_Ai + intercept) + e_log ∧
            Y j.val b_Ai ≤ airyReferenceHeight j.val b_Ai + (slope * b_Ai + intercept) + e_log} := by ext Y; simp
      rw [hEq]
      exact MeasurableSet.iInter fun j =>
        (measurableSet_le (measurable_eval_exterior 0 m_top j.val a_Ai b_Ai a_Ai (by simp)) measurable_const).inter
        (measurableSet_le (measurable_eval_exterior 0 m_top j.val a_Ai b_Ai b_Ai (by simp)) measurable_const)
    let F_fl (Y : Ensemble) (s : ℝ) : ℝ :=
      Y (m_top + 1) s - (airyReferenceHeight (m_top + 1) s + (slope * s + intercept) + e_log)
    have hFl : MeasurableSet {Y : Ensemble | ∀ s ∈ Icc a_Ai b_Ai,
        Y (m_top + 1) s ≤ airyReferenceHeight (m_top + 1) s + (slope * s + intercept) + e_log} := by
      have hEq : {Y : Ensemble | ∀ s ∈ Icc a_Ai b_Ai,
          Y (m_top + 1) s ≤ airyReferenceHeight (m_top + 1) s + (slope * s + intercept) + e_log} =
          {Y : Ensemble | ∀ s ∈ Icc a_Ai b_Ai, F_fl Y s ≤ 0} := by ext Y; simp only [mem_setOf_eq, F_fl, sub_nonpos]
      rw [hEq]
      exact measurableSet_forall_continuous_nonpos_on (Icc a_Ai b_Ai) F_fl
        (fun Y => by dsimp only [F_fl, airyReferenceHeight]; fun_prop)
        (fun s => (measurable_eval_exterior 0 m_top (m_top + 1) a_Ai b_Ai s (by simp)).sub measurable_const)
    exact hEnd.inter hFl
  let Band := tallAiryReferenceBand (P_nat * k + 1) (max 1 (D_ai * onScaleTime k)) e_log
  have hBandSubD : affineShift slope intercept '' Band ⊆ D_ext := by
    rintro _ ⟨X, hX, rfl⟩
    have hmLt : m_top + 1 < P_nat * k + 1 := by
      have h1 : m_top + 1 < m * k := hmTopLtN
      have h2 : m * k ≤ (m + 2) * k := Nat.mul_le_mul_right k (by omega)
      dsimp only [P_nat]; omega
    have hTle : L_Ai / 2 ≤ max 1 (D_ai * onScaleTime k) := by
      refine le_trans (le_of_eq ?_) (le_max_right 1 _); dsimp only [L_Ai, D_ai]; ring
    have hInT (s : ℝ) (hs : s ∈ Icc a_Ai b_Ai) : s ∈ Icc (-(max 1 (D_ai * onScaleTime k))) (max 1 (D_ai * onScaleTime k)) :=
      ⟨by dsimp only [a_Ai] at hs; linarith only [hs.1, hTle], by dsimp only [b_Ai] at hs; linarith only [hs.2, hTle]⟩
    refine ⟨fun j => ⟨?_, ?_⟩, fun s hs => ?_⟩
    · have h1 := (abs_le.mp (hX j.val (lt_of_lt_of_le j.isLt hmLt.le) a_Ai (hInT a_Ai ⟨le_rfl, habAi.le⟩))).2
      simp only [affineShift_apply]; linarith only [h1]
    · have h1 := (abs_le.mp (hX j.val (lt_of_lt_of_le j.isLt hmLt.le) b_Ai (hInT b_Ai ⟨habAi.le, le_rfl⟩))).2
      simp only [affineShift_apply]; linarith only [h1]
    · have h1 := (abs_le.mp (hX (m_top + 1) hmLt s (hInT s hs))).2
      simp only [affineShift_apply]; linarith only [h1]
  have hBandCompLt : μ_raw Bandᶜ < ENNReal.ofReal (1 / 16 : ℝ) :=
    hBandK.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hBandSmall)
  have hDextHalf : (1 : ℝ≥0∞) / 2 ≤ μ_ai D_ext := by
    have hPre : Band ⊆ affineShift slope intercept ⁻¹' D_ext := fun X hX => hBandSubD ⟨X, hX, rfl⟩
    have hMeasD : MeasurableSet D_ext := exteriorSigma_le 0 m_top a_Ai b_Ai D_ext hDextM
    rw [Measure.map_apply (measurable_affineShift _ _) hMeasD]
    have hAdd := measure_add_measure_compl (μ := μ_raw) (s := Band) (isClosed_tallAiryReferenceBand _ _ _).measurableSet
    rw [measure_univ] at hAdd
    have hGe : (1 : ℝ≥0∞) / 2 ≤ μ_raw Band := by
      by_contra! hLt
      have hSum := ENNReal.add_lt_add hLt hBandCompLt
      rw [hAdd] at hSum
      have hRhs : (1 : ℝ≥0∞) / 2 + ENNReal.ofReal (1 / 16 : ℝ) < 1 := by
        rw [show (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (1 / 2 : ℝ) by
              rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      exact lt_irrefl 1 (hSum.trans hRhs)
    exact hGe.trans (measure_mono hPre)
  -- Verify endpoint domination (`normalizedEndpoint ... Y ≤ a_o ∘ topBridgePick` and `b_o ∘ topBridgePick`)!
  have hEndRank (u_e : UnitTime) (v : Fin n → ℝ) (hvEq : ∀ i, p_end i u_e = v i) :
      ∀ j : Fin (m_top + 1),
        invertedHeight (ν (bridgeCutTime aU bU habU.le u_e)) (((j.val : ℝ) + 1) / (k : ℝ) + 2 * η) - 2 * η ≤
          c_d * (v (topBridgePick hmTopLtN j) / tallBridgeHeightScale k) := by
    intro j
    have hAppU := (mem_iInter.mp hpEndInt.2) u_e
    have hvAnti : Antitone (fun i => scaleBridgeFamily c_d p_end i u_e / tallBridgeHeightScale k) := fun i₁ i₂ hij => by
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hpEndInt.1 u_e i₁ i₂ hlt).le) hSqKPos.le
    have hyLoW : ((j.val : ℝ) + 1) / (k : ℝ) + 2 * η ≤ w := by
      have h1 : (j.val : ℝ) ≤ (m_top : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have h2 : (m_top : ℝ) ≤ (w - 3 * η) * (k : ℝ) := Nat.floor_le (by nlinarith only [hη_w, hw0, hkPos])
      rw [← mul_le_mul_iff_left₀ hkPos, add_mul, div_mul_cancel₀ _ hkPos.ne']
      nlinarith only [h1, h2, h4k, hkPos, hηPos]
    have hRank := (tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppU).1
      (topBridgePick hmTopLtN j) (((j.val : ℝ) + 1) / (k : ℝ) + 2 * η) (by positivity) (hyLoW.trans hwM.le) (by
        rw [add_sub_cancel_right]
        exact div_le_div_of_nonneg_right (by change (j.val : ℝ) ≤ (j.val : ℝ) + 1; linarith) hkPos.le)
    simpa only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, hvEq, mul_div_assoc] using hRank
  have hDomX : ∀ Y ∈ D_ext, normalizedEndpoint a_Ai b_Ai 0 a_Ai m_top Y ≤ fun j => a_o (topBridgePick hmTopLtN j) := by
    intro Y hYD j
    have hCut0 : bridgeCutTime aU bU habU.le unitTimeZero = aU := Subtype.ext (by rw [bridgeCutTime_coe]; simp [unitTimeZero, aU])
    have hClampA : clampUnitTime a = aU := Subtype.ext (clampUnitTime_eq aU.2)
    have hRank := hEndRank unitTimeZero a_o (fun i => congrFun hpEndZ i) j
    rw [hCut0, ← hClampA] at hRank
    have hyLoW : ((j.val : ℝ) + 1) / (k : ℝ) + 2 * η ≤ w := by
      have h1 : (j.val : ℝ) ≤ (m_top : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have h2 : (m_top : ℝ) ≤ (w - 3 * η) * (k : ℝ) := Nat.floor_le (by nlinarith only [hη_w, hw0, hkPos])
      rw [← mul_le_mul_iff_left₀ hkPos, add_mul, div_mul_cancel₀ _ hkPos.ne']
      nlinarith only [h1, h2, h4k, hkPos, hηPos]
    have hModA := hMod a ⟨le_rfl, hab.le⟩ (((j.val : ℝ) + 1) / (k : ℝ)) (((j.val : ℝ) + 1) / (k : ℝ) + 2 * η)
      (by positivity) (by linarith only [hηPos]) hyLoW
    have hSub23 : (((j.val : ℝ) + 1) / (k : ℝ) + 2 * η) ^ (2 / 3 : ℝ) - (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) ≤
        (6 * η) ^ (2 / 3 : ℝ) :=
      (rpow_two_thirds_sub_le (by positivity) (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) (by linarith only [hηPos]) (by norm_num))
    have hKmLe : K_m * (6 * η) ^ (2 / 3 : ℝ) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right (by dsimp only [K_tot]; linarith only [hKai0]) (Real.rpow_nonneg (by positivity) _)).trans hMod6η
    have hA0 := hLeft (((j.val : ℝ) + 1) / (k : ℝ)) ⟨by positivity, by linarith only [hyLoW, hηPos]⟩
    have hAoGe : (airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η)) /
        c_d * tallBridgeHeightScale k ≤ a_o (topBridgePick hmTopLtN j) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcdPos, mul_comm (a_o _)]
      have h1 := mul_le_mul_of_nonneg_right (show airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η) ≤
          c_d * (a_o (topBridgePick hmTopLtN j) / tallBridgeHeightScale k) by
        have := mul_le_mul_of_nonneg_left hSub23 hKm; linarith only [hA0, hModA, this, hKmLe, hRank]) hSqKPos.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hSqKPos.ne'] at h1
    have hY := (hYD.1 j).1
    have hPhys0 : physicalTime a_Ai b_Ai unitTimeZero = a_Ai := by rw [physicalTime_apply]; simp [unitTimeZero]
    have hAiEq := airyReferenceHeight_subinterval_eq (α := α) (β := β) (sh := -ε) hab hc hk0 j.val unitTimeZero
    dsimp only at hAiEq
    rw [hPhys0] at hAiEq; simp only [unitTimeZero, Subtype.coe_mk, mul_zero, add_zero] at hAiEq
    have hYdiv : normalizedEndpoint a_Ai b_Ai 0 a_Ai m_top Y j ≤
        (airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) + (-ε)) / c_d * tallBridgeHeightScale k +
        e_log / Real.sqrt L_Ai := by
      unfold normalizedEndpoint; rw [sub_zero, hbaAi]
      have hDiv := div_le_div_of_nonneg_right hY (Real.sqrt_pos.mpr hLpos).le
      rw [add_div] at hDiv; rwa [hAiEq] at hDiv
    have hGap : (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k + e_log / Real.sqrt L_Ai ≤
        ε / c_d * tallBridgeHeightScale k := by
      have h1 : (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k ≤ (3 * ε / 8) / c_d * tallBridgeHeightScale k :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hη_ε]) hcdPos.le) hSqKPos.le
      have h2 : (3 * ε / 8) / c_d * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k ≤
          ε / c_d * tallBridgeHeightScale k := by
        have hEq : (3 * ε / 8) / c_d * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k =
            (1 / 2 : ℝ) * (ε / c_d * tallBridgeHeightScale k) := by ring
        rw [hEq]; nlinarith only [show 0 < ε / c_d * tallBridgeHeightScale k by positivity]
      linarith only [h1, hErrLog, h2]
    have hSplit : (airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η)) / c_d * tallBridgeHeightScale k -
        (airySubintervalProfile a b α β c a (((j.val : ℝ) + 1) / (k : ℝ)) + (-ε)) / c_d * tallBridgeHeightScale k =
        ε / c_d * tallBridgeHeightScale k - (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k := by ring
    linarith only [hAoGe, hYdiv, hGap, hSplit]
  have hDomY : ∀ Y ∈ D_ext, normalizedEndpoint a_Ai b_Ai 0 b_Ai m_top Y ≤ fun j => b_o (topBridgePick hmTopLtN j) := by
    intro Y hYD j
    have hCut1 : bridgeCutTime aU bU habU.le unitTimeOne = bU := Subtype.ext (by rw [bridgeCutTime_coe]; simp [unitTimeOne, bU])
    have hClampB : clampUnitTime b = bU := Subtype.ext (clampUnitTime_eq bU.2)
    have hRank := hEndRank unitTimeOne b_o (fun i => congrFun hpEndO i) j
    rw [hCut1, ← hClampB] at hRank
    have hyLoW : ((j.val : ℝ) + 1) / (k : ℝ) + 2 * η ≤ w := by
      have h1 : (j.val : ℝ) ≤ (m_top : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have h2 : (m_top : ℝ) ≤ (w - 3 * η) * (k : ℝ) := Nat.floor_le (by nlinarith only [hη_w, hw0, hkPos])
      rw [← mul_le_mul_iff_left₀ hkPos, add_mul, div_mul_cancel₀ _ hkPos.ne']
      nlinarith only [h1, h2, h4k, hkPos, hηPos]
    have hModB := hMod b ⟨hab.le, le_rfl⟩ (((j.val : ℝ) + 1) / (k : ℝ)) (((j.val : ℝ) + 1) / (k : ℝ) + 2 * η)
      (by positivity) (by linarith only [hηPos]) hyLoW
    have hSub23 : (((j.val : ℝ) + 1) / (k : ℝ) + 2 * η) ^ (2 / 3 : ℝ) - (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) ≤
        (6 * η) ^ (2 / 3 : ℝ) :=
      (rpow_two_thirds_sub_le (by positivity) (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) (by linarith only [hηPos]) (by norm_num))
    have hKmLe : K_m * (6 * η) ^ (2 / 3 : ℝ) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right (by dsimp only [K_tot]; linarith only [hKai0]) (Real.rpow_nonneg (by positivity) _)).trans hMod6η
    have hB0 := hRight (((j.val : ℝ) + 1) / (k : ℝ)) ⟨by positivity, by linarith only [hyLoW, hηPos]⟩
    have hBoGe : (airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η)) /
        c_d * tallBridgeHeightScale k ≤ b_o (topBridgePick hmTopLtN j) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcdPos, mul_comm (b_o _)]
      have h1 := mul_le_mul_of_nonneg_right (show airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η) ≤
          c_d * (b_o (topBridgePick hmTopLtN j) / tallBridgeHeightScale k) by
        have := mul_le_mul_of_nonneg_left hSub23 hKm; linarith only [hB0, hModB, this, hKmLe, hRank]) hSqKPos.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hSqKPos.ne'] at h1
    have hY := (hYD.1 j).2
    have hPhys1 : physicalTime a_Ai b_Ai unitTimeOne = b_Ai := by rw [physicalTime_apply]; simp [unitTimeOne]
    have hAiEq := airyReferenceHeight_subinterval_eq (α := α) (β := β) (sh := -ε) hab hc hk0 j.val unitTimeOne
    dsimp only at hAiEq
    rw [hPhys1] at hAiEq
    have habEq : a + d * (unitTimeOne : ℝ) = b := by dsimp only [d, unitTimeOne]; ring
    rw [habEq] at hAiEq
    have hYdiv : normalizedEndpoint a_Ai b_Ai 0 b_Ai m_top Y j ≤
        (airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) + (-ε)) / c_d * tallBridgeHeightScale k +
        e_log / Real.sqrt L_Ai := by
      unfold normalizedEndpoint; rw [sub_zero, hbaAi]
      have hDiv := div_le_div_of_nonneg_right hY (Real.sqrt_pos.mpr hLpos).le
      rw [add_div] at hDiv; rwa [hAiEq] at hDiv
    have hGap : (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k + e_log / Real.sqrt L_Ai ≤
        ε / c_d * tallBridgeHeightScale k := by
      have h1 : (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k ≤ (3 * ε / 8) / c_d * tallBridgeHeightScale k :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hη_ε]) hcdPos.le) hSqKPos.le
      have h2 : (3 * ε / 8) / c_d * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k ≤
          ε / c_d * tallBridgeHeightScale k := by
        have hEq : (3 * ε / 8) / c_d * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k =
            (1 / 2 : ℝ) * (ε / c_d * tallBridgeHeightScale k) := by ring
        rw [hEq]; nlinarith only [show 0 < ε / c_d * tallBridgeHeightScale k by positivity]
      linarith only [h1, hErrLog, h2]
    have hSplit : (airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η)) / c_d * tallBridgeHeightScale k -
        (airySubintervalProfile a b α β c b (((j.val : ℝ) + 1) / (k : ℝ)) + (-ε)) / c_d * tallBridgeHeightScale k =
        ε / c_d * tallBridgeHeightScale k - (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k := by ring
    linarith only [hBoGe, hYdiv, hGap, hSplit]
  -- Verify lower-wall domination on `G_cut := scaleBridgeFamily c_d ⁻¹' E_int`!
  let G_cut : Set (BridgeFamily n) := scaleBridgeFamily c_d ⁻¹' E_int
  have hGcutM : MeasurableSet G_cut := hEintM.preimage (continuous_scaleBridgeFamily c_d).measurable
  have hWallDom : ∀ p ∈ G_cut, ∀ Y ∈ D_ext,
      normalizedFloor a_Ai b_Ai 0 m_top Y ≤ fun u => (p (topBridgeLowerIndex hmTopLtN) u : EReal) := by
    intro p hp Y hYD u
    apply EReal.coe_le_coe_iff.mpr
    have hAppU := (mem_iInter.mp hp.2) u
    have hvAnti : Antitone (fun i => scaleBridgeFamily c_d p i u / tallBridgeHeightScale k) := fun i₁ i₂ hij => by
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hp.1 u i₁ i₂ hlt).le) hSqKPos.le
    have hRank := (tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppU).1
      (topBridgeLowerIndex hmTopLtN) w hw0 hwM.le (by
        rw [div_le_iff₀ hkPos]
        simp only [topBridgeLowerIndex, Nat.cast_add, Nat.cast_one]
        have h1 : (m_top : ℝ) ≤ (w - 3 * η) * (k : ℝ) := Nat.floor_le (by nlinarith only [hη_w, hw0, hkPos])
        nlinarith only [h1, h4k, hkPos, hηPos])
    rw [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc] at hRank
    let t_u : ℝ := (bridgeCutTime aU bU habU.le u : ℝ)
    have htuEq : t_u = a + d * (u : ℝ) := by dsimp only [t_u, d]; rw [bridgeCutTime_coe]
    have htuIn : t_u ∈ Icc a b := hCutIn u
    have hFl := hFloor t_u htuIn; rw [hClampCut u] at hFl
    -- Bound `A(t_u, (m_top + 2) / k) ≤ A(t_u, w) + ε / 4` using `w - 3 η ≤ (m_top + 2) / k`!
    have hmGe : w - 3 * η ≤ (((m_top + 1 : ℕ) : ℝ) + 1) / (k : ℝ) := by
      rw [le_div_iff₀ hkPos]
      have h1 : (w - 3 * η) * (k : ℝ) < (m_top : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast; linarith only [h1]
    have hAiDiff : airySubintervalProfile a b α β c t_u ((((m_top + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) ≤
        airySubintervalProfile a b α β c t_u w + ε / 4 := by
      unfold airySubintervalProfile
      have hwSub : 0 ≤ w - 3 * η := by linarith only [hη_w, hw0]
      have hDiff : w ^ (2 / 3 : ℝ) - ((((m_top + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) ≤ (6 * η) ^ (2 / 3 : ℝ) := by
        have h1 := Real.rpow_le_rpow hwSub hmGe (by norm_num : (0 : ℝ) ≤ 2 / 3)
        have h2 := rpow_two_thirds_sub_le hwSub (by positivity : 0 ≤ 3 * η)
        rw [sub_add_cancel] at h2
        have h3 := Real.rpow_le_rpow (by positivity) (by linarith only [hηPos] : 3 * η ≤ 6 * η) (by norm_num : (0 : ℝ) ≤ 2 / 3)
        linarith only [h1, h2, h3]
      have hKaiLe : K_ai * (6 * η) ^ (2 / 3 : ℝ) ≤ ε / 4 :=
        (mul_le_mul_of_nonneg_right (by dsimp only [K_tot]; linarith only [hKm]) (Real.rpow_nonneg (by positivity) _)).trans hMod6η
      have hMul := mul_le_mul_of_nonneg_left hDiff hKai0.le
      change _ ≤ _ + ε / 4
      dsimp only [K_ai] at hMul hKaiLe
      linarith only [hMul, hKaiLe]
    have hPuGe : (airySubintervalProfile a b α β c t_u ((((m_top + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η)) /
        c_d * tallBridgeHeightScale k ≤ p (topBridgeLowerIndex hmTopLtN) u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcdPos, mul_comm (p _ u)]
      have h1 := mul_le_mul_of_nonneg_right (by linarith only [hRank, hFl, hAiDiff] :
        airySubintervalProfile a b α β c t_u ((((m_top + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η) ≤
        c_d * (p (topBridgeLowerIndex hmTopLtN) u / tallBridgeHeightScale k)) hSqKPos.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hSqKPos.ne'] at h1
    have hPhysIn : physicalTime a_Ai b_Ai u ∈ Icc a_Ai b_Ai := by
      rw [physicalTime_apply]; exact ⟨by nlinarith only [habAi, u.2.1, u.2.2], by nlinarith only [habAi, u.2.1, u.2.2]⟩
    have hYfl := hYD.2 (physicalTime a_Ai b_Ai u) hPhysIn
    have hAiEq := airyReferenceHeight_subinterval_eq (α := α) (β := β) (sh := -ε) hab hc hk0 (m_top + 1) u
    dsimp only at hAiEq
    rw [← htuEq] at hAiEq
    have hYdiv : (Y (m_top + 1) (physicalTime a_Ai b_Ai u) - 0) / Real.sqrt (b_Ai - a_Ai) ≤
        (airySubintervalProfile a b α β c t_u ((((m_top + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) + (-ε)) /
          c_d * tallBridgeHeightScale k + e_log / Real.sqrt L_Ai := by
      rw [sub_zero, hbaAi]
      have hDiv := div_le_div_of_nonneg_right hYfl (Real.sqrt_pos.mpr hLpos).le
      rw [add_div] at hDiv; rwa [hAiEq] at hDiv
    have hGap : (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k + e_log / Real.sqrt L_Ai ≤
        ε / c_d * tallBridgeHeightScale k := by
      have h1 : (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k ≤ (3 * ε / 8) / c_d * tallBridgeHeightScale k :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hη_ε]) hcdPos.le) hSqKPos.le
      have h2 : (3 * ε / 8) / c_d * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k ≤
          ε / c_d * tallBridgeHeightScale k := by
        have hEq : (3 * ε / 8) / c_d * tallBridgeHeightScale k + ε / (8 * c_d) * tallBridgeHeightScale k =
            (1 / 2 : ℝ) * (ε / c_d * tallBridgeHeightScale k) := by ring
        rw [hEq]; nlinarith only [show 0 < ε / c_d * tallBridgeHeightScale k by positivity]
      linarith only [h1, hErrLog, h2]
    have hSplit : (airySubintervalProfile a b α β c t_u ((((m_top + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) - (ε / 4 + 2 * η)) / c_d * tallBridgeHeightScale k -
        (airySubintervalProfile a b α β c t_u ((((m_top + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) + (-ε)) / c_d * tallBridgeHeightScale k =
        ε / c_d * tallBridgeHeightScale k - (ε / 4 + 2 * η) / c_d * tallBridgeHeightScale k := by ring
    linarith only [hPuGe, hYdiv, hGap, hSplit]
  -- Apply `topBridge_lowerCrossing_le_gibbsReference` at probe index `i_probe` with barrier `g_bar`!
  let g_bar : UnitPath :=
    ⟨fun u => (airySubintervalProfile a b α β c (a + d * (u : ℝ)) (4 * η) - 2 * ε) / c_d * tallBridgeHeightScale k,
      by unfold airySubintervalProfile; fun_prop⟩
  have hAccO : 0 < independentUnitBridges a_o b_o (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered]
    exact freeBridgeOrdered_mass_pos haoA hboA
  have hLowCross := topBridge_lowerCrossing_le_gibbsReference hmTopLtN a_o b_o (fun _ => ⊥) continuous_const hAccO
    hGibbsAi habAi hDextM hDextHalf hDomX hDomY hGcutM hWallDom i_probe g_bar
  rw [← freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance] at hLowCross
  -- Bound the Airy lower-crossing probability by `μ_raw Bandᶜ < 1/16`!
  have hAiCrossLe : μ_ai (extractBlock a_Ai b_Ai 0 m_top ⁻¹'
      (normalizeTopBlock a_Ai b_Ai 0 ⁻¹' (bridgeProfile true i_probe g_bar)ᶜ)) ≤ μ_raw Bandᶜ := by
    have hMeasEv : MeasurableSet (extractBlock a_Ai b_Ai 0 m_top ⁻¹'
        (normalizeTopBlock a_Ai b_Ai 0 ⁻¹' (bridgeProfile true i_probe g_bar)ᶜ)) :=
      (measurable_extractBlock a_Ai b_Ai 0 m_top)
        ((continuous_normalizeTopBlock a_Ai b_Ai 0 m_top).measurable (measurableSet_bridgeProfile true i_probe g_bar).compl)
    rw [Measure.map_apply (measurable_affineShift _ _) hMeasEv]
    refine measure_mono fun X hX hInBand => hX ?_
    intro u
    simp only [↓reduceIte, normalizeTopBlock_apply, extractBlock, zero_add,
      ContinuousMap.comp_apply, sub_zero, hbaAi, affineShift_apply]
    have hTle : L_Ai / 2 ≤ max 1 (D_ai * onScaleTime k) := by
      refine le_trans (le_of_eq ?_) (le_max_right 1 _); dsimp only [L_Ai, D_ai]; ring
    have hPhysIn : physicalTime a_Ai b_Ai u ∈ Icc (-(max 1 (D_ai * onScaleTime k))) (max 1 (D_ai * onScaleTime k)) := by
      rw [physicalTime_apply]; dsimp only [a_Ai, b_Ai]
      exact ⟨by nlinarith only [hLpos, hTle, u.2.1, u.2.2], by nlinarith only [hLpos, hTle, u.2.1, u.2.2]⟩
    have hiLtBand : i_probe.val < P_nat * k + 1 := by
      have h1 : idx_p < m * k := hIdxLt.trans hmTopLtN
      have h2 : m * k ≤ (m + 2) * k := Nat.mul_le_mul_right k (by omega)
      dsimp only [i_probe, P_nat]; omega
    have hXi := (abs_le.mp (hInBand i_probe.val hiLtBand (physicalTime a_Ai b_Ai u) hPhysIn)).1
    have hAiEq := airyReferenceHeight_subinterval_eq (α := α) (β := β) (sh := -ε) hab hc hk0 i_probe.val u
    dsimp only at hAiEq
    have hDiv := div_le_div_of_nonneg_right (show (airyReferenceHeight i_probe.val (physicalTime a_Ai b_Ai u) +
        (slope * physicalTime a_Ai b_Ai u + intercept)) - e_log ≤
        X i_probe.val (physicalTime a_Ai b_Ai u) + (slope * physicalTime a_Ai b_Ai u + intercept) by
      linarith only [hXi]) (Real.sqrt_pos.mpr hLpos).le
    rw [sub_div, hAiEq] at hDiv
    have hiLe4η : ((i_probe.val : ℝ) + 1) / (k : ℝ) ≤ 4 * η := by
      rw [div_le_iff₀ hkPos]
      have h1 : (idx_p : ℝ) ≤ 3 * η * (k : ℝ) := Nat.floor_le (by positivity)
      change (idx_p : ℝ) + 1 ≤ 4 * η * (k : ℝ); nlinarith only [h1, h4k, hkPos, hηPos]
    have hMono4η : airySubintervalProfile a b α β c (a + d * (u : ℝ)) (4 * η) ≤
        airySubintervalProfile a b α β c (a + d * (u : ℝ)) (((i_probe.val : ℝ) + 1) / (k : ℝ)) := by
      unfold airySubintervalProfile
      have hPow := Real.rpow_le_rpow (by positivity) hiLe4η (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hCoef : 0 ≤ (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
      nlinarith only [hPow, hCoef]
    have hStep1 : (airySubintervalProfile a b α β c (a + d * (u : ℝ)) (4 * η) + (-ε)) / c_d * tallBridgeHeightScale k ≤
        (airySubintervalProfile a b α β c (a + d * (u : ℝ)) (((i_probe.val : ℝ) + 1) / (k : ℝ)) + (-ε)) /
          c_d * tallBridgeHeightScale k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add_left hMono4η (-ε)) hcdPos.le) hSqKPos.le
    have hStep2 : e_log / Real.sqrt L_Ai ≤ ε / c_d * tallBridgeHeightScale k := by
      have h1 : ε / (8 * c_d) * tallBridgeHeightScale k ≤ ε / c_d * tallBridgeHeightScale k := by
        have hEq : ε / (8 * c_d) * tallBridgeHeightScale k = (1 / 8 : ℝ) * (ε / c_d * tallBridgeHeightScale k) := by ring
        rw [hEq]; nlinarith only [show 0 < ε / c_d * tallBridgeHeightScale k by positivity]
      exact hErrLog.le.trans h1
    change (airySubintervalProfile a b α β c (a + d * (u : ℝ)) (4 * η) - 2 * ε) / c_d * tallBridgeHeightScale k ≤
      (X i_probe.val (physicalTime a_Ai b_Ai u) + (slope * physicalTime a_Ai b_Ai u + intercept)) / Real.sqrt L_Ai
    have hSplit : (airySubintervalProfile a b α β c (a + d * (u : ℝ)) (4 * η) - 2 * ε) / c_d * tallBridgeHeightScale k =
        (airySubintervalProfile a b α β c (a + d * (u : ℝ)) (4 * η) + (-ε)) / c_d * tallBridgeHeightScale k -
        ε / c_d * tallBridgeHeightScale k := by ring
    linarith only [hDiv, hStep1, hStep2, hSplit]
  -- Intersect `G_cut` with `{p | ∀ u, g_bar u ≤ p (topBridgePick hmTopLtN i_probe) u}`!
  let Q := freeOrderedBridgeMeasure a_o b_o
  haveI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability haoA hboA
  have hGcutC : Q G_cutᶜ < ENNReal.ofReal (1 / 8 : ℝ) := by
    have hAdd := measure_add_measure_compl (μ := Q) hGcutM
    rw [measure_univ] at hAdd
    by_contra! hGe
    have hSum := ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hProbO hGe
    rw [hAdd, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, ENNReal.ofReal_one] at hSum
    exact lt_irrefl 1 hSum
  let F_bad : Set (BridgeFamily n) := {p | ∃ u : UnitTime, p (topBridgePick hmTopLtN i_probe) u < g_bar u}
  have hFbadLt : Q F_bad < ENNReal.ofReal (1 / 4 : ℝ) := by
    have h2 : 2 * μ_raw Bandᶜ < ENNReal.ofReal (1 / 8 : ℝ) := by
      have h1 := ENNReal.mul_lt_mul_right (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hBandCompLt
      rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 16 : ℝ) = ENNReal.ofReal (1 / 8 : ℝ) by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num] at h1
      exact h1
    refine hLowCross.trans_lt ?_
    have h1 := ENNReal.add_lt_add hGcutC ((mul_le_mul_right hAiCrossLe 2).trans_lt h2)
    rwa [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] at h1
  have hNE : (G_cut ∩ F_badᶜ).Nonempty := by
    by_contra hEmp
    have hCov : (univ : Set (BridgeFamily n)) ⊆ G_cutᶜ ∪ F_bad := fun p _ => by
      by_cases hpG : p ∈ G_cut
      · by_cases hpF : p ∈ F_bad
        · exact Or.inr hpF
        · exact False.elim (hEmp ⟨p, hpG, hpF⟩)
      · exact Or.inl hpG
    have h1 : (1 : ℝ≥0∞) ≤ Q G_cutᶜ + Q F_bad := by
      calc (1 : ℝ≥0∞) = Q univ := measure_univ.symm
        _ ≤ Q (G_cutᶜ ∪ F_bad) := measure_mono hCov
        _ ≤ Q G_cutᶜ + Q F_bad := measure_union_le _ _
    have h2 : Q G_cutᶜ + Q F_bad < ENNReal.ofReal (3 / 8 : ℝ) := by
      have h := ENNReal.add_lt_add hGcutC hFbadLt
      rwa [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 8 : ℝ) + 1 / 4 = 3 / 8 by norm_num] at h
    have h3 : ENNReal.ofReal (3 / 8 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact lt_irrefl 1 (h1.trans_lt (h2.trans h3))
  obtain ⟨p, hpG, hpGood⟩ := hNE
  have hpGe : g_bar u_t ≤ p (topBridgePick hmTopLtN i_probe) u_t := by
    by_contra! hLt; exact hpGood ⟨u_t, hLt⟩
  -- Extract `A(t, 4 η) - 2 ε ≤ c_d * p i_probe u_t / √k ≤ G_inv(t, η) + 2 η ≤ G_inv(t, 0) + 2 η`!
  have hAppUt := (mem_iInter.mp hpG.2) u_t
  have hvAnti : Antitone (fun i => scaleBridgeFamily c_d p i u_t / tallBridgeHeightScale k) := fun i₁ i₂ hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hpG.1 u_t i₁ i₂ hlt).le) hSqKPos.le
  have hRank := (tallEmpiricalRank_bounds_of_tailApprox hk0 hM0 hηPos (hLim.total _) (hSuppAll _) hvAnti hAppUt).2
    (topBridgePick hmTopLtN i_probe) η hηPos (by dsimp only [M]; linarith only [hη_w, hwM, hηPos]) (by
      rw [le_div_iff₀ hkPos]
      change (η + 2 * η) * (k : ℝ) ≤ (idx_p : ℝ) + 1
      have h1 : 3 * η * (k : ℝ) < (idx_p : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith only [h1])
  rw [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc, ← hClampT] at hRank
  have hPtBnd : airySubintervalProfile a b α β c t (4 * η) - 2 * ε ≤
      c_d * (p (topBridgePick hmTopLtN i_probe) u_t / tallBridgeHeightScale k) := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpGe hSqKPos.le) hcdPos.le
    change c_d * ((airySubintervalProfile a b α β c (a + d * (u_t : ℝ)) (4 * η) - 2 * ε) / c_d *
      tallBridgeHeightScale k / tallBridgeHeightScale k) ≤ _ at h1
    have hAtEq : a + d * (u_t : ℝ) = t := by dsimp only [u_t, d]; rw [mul_div_cancel₀ _ hd.ne']; ring
    rw [hAtEq, mul_div_cancel_right₀ _ hSqKPos.ne', mul_div_cancel₀ _ hcdPos.ne'] at h1
    exact h1
  have hGηLe0 : invertedHeight (ν (clampUnitTime t)) η ≤ invertedHeight (ν (clampUnitTime t)) 0 := by
    haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
    have hRealU : (ν (clampUnitTime t)).real univ = M := by
      rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
    have hNE := (upperTailQuantile_levels_of_compact_support (hSuppAll (clampUnitTime t)) hηPos
      (hRealU ▸ (by dsimp only [M]; linarith only [hη_w, hwM, hηPos] : η ≤ M))).1
    have hNE0 : {x : ℝ | (ν (clampUnitTime t)).real (Ici x) = 0}.Nonempty := by
      refine ⟨R_s + 1, ?_⟩
      have hZero : (ν (clampUnitTime t)) (Ici (R_s + 1)) = 0 :=
        measure_mono_null (t := (Icc (-R_s) R_s)ᶜ)
          (fun w (hw : R_s + 1 ≤ w) (hIn : w ∈ Icc (-R_s) R_s) => by linarith only [hw, hIn.2])
          (hSuppAll (clampUnitTime t))
      show (ν (clampUnitTime t)).real (Ici (R_s + 1)) = 0
      rw [measureReal_def, hZero, ENNReal.toReal_zero]
    rw [invertedHeight_of_pos _ hηPos,
      show invertedHeight (ν (clampUnitTime t)) 0 = sInf {x : ℝ | (ν (clampUnitTime t)).real (Ici x) = 0} from by
        unfold invertedHeight; exact if_pos rfl]
    refine le_csInf hNE0 fun z hz => csSup_le hNE fun r hr => ?_
    change (ν (clampUnitTime t)).real (Ici z) = 0 at hz
    change η ≤ (ν (clampUnitTime t)).real (Ici r) at hr
    by_contra! hGt
    have hLe : (ν (clampUnitTime t)).real (Ici r) ≤ (ν (clampUnitTime t)).real (Ici z) :=
      measureReal_mono (Ici_subset_Ici.mpr hGt.le) (measure_ne_top _ _)
    rw [hz] at hLe
    exact not_le_of_gt hηPos (hr.trans hLe)
  have hAiAt0 : airySubintervalProfile a b α β c t 0 - airySubintervalProfile a b α β c t (4 * η) ≤ ε / 4 := by
    unfold airySubintervalProfile
    rw [Real.zero_rpow (by norm_num), mul_zero, sub_zero]
    have h1 := Real.rpow_le_rpow (by positivity) (by linarith only [hηPos] : 4 * η ≤ 6 * η) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hKaiLe : K_ai * (6 * η) ^ (2 / 3 : ℝ) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right (by dsimp only [K_tot]; linarith only [hKm]) (Real.rpow_nonneg (by positivity) _)).trans hMod6η
    have h2 := mul_le_mul_of_nonneg_left h1 hKai0.le
    dsimp only [K_ai] at h2 hKaiLe
    linarith only [h2, hKaiLe]
  linarith only [hAiAt0, hPtBnd, hRank, hGηLe0, hη_ε, hε]

/-! ### Part 4: Proposition 9.6 Part 2 (Two-Sided Concavity & Lipschitz Bound on Upper Edge) -/

/-- **Proposition 9.6 Part 2 (`tallLimit_prop96_part2`)**:
For any `B ≥ 10`, there exists `C₁ = C₁(B) > 1` such that for every strict-slope limit
`ν` as in `tallLimit_prop96_part1`, setting `γ(t) := invertedHeight (ν (clampUnitTime t)) 0`:
1. For every `a, b ∈ [3 B⁻¹, 1 - 3 B⁻¹]` with `a < b` and every `t ∈ [a, b]`:
   `C₁⁻¹ * (b - t) * (t - a) ≤ γ t - ((b - t) / (b - a) * γ a + (t - a) / (b - a) * γ b) ∧
    γ t - ((b - t) / (b - a) * γ a + (t - a) / (b - a) * γ b) ≤ C₁ * (b - t) * (t - a)`,
2. For every `t, t' ∈ [3 B⁻¹, 1 - 3 B⁻¹]`:
   `|γ t - γ t'| ≤ (40 * B ^ 2 + C₁) * |t - t'|`. -/
theorem tallLimit_prop96_part2 {B : ℝ} (hB : 10 ≤ B) :
    ∃ C₁ : ℝ, 1 < C₁ ∧
      ∀ {L δ : ℝ} {m : ℕ} {G₀ H₀ : ℝ → ℝ} {ν : UnitTime → Measure ℝ},
        2 * B ^ 4 ≤ L → 1 ≤ m → L ^ (3 / 2 : ℝ) = (m : ℝ) →
        0 < δ → δ ≤ (2 / 3 : ℝ) * (B / 2) / L ^ (1 / 2 : ℝ) →
        TallRectangleEndpointProfile L (B / 2) G₀ →
        TallRectangleEndpointProfile L (B / 2) H₀ →
        G₀ 0 = 0 → H₀ 0 = 0 →
        IsTallFixedBridgeLimit L (strictSlopeProfile δ G₀) (strictSlopeProfile δ H₀) ν →
        let γ : ℝ → ℝ := fun t => invertedHeight (ν (clampUnitTime t)) 0
        (∀ a b : ℝ, a ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹) → b ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹) → a < b →
          ∀ t ∈ Icc a b,
            C₁⁻¹ * (b - t) * (t - a) ≤ γ t - ((b - t) / (b - a) * γ a + (t - a) / (b - a) * γ b) ∧
            γ t - ((b - t) / (b - a) * γ a + (t - a) / (b - a) * γ b) ≤ C₁ * (b - t) * (t - a)) ∧
        (∀ t ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹), ∀ t' ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹),
          |γ t - γ t'| ≤ (40 * B ^ 2 + C₁) * |t - t'|) := by
  have hB0 : 0 < B := by linarith only [hB]
  obtain ⟨c_lo, hcLoPos, _, hProp1⟩ := tallLimit_prop96_part1 hB
  let C_low : ℝ := coarseLowerAiryConstant 1 B
  have hClowPos : 0 < C_low := coarseLowerAiryConstant_pos hB0.le
  -- Choose Airy upper-comparison coefficient `K_hi > 0` and curvature `c_hi = 9 π² / (16 K_hi³)`:
  let K_hi : ℝ := min ((3 / 2 : ℝ) * c_lo) ((1 / 9 : ℝ) * B ^ (-(2 / 3 : ℝ)))
  have hKhiPos : 0 < K_hi := lt_min (by positivity) (by positivity)
  let c_hi : ℝ := 9 * Real.pi ^ 2 / (16 * K_hi ^ 3)
  have hcHiPos : 0 < c_hi := by dsimp only [c_hi]; positivity
  -- Choose Airy lower-comparison coefficient `K_lo > 0` and curvature `c_lo_ai = 9 π² / (16 K_lo³)`:
  let K_lo : ℝ := max (max (10 * B) (C_low + 4 * B ^ 2 + 1)) (3 * Real.pi / 4 + 1)
  have hKloPos : 0 < K_lo := lt_of_lt_of_le (by positivity : 0 < 10 * B) ((le_max_left _ _).trans (le_max_left _ _))
  let c_lo_ai : ℝ := 9 * Real.pi ^ 2 / (16 * K_lo ^ 3)
  have hcLoAiPos : 0 < c_lo_ai := by dsimp only [c_lo_ai]; positivity
  have hcLoAiLe1 : c_lo_ai ≤ 1 := by
    dsimp only [c_lo_ai]
    have hKGe : 3 * Real.pi / 4 ≤ K_lo := (by linarith : 3 * Real.pi / 4 ≤ 3 * Real.pi / 4 + 1).trans (le_max_right _ _)
    have hKGe1 : 1 ≤ K_lo := (by linarith only [hB] : (1 : ℝ) ≤ 10 * B).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hSq : 9 * Real.pi ^ 2 / 16 ≤ K_lo ^ 2 := by
      have h1 := mul_self_le_mul_self (by positivity) hKGe
      have h2 : (3 * Real.pi / 4) * (3 * Real.pi / 4) = 9 * Real.pi ^ 2 / 16 := by ring
      rw [h2, ← sq] at h1; exact h1
    have hCub : 9 * Real.pi ^ 2 / 16 ≤ K_lo ^ 3 := by nlinarith only [hSq, hKGe1, sq_nonneg K_lo]
    rw [div_le_one (by positivity)]; linarith only [hCub]
  let C₁ : ℝ := max 2 (max c_hi c_lo_ai⁻¹)
  have hC1Gt : 1 < C₁ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have hcHiLe : c_hi ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hcLoAiGe : C₁⁻¹ ≤ c_lo_ai := by
    have h1 : c_lo_ai⁻¹ ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 := (inv_le_inv₀ (by linarith only [hC1Gt]) (inv_pos.mpr hcLoAiPos)).mpr h1
    rwa [inv_inv] at h2
  -- Helper identity: `(3 π / (4 √(9 π² / (16 K³))))^(2/3) = K` for any `K > 0`!
  have hAiryK (K : ℝ) (hK : 0 < K) :
      (3 * Real.pi / (4 * Real.sqrt (9 * Real.pi ^ 2 / (16 * K ^ 3)))) ^ (2 / 3 : ℝ) = K := by
    have hSq : Real.sqrt (9 * Real.pi ^ 2 / (16 * K ^ 3)) = 3 * Real.pi / (4 * K ^ (3 / 2 : ℝ)) := by
      have hEq : 9 * Real.pi ^ 2 / (16 * K ^ 3) = (3 * Real.pi / (4 * K ^ (3 / 2 : ℝ))) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, ← Real.rpow_natCast (K ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul hK.le, show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        ring
      rw [hEq, Real.sqrt_sq (by positivity)]
    rw [hSq]
    have hDiv : 3 * Real.pi / (4 * (3 * Real.pi / (4 * K ^ (3 / 2 : ℝ)))) = K ^ (3 / 2 : ℝ) := by
      field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos hK (3 / 2 : ℝ)).ne']
    rw [hDiv, ← Real.rpow_mul hK.le, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]
  refine ⟨C₁, hC1Gt, ?_⟩
  intro L δ m G₀ H₀ ν hL2B hm hLm hδPos hδLe hG₀ hH₀ hG₀0 hH₀0 hLim γ
  have hL1 : 1 ≤ L := by
    have hB2 : 1 ≤ B ^ 2 := by nlinarith only [hB]
    have hB4 : 1 ≤ B ^ 4 := by nlinarith only [hB2]
    linarith only [hL2B, hB4]
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  let M := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hMGe : 2 * B ^ 6 ≤ M := by
    have h1 : (2 * B ^ 4) ^ (3 / 2 : ℝ) ≤ M := Real.rpow_le_rpow (by positivity) hL2B (by norm_num)
    have h2 : (2 * B ^ 4) ^ (3 / 2 : ℝ) = 2 ^ (3 / 2 : ℝ) * B ^ 6 := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 4,
        ← Real.rpow_mul hB0.le, show (4 : ℕ) * (3 / 2 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    have h23 : (2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [h2] at h1; nlinarith only [h1, h23, pow_pos hB0 6]
  have hB5Pos : 0 < B ^ 5 := pow_pos hB0 5
  have hB5M : B ^ 5 < M := by
    have hEq6 : B ^ 6 = B * B ^ 5 := by ring
    nlinarith only [hMGe, hB, hB5Pos, hEq6]
  have hGProf := strictSlopeProfile_tallRectangleEndpointProfile hL1 (by positivity : 0 < B / 2) hδPos hδLe hG₀ hG₀0
  have hHProf := strictSlopeProfile_tallRectangleEndpointProfile hL1 (by positivity : 0 < B / 2) hδPos hδLe hH₀ hH₀0
  rw [show 2 * (B / 2) = B by ring] at hGProf hHProf
  have hUpAll := tallLimit_coarse_upper_bound hL1 hB hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim
  have hLowAll := tallLimit_coarse_lower_bound hL1 hB hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim
  have hP1 := (hProp1 hL2B hm hLm hδPos hδLe hG₀ hH₀ hG₀0 hH₀0 hLim).1
  have hSupp : ∃ R > 0, ∀ t : UnitTime, (ν t) (Icc (-R) R)ᶜ = 0 := by
    refine ⟨max (2 * B * L) (4 * B ^ 2), by positivity, fun t => ?_⟩
    refine measure_mono_null (t := (Icc (-(2 * B * L)) (4 * B ^ 2))ᶜ) ?_ (hUpAll.2 t)
    intro x hx hIn
    exact hx ⟨by linarith only [le_max_left (2 * B * L) (4 * B ^ 2), hIn.1],
      by linarith only [le_max_right (2 * B * L) (4 * B ^ 2), hIn.2]⟩
  have hγBounds (s : ℝ) : 0 ≤ γ s ∧ γ s ≤ 4 * B ^ 2 := by
    refine ⟨hLowAll.1 (clampUnitTime s), ?_⟩
    have h1 := hUpAll.1 (clampUnitTime s) 0 ⟨le_rfl, hM0.le⟩
    rw [zero_div, Real.zero_rpow (by norm_num), sub_zero] at h1
    exact h1
  -- Step 1: Two-sided concavity on every `[a, b] ⊆ [3 B⁻¹, 1 - 3 B⁻¹]`!
  have hConc : ∀ a b : ℝ, a ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹) → b ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹) → a < b →
      ∀ t ∈ Icc a b,
        C₁⁻¹ * (b - t) * (t - a) ≤ γ t - ((b - t) / (b - a) * γ a + (t - a) / (b - a) * γ b) ∧
        γ t - ((b - t) / (b - a) * γ a + (t - a) / (b - a) * γ b) ≤ C₁ * (b - t) * (t - a) := by
    intro a b ha hb hab t ht
    have hba : 0 < b - a := sub_pos.mpr hab
    have ha0 : 0 < a := (by positivity : (0 : ℝ) < 3 * B⁻¹).trans_le ha.1
    have hb1 : b < 1 := hb.2.trans_lt (by linarith only [inv_pos.mpr hB0])
    have hSub : Icc a b ⊆ Icc (3 * B⁻¹) (1 - 3 * B⁻¹) := fun s hs => ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
    -- Affine chord coefficients `α + β * s = (b - s)/(b - a) * γ a + (s - a)/(b - a) * γ b`!
    let α_ch : ℝ := (b * γ a - a * γ b) / (b - a)
    let β_ch : ℝ := (γ b - γ a) / (b - a)
    have hChord (s : ℝ) : α_ch + β_ch * s = (b - s) / (b - a) * γ a + (s - a) / (b - a) * γ b := by
      dsimp only [α_ch, β_ch]; field_simp [hba.ne']; ring
    have hChordBounds (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ α_ch + β_ch * s ∧ α_ch + β_ch * s ≤ 4 * B ^ 2 := by
      rw [hChord s]
      have hw1 : 0 ≤ (b - s) / (b - a) := div_nonneg (sub_nonneg.mpr hs.2) hba.le
      have hw2 : 0 ≤ (s - a) / (b - a) := div_nonneg (sub_nonneg.mpr hs.1) hba.le
      have hSum : (b - s) / (b - a) + (s - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
      constructor
      · exact add_nonneg (mul_nonneg hw1 (hγBounds a).1) (mul_nonneg hw2 (hγBounds b).1)
      · nlinarith only [mul_le_mul_of_nonneg_left (hγBounds a).2 hw1,
          mul_le_mul_of_nonneg_left (hγBounds b).2 hw2, hSum]
    have hModAll : ∀ s ∈ Icc a b, ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ B ^ 5 →
        invertedHeight (ν (clampUnitTime s)) y₁ - invertedHeight (ν (clampUnitTime s)) y₂ ≤
          10 * B * (y₂ ^ (2 / 3 : ℝ) - y₁ ^ (2 / 3 : ℝ)) :=
      fun s hs y₁ y₂ hy1 hy12 hy2 => (hP1 s (hSub hs) y₁ y₂ hy1 hy12 hy2).2
    have hB5Pow : (B ^ 5) ^ (2 / 3 : ℝ) = B ^ (10 / 3 : ℝ) := by
      rw [← Real.rpow_natCast B 5, ← Real.rpow_mul hB0.le]; norm_num
    -- 1a. Lower bound via `continuum_airy_subinterval_lower` with `(α_ch, β_ch, c_lo_ai)`!
    have hLower : C₁⁻¹ * (b - t) * (t - a) ≤ γ t - (α_ch + β_ch * t) := by
      have hLowCmp := continuum_airy_subinterval_lower hL1 hm hLm hGProf.1.2.1 hHProf.1.2.1 hLim hSupp
        ha0 hab hb1 hB5Pos hB5M hcLoAiPos (by positivity : (0 : ℝ) ≤ 10 * B) hModAll
        (fun y hy => by
          unfold airySubintervalProfile
          rw [sub_self, mul_zero, add_zero, hAiryK K_lo hKloPos, hChord a, div_self hba.ne', one_mul, sub_self, zero_div, zero_mul, add_zero]
          have h1 := (hP1 a ha 0 y le_rfl hy.1 hy.2).2
          rw [Real.zero_rpow (by norm_num), sub_zero] at h1
          have hKGe : 10 * B ≤ K_lo := (le_max_left _ _).trans (le_max_left _ _)
          have hMul := mul_le_mul_of_nonneg_right hKGe (Real.rpow_nonneg hy.1 (2 / 3 : ℝ))
          change γ a - K_lo * y ^ (2 / 3 : ℝ) ≤ _; dsimp only [γ] at h1 ⊢; linarith only [h1, hMul])
        (fun y hy => by
          unfold airySubintervalProfile
          rw [sub_self, mul_zero, zero_mul, add_zero, hAiryK K_lo hKloPos, hChord b, sub_self, zero_div, zero_mul, zero_add, div_self hba.ne', one_mul]
          have h1 := (hP1 b hb 0 y le_rfl hy.1 hy.2).2
          rw [Real.zero_rpow (by norm_num), sub_zero] at h1
          have hKGe : 10 * B ≤ K_lo := (le_max_left _ _).trans (le_max_left _ _)
          have hMul := mul_le_mul_of_nonneg_right hKGe (Real.rpow_nonneg hy.1 (2 / 3 : ℝ))
          change γ b - K_lo * y ^ (2 / 3 : ℝ) ≤ _; dsimp only [γ] at h1 ⊢; linarith only [h1, hMul])
        (fun s hs => by
          unfold airySubintervalProfile
          rw [hAiryK K_lo hKloPos, hB5Pow]
          have hLowS := hLowAll.2 (clampUnitTime s) (B ^ 5) ⟨hB5Pos.le, hB5M.le⟩
          rw [hB5Pow] at hLowS
          have hProd1 : (b - s) * (s - a) ≤ 1 := by
            have h1 : b - s ≤ 1 := by linarith only [hb1, hs.1, ha0]
            have h2 : s - a ≤ 1 := by linarith only [hs.2, hb1, ha0]
            nlinarith only [h1, h2, sub_nonneg.mpr hs.1, sub_nonneg.mpr hs.2]
          have hB10 : (1 : ℝ) ≤ B ^ (10 / 3 : ℝ) := Real.one_le_rpow (by linarith only [hB]) (by norm_num)
          have hKGe : C_low + 4 * B ^ 2 + 1 ≤ K_lo := (le_max_right _ _).trans (le_max_left _ _)
          have hC1 : c_lo_ai * (b - s) * (s - a) ≤ 1 := by
            rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hProd1 hcLoAiPos.le).trans (by linarith only [hcLoAiLe1])
          have hC2 : α_ch + β_ch * s ≤ 4 * B ^ 2 := (hChordBounds s hs).2
          have hMul : (C_low + 4 * B ^ 2 + 1) * B ^ (10 / 3 : ℝ) ≤ K_lo * B ^ (10 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hKGe (by positivity)
          nlinarith only [hLowS, hC1, hC2, hB10, hMul])
        t ht
      unfold airySubintervalProfile at hLowCmp
      rw [Real.zero_rpow (by norm_num), mul_zero, sub_zero] at hLowCmp
      have hStep := mul_le_mul_of_nonneg_right hcLoAiGe (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1))
      dsimp only [γ]; linarith only [hLowCmp, hStep]
    -- 1b. Upper bound via `continuum_airy_subinterval_upper` with `(α_ch, β_ch, c_hi)`!
    have hUpper : γ t - (α_ch + β_ch * t) ≤ C₁ * (b - t) * (t - a) := by
      have hUpCmp := continuum_airy_subinterval_upper hL1 hm hLm hGProf.1.2.1 hHProf.1.2.1 hLim hSupp
        ha0 hab hb1 hB5Pos hB5M hcHiPos (by positivity : (0 : ℝ) ≤ 10 * B) hModAll
        (fun y hy => by
          unfold airySubintervalProfile
          rw [sub_self, mul_zero, add_zero, hAiryK K_hi hKhiPos, hChord a, div_self hba.ne', one_mul, sub_self, zero_div, zero_mul, add_zero]
          have h1 := (hP1 a ha 0 y le_rfl hy.1 hy.2).1
          rw [Real.zero_rpow (by norm_num), sub_zero] at h1
          have hKLe : K_hi ≤ (3 / 2 : ℝ) * c_lo := min_le_left _ _
          have hMul := mul_le_mul_of_nonneg_right hKLe (Real.rpow_nonneg hy.1 (2 / 3 : ℝ))
          change _ ≤ γ a - K_hi * y ^ (2 / 3 : ℝ); dsimp only [γ] at h1 ⊢; linarith only [h1, hMul])
        (fun y hy => by
          unfold airySubintervalProfile
          rw [sub_self, mul_zero, zero_mul, add_zero, hAiryK K_hi hKhiPos, hChord b, sub_self, zero_div, zero_mul, zero_add, div_self hba.ne', one_mul]
          have h1 := (hP1 b hb 0 y le_rfl hy.1 hy.2).1
          rw [Real.zero_rpow (by norm_num), sub_zero] at h1
          have hKLe : K_hi ≤ (3 / 2 : ℝ) * c_lo := min_le_left _ _
          have hMul := mul_le_mul_of_nonneg_right hKLe (Real.rpow_nonneg hy.1 (2 / 3 : ℝ))
          change _ ≤ γ b - K_hi * y ^ (2 / 3 : ℝ); dsimp only [γ] at h1 ⊢; linarith only [h1, hMul])
        (fun s hs => by
          unfold airySubintervalProfile
          rw [hAiryK K_hi hKhiPos, hB5Pow]
          have hUpS := hUpAll.1 (clampUnitTime s) (B ^ 5) ⟨hB5Pos.le, hB5M.le⟩
          have hDivPow : (B ^ 5 / B) ^ (2 / 3 : ℝ) = B ^ (8 / 3 : ℝ) := by
            rw [show B ^ 5 / B = B ^ 4 by field_simp [hB0.ne'], ← Real.rpow_natCast B 4, ← Real.rpow_mul hB0.le]; norm_num
          rw [hDivPow] at hUpS
          have hB23 : (9 / 2 : ℝ) ≤ B ^ (2 / 3 : ℝ) := by
            have hCub : (9 / 2 : ℝ) ^ 3 ≤ (B ^ (2 / 3 : ℝ)) ^ 3 := by
              rw [← Real.rpow_natCast (B ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hB0.le,
                show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
              nlinarith only [hB]
            by_contra! hLt
            have := pow_lt_pow_left₀ hLt (Real.rpow_nonneg hB0.le _) (by norm_num : 3 ≠ 0)
            linarith only [this, hCub]
          have h4B2 : 4 * B ^ 2 ≤ (8 / 9 : ℝ) * B ^ (8 / 3 : ℝ) := by
            have hSplit8 : B ^ (8 / 3 : ℝ) = B ^ 2 * B ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_natCast B 2, ← Real.rpow_add hB0]; norm_num
            rw [hSplit8]; nlinarith only [hB23, pow_pos hB0 2]
          have hKLe : K_hi * B ^ (10 / 3 : ℝ) ≤ (1 / 9 : ℝ) * B ^ (8 / 3 : ℝ) := by
            have h1 : K_hi ≤ (1 / 9 : ℝ) * B ^ (-(2 / 3 : ℝ)) := min_le_right _ _
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hB0.le (10 / 3 : ℝ))
            have hEq : (1 / 9 : ℝ) * B ^ (-(2 / 3 : ℝ)) * B ^ (10 / 3 : ℝ) = (1 / 9 : ℝ) * B ^ (8 / 3 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hB0]; norm_num
            linarith only [h2, hEq]
          have hChNN : 0 ≤ α_ch + β_ch * s := (hChordBounds s hs).1
          have hArchNN : 0 ≤ c_hi * (b - s) * (s - a) :=
            mul_nonneg (mul_nonneg hcHiPos.le (sub_nonneg.mpr hs.2)) (sub_nonneg.mpr hs.1)
          linarith only [hUpS, h4B2, hKLe, hChNN, hArchNN])
        t ht
      unfold airySubintervalProfile at hUpCmp
      rw [Real.zero_rpow (by norm_num), mul_zero, sub_zero] at hUpCmp
      have hStep := mul_le_mul_of_nonneg_right hcHiLe (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1))
      dsimp only [γ]; linarith only [hUpCmp, hStep]
    rw [← hChord t]; exact ⟨hLower, hUpper⟩
  -- Step 2: Deduce Lipschitz bound `|γ t - γ t'| ≤ (40 B^2 + C₁) |t - t'|` on `[3 B⁻¹, 1 - 3 B⁻¹]`!
  refine ⟨hConc, ?_⟩
  have hLipOrdered (s₁ s₂ : ℝ) (hs1 : s₁ ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹))
      (hs2 : s₂ ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹)) (hLt : s₁ < s₂) :
      |γ s₂ - γ s₁| ≤ (40 * B ^ 2 + C₁) * (s₂ - s₁) := by
    have hBinv : B⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ hB0 (by norm_num)]; linarith only [hB]
    have hDiffPos : 0 < s₂ - s₁ := sub_pos.mpr hLt
    by_cases hHalf : s₁ < 1 / 2
    · -- Set `(a, b) = (s₁, 1 - 3 B⁻¹)` so `b - a ≥ 1/5`!
      let b_e := 1 - 3 * B⁻¹
      have hba : 1 / 5 ≤ b_e - s₁ := by dsimp only [b_e]; linarith only [hHalf, hBinv]
      have hbaPos : 0 < b_e - s₁ := by linarith only [hba]
      have hbaLe1 : b_e - s₁ ≤ 1 := by dsimp only [b_e]; linarith only [hs1.1, inv_pos.mpr hB0]
      have hC := hConc s₁ b_e hs1 ⟨by linarith only [hBinv], le_rfl⟩ (sub_pos.mp hbaPos) s₂ ⟨hLt.le, hs2.2⟩
      have hChordEq : γ s₂ - ((b_e - s₂) / (b_e - s₁) * γ s₁ + (s₂ - s₁) / (b_e - s₁) * γ b_e) =
          (γ s₂ - γ s₁) - (s₂ - s₁) / (b_e - s₁) * (γ b_e - γ s₁) := by field_simp [hbaPos.ne']; ring
      rw [hChordEq] at hC
      have hRem : |(γ s₂ - γ s₁) - (s₂ - s₁) / (b_e - s₁) * (γ b_e - γ s₁)| ≤ C₁ * (s₂ - s₁) := by
        have hC1D : 0 < C₁ * (s₂ - s₁) := mul_pos (by linarith only [hC1Gt]) hDiffPos
        have hNN : 0 ≤ C₁⁻¹ * (b_e - s₂) * (s₂ - s₁) := by
          have : 0 < C₁ := by linarith only [hC1Gt]
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr this.le) (sub_nonneg.mpr hs2.2)) hDiffPos.le
        have hUp : C₁ * (b_e - s₂) * (s₂ - s₁) ≤ C₁ * (s₂ - s₁) := by
          have h1 : b_e - s₂ ≤ 1 := by linarith only [hLt, hbaLe1]
          have h2 := mul_le_mul_of_nonneg_left h1 hC1D.le
          rw [mul_one, mul_right_comm] at h2; exact h2
        rw [abs_le]; exact ⟨by linarith only [hC.1, hNN, hC1D], by linarith only [hC.2, hUp]⟩
      have hSec : |(s₂ - s₁) / (b_e - s₁) * (γ b_e - γ s₁)| ≤ 40 * B ^ 2 * (s₂ - s₁) := by
        rw [abs_mul, abs_of_pos (div_pos hDiffPos hbaPos)]
        have hγD : |γ b_e - γ s₁| ≤ 4 * B ^ 2 :=
          abs_le.mpr ⟨by linarith only [(hγBounds b_e).1, (hγBounds s₁).2],
                      by linarith only [(hγBounds b_e).2, (hγBounds s₁).1]⟩
        have hInv : (s₂ - s₁) / (b_e - s₁) ≤ 5 * (s₂ - s₁) := by
          rw [div_le_iff₀ hbaPos]; nlinarith only [hba, hDiffPos]
        have h1 := mul_le_mul hInv hγD (abs_nonneg _) (by positivity)
        nlinarith only [h1, pow_pos hB0 2, hDiffPos]
      have hTri : |γ s₂ - γ s₁| ≤ |(γ s₂ - γ s₁) - (s₂ - s₁) / (b_e - s₁) * (γ b_e - γ s₁)| +
          |(s₂ - s₁) / (b_e - s₁) * (γ b_e - γ s₁)| := by
        simpa only [sub_add_cancel] using abs_add_le
          ((γ s₂ - γ s₁) - (s₂ - s₁) / (b_e - s₁) * (γ b_e - γ s₁))
          ((s₂ - s₁) / (b_e - s₁) * (γ b_e - γ s₁))
      linarith only [hTri, hRem, hSec]
    · -- Symmetric case `s₁ ≥ 1 / 2`: set `(a, b) = (3 B⁻¹, s₂)` so `b - a ≥ 1/5`!
      let a_e := 3 * B⁻¹
      have hba : 1 / 5 ≤ s₂ - a_e := by dsimp only [a_e]; linarith only [hHalf, hLt, hBinv]
      have hbaPos : 0 < s₂ - a_e := by linarith only [hba]
      have hbaLe1 : s₂ - a_e ≤ 1 := by dsimp only [a_e]; linarith only [hs2.2, inv_pos.mpr hB0]
      have hC := hConc a_e s₂ ⟨le_rfl, by linarith only [hBinv]⟩ hs2 (sub_pos.mp hbaPos) s₁ ⟨hs1.1, hLt.le⟩
      have hChordEq : γ s₁ - ((s₂ - s₁) / (s₂ - a_e) * γ a_e + (s₁ - a_e) / (s₂ - a_e) * γ s₂) =
          -(γ s₂ - γ s₁) + (s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e) := by field_simp [hbaPos.ne']; ring
      rw [hChordEq] at hC
      have hRem : |-(γ s₂ - γ s₁) + (s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e)| ≤ C₁ * (s₂ - s₁) := by
        have hC1D : 0 < C₁ * (s₂ - s₁) := mul_pos (by linarith only [hC1Gt]) hDiffPos
        have hNN : 0 ≤ C₁⁻¹ * (s₂ - s₁) * (s₁ - a_e) := by
          have : 0 < C₁ := by linarith only [hC1Gt]
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr this.le) hDiffPos.le) (sub_nonneg.mpr hs1.1)
        have hUp : C₁ * (s₂ - s₁) * (s₁ - a_e) ≤ C₁ * (s₂ - s₁) := by
          have h1 : s₁ - a_e ≤ 1 := by linarith only [hLt, hbaLe1]
          have h2 := mul_le_mul_of_nonneg_left h1 hC1D.le
          rwa [mul_one] at h2
        rw [abs_le]; exact ⟨by linarith only [hC.1, hNN, hC1D], by linarith only [hC.2, hUp]⟩
      have hSec : |(s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e)| ≤ 40 * B ^ 2 * (s₂ - s₁) := by
        rw [abs_mul, abs_of_pos (div_pos hDiffPos hbaPos)]
        have hγD : |γ s₂ - γ a_e| ≤ 4 * B ^ 2 :=
          abs_le.mpr ⟨by linarith only [(hγBounds s₂).1, (hγBounds a_e).2],
                      by linarith only [(hγBounds s₂).2, (hγBounds a_e).1]⟩
        have hInv : (s₂ - s₁) / (s₂ - a_e) ≤ 5 * (s₂ - s₁) := by
          rw [div_le_iff₀ hbaPos]; nlinarith only [hba, hDiffPos]
        have h1 := mul_le_mul hInv hγD (abs_nonneg _) (by positivity)
        nlinarith only [h1, pow_pos hB0 2, hDiffPos]
      have hTri : |γ s₂ - γ s₁| ≤ |-(γ s₂ - γ s₁) + (s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e)| +
          |(s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e)| := by
        have hEq : γ s₂ - γ s₁ = (s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e) -
            (-(γ s₂ - γ s₁) + (s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e)) := by ring
        conv_lhs => rw [hEq]
        linarith only [abs_sub ((s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e))
          (-(γ s₂ - γ s₁) + (s₂ - s₁) / (s₂ - a_e) * (γ s₂ - γ a_e))]
      linarith only [hTri, hRem, hSec]
  intro t ht t' ht'
  rcases lt_trichotomy t t' with hlt | rfl | hgt
  · rw [abs_sub_comm (γ t), abs_sub_comm t, abs_of_pos (sub_pos.mpr hlt)]
    exact hLipOrdered t t' ht ht' hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hLipOrdered t' t ht' ht hgt

end

end AggarwalHuang
