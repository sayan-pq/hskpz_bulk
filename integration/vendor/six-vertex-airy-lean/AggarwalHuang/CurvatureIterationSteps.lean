import AggarwalHuang.BridgeQuantitativeConcentration
import AggarwalHuang.CurvatureIterationObjects
import AggarwalHuang.CurvatureBlockBound
import AggarwalHuang.CurvatureLemma175
import AggarwalHuang.CurvatureIterationProbability
import AggarwalHuang.TopBridgeNormalization

/-!
# Section 17.3 Curvature Iteration: Closed-Strip Concentration, Full-Block Base, & Inductive Steps

This module bridges Pillar 2 (`BridgeQuantitativeConcentration`) and Pillar 3
(`CurvatureIterationObjects`) to construct the complete multi-scale curvature iteration for
Proposition 17.2 (`HasNormalizedLocalBridgeCurvature`):

1. **Part 1 (Bridge Normalization, Sub-Block Resampling, Closed-Strip Concentration, & Full-Block Base):**
   - `avoidanceBlockMeasure_eq_map_scale` & `independentUnitBridges_avoidance_pos_of_isProbability`:
     identifies `avoidanceBlockMeasure 1 a b k m L` (`0 < k`) with the rescaled two-walled avoiding
     unit bridge measure.
   - `twoWall_subblock_event_le_of_ae`: general exterior-invariant sub-block resampling bound for
     arbitrary measurable sub-block events under a two-walled avoiding bridge law.
   - `avoidingBridge_quantitative_upper_of_closedStripPDE` &
     `avoidingBridge_quantitative_lower_of_closedStripPDE`: upgrades Pillar 2's open-domain
     quantitative concentration to closed-in-time strips `Icc 0 L⁻¹ ×ˢ Icc (a - δ_y) (a + 1 + δ_y)`
     via the exact PDE-preserving time-squeezing symmetry
     `F_τ(t, y) := (1 - 2 τ)^{-1/2} * F(τ L⁻¹ + (1 - 2 τ) t, y)`.
   - `normalizedCurvatureProfile_fullBlock_concentration`: applies Pillar 2 on the full middle block
     `[-T, T] × [0, 1]` to obtain uniform concentration to `normalizedCurvatureProfile` with failure
     probability `≤ n^{-22}`.
2. **Part 2 (Deterministic Disjoint Finite-Net History Tree & Inductive Step Bounds):**
   - Constructs the finite-net history tree `CurvatureStepTree` and the deterministic PDE sequence
     `(F_k, F_k^+, F_k^-)` with exact rank-matched heights `w̃_k = (4/7) * (2 h_k + 1) / n`.
   - Proves the `k = 0` and `k → k + 1` probability estimates matching `CurvatureIterationProbability`.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set TopologicalSpace
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

noncomputable section

/-! ### Part 1: Bridge Normalization, General Sub-Block Resampling, & Closed-Strip Concentration -/

/-- Exact normalized representation of `avoidanceBlockMeasure 1 a b k m L` (`a < b`, `0 < k`) as the
pushforward of a diffusion-1 two-walled avoiding unit bridge by `scaleBridgeFamily (√(b - a))`. -/
theorem avoidanceBlockMeasure_eq_map_scale {a b : ℝ} (hab : a < b) {k m : ℕ} (hk : 0 < k)
    (L : Ensemble) :
    let σ : ℝ := Real.sqrt (b - a)
    let x₀ : Fin (m + 1) → ℝ := fun i => σ⁻¹ * L (k + i.val) a
    let y₀ : Fin (m + 1) → ℝ := fun i => σ⁻¹ * L (k + i.val) b
    let l₀ : UnitTime → EReal := fun t => ((σ⁻¹ * L (k + m + 1) (physicalTime a b t) : ℝ) : EReal)
    let u₀ : UnitTime → EReal := fun t => ((σ⁻¹ * L (k - 1) (physicalTime a b t) : ℝ) : EReal)
    avoidanceBlockMeasure 1 a b k m L =
      (normalizedRestriction (independentUnitBridges x₀ y₀)
        (unitBridgeAvoidanceEvent l₀ u₀)).map (scaleBridgeFamily σ) := by
  intro σ x₀ y₀ l₀ u₀
  have hσPos : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hl₀ : Continuous l₀ :=
    continuous_coe_real_ereal.comp
      (continuous_const.mul ((L (k + m + 1)).continuous.comp (physicalTime a b).continuous))
  have hu₀ : Continuous u₀ :=
    continuous_coe_real_ereal.comp
      (continuous_const.mul ((L (k - 1)).continuous.comp (physicalTime a b).continuous))
  have hNormMap : (blockBridgeMeasure 1 a b k m L).map (normalizeTopBlock a b 0) =
      independentUnitBridges x₀ y₀ := by
    let V : Ensemble := fun i => L (k + i)
    have hEq : blockBridgeMeasure 1 a b k m L = blockBridgeMeasure 1 a b 0 m V := by
      rw [blockBridgeMeasure_eq_pi, blockBridgeMeasure_eq_pi]
      simp only [V, zero_add]
    rw [hEq, blockBridgeMeasure_map_normalizeTopBlock hab 0 m V]
    congr 1 <;> (funext i; simp only [normalizedEndpoint, x₀, y₀, V, σ, sub_zero, div_eq_inv_mul])
  have hAccIff (Z : Block m) : AcceptsBlock a b k m L Z ↔
      normalizeTopBlock a b 0 Z ∈ unitBridgeAvoidanceEvent l₀ u₀ := by
    let Y := normalizeTopBlock a b 0 Z
    have hYval (i : Fin (m + 1)) (t : UnitTime) : Y i t = σ⁻¹ * Z i t := by
      simp [Y, normalizeTopBlock, σ]
    have hYlt (i j : Fin (m + 1)) (t : UnitTime) : Y j t < Y i t ↔ Z j t < Z i t := by
      rw [hYval, hYval, mul_lt_mul_iff_right₀ (inv_pos.mpr hσPos)]
    have hFl (i : Fin (m + 1)) (t : UnitTime) :
        l₀ t < (Y i t : EReal) ↔ L (k + m + 1) (physicalTime a b t) < Z i t := by
      simp only [l₀, hYval, EReal.coe_lt_coe_iff, mul_lt_mul_iff_right₀ (inv_pos.mpr hσPos)]
    have hRf (i : Fin (m + 1)) (t : UnitTime) :
        (Y i t : EReal) < u₀ t ↔ Z i t < L (k - 1) (physicalTime a b t) := by
      simp only [u₀, hYval, EReal.coe_lt_coe_iff, mul_lt_mul_iff_right₀ (inv_pos.mpr hσPos)]
    constructor
    · rintro ⟨hOrd, hLo, hUp⟩ t
      have hAnti : StrictAnti (fun j : Fin (m + 1) => Z j t) :=
        Fin.strictAnti_iff_succ_lt.mpr fun j => hOrd j t
      refine ⟨fun i j hij => (hYlt i j t).mpr (hAnti hij), fun i => ?_⟩
      exact ⟨(hFl i t).mpr ((hLo t).trans_le (hAnti.antitone (Fin.le_last i))),
        (hRf i t).mpr ((hAnti.antitone (Fin.zero_le i)).trans_lt (hUp hk t))⟩
    · intro h
      exact ⟨fun i t => (hYlt _ _ t).mp ((h t).1 _ _ (Fin.castSucc_lt_succ (i := i))),
        fun t => (hFl _ _).mp ((h t).2 _).1,
        fun _ t => (hRf _ _).mp ((h t).2 _).2⟩
  have hE : MeasurableSet (unitBridgeAvoidanceEvent (n := m + 1) l₀ u₀) :=
    measurableSet_unitBridgeAvoidanceEvent hl₀ hu₀
  have hNormM : Measurable (normalizeTopBlock a b 0 : Block m → Block m) :=
    (continuous_normalizeTopBlock a b 0 m).measurable
  have hScM : Measurable (scaleBridgeFamily (n := m + 1) σ) :=
    (continuous_scaleBridgeFamily σ).measurable
  have hPush : (avoidanceBlockMeasure 1 a b k m L).map (normalizeTopBlock a b 0) =
      normalizedRestriction (independentUnitBridges x₀ y₀) (unitBridgeAvoidanceEvent l₀ u₀) := by
    let μ₀ := blockBridgeMeasure 1 a b k m L
    let A := {Z : Block m | AcceptsBlock a b k m L Z}
    have hA : A = normalizeTopBlock a b 0 ⁻¹' unitBridgeAvoidanceEvent l₀ u₀ := Set.ext hAccIff
    change ((μ₀ A)⁻¹ • μ₀.restrict A).map (normalizeTopBlock a b 0) = _
    rw [hA, Measure.map_smul _ hNormM.aemeasurable, ← Measure.map_apply hNormM hE, ← Measure.restrict_map hNormM hE,
      hNormMap, normalizedRestriction]
  have hInv : scaleBridgeFamily σ ∘ (normalizeTopBlock a b 0 : Block m → Block m) = id := by
    funext Z; funext i; ext t
    simp [scaleBridgeFamily, normalizeTopBlock, σ, mul_inv_cancel_left₀ hσPos.ne']
  rw [← hPush, Measure.map_map hScM hNormM, hInv, Measure.map_id]

/-- If `avoidanceBlockMeasure 1 a b k m L` is a probability measure (`a < b`, `0 < k`), then the
corresponding normalized unit bridge avoidance event has strictly positive probability. -/
theorem independentUnitBridges_avoidance_pos_of_isProbability {a b : ℝ} (hab : a < b)
    {k m : ℕ} (hk : 0 < k) (L : Ensemble)
    (hProb : IsProbabilityMeasure (avoidanceBlockMeasure 1 a b k m L)) :
    let σ : ℝ := Real.sqrt (b - a)
    let x₀ : Fin (m + 1) → ℝ := fun i => σ⁻¹ * L (k + i.val) a
    let y₀ : Fin (m + 1) → ℝ := fun i => σ⁻¹ * L (k + i.val) b
    let l₀ : UnitTime → EReal := fun t => ((σ⁻¹ * L (k + m + 1) (physicalTime a b t) : ℝ) : EReal)
    let u₀ : UnitTime → EReal := fun t => ((σ⁻¹ * L (k - 1) (physicalTime a b t) : ℝ) : EReal)
    0 < independentUnitBridges x₀ y₀ (unitBridgeAvoidanceEvent l₀ u₀) := by
  intro σ x₀ y₀ l₀ u₀
  by_contra hLe
  have hZero : independentUnitBridges x₀ y₀ (unitBridgeAvoidanceEvent l₀ u₀) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt hLe)
  have hEq := avoidanceBlockMeasure_eq_map_scale hab hk (m := m) L
  have hOne : avoidanceBlockMeasure 1 a b k m L Set.univ = 1 := hProb.measure_univ
  rw [hEq, Measure.map_apply (continuous_scaleBridgeFamily σ).measurable MeasurableSet.univ,
    Set.preimage_univ, normalizedRestriction, Measure.smul_apply, Measure.restrict_apply_univ,
    hZero, smul_eq_mul, mul_zero] at hOne
  simp at hOne

set_option maxHeartbeats 3000000 in
/-- General exterior-invariant sub-block resampling bound under a two-walled avoiding bridge law:
if `G` is measurable and invariant under replacing the sub-block `{r₁, ..., r₁ + m'}`, and for
every `p ∈ G` the conditioned two-walled sub-block law assigns measure `≤ q` to a measurable event
`B_sub`, then `P (G ∩ {p | subblock p ∈ B_sub}) ≤ q`. -/
theorem twoWall_subblock_event_le_of_ae {r₁ m' n : ℕ} (h : r₁ + m' < n)
    {x y : Fin n → ℝ} {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u)
    (hAcc : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u))
    {G : Set (BridgeFamily n)} (hG : MeasurableSet G)
    (hGext : ∀ p z, replaceBridgeSubset (subblockPick h) p z ∈ G ↔ p ∈ G)
    {B_sub : Set (Block m')} (hBsub : MeasurableSet B_sub) {q : ℝ≥0∞}
    (hBound : ∀ p ∈ G,
      let x_m := fun j => x (subblockPick h j)
      let y_m := fun j => y (subblockPick h j)
      let l_p := subblockLowerWall h l p
      let u_p := subblockUpperWall h u p
      0 < independentUnitBridges x_m y_m (unitBridgeAvoidanceEvent l_p u_p) →
      normalizedRestriction (independentUnitBridges x_m y_m)
        (unitBridgeAvoidanceEvent l_p u_p) B_sub ≤ q) :
    let P := normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
    P (G ∩ {p | (fun j => p (subblockPick h j)) ∈ B_sub}) ≤ q := by
  intro P
  let E := unitBridgeAvoidanceEvent (n := n) l u
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent hl hu
  haveI : IsProbabilityMeasure P := normalizedRestriction_isProbability _ hAcc
  let proj : BridgeFamily n → Block m' := fun p j => p (subblockPick h j)
  have hProjM : Measurable proj :=
    Measurable.of_eval fun j => measurable_pi_apply (subblockPick h j)
  let F : Set (BridgeFamily n) := proj ⁻¹' B_sub
  have hF : MeasurableSet F := hProjM hBsub
  let K := bridgeSubsetResamplingKernel (subblockPick h)
    (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE
  have hInv : K ∘ₘ P = P := bridgeSubsetResamplingKernel_invariant _ _ hE
  have hAE_E : ∀ᵐ p ∂P, p ∈ E := by
    rw [ae_iff]
    change (((independentUnitBridges x y) E)⁻¹ • (independentUnitBridges x y).restrict E) Eᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply hE.compl, Set.compl_inter_self, measure_empty,
      smul_eq_mul, mul_zero]
  have hAC : P ≪ independentUnitBridges x y :=
    Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
  have hAE : ∀ᵐ p ∂P, p ∈ E ∧
      (fun j => p j unitTimeZero) = x ∧ (fun j => p j unitTimeOne) = y :=
    hAE_E.and (hAC.ae_le (independentUnitBridges_endpoints_ae x y))
  have hKBound : ∀ᵐ p ∂P, K p (G ∩ F) ≤ q := by
    filter_upwards [hAE] with p hp
    let x_m := fun j => x (subblockPick h j)
    let y_m := fun j => y (subblockPick h j)
    let l_p := subblockLowerWall h l p
    let u_p := subblockUpperWall h u p
    have hl_p : Continuous l_p := continuous_subblockLowerWall h hl p
    have hu_p : Continuous u_p := continuous_subblockUpperWall h hu p
    have hPreE : replaceBridgeSubset (subblockPick h) p ⁻¹' E =
        unitBridgeAvoidanceEvent l_p u_p := Set.ext fun z => replaceSubblock_avoidance_iff h hp.1 z
    have hPosTwo : 0 < independentUnitBridges x_m y_m (unitBridgeAvoidanceEvent l_p u_p) := by
      let q_sub : Block m' := fun j => p (subblockPick h j)
      have hQ : q_sub ∈ unitBridgeAvoidanceEvent l_p u_p := by
        have hId : replaceBridgeSubset (subblockPick h) p q_sub = p := by
          funext k
          by_cases hkLo : r₁ ≤ k.val
          · by_cases hkHi : k.val ≤ r₁ + m'
            · rw [replaceSubblock_at h p q_sub hkLo hkHi]
              dsimp only [q_sub]; congr 1; exact Fin.ext (by change r₁ + (k.val - r₁) = k.val; omega)
            · exact replaceSubblock_off h p q_sub (Or.inr (by omega))
          · exact replaceSubblock_off h p q_sub (Or.inl (by omega))
        exact (replaceSubblock_avoidance_iff h hp.1 q_sub).mp (hId.symm ▸ hp.1)
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isOpen_unitBridgeAvoidanceEvent hl_p hu_p) q_sub hQ
      exact (independentUnitBridges_tube_pos x_m y_m q_sub
        (fun j => congrFun hp.2.1 (subblockPick h j))
        (fun j => congrFun hp.2.2 (subblockPick h j)) hε).trans_le (measure_mono hBall)
    have hPosNE : (Measure.pi fun j => brownianUnitBridgeFromTo (x_m j) (y_m j))
        (replaceBridgeSubset (subblockPick h) p ⁻¹' E) ≠ 0 := hPreE.symm ▸ hPosTwo.ne'
    have hPair : Measurable (fun z : Block m' => (p, z)) :=
      measurable_const.prodMk measurable_id
    have hReplace : Measurable (replaceBridgeSubset (subblockPick h) p) :=
      (measurable_replaceBridgeSubset (subblockPick h)).comp hPair
    let replace := replaceBridgeSubset (subblockPick h) p
    let ρ := independentUnitBridges x_m y_m
    have hKernel : K p = (normalizedRestriction ρ (replace ⁻¹' E)).map replace :=
      bridgeSubsetResamplingKernel_apply (subblockPick h)
        (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE p hPosNE
    have hKernelEvent : K p (G ∩ F) =
        normalizedRestriction ρ (unitBridgeAvoidanceEvent l_p u_p) (replace ⁻¹' (G ∩ F)) := by
      calc
        K p (G ∩ F) = (normalizedRestriction ρ (replace ⁻¹' E)).map replace (G ∩ F) :=
          congrArg (fun μ : Measure (BridgeFamily n) => μ (G ∩ F)) hKernel
        _ = normalizedRestriction ρ (replace ⁻¹' E) (replace ⁻¹' (G ∩ F)) :=
          Measure.map_apply (μ := normalizedRestriction ρ (replace ⁻¹' E)) hReplace (hG.inter hF)
        _ = normalizedRestriction ρ (unitBridgeAvoidanceEvent l_p u_p) (replace ⁻¹' (G ∩ F)) :=
          congrArg (fun U : Set (Block m') => normalizedRestriction ρ U (replace ⁻¹' (G ∩ F))) hPreE
    rw [hKernelEvent]
    change normalizedRestriction ρ (unitBridgeAvoidanceEvent l_p u_p)
      (replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F)) ≤ q
    by_cases hpG : p ∈ G
    · have hPreGF : replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F) = B_sub := by
        ext z
        simp only [mem_preimage, mem_inter_iff, hGext p z, hpG, true_and, F, proj]
        have hEqZ : (fun j => replaceBridgeSubset (subblockPick h) p z (subblockPick h j)) = z :=
          funext fun j => replaceBridgeSubset_at_pick (subblockPick h) p z j
        rw [hEqZ]
      rw [hPreGF]
      exact hBound p hpG hPosTwo
    · have hPreGF : replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F) = ∅ := by
        ext z; simp only [mem_preimage, mem_inter_iff, hGext p z, hpG, false_and, mem_empty_iff_false]
      rw [hPreGF, measure_empty]
      exact zero_le
  change P (G ∩ F) ≤ q
  rw [← invariantKernel_event_integral P K hInv (hG.inter hF)]
  refine (lintegral_mono_ae hKBound).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 1800000 in
/-- Exact PDE-preserving time-squeezing approximation on a closed-in-time strip:
given `F` that is `C^{36}` on `S = [0, L⁻¹] × [a - δ_y, a + 1 + δ_y]` (`δ_y > 0`) and solves the
inverse-height PDE on `S_open = (0, L⁻¹) × (a - δ_y, a + 1 + δ_y)` with `-F_y ∈ [B⁻¹, B]` and
`‖D^k F‖ ≤ B L^{k-1}`, for ANY `ε > 0` there exists an OPEN set `Ω ⊇ [0, L⁻¹] × [a, a + 1]` and a
`C^{36}` inverse-height PDE solution `F_τ` on `Ω` with `-∂_y F_τ ∈ [(2B)⁻¹, 2B]`,
`‖D^k F_τ‖ ≤ 2 B L^{k-1}`, and `|F_τ p - F p| ≤ ε` uniformly on `[0, L⁻¹] × [a, a + 1]`. -/
theorem exists_openStrip_pde_approx_of_closedStrip
    {B L a δ_y ε : ℝ} (hB : 2 ≤ B) (hL : 0 < L) (hδy : 0 < δ_y) (hε : 0 < ε)
    {F : ℝ × ℝ → ℝ}
    (hFCD : ContDiffOn ℝ 36 F (Icc (0 : ℝ) L⁻¹ ×ˢ Icc (a - δ_y) (a + 1 + δ_y)))
    (hFPDE : ∀ p ∈ Ioo (0 : ℝ) L⁻¹ ×ˢ Ioo (a - δ_y) (a + 1 + δ_y), SatisfiesInverseHeightEquation F p)
    (hFSlope : ∀ p ∈ Ioo (0 : ℝ) L⁻¹ ×ˢ Ioo (a - δ_y) (a + 1 + δ_y),
      B⁻¹ ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ B)
    (hFDeriv : ∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc (a - δ_y) (a + 1 + δ_y),
      ‖iteratedFDerivWithin ℝ k F (Icc (0 : ℝ) L⁻¹ ×ˢ Icc (a - δ_y) (a + 1 + δ_y)) p‖ ≤ B * L ^ (k - 1)) :
    ∃ (Ω : Set (ℝ × ℝ)) (F_τ : ℝ × ℝ → ℝ),
      IsOpen Ω ∧ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1) ⊆ Ω ∧
      ContDiffOn ℝ 36 F_τ Ω ∧
      (∀ p ∈ Ω, SatisfiesInverseHeightEquation F_τ p) ∧
      (∀ p ∈ Ω, (2 * B)⁻¹ ≤ -inverseHeightPartialY F_τ p ∧ -inverseHeightPartialY F_τ p ≤ 2 * B) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Ω, ‖iteratedFDeriv ℝ k F_τ p‖ ≤ (2 * B) * L ^ (k - 1)) ∧
      (∀ p ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1), |F_τ p - F p| ≤ ε) := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) L⁻¹ ×ˢ Icc (a - δ_y) (a + 1 + δ_y)
  let S_open : Set (ℝ × ℝ) := Ioo (0 : ℝ) L⁻¹ ×ˢ Ioo (a - δ_y) (a + 1 + δ_y)
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1)
  have hBPos : 0 < B := by linarith
  have hLinvPos : 0 < L⁻¹ := inv_pos.mpr hL
  have hSOpen : IsOpen S_open := isOpen_Ioo.prod isOpen_Ioo
  have hSOpenSub : S_open ⊆ S := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hKSubS : K ⊆ S := Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith) (by linarith))
  have hUDS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hLinvPos).prod (uniqueDiffOn_Icc (by linarith))
  have hSComp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hFCont : ContinuousOn F S := hFCD.continuousOn
  obtain ⟨M_F, hMF⟩ := hSComp.exists_bound_of_continuousOn hFCont
  let M : ℝ := max M_F 1
  have hMPos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hFM (p : ℝ × ℝ) (hp : p ∈ S) : |F p| ≤ M :=
    (show |F p| ≤ M_F by simpa only [Real.norm_eq_abs] using hMF p hp).trans (le_max_left _ _)
  -- Uniform continuity of `F` on compact `S`: find `δ_u > 0` for `ε / 4`:
  have hUC : UniformContinuousOn F S := hSComp.uniformContinuousOn_of_continuous hFCont
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ_u, hδuPos, hδu⟩ := hUC (ε / 4) (by positivity)
  -- Choose `τ ∈ (0, 1/8]` small enough that `τ * L⁻¹ < δ_u` and `|(1 - 2 τ)^{-1/2} - 1| * M ≤ ε / 2`:
  let τ : ℝ := min (1 / 8 : ℝ) (min (δ_u / (2 * L⁻¹)) (ε / (16 * M)))
  have hτPos : 0 < τ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hτ18 : τ ≤ 1 / 8 := min_le_left _ _
  have hτδu : τ * L⁻¹ < δ_u := by
    have h1 : τ ≤ δ_u / (2 * L⁻¹) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : τ * (2 * L⁻¹) ≤ δ_u := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [hτPos, hLinvPos]
  have hτε : τ ≤ ε / (16 * M) := (min_le_right _ _).trans (min_le_right _ _)
  let α : ℝ := 1 - 2 * τ
  have hαLo : 3 / 4 ≤ α := by dsimp only [α]; linarith
  have hαPos : 0 < α := by linarith
  have hαLt1 : α < 1 := by dsimp only [α]; linarith
  let c : ℝ := α ^ (-(1 / 2 : ℝ))
  have hcPos : 0 < c := Real.rpow_pos_of_pos hαPos _
  have hcGe1 : 1 ≤ c := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hαPos hαLt1.le (by norm_num)
  have hcSq : c ^ 2 = α⁻¹ := by
    dsimp only [c]; rw [← Real.rpow_mul_natCast hαPos.le]; norm_num; exact Real.rpow_neg_one α
  have hcLe2 : c ≤ 2 := by
    have hPow : c ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [hcSq]; rw [inv_le_comm₀ hαPos (by norm_num)]; linarith
    exact (pow_le_pow_iff_left₀ hcPos.le (by norm_num) (by decide : 2 ≠ 0)).mp hPow
  have hcSub1 : c - 1 ≤ 4 * τ := by
    have hSqDiff : (c - 1) * (c + 1) = c ^ 2 - 1 := by ring
    have hC2Sub : c ^ 2 - 1 = 2 * τ / α := by
      rw [hcSq]; field_simp [hαPos.ne']; dsimp only [α]; ring
    have hLe : 2 * τ / α ≤ 4 * τ := by
      rw [div_le_iff₀ hαPos]; nlinarith [hαLo, hτPos]
    nlinarith [hSqDiff, hC2Sub, hLe, hcGe1]
  -- Define the open domain `Ω` and the squeezed PDE solution `F_τ`:
  let Ω : Set (ℝ × ℝ) := Ioo (-(τ / (2 * α)) * L⁻¹) ((1 + τ / (2 * α)) * L⁻¹) ×ˢ Ioo (a - δ_y) (a + 1 + δ_y)
  let φ (p : ℝ × ℝ) : ℝ × ℝ := (τ * L⁻¹ + α * p.1, p.2)
  let F_τ (p : ℝ × ℝ) : ℝ := c * F (φ p)
  have hΩOpen : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hKSubΩ : K ⊆ Ω := fun p hp => by
    have h1 : 0 < (τ / (2 * α)) * L⁻¹ := by positivity
    refine ⟨⟨by linarith [hp.1.1], by nlinarith [hp.1.2, h1]⟩,
           ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hφMaps : MapsTo φ Ω S_open := fun p hp => by
    have h1 : -(τ / (2 * α)) * L⁻¹ < p.1 := hp.1.1
    have h2 : p.1 < (1 + τ / (2 * α)) * L⁻¹ := hp.1.2
    have hLo : 0 < τ * L⁻¹ + α * p.1 := by
      have hm := mul_lt_mul_of_pos_left h1 hαPos
      have hAlg : α * (-(τ / (2 * α)) * L⁻¹) = -(τ / 2) * L⁻¹ := by field_simp [hαPos.ne']
      rw [hAlg] at hm
      have hHalf : 0 < (τ / 2) * L⁻¹ := by positivity
      linarith
    have hHi : τ * L⁻¹ + α * p.1 < L⁻¹ := by
      have hm := mul_lt_mul_of_pos_left h2 hαPos
      have hAlg : α * ((1 + τ / (2 * α)) * L⁻¹) = (α + τ / 2) * L⁻¹ := by field_simp [hαPos.ne']
      rw [hAlg] at hm
      have hSum : τ * L⁻¹ + (α + τ / 2) * L⁻¹ = (1 - τ / 2) * L⁻¹ := by dsimp only [α]; ring
      have hHalf : 0 < (τ / 2) * L⁻¹ := by positivity
      linarith
    exact ⟨⟨hLo, hHi⟩, hp.2⟩
  have hφCD : ContDiff ℝ 36 φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hFOpenCD : ContDiffOn ℝ 36 F S_open := hFCD.mono hSOpenSub
  have hFτCD : ContDiffOn ℝ 36 F_τ Ω := contDiffOn_const.mul (hFOpenCD.comp hφCD.contDiffOn hφMaps)
  -- Exact partial derivatives of `F_τ`:
  have hFτY (p : ℝ × ℝ) : inverseHeightPartialY F_τ p = c * inverseHeightPartialY F (φ p) := by
    unfold inverseHeightPartialY F_τ φ; exact deriv_const_mul_field c
  have hFτYY (p : ℝ × ℝ) : inverseHeightSecondY F_τ p = c * inverseHeightSecondY F (φ p) := by
    unfold inverseHeightSecondY
    have hEq : deriv (fun y : ℝ => F_τ (p.1, y)) = fun y => c * deriv (fun z => F (τ * L⁻¹ + α * p.1, z)) y := by
      funext y; exact deriv_const_mul_field c
    rw [hEq]; exact deriv_const_mul_field c
  have hFτTT (p : ℝ × ℝ) (hp : p ∈ Ω) : inverseHeightSecondT F_τ p = c * α ^ 2 * inverseHeightSecondT F (φ p) := by
    unfold inverseHeightSecondT
    have hOpenT : IsOpen {t : ℝ | (t, p.2) ∈ Ω} := hΩOpen.preimage (continuous_id.prodMk continuous_const)
    have hD1 (t : ℝ) (ht : (t, p.2) ∈ Ω) :
        deriv (fun s : ℝ => F_τ (s, p.2)) t = c * α * deriv (fun u => F (u, p.2)) (τ * L⁻¹ + α * t) := by
      have hAt : DifferentiableAt ℝ (fun u => F (u, p.2)) (τ * L⁻¹ + α * t) :=
        (((hFOpenCD.of_le (m := 1) (by norm_num)).contDiffAt (hSOpen.mem_nhds (hφMaps ht))).comp (τ * L⁻¹ + α * t)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
      have hLin : HasDerivAt (fun s : ℝ => τ * L⁻¹ + α * s) α t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul α).const_add (τ * L⁻¹)
      have hComp : HasDerivAt (fun s : ℝ => c * F (τ * L⁻¹ + α * s, p.2))
          (c * (deriv (fun u => F (u, p.2)) (τ * L⁻¹ + α * t) * α)) t := by
        simpa only [Function.comp_apply] using! (hAt.hasDerivAt.comp t hLin).const_mul c
      change deriv (fun s : ℝ => c * F (τ * L⁻¹ + α * s, p.2)) t = _
      rw [hComp.deriv]
      ring
    have hEv : deriv (fun s : ℝ => F_τ (s, p.2)) =ᶠ[𝓝 p.1]
        fun t => c * α * deriv (fun u => F (u, p.2)) (τ * L⁻¹ + α * t) := by
      filter_upwards [hOpenT.mem_nhds hp] with t ht; exact hD1 t ht
    rw [hEv.deriv_eq, deriv_const_mul_field]
    have hAt2 : DifferentiableAt ℝ (deriv fun u => F (u, p.2)) (τ * L⁻¹ + α * p.1) := by
      have hOpenU : IsOpen {u : ℝ | (u, p.2) ∈ S_open} := hSOpen.preimage (continuous_id.prodMk continuous_const)
      have hCD2 : ContDiffOn ℝ 2 (fun u => F (u, p.2)) {u : ℝ | (u, p.2) ∈ S_open} :=
        (hFOpenCD.of_le (by norm_num)).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hu => hu
      exact ((hCD2.deriv_of_isOpen hOpenU (by norm_num)).contDiffAt (hOpenU.mem_nhds (hφMaps hp))).differentiableAt one_ne_zero
    have hLin : HasDerivAt (fun s : ℝ => τ * L⁻¹ + α * s) α p.1 := by
      simpa only [mul_one] using ((hasDerivAt_id' p.1).const_mul α).const_add (τ * L⁻¹)
    have hComp2 := hAt2.hasDerivAt.comp p.1 hLin
    change HasDerivAt (fun t => deriv (fun u => F (u, p.2)) (τ * L⁻¹ + α * t)) _ p.1 at hComp2
    rw [hComp2.deriv]; ring
  have hFτPDE (p : ℝ × ℝ) (hp : p ∈ Ω) : SatisfiesInverseHeightEquation F_τ p := by
    unfold SatisfiesInverseHeightEquation
    rw [hFτY p, hFτYY p, hFτTT p hp]
    have hc4 : c⁻¹ ^ 4 = α ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, inv_pow, hcSq, inv_inv]
    have hAlg : c * α ^ 2 * inverseHeightSecondT F (φ p) +
        Real.pi ^ 2 * (c * inverseHeightPartialY F (φ p))⁻¹ ^ 4 * (c * inverseHeightSecondY F (φ p)) =
        c * α ^ 2 * (inverseHeightSecondT F (φ p) +
          Real.pi ^ 2 * (inverseHeightPartialY F (φ p))⁻¹ ^ 4 * inverseHeightSecondY F (φ p)) := by
      rw [mul_inv, mul_pow, hc4]; ring
    rw [hAlg, hFPDE (φ p) (hφMaps hp), mul_zero]
  have hFτSlope (p : ℝ × ℝ) (hp : p ∈ Ω) :
      (2 * B)⁻¹ ≤ -inverseHeightPartialY F_τ p ∧ -inverseHeightPartialY F_τ p ≤ 2 * B := by
    rw [hFτY p, ← mul_neg]
    have ⟨hLo, hHi⟩ := hFSlope (φ p) (hφMaps hp)
    refine ⟨?_, mul_le_mul hcLe2 hHi (le_trans (by positivity) hLo) (by norm_num)⟩
    calc (2 * B)⁻¹ ≤ B⁻¹ := inv_anti₀ hBPos (by linarith)
      _ = 1 * B⁻¹ := (one_mul _).symm
      _ ≤ c * -inverseHeightPartialY F (φ p) := mul_le_mul hcGe1 hLo (by positivity) hcPos.le
  -- Higher derivative bounds via `iteratedFDerivWithin_comp_right` for `T_lin (u, v) = (α * u, v)`:
  have hFτDeriv (k : ℕ) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (p : ℝ × ℝ) (hp : p ∈ Ω) :
      ‖iteratedFDeriv ℝ k F_τ p‖ ≤ (2 * B) * L ^ (k - 1) := by
    let T_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (α • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hTnorm (v : ℝ × ℝ) : ‖T_lin v‖ ≤ ‖v‖ := by
      simp only [T_lin, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.norm_def,
        Real.norm_eq_abs, abs_mul, abs_of_pos hαPos]
      refine max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)
      exact mul_le_of_le_one_left (abs_nonneg v.1) hαLt1.le
    let s : Set (ℝ × ℝ) := {w : ℝ × ℝ | (τ * L⁻¹, (0 : ℝ)) + w ∈ S_open}
    have hsOpen : IsOpen s := hSOpen.preimage (continuous_const.add continuous_id)
    have hPreOpen : IsOpen (T_lin ⁻¹' s) := hsOpen.preimage T_lin.continuous
    have hφEq (r : ℝ × ℝ) : φ r = (τ * L⁻¹, (0 : ℝ)) + T_lin r := by
      ext <;> simp [φ, T_lin]
    have hInS : T_lin p ∈ s := by show (τ * L⁻¹, (0 : ℝ)) + T_lin p ∈ S_open; rw [← hφEq]; exact hφMaps hp
    have hfCD : ContDiffOn ℝ k (fun w : ℝ × ℝ => F ((τ * L⁻¹, (0 : ℝ)) + w)) s :=
      (hFOpenCD.of_le (by exact_mod_cast hk36)).comp (contDiffOn_const.add contDiffOn_id) fun _ hw => hw
    have hAt : ContDiffAt ℝ k (fun w : ℝ × ℝ => F ((τ * L⁻¹, (0 : ℝ)) + w)) (T_lin p) :=
      hfCD.contDiffAt (hsOpen.mem_nhds hInS)
    have hCompW := T_lin.iteratedFDerivWithin_comp_right hfCD hsOpen.uniqueDiffOn hPreOpen.uniqueDiffOn hInS le_rfl
    rw [iteratedFDerivWithin_of_isOpen k hPreOpen hInS,
        iteratedFDerivWithin_of_isOpen k hsOpen hInS] at hCompW
    have hEqFτ : F_τ = c • ((fun w : ℝ × ℝ => F ((τ * L⁻¹, (0 : ℝ)) + w)) ∘ T_lin) := by
      funext r; simp [F_τ, hφEq]
    rw [hEqFτ, iteratedFDeriv_const_smul_apply (hAt.comp p T_lin.contDiff.contDiffAt), hCompW,
      iteratedFDeriv_comp_add_left k (τ * L⁻¹, (0 : ℝ)) (T_lin p), ← hφEq,
      norm_smul, Real.norm_eq_abs, abs_of_pos hcPos]
    have hOp : ‖(iteratedFDeriv ℝ k F (φ p)).compContinuousLinearMap (fun _ => T_lin)‖ ≤
        ‖iteratedFDeriv ℝ k F (φ p)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hTnorm (v j))
        (norm_nonneg _)
    have hFeqW : iteratedFDeriv ℝ k F (φ p) = iteratedFDerivWithin ℝ k F S (φ p) :=
      (iteratedFDerivWithin_eq_iteratedFDeriv hUDS
        ((hFOpenCD.of_le (by exact_mod_cast hk36)).contDiffAt (hSOpen.mem_nhds (hφMaps hp)))
        (hSOpenSub (hφMaps hp))).symm
    have hNormF : ‖iteratedFDeriv ℝ k F (φ p)‖ ≤ B * L ^ (k - 1) :=
      hFeqW ▸ hFDeriv k hk1 hk36 (φ p) (hSOpenSub (hφMaps hp))
    calc c * ‖(iteratedFDeriv ℝ k F (φ p)).compContinuousLinearMap (fun _ => T_lin)‖
        ≤ 2 * (B * L ^ (k - 1)) := mul_le_mul hcLe2 (hOp.trans hNormF) (norm_nonneg _) (by norm_num)
      _ = (2 * B) * L ^ (k - 1) := by ring
  -- Uniform approximation `|F_τ p - F p| ≤ ε` on `K`:
  refine ⟨Ω, F_τ, hΩOpen, hKSubΩ, hFτCD, hFτPDE, hFτSlope, hFτDeriv, fun p hp => ?_⟩
  have hφInS : φ p ∈ S := hSOpenSub (hφMaps (hKSubΩ hp))
  have hDist : dist (φ p) p < δ_u := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simp [φ, hδuPos]⟩
    rw [Real.dist_eq]
    have hSub : (φ p).1 - p.1 = τ * (L⁻¹ - 2 * p.1) := by dsimp only [φ, α]; ring
    rw [hSub, abs_mul, abs_of_pos hτPos]
    have hAbs : |L⁻¹ - 2 * p.1| ≤ L⁻¹ := abs_le.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    exact (mul_le_mul_of_nonneg_left hAbs hτPos.le).trans_lt hτδu
  have hDiff1 : |F (φ p) - F p| < ε / 4 := by
    simpa only [Real.dist_eq] using hδu (φ p) hφInS p (hKSubS hp) hDist
  have hDiff2 : |(c - 1) * F (φ p)| ≤ ε / 4 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hcGe1)]
    calc (c - 1) * |F (φ p)| ≤ (4 * τ) * M := mul_le_mul hcSub1 (hFM (φ p) hφInS) (abs_nonneg _) (by positivity)
      _ ≤ (4 * (ε / (16 * M))) * M := by nlinarith [hτε, hMPos]
      _ = ε / 4 := by field_simp [hMPos.ne']; ring
  have hSplit : F_τ p - F p = (c - 1) * F (φ p) + (F (φ p) - F p) := by dsimp only [F_τ]; ring
  rw [hSplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Closed-Strip Upper Quantitative Concentration:**
Upgrades `avoidingBridge_quantitative_upper_of_smoothPDE` to a `C^{36}` inverse-height PDE
solution `F` on a closed-in-time strip `S = [0, L⁻¹] × [a - δ_y, a + 1 + δ_y]` (`δ_y > 0`), with
boundary offset `ε_bd ≥ 0`, yielding deviation `≤ ε_bd + 2 * N^{-9/10}` with failure probability
`≤ N^{-23}`. -/
theorem avoidingBridge_quantitative_upper_of_closedStripPDE {B : ℝ} (hB : 2 ≤ B) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {m : ℕ} {L a δ_y ε_bd : ℝ} {F : ℝ × ℝ → ℝ}
        {x y : Fin (m + 1) → ℝ} {l u : UnitTime → EReal},
        N₀ ≤ m + 1 →
        B⁻¹ ≤ L → L ≤ ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4000) →
        0 < δ_y → 0 ≤ ε_bd →
        let S : Set (ℝ × ℝ) := Icc (0 : ℝ) L⁻¹ ×ˢ Icc (a - δ_y) (a + 1 + δ_y)
        let S_open : Set (ℝ × ℝ) := Ioo (0 : ℝ) L⁻¹ ×ˢ Ioo (a - δ_y) (a + 1 + δ_y)
        ContDiffOn ℝ 36 F S →
        (∀ p ∈ S_open, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ S_open, B⁻¹ ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ B) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k F S p‖ ≤ B * L ^ (k - 1)) →
        Continuous l → Continuous u →
        0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u) →
        let N : ℕ := m + 1
        let s_sc : ℝ := Real.sqrt (L⁻¹ / (N : ℝ))
        (∀ i : Fin N, s_sc * x i ≤ F (0, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + ε_bd) →
        (∀ i : Fin N, s_sc * y i ≤ F (L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + ε_bd) →
        (∀ r : UnitTime, scaleERealWall s_sc u r ≤ ((F ((r : ℝ) * L⁻¹, a) + ε_bd : ℝ) : EReal)) →
        (∀ r : UnitTime, scaleERealWall s_sc l r ≤ ((F ((r : ℝ) * L⁻¹, a + 1) + ε_bd : ℝ) : EReal)) →
        normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
          {p | ∃ i : Fin N, ∃ r : UnitTime,
            F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + ε_bd + 2 * (N : ℝ) ^ (-(9 / 10 : ℝ)) <
              s_sc * p i r} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(23 : ℝ))) := by
  obtain ⟨N₀, hN₀, hUp⟩ := avoidingBridge_quantitative_upper_of_smoothPDE (B := 2 * B) (by linarith)
  refine ⟨N₀, hN₀, ?_⟩
  intro m L a δ_y ε_bd F x y l u hNGe hLLo hLHi hδy hεbd S S_open hFCD hFPDE hFSlope hFDeriv
    hl hu hAcc N s_sc hxUp hyUp huUp hlUp
  have hBPos : 0 < B := by linarith
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hLLo
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let ε_app : ℝ := (1 / 2 : ℝ) * (N : ℝ) ^ (-(9 / 10 : ℝ))
  have hεAppPos : 0 < ε_app := by dsimp only [ε_app]; positivity
  obtain ⟨Ω, F_τ, hΩOpen, hKSubΩ, hFτCD, hFτPDE, hFτSlope, hFτDeriv, hFτClose⟩ :=
    exists_openStrip_pde_approx_of_closedStrip hB hLPos hδy hεAppPos hFCD hFPDE hFSlope hFDeriv
  -- Shift `F_τ` up by `c_up := ε_bd + ε_app` so it dominates `F + ε_bd` on `K`:
  let c_up : ℝ := ε_bd + ε_app
  let F_hi (p : ℝ × ℝ) : ℝ := F_τ p + c_up
  have hFhiY (p : ℝ × ℝ) : inverseHeightPartialY F_hi p = inverseHeightPartialY F_τ p := deriv_add_const _
  have hFhiCD : ContDiffOn ℝ 36 F_hi Ω := hFτCD.add contDiffOn_const
  have hFhiPDE (p : ℝ × ℝ) (hp : p ∈ Ω) : SatisfiesInverseHeightEquation F_hi p := by
    unfold SatisfiesInverseHeightEquation inverseHeightSecondT inverseHeightSecondY
    rw [hFhiY p]
    have h1 : deriv (fun t : ℝ => F_τ (t, p.2) + c_up) = deriv (fun t => F_τ (t, p.2)) := by
      ext t; exact deriv_add_const _
    have h2 : deriv (fun y : ℝ => F_τ (p.1, y) + c_up) = deriv (fun y => F_τ (p.1, y)) := by
      ext y; exact deriv_add_const _
    rw [h1, h2]; exact hFτPDE p hp
  have hFhiSlope (p : ℝ × ℝ) (hp : p ∈ Ω) :
      (2 * B)⁻¹ ≤ -inverseHeightPartialY F_hi p ∧ -inverseHeightPartialY F_hi p ≤ 2 * B := by
    rw [hFhiY p]; exact hFτSlope p hp
  have hFhiDeriv (k : ℕ) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (p : ℝ × ℝ) (hp : p ∈ Ω) :
      ‖iteratedFDeriv ℝ k F_hi p‖ ≤ (2 * B) * L ^ (k - 1) := by
    have hC : ContDiffAt ℝ k F_τ p := (hFτCD.of_le (by exact_mod_cast hk36)).contDiffAt (hΩOpen.mem_nhds hp)
    have hAdd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) hC (contDiffAt_const (c := c_up))
    have hZ : iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => c_up) p = 0 := by
      rw [iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]; rfl
    rw [show F_hi = F_τ + fun _ => c_up from rfl, hAdd, hZ, add_zero]
    exact hFτDeriv k hk1 hk36 p hp
  have hYmem (i : Fin N) : a + ((i.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Icc a (a + 1) := by
    have h1 : (0 : ℝ) ≤ ((i.val : ℝ) + 1 / 2) / (N : ℝ) := by positivity
    have h2 : ((i.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNPos]
      have : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
      linarith
    exact ⟨by linarith, by linarith⟩
  have hTmem (r : UnitTime) : (r : ℝ) * L⁻¹ ∈ Icc (0 : ℝ) L⁻¹ :=
    ⟨mul_nonneg r.property.1 (inv_pos.mpr hLPos).le,
     by simpa only [one_mul] using mul_le_mul_of_nonneg_right r.property.2 (inv_pos.mpr hLPos).le⟩
  have hFhiGe (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1)) : F p + ε_bd ≤ F_hi p := by
    have hC := (abs_le.mp (hFτClose p hp)).1
    dsimp only [F_hi, c_up]; linarith
  have hFhiLe (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1)) :
      F_hi p ≤ F p + ε_bd + (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
    have hC := (abs_le.mp (hFτClose p hp)).2
    dsimp only [F_hi, c_up, ε_app] at hC ⊢; linarith
  have hSub : {p : BridgeFamily N | ∃ i : Fin N, ∃ r : UnitTime,
        F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + ε_bd + 2 * (N : ℝ) ^ (-(9 / 10 : ℝ)) <
          s_sc * p i r} ⊆
      {p : BridgeFamily N | ∃ i : Fin N, ∃ r : UnitTime,
        F_hi ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) + (N : ℝ) ^ (-(9 / 10 : ℝ)) <
          s_sc * p i r} := by
    rintro p ⟨i, r, hgt⟩
    refine ⟨i, r, lt_of_le_of_lt ?_ hgt⟩
    have h1 := hFhiLe ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) ⟨hTmem r, hYmem i⟩
    linarith
  refine (measure_mono hSub).trans ?_
  exact hUp hNGe ((inv_anti₀ hBPos (by linarith)).trans hLLo) hLHi hΩOpen hKSubΩ
    hFhiCD hFhiPDE hFhiSlope hFhiDeriv hl hu hAcc
    (fun i => (hxUp i).trans (hFhiGe _ ⟨⟨le_rfl, (inv_pos.mpr hLPos).le⟩, hYmem i⟩))
    (fun i => (hyUp i).trans (hFhiGe _ ⟨⟨(inv_pos.mpr hLPos).le, le_rfl⟩, hYmem i⟩))
    (fun r => (huUp r).trans (EReal.coe_le_coe_iff.mpr (hFhiGe _ ⟨hTmem r, ⟨le_rfl, by linarith⟩⟩)))
    (fun r => (hlUp r).trans (EReal.coe_le_coe_iff.mpr (hFhiGe _ ⟨hTmem r, ⟨by linarith, le_rfl⟩⟩)))

/-- **Closed-Strip Lower Quantitative Concentration:**
Dual of `avoidingBridge_quantitative_upper_of_closedStripPDE` for lower-bounding `s_sc * p i r`
above `F - ε_bd - 2 * N^{-9/10}` with failure probability `≤ N^{-23}`. -/
theorem avoidingBridge_quantitative_lower_of_closedStripPDE {B : ℝ} (hB : 2 ≤ B) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {m : ℕ} {L a δ_y ε_bd : ℝ} {F : ℝ × ℝ → ℝ}
        {x y : Fin (m + 1) → ℝ} {l u : UnitTime → EReal},
        N₀ ≤ m + 1 →
        B⁻¹ ≤ L → L ≤ ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4000) →
        0 < δ_y → 0 ≤ ε_bd →
        let S : Set (ℝ × ℝ) := Icc (0 : ℝ) L⁻¹ ×ˢ Icc (a - δ_y) (a + 1 + δ_y)
        let S_open : Set (ℝ × ℝ) := Ioo (0 : ℝ) L⁻¹ ×ˢ Ioo (a - δ_y) (a + 1 + δ_y)
        ContDiffOn ℝ 36 F S →
        (∀ p ∈ S_open, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ S_open, B⁻¹ ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ B) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k F S p‖ ≤ B * L ^ (k - 1)) →
        Continuous l → Continuous u →
        0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u) →
        let N : ℕ := m + 1
        let s_sc : ℝ := Real.sqrt (L⁻¹ / (N : ℝ))
        (∀ i : Fin N, F (0, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) - ε_bd ≤ s_sc * x i) →
        (∀ i : Fin N, F (L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) - ε_bd ≤ s_sc * y i) →
        (∀ r : UnitTime, ((F ((r : ℝ) * L⁻¹, a) - ε_bd : ℝ) : EReal) ≤ scaleERealWall s_sc u r) →
        (∀ r : UnitTime, ((F ((r : ℝ) * L⁻¹, a + 1) - ε_bd : ℝ) : EReal) ≤ scaleERealWall s_sc l r) →
        normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
          {p | ∃ i : Fin N, ∃ r : UnitTime,
            s_sc * p i r <
              F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) - ε_bd - 2 * (N : ℝ) ^ (-(9 / 10 : ℝ))} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(23 : ℝ))) := by
  obtain ⟨N₀, hN₀, hLo⟩ := avoidingBridge_quantitative_lower_of_smoothPDE (B := 2 * B) (by linarith)
  refine ⟨N₀, hN₀, ?_⟩
  intro m L a δ_y ε_bd F x y l u hNGe hLLo hLHi hδy hεbd S S_open hFCD hFPDE hFSlope hFDeriv
    hl hu hAcc N s_sc hxLo hyLo huLo hlLo
  have hBPos : 0 < B := by linarith
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hLLo
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let ε_app : ℝ := (1 / 2 : ℝ) * (N : ℝ) ^ (-(9 / 10 : ℝ))
  have hεAppPos : 0 < ε_app := by dsimp only [ε_app]; positivity
  obtain ⟨Ω, F_τ, hΩOpen, hKSubΩ, hFτCD, hFτPDE, hFτSlope, hFτDeriv, hFτClose⟩ :=
    exists_openStrip_pde_approx_of_closedStrip hB hLPos hδy hεAppPos hFCD hFPDE hFSlope hFDeriv
  let c_lo : ℝ := -(ε_bd + ε_app)
  let F_lo (p : ℝ × ℝ) : ℝ := F_τ p + c_lo
  have hFloY (p : ℝ × ℝ) : inverseHeightPartialY F_lo p = inverseHeightPartialY F_τ p := deriv_add_const _
  have hFloCD : ContDiffOn ℝ 36 F_lo Ω := hFτCD.add contDiffOn_const
  have hFloPDE (p : ℝ × ℝ) (hp : p ∈ Ω) : SatisfiesInverseHeightEquation F_lo p := by
    unfold SatisfiesInverseHeightEquation inverseHeightSecondT inverseHeightSecondY
    rw [hFloY p]
    have h1 : deriv (fun t : ℝ => F_τ (t, p.2) + c_lo) = deriv (fun t => F_τ (t, p.2)) := by
      ext t; exact deriv_add_const _
    have h2 : deriv (fun y : ℝ => F_τ (p.1, y) + c_lo) = deriv (fun y => F_τ (p.1, y)) := by
      ext y; exact deriv_add_const _
    rw [h1, h2]; exact hFτPDE p hp
  have hFloSlope (p : ℝ × ℝ) (hp : p ∈ Ω) :
      (2 * B)⁻¹ ≤ -inverseHeightPartialY F_lo p ∧ -inverseHeightPartialY F_lo p ≤ 2 * B := by
    rw [hFloY p]; exact hFτSlope p hp
  have hFloDeriv (k : ℕ) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (p : ℝ × ℝ) (hp : p ∈ Ω) :
      ‖iteratedFDeriv ℝ k F_lo p‖ ≤ (2 * B) * L ^ (k - 1) := by
    have hC : ContDiffAt ℝ k F_τ p := (hFτCD.of_le (by exact_mod_cast hk36)).contDiffAt (hΩOpen.mem_nhds hp)
    have hAdd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) hC (contDiffAt_const (c := c_lo))
    have hZ : iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => c_lo) p = 0 := by
      rw [iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]; rfl
    rw [show F_lo = F_τ + fun _ => c_lo from rfl, hAdd, hZ, add_zero]
    exact hFτDeriv k hk1 hk36 p hp
  have hYmem (i : Fin N) : a + ((i.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Icc a (a + 1) := by
    have h1 : (0 : ℝ) ≤ ((i.val : ℝ) + 1 / 2) / (N : ℝ) := by positivity
    have h2 : ((i.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNPos]
      have : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
      linarith
    exact ⟨by linarith, by linarith⟩
  have hTmem (r : UnitTime) : (r : ℝ) * L⁻¹ ∈ Icc (0 : ℝ) L⁻¹ :=
    ⟨mul_nonneg r.property.1 (inv_pos.mpr hLPos).le,
     by simpa only [one_mul] using mul_le_mul_of_nonneg_right r.property.2 (inv_pos.mpr hLPos).le⟩
  have hFloLe (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1)) : F_lo p ≤ F p - ε_bd := by
    have hC := (abs_le.mp (hFτClose p hp)).2
    dsimp only [F_lo, c_lo]; linarith
  have hFloGe (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) L⁻¹ ×ˢ Icc a (a + 1)) :
      F p - ε_bd - (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ F_lo p := by
    have hC := (abs_le.mp (hFτClose p hp)).1
    dsimp only [F_lo, c_lo, ε_app] at hC ⊢; linarith
  have hSub : {p : BridgeFamily N | ∃ i : Fin N, ∃ r : UnitTime,
        s_sc * p i r <
          F ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) - ε_bd - 2 * (N : ℝ) ^ (-(9 / 10 : ℝ))} ⊆
      {p : BridgeFamily N | ∃ i : Fin N, ∃ r : UnitTime,
        s_sc * p i r <
          F_lo ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) - (N : ℝ) ^ (-(9 / 10 : ℝ))} := by
    rintro p ⟨i, r, hlt⟩
    refine ⟨i, r, lt_of_lt_of_le hlt ?_⟩
    have h1 := hFloGe ((r : ℝ) * L⁻¹, a + ((i.val : ℝ) + 1 / 2) / (N : ℝ)) ⟨hTmem r, hYmem i⟩
    linarith
  refine (measure_mono hSub).trans ?_
  exact hLo hNGe ((inv_anti₀ hBPos (by linarith)).trans hLLo) hLHi hΩOpen hKSubΩ
    hFloCD hFloPDE hFloSlope hFloDeriv hl hu hAcc
    (fun i => (hFloLe _ ⟨⟨le_rfl, (inv_pos.mpr hLPos).le⟩, hYmem i⟩).trans (hxLo i))
    (fun i => (hFloLe _ ⟨⟨(inv_pos.mpr hLPos).le, le_rfl⟩, hYmem i⟩).trans (hyLo i))
    (fun r => (EReal.coe_le_coe_iff.mpr (hFloLe _ ⟨hTmem r, ⟨le_rfl, by linarith⟩⟩)).trans (huLo r))
    (fun r => (EReal.coe_le_coe_iff.mpr (hFloLe _ ⟨hTmem r, ⟨by linarith, le_rfl⟩⟩)).trans (hlLo r))

set_option maxHeartbeats 800000 in
/-- **Step 0a (Full-Block Concentration to the Reference Airy Profile):**
For any `A > 1` and `η > 0`, for all sufficiently large `m` (`n = m + 1`), on any exterior `L` in
`curvatureBoundaryGood n A η` whose avoidance block measure `V L` is a probability measure, all `n`
curves of `Z ~ V L` stay within `3 * η` of `normalizedCurvatureProfile (-A + 2 A u) ((i + 1) / n)`
uniformly in `i : Fin n` and `u : UnitTime`, with failure probability at most `n^{-22}`. -/
theorem normalizedCurvatureProfile_fullBlock_concentration {A η : ℝ} (hA : 1 < A) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      let n := m + 1
      let T := A * onScaleTime n
      let V (L : Ensemble) := avoidanceBlockMeasure 1 (-T) T n m L
      ∀ L ∈ curvatureBoundaryGood n A η,
        IsProbabilityMeasure (V L) →
        V L {Z : Block m | ∃ i : Fin n, ∃ u : UnitTime,
          3 * η < |(onScaleTime n ^ 2)⁻¹ * Z i u -
            normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))|} ≤
          ENNReal.ofReal ((n : ℝ) ^ (-(22 : ℝ))) := by
  have hAPos : 0 < A := by linarith
  -- Build an open rectangle `Ω_full ⊇ [0, 2A] × [0, 1]` and uniform `C^{36}` bound `B_full` for `F_full`:
  let Ω_full : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (2 * A + 1 / 2) ×ˢ Ioo (-1 / 8 : ℝ) (9 / 8)
  let Ω_big : Set (ℝ × ℝ) := Ioo (-1 : ℝ) (2 * A + 1) ×ˢ Ioo (-1 / 4 : ℝ) (5 / 4)
  let F_full (p : ℝ × ℝ) : ℝ := normalizedCurvatureProfile (-A + p.1) p.2
  have hΩFullOpen : IsOpen Ω_full := isOpen_Ioo.prod isOpen_Ioo
  have hΩBigOpen : IsOpen Ω_big := isOpen_Ioo.prod isOpen_Ioo
  have hΩSub : Icc (0 : ℝ) (2 * A) ×ˢ Icc (0 : ℝ) 1 ⊆ Ω_full :=
    Set.prod_mono (Icc_subset_Ioo (by norm_num) (by linarith)) (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hFCD2 : ContDiffOn ℝ 2 F_full Ω_big := by
    have hEq : F_full = fun p : ℝ × ℝ => -((-A + p.1) ^ 2 / Real.sqrt 2) -
        airyRankConstant * (p.2 + 1) ^ (2 / 3 : ℝ) := by
      funext p; dsimp only [F_full, normalizedCurvatureProfile, curvatureBoundaryProfile]
    rw [hEq]
    have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => -((-A + p.1) ^ 2 / Real.sqrt 2)) :=
      (((contDiff_const.add contDiff_fst).pow 2).div_const (Real.sqrt 2)).neg
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => airyRankConstant * (p.2 + 1) ^ (2 / 3 : ℝ)) Ω_big :=
      contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne (contDiff_snd.add contDiff_const).contDiffOn
        fun p hp => by linarith [hp.2.1])
    exact h1.contDiffOn.sub h2
  have hFCD36 : ContDiffOn ℝ 36 F_full Ω_full := by
    have hEq : F_full = fun p : ℝ × ℝ => -((-A + p.1) ^ 2 / Real.sqrt 2) -
        airyRankConstant * (p.2 + 1) ^ (2 / 3 : ℝ) := by
      funext p; dsimp only [F_full, normalizedCurvatureProfile, curvatureBoundaryProfile]
    rw [hEq]
    have h1 : ContDiff ℝ 36 (fun p : ℝ × ℝ => -((-A + p.1) ^ 2 / Real.sqrt 2)) :=
      (((contDiff_const.add contDiff_fst).pow 2).div_const (Real.sqrt 2)).neg
    have h2 : ContDiffOn ℝ 36 (fun p : ℝ × ℝ => airyRankConstant * (p.2 + 1) ^ (2 / 3 : ℝ)) Ω_full :=
      contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne (contDiff_snd.add contDiff_const).contDiffOn
        fun p hp => by linarith [hp.2.1])
    exact h1.contDiffOn.sub h2
  have hFy (p : ℝ × ℝ) (hp : p ∈ Ω_big) :
      inverseHeightPartialY F_full p = normalizedCurvatureProfileSpatialDeriv p.2 := by
    unfold inverseHeightPartialY F_full
    exact (normalizedCurvatureProfile_hasDerivAt_space (-A + p.1) (by linarith [hp.2.1])).deriv
  have hFyy (p : ℝ × ℝ) (hp : p ∈ Ω_big) :
      inverseHeightSecondY F_full p = normalizedCurvatureProfileSpatialSecond p.2 := by
    unfold inverseHeightSecondY
    have hEv : deriv (fun y => F_full (p.1, y)) =ᶠ[𝓝 p.2] normalizedCurvatureProfileSpatialDeriv := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.2] with y hy; exact hFy (p.1, y) ⟨hp.1, hy⟩
    rw [hEv.deriv_eq]
    exact (normalizedCurvatureProfile_hasDerivAt_space_second (by linarith [hp.2.1])).deriv
  have hFt (p : ℝ × ℝ) : HasDerivAt (fun t => F_full (t, p.2)) (-Real.sqrt 2 * (-A + p.1)) p.1 := by
    have hD := normalizedCurvatureProfile_hasDerivAt_time (-A + p.1) p.2
    have hLin : HasDerivAt (fun t => -A + t) 1 p.1 := (hasDerivAt_id' p.1).const_add (-A)
    simpa only [F_full, Function.comp_apply, mul_one] using! hD.comp p.1 hLin
  have hFtt (p : ℝ × ℝ) : inverseHeightSecondT F_full p = -Real.sqrt 2 := by
    unfold inverseHeightSecondT
    have hEq : deriv (fun t => F_full (t, p.2)) = fun t => -Real.sqrt 2 * (-A + t) :=
      funext fun t => (hFt (t, p.2)).deriv
    rw [hEq]
    have hD : HasDerivAt (fun t => -Real.sqrt 2 * (-A + t)) (-Real.sqrt 2) p.1 := by
      simpa only [mul_one] using ((hasDerivAt_id' p.1).const_add (-A)).const_mul (-Real.sqrt 2)
    exact hD.deriv
  have hFPDE (p : ℝ × ℝ) (hp : p ∈ Ω_big) : SatisfiesInverseHeightEquation F_full p := by
    unfold SatisfiesInverseHeightEquation
    rw [hFy p hp, hFyy p hp, hFtt p]
    exact normalizedCurvatureProfile_elliptic (by linarith [hp.2.1])
  have hFSlope (p : ℝ × ℝ) (hp : p ∈ Ω_big) :
      (1 / 4 : ℝ) ≤ -inverseHeightPartialY F_full p ∧ -inverseHeightPartialY F_full p ≤ 4 := by
    rw [hFy p hp, normalizedCurvatureProfileSpatialDeriv, neg_mul, neg_neg]
    have hx1 : 3 / 4 < p.2 + 1 := by linarith [hp.2.1]
    have hx2 : p.2 + 1 < 9 / 4 := by linarith [hp.2.2]
    have hValPos : 0 < 2 * airyRankConstant / 3 * (p.2 + 1) ^ (-(1 / 3 : ℝ)) := by
      have := airyRankConstant_pos; positivity
    have hCube : (2 * airyRankConstant / 3 * (p.2 + 1) ^ (-(1 / 3 : ℝ))) ^ 3 =
        Real.pi ^ 2 / (3 * Real.sqrt 2 * (p.2 + 1)) := by
      rw [mul_pow, div_pow, mul_pow, airyRankConstant_cube,
        ← Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ p.2 + 1), Nat.cast_ofNat,
        show (-(1 / 3 : ℝ)) * (3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      have hS : (0 : ℝ) < Real.sqrt 2 := by positivity
      field_simp; norm_num
    have hS1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hS2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hLo3 : (1 / 4 : ℝ) ^ 3 ≤ (2 * airyRankConstant / 3 * (p.2 + 1) ^ (-(1 / 3 : ℝ))) ^ 3 := by
      rw [hCube, le_div_iff₀ (by positivity)]
      have hPi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [hS2, hx2, hPi]
    have hHi3 : (2 * airyRankConstant / 3 * (p.2 + 1) ^ (-(1 / 3 : ℝ))) ^ 3 ≤ (4 : ℝ) ^ 3 := by
      rw [hCube, div_le_iff₀ (by positivity)]
      have hPi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      nlinarith [hS1, hx1, hPi]
    exact ⟨(pow_le_pow_iff_left₀ (by norm_num) hValPos.le (by decide : 3 ≠ 0)).mp hLo3,
           (pow_le_pow_iff_left₀ hValPos.le (by norm_num) (by decide : 3 ≠ 0)).mp hHi3⟩
  -- Uniform `C^{36}` bound on `Ω_full` via `inverseHeight_interior_higher_regularity` at `r = 1 / 16`:
  have hExK (k : ℕ) : ∃ C : ℝ, 0 < C ∧ (2 ≤ k →
      ∀ p ∈ Ω_full, ‖iteratedFDeriv ℝ k F_full p‖ ≤ C * (16 : ℝ) ^ (k - 1)) := by
    by_cases hk : 2 ≤ k
    · obtain ⟨C, hC, hReg⟩ := inverseHeight_interior_higher_regularity (c_lo := 1 / 4) (c_hi := 4)
        (by norm_num) (by norm_num) k hk
      refine ⟨C, hC, fun _ p hp => ?_⟩
      have hBallSub : Metric.closedBall p (1 / 16 : ℝ) ⊆ Ω_big := fun q hq => by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hq
        exact ⟨⟨by linarith [hp.1.1, hq.1.1], by linarith [hp.1.2, hq.1.2]⟩,
               ⟨by linarith [hp.2.1, hq.2.1], by linarith [hp.2.2, hq.2.2]⟩⟩
      have hNorm := (hReg hΩBigOpen (by norm_num) hBallSub hFCD2 hFPDE hFSlope).2 p
        (Metric.mem_ball_self (by norm_num))
      have hPowEq : (1 / 16 : ℝ) ^ (1 - (k : ℤ)) = (16 : ℝ) ^ (k - 1) := by
        have h1 : (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) := by omega
        rw [h1, zpow_neg, zpow_natCast, ← inv_pow, one_div, inv_inv]
      rwa [hPowEq] at hNorm
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose C_k hCkPos hCkBd using hExK
  let C_max : ℝ := (Finset.range 37).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ C_k
  have hCmaxPos : 0 < C_max := lt_of_lt_of_le (hCkPos 0) (Finset.le_sup' C_k (Finset.mem_range.mpr (by omega)))
  let L_full : ℝ := (2 * A)⁻¹
  have hLfullPos : 0 < L_full := by dsimp only [L_full]; positivity
  let B_full : ℝ := max (max (2 * A) 4) (max (2 * (A + 1) + 4) (C_max * (16 * (2 * A)) ^ (35 : ℕ)))
  have hBfull2 : 2 ≤ B_full := le_trans (by norm_num) ((le_max_right (2 * A) 4).trans (le_max_left _ _))
  have hBfull4 : 4 ≤ B_full := (le_max_right (2 * A) 4).trans (le_max_left _ _)
  have hLfullLo : B_full⁻¹ ≤ L_full := inv_anti₀ (by positivity) ((le_max_left (2 * A) 4).trans (le_max_left _ _))
  have hFfullDeriv (k : ℕ) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (p : ℝ × ℝ) (hp : p ∈ Ω_full) :
      ‖iteratedFDeriv ℝ k F_full p‖ ≤ B_full * L_full ^ (k - 1) := by
    by_cases hk2 : 2 ≤ k
    · have h1 := hCkBd k hk2 p hp
      have hCkLe : C_k k ≤ C_max := Finset.le_sup' C_k (Finset.mem_range.mpr (by omega))
      have hProd : (16 : ℝ) ^ (k - 1) * (2 * A) ^ (k - 1) ≤ (16 * (2 * A)) ^ (35 : ℕ) := by
        rw [← mul_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)
      have hInv : L_full ^ (k - 1) = ((2 * A) ^ (k - 1))⁻¹ := by dsimp only [L_full]; rw [inv_pow]
      rw [hInv]
      have hBge : C_max * (16 * (2 * A)) ^ (35 : ℕ) ≤ B_full :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hMul : C_k k * (16 : ℝ) ^ (k - 1) * (2 * A) ^ (k - 1) ≤ B_full := by
        calc C_k k * (16 : ℝ) ^ (k - 1) * (2 * A) ^ (k - 1)
            = C_k k * ((16 : ℝ) ^ (k - 1) * (2 * A) ^ (k - 1)) := by ring
          _ ≤ C_max * (16 * (2 * A)) ^ (35 : ℕ) := mul_le_mul hCkLe hProd (by positivity) hCmaxPos.le
          _ ≤ B_full := hBge
      have h2APos : (0 : ℝ) < (2 * A) ^ (k - 1) := by positivity
      calc ‖iteratedFDeriv ℝ k F_full p‖ ≤ C_k k * (16 : ℝ) ^ (k - 1) := h1
        _ = (C_k k * (16 : ℝ) ^ (k - 1) * (2 * A) ^ (k - 1)) * ((2 * A) ^ (k - 1))⁻¹ := by
            field_simp [h2APos.ne']
        _ ≤ B_full * ((2 * A) ^ (k - 1))⁻¹ := mul_le_mul_of_nonneg_right hMul (by positivity)
    · have hkEq1 : k = 1 := by omega
      subst hkEq1
      rw [Nat.sub_self, pow_zero, mul_one, ← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hpBig : p ∈ Ω_big := ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
      have hvEq : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hvEq]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
      have hLine : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hDFt := ((hFCD2.contDiffAt (hΩBigOpen.mem_nhds hpBig)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 hLine
      change HasDerivAt (fun s : ℝ => F_full (s, p.2)) (fderiv ℝ F_full p (1, 0)) p.1 at hDFt
      have hFtAbs : |fderiv ℝ F_full p (1, 0)| ≤ 2 * (A + 1) := by
        rw [hDFt.unique (hFt p), abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2)]
        have hS2 : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hP : |-A + p.1| ≤ A + 1 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        exact mul_le_mul hS2 hP (abs_nonneg _) (by norm_num)
      have hFyEq : fderiv ℝ F_full p (0, 1) = inverseHeightPartialY F_full p :=
        (inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hΩBigOpen.mem_nhds hpBig)).differentiableAt (by norm_num))).symm
      have hFyAbs : |fderiv ℝ F_full p (0, 1)| ≤ 4 := by
        rw [hFyEq, ← abs_neg, abs_of_pos (by linarith [(hFSlope p hpBig).1])]; exact (hFSlope p hpBig).2
      have hv1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
      have hv2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
      calc |v.1 * fderiv ℝ F_full p (1, 0) + v.2 * fderiv ℝ F_full p (0, 1)|
          ≤ |v.1 * fderiv ℝ F_full p (1, 0)| + |v.2 * fderiv ℝ F_full p (0, 1)| := abs_add_le _ _
        _ = |v.1| * |fderiv ℝ F_full p (1, 0)| + |v.2| * |fderiv ℝ F_full p (0, 1)| := by rw [abs_mul, abs_mul]
        _ ≤ ‖v‖ * (2 * (A + 1)) + ‖v‖ * 4 := add_le_add (mul_le_mul hv1 hFtAbs (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hv2 hFyAbs (abs_nonneg _) (norm_nonneg _))
        _ = (2 * (A + 1) + 4) * ‖v‖ := by ring
        _ ≤ B_full * ‖v‖ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  -- Obtain Pillar 2 threshold `N₀` for `B_full`:
  obtain ⟨N₀, hN₀, hConc⟩ := avoidingBridge_quantitative_concentration_of_smoothPDE hBfull2
  have hN1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hSmallPow : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(9 / 10 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hN1
  have hInvN : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN1
  filter_upwards [eventually_ge_atTop N₀, hSmallPow.eventually_lt_const (by linarith : (0 : ℝ) < η / 2),
    hInvN.eventually_lt_const (by linarith : (0 : ℝ) < η / 2)] with m hm hPowSmall hInvSmall
  intro n T V L hL hProb
  have hnPos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by dsimp only [n]; exact_mod_cast Nat.succ_pos m
  have hrPos : 0 < onScaleTime n := onScaleTime_pos (Nat.succ_pos m)
  have hTPos : 0 < T := mul_pos hAPos hrPos
  have hab : -T < T := by linarith
  have hLfullHi : L_full ≤ (n : ℝ) ^ ((1 : ℝ) / 4000) := by
    have h1 : L_full ≤ 1 := by dsimp only [L_full]; rw [inv_le_one_iff₀]; right; linarith
    exact h1.trans (Real.one_le_rpow hn1 (by norm_num))
  -- Identify `V L` with `(normalizedRestriction ...).map (scaleBridgeFamily σ)`!
  let σ : ℝ := Real.sqrt (T - -T)
  let x₀ : Fin n → ℝ := fun i => σ⁻¹ * L (n + i.val) (-T)
  let y₀ : Fin n → ℝ := fun i => σ⁻¹ * L (n + i.val) T
  let l₀ : UnitTime → EReal := fun t => ((σ⁻¹ * L (n + m + 1) (physicalTime (-T) T t) : ℝ) : EReal)
  let u₀ : UnitTime → EReal := fun t => ((σ⁻¹ * L (n - 1) (physicalTime (-T) T t) : ℝ) : EReal)
  have hσPos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hVeq := avoidanceBlockMeasure_eq_map_scale hab (k := n) (m := m) (Nat.succ_pos m) L
  have hAcc := independentUnitBridges_avoidance_pos_of_isProbability hab (k := n) (m := m) (Nat.succ_pos m) L hProb
  have hl₀Cont : Continuous l₀ :=
    continuous_coe_real_ereal.comp (continuous_const.mul ((L (n + m + 1)).continuous.comp (physicalTime (-T) T).continuous))
  have hu₀Cont : Continuous u₀ :=
    continuous_coe_real_ereal.comp (continuous_const.mul ((L (n - 1)).continuous.comp (physicalTime (-T) T).continuous))
  let s_sc : ℝ := Real.sqrt (L_full⁻¹ / (n : ℝ))
  have hsScPos : 0 < s_sc := Real.sqrt_pos.mpr (div_pos (inv_pos.mpr hLfullPos) hnPos)
  -- Exact identity: `s_sc * (σ⁻¹ * v) = (onScaleTime n ^ 2)⁻¹ * v`!
  have hScEq : s_sc * σ⁻¹ = (onScaleTime n ^ 2)⁻¹ := by
    have hLfullInv : L_full⁻¹ = 2 * A := by dsimp only [L_full]; rw [inv_inv]
    have hσEq : σ = Real.sqrt (2 * A * onScaleTime n) := by
      dsimp only [σ, T]; congr 1; ring
    have hProd : (s_sc * σ⁻¹) ^ 2 = ((onScaleTime n ^ 2)⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), hLfullInv, hσEq,
        Real.sq_sqrt (by positivity), ← pow_mul]
      have hr3 : onScaleTime n ^ 3 = (n : ℝ) := by
        unfold onScaleTime; rw [← Real.rpow_mul_natCast hnPos.le]; norm_num
      have hr4 : onScaleTime n ^ 4 = (n : ℝ) * onScaleTime n := by
        rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, hr3]
      rw [hr4]; field_simp [hAPos.ne', hnPos.ne', hrPos.ne']
    exact (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hProd
  have hScMul (v : ℝ) : s_sc * (σ⁻¹ * v) = (onScaleTime n ^ 2)⁻¹ * v := by
    rw [← mul_assoc, hScEq]
  -- Lipschitz bound on `normalizedCurvatureProfile s ·` on `[0, 1]` with constant `2`:
  have hProfLip (s x₁ x₂ : ℝ) (hx₁ : x₁ ∈ Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) :
      |normalizedCurvatureProfile s x₁ - normalizedCurvatureProfile s x₂| ≤ 2 * |x₁ - x₂| := by
    have hDiff : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (normalizedCurvatureProfile s) (normalizedCurvatureProfileSpatialDeriv x) (Icc (0 : ℝ) 1) x :=
      fun x hx => (normalizedCurvatureProfile_hasDerivAt_space s (by linarith [hx.1])).hasDerivWithinAt
    have hBound : ∀ x ∈ Icc (0 : ℝ) 1, ‖normalizedCurvatureProfileSpatialDeriv x‖ ≤ 2 := fun x hx => by
      have hS := normalizedCurvatureProfile_spatial_slope hx
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hS.1, by linarith [hS.2]⟩
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDiff hBound (convex_Icc 0 1) hx₂ hx₁
  -- Scaled `airyReferenceHeight (n + i) (±T)` equals `normalizedCurvatureProfile (±A) ((i+1)/n)`:
  have hRefScale (s : ℝ) (x : ℝ) (hx : 0 ≤ x) :
      (onScaleTime n ^ 2)⁻¹ * curvatureBoundaryProfile (s * onScaleTime n) ((x + 1) * (n : ℝ)) =
        normalizedCurvatureProfile s x := by
    unfold normalizedCurvatureProfile curvatureBoundaryProfile
    rw [mul_pow, Real.mul_rpow (by linarith) hnPos.le, ← onScaleTime_sq]
    have hrSqNe : onScaleTime n ^ 2 ≠ 0 := pow_ne_zero 2 hrPos.ne'
    field_simp [hrSqNe]
  have hAiryEq (i : Fin n) (s : ℝ) :
      (onScaleTime n ^ 2)⁻¹ * airyReferenceHeight (n + i.val) (s * onScaleTime n) =
        normalizedCurvatureProfile s (((i.val : ℝ) + 1) / (n : ℝ)) := by
    have hCast : ((n + i.val : ℕ) : ℝ) + 1 = ((((i.val : ℝ) + 1) / (n : ℝ)) + 1) * (n : ℝ) := by
      push_cast; field_simp [hnPos.ne']; ring
    unfold airyReferenceHeight
    rw [hCast]
    exact hRefScale s _ (by positivity)
  have hEndDiff (s : ℝ) (i : Fin n) :
      |normalizedCurvatureProfile s (((i.val : ℝ) + 1) / (n : ℝ)) -
       normalizedCurvatureProfile s (((i.val : ℝ) + 1 / 2) / (n : ℝ))| ≤ ((n : ℝ))⁻¹ := by
    have hx1 : ((i.val : ℝ) + 1) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hnPos).mpr (by exact_mod_cast i.isLt)⟩
    have hx2 : ((i.val : ℝ) + 1 / 2) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hnPos).mpr (by
        have hLt : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
        linarith only [hLt])⟩
    have hSub : ((i.val : ℝ) + 1) / (n : ℝ) - ((i.val : ℝ) + 1 / 2) / (n : ℝ) = (2 * (n : ℝ))⁻¹ := by
      field_simp [hnPos.ne']; ring
    have hLip := hProfLip s _ _ hx1 hx2
    rw [hSub, abs_of_pos (show (0 : ℝ) < (2 * (n : ℝ))⁻¹ by positivity)] at hLip
    exact hLip.trans_eq (by field_simp [hnPos.ne'])
  have hInvLe : ((n : ℝ))⁻¹ ≤ η := (hInvSmall.le).trans (by linarith)
  have hxBd (i : Fin n) : |s_sc * x₀ i - F_full (0, 0 + ((i.val : ℝ) + 1 / 2) / (n : ℝ))| ≤ 2 * η := by
    dsimp only [x₀, F_full]; rw [hScMul, add_zero, zero_add]
    have hG := hL.1 i (-T) (mem_insert _ _)
    have hDiv := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr (sq_nonneg (onScaleTime n)))
    rw [← abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrPos)), ← abs_mul, mul_sub] at hDiv
    have hCancel : (onScaleTime n ^ 2)⁻¹ * (η * onScaleTime n ^ 2) = η := by
      field_simp [pow_ne_zero 2 hrPos.ne']
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrPos)), hCancel,
      show -T = (-A) * onScaleTime n by dsimp only [T]; ring, hAiryEq i (-A)] at hDiv
    have hTri := abs_sub_le ((onScaleTime n ^ 2)⁻¹ * L (n + i.val) ((-A) * onScaleTime n))
      (normalizedCurvatureProfile (-A) (((i.val : ℝ) + 1) / (n : ℝ)))
      (normalizedCurvatureProfile (-A) (((i.val : ℝ) + 1 / 2) / (n : ℝ)))
    rw [show -T = (-A) * onScaleTime n by dsimp only [T]; ring]
    linarith only [hTri, hDiv, hEndDiff (-A) i, hInvLe]
  have hyBd (i : Fin n) : |s_sc * y₀ i - F_full (L_full⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (n : ℝ))| ≤ 2 * η := by
    dsimp only [y₀, F_full, L_full]; rw [hScMul, inv_inv, zero_add, show -A + 2 * A = A by ring]
    have hG := hL.1 i T (mem_insert_of_mem _ (mem_singleton _))
    have hDiv := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr (sq_nonneg (onScaleTime n)))
    rw [← abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrPos)), ← abs_mul, mul_sub] at hDiv
    have hCancel : (onScaleTime n ^ 2)⁻¹ * (η * onScaleTime n ^ 2) = η := by
      field_simp [pow_ne_zero 2 hrPos.ne']
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrPos)), hCancel,
      show T = A * onScaleTime n by rfl, hAiryEq i A] at hDiv
    have hTri := abs_sub_le ((onScaleTime n ^ 2)⁻¹ * L (n + i.val) (A * onScaleTime n))
      (normalizedCurvatureProfile A (((i.val : ℝ) + 1) / (n : ℝ)))
      (normalizedCurvatureProfile A (((i.val : ℝ) + 1 / 2) / (n : ℝ)))
    linarith only [hTri, hDiv, hEndDiff A i, hInvLe]
  have hPhysEq (r : UnitTime) : physicalTime (-T) T r = (-A + (r : ℝ) * L_full⁻¹) * onScaleTime n := by
    rw [physicalTime_apply]; dsimp only [T, L_full]; rw [inv_inv]; ring
  have hPhysMem (r : UnitTime) : physicalTime (-T) T r ∈ Icc (-T) T := by
    rw [physicalTime_apply]; exact ⟨by nlinarith only [r.property.1, hTPos], by nlinarith only [r.property.2, hTPos]⟩
  have huBd (r : UnitTime) :
      ((F_full ((r : ℝ) * L_full⁻¹, 0) - 2 * η : ℝ) : EReal) ≤ scaleERealWall s_sc u₀ r ∧
      scaleERealWall s_sc u₀ r ≤ ((F_full ((r : ℝ) * L_full⁻¹, 0) + 2 * η : ℝ) : EReal) := by
    have hSc : scaleERealWall s_sc u₀ r = (((onScaleTime n ^ 2)⁻¹ * L (n - 1) (physicalTime (-T) T r) : ℝ) : EReal) := by
      simp only [scaleERealWall, u₀, ← EReal.coe_mul, hScMul]
    rw [hSc, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    have hG := hL.2.1 (physicalTime (-T) T r) (hPhysMem r)
    have hDiv := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr (sq_nonneg (onScaleTime n)))
    rw [← abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrPos)), ← abs_mul, mul_sub] at hDiv
    have hCancel : (onScaleTime n ^ 2)⁻¹ * (η * onScaleTime n ^ 2) = η := by
      field_simp [pow_ne_zero 2 hrPos.ne']
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrPos)), hCancel, hPhysEq r] at hDiv
    have hProf0 : (onScaleTime n ^ 2)⁻¹ * curvatureBoundaryProfile ((-A + (r : ℝ) * L_full⁻¹) * onScaleTime n) (n : ℝ) =
        F_full ((r : ℝ) * L_full⁻¹, 0) := by
      simpa only [zero_add, one_mul, F_full] using hRefScale (-A + (r : ℝ) * L_full⁻¹) 0 le_rfl
    rw [hProf0] at hDiv
    have ⟨h1, h2⟩ := abs_le.mp hDiv
    rw [hPhysEq r]
    exact ⟨by linarith only [h1, hη], by linarith only [h2, hη]⟩
  have hlBd (r : UnitTime) :
      ((F_full ((r : ℝ) * L_full⁻¹, 0 + 1) - 2 * η : ℝ) : EReal) ≤ scaleERealWall s_sc l₀ r ∧
      scaleERealWall s_sc l₀ r ≤ ((F_full ((r : ℝ) * L_full⁻¹, 0 + 1) + 2 * η : ℝ) : EReal) := by
    have hIdx : n + m + 1 = 2 * n := by dsimp only [n]; omega
    have hSc : scaleERealWall s_sc l₀ r = (((onScaleTime n ^ 2)⁻¹ * L (2 * n) (physicalTime (-T) T r) : ℝ) : EReal) := by
      simp only [scaleERealWall, l₀, ← EReal.coe_mul, hIdx, hScMul]
    rw [hSc, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    have hG := hL.2.2 (physicalTime (-T) T r) (hPhysMem r)
    have hDiv := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr (sq_nonneg (onScaleTime n)))
    rw [← abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrPos)), ← abs_mul, mul_sub] at hDiv
    have hCancel : (onScaleTime n ^ 2)⁻¹ * (η * onScaleTime n ^ 2) = η := by
      field_simp [pow_ne_zero 2 hrPos.ne']
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrPos)), hCancel, hPhysEq r] at hDiv
    have hProf1 : (onScaleTime n ^ 2)⁻¹ * curvatureBoundaryProfile ((-A + (r : ℝ) * L_full⁻¹) * onScaleTime n) (2 * (n : ℝ)) =
        F_full ((r : ℝ) * L_full⁻¹, 0 + 1) := by
      simpa only [zero_add, show (1 : ℝ) + 1 = 2 by norm_num, F_full] using hRefScale (-A + (r : ℝ) * L_full⁻¹) 1 zero_le_one
    rw [hProf1] at hDiv
    have ⟨h1, h2⟩ := abs_le.mp hDiv
    rw [hPhysEq r]
    exact ⟨by linarith only [h1, hη], by linarith only [h2, hη]⟩
  -- Pull back the target event through `scaleBridgeFamily σ` and apply `hConc`!
  let BadZ : Set (Block m) := {Z : Block m | ∃ i : Fin n, ∃ u : UnitTime,
    3 * η < |(onScaleTime n ^ 2)⁻¹ * Z i u -
      normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))|}
  have hBadZMeas : MeasurableSet BadZ := by
    have hEq : BadZ = ⋃ i : Fin n, ⋃ u : UnitTime,
        {Z : Block m | 3 * η < |(onScaleTime n ^ 2)⁻¹ * Z i u -
          normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))|} := by
      ext Z; simp only [BadZ, mem_iUnion, mem_setOf_eq]
    rw [hEq]
    exact MeasurableSet.iUnion fun i => (isOpen_iUnion fun u =>
      isOpen_lt continuous_const (((continuous_const.mul ((continuous_eval_const u).comp (continuous_apply i))).sub
        continuous_const).abs)).measurableSet
  have hPreSub : scaleBridgeFamily σ ⁻¹' BadZ ⊆
      {p : BridgeFamily n | ∃ i : Fin n, ∃ r : UnitTime,
        2 * η + (n : ℝ) ^ (-(9 / 10 : ℝ)) <
          |s_sc * p i r - F_full ((r : ℝ) * L_full⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (n : ℝ))|} := by
    rintro p ⟨i, u, hgt⟩
    refine ⟨i, u, ?_⟩
    have hVal : (onScaleTime n ^ 2)⁻¹ * (scaleBridgeFamily σ p i u) = s_sc * p i u := by
      simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← hScEq]; field_simp [hσPos.ne']
    rw [hVal] at hgt
    have hFfullEq : F_full ((u : ℝ) * L_full⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (n : ℝ)) =
        normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1 / 2) / (n : ℝ)) := by
      dsimp only [F_full, L_full]; rw [inv_inv, zero_add]; congr 1; ring
    rw [hFfullEq]
    have hTri := abs_sub_le (s_sc * p i u)
      (normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1 / 2) / (n : ℝ)))
      (normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ)))
    have hD := hEndDiff (-A + 2 * A * (u : ℝ)) i
    rw [abs_sub_comm] at hD
    linarith [hgt, hTri, hD, hPowSmall, hInvSmall]
  change V L BadZ ≤ ENNReal.ofReal ((n : ℝ) ^ (-(22 : ℝ)))
  dsimp only [V]
  rw [hVeq, Measure.map_apply (continuous_scaleBridgeFamily σ).measurable hBadZMeas]
  refine (measure_mono hPreSub).trans ?_
  exact hConc (by omega) hLfullLo hLfullHi (by positivity) hΩFullOpen
    (by simpa only [L_full, inv_inv, zero_add] using hΩSub) hFCD36
    (fun p hp => hFPDE p ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
    (fun p hp => by
      have ⟨h1, h2⟩ := hFSlope p ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
      exact ⟨((inv_anti₀ (by norm_num) hBfull4).trans_eq (one_div 4).symm).trans h1, h2.trans hBfull4⟩)
    hFfullDeriv hl₀Cont hu₀Cont hAcc hxBd hyBd huBd hlBd

/-! ### Part 2: Closed-Strip Barrier Rescaling & Single-Step Disjoint-History Concentration -/

/-- Isotropic affine rescaling `(t, y) ↦ (t₀ + s t, y₀ + s y)` with `H(q) = s⁻¹ F(Φ q)`
preserves `SatisfiesInverseHeightEquation` and `inverseHeightPartialY`, and scales second
derivatives by `s`. -/
private lemma inverseHeight_rescale_derivs_cis {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    {t₀ y₀ s : ℝ} (hs : 0 < s)
    (hMaps : MapsTo (fun q : ℝ × ℝ => (t₀ + s * q.1, y₀ + s * q.2)) V U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (q : ℝ × ℝ) (hq : q ∈ V) :
    let Φ (r : ℝ × ℝ) : ℝ × ℝ := (t₀ + s * r.1, y₀ + s * r.2)
    let H (r : ℝ × ℝ) : ℝ := s⁻¹ * F (Φ r)
    inverseHeightPartialY H q = inverseHeightPartialY F (Φ q) ∧
    inverseHeightSecondT H q = s * inverseHeightSecondT F (Φ q) ∧
    inverseHeightSecondY H q = s * inverseHeightSecondY F (Φ q) := by
  intro Φ H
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
  exact ⟨hHy, hHtt, hHyy⟩

open scoped Pointwise in
set_option maxHeartbeats 400000 in
/-- Exact isotropic rescaling of a `C^{36}` barrier `H` on `S_1516 = [-1/(2L), 1/(2L)] × [-15/16, 15/16]`
to the unit-height closed strip `S_box = [0, L_box⁻¹] × [-1/28, 1 + 1/28]` with `L_box = (7/4) * L`:
`H_box(t, y) := (4/7) * H(-1/(2L) + (7/4) * t, -7/8 + (7/4) * y)`.
Notice that the `(4/7) * (7/4)^k = (7/4)^{k-1}` derivative factor matches `L_box^{k-1} = ((7/4) * L)^{k-1}`
**with ZERO extra constant blowup**! -/
theorem rescale_closedStrip_barrier {L C_36 : ℝ} (hL : 1 ≤ L) (hC36 : 0 < C_36)
    {H : ℝ × ℝ → ℝ}
    (hHCD : ContDiffOn ℝ 36 H (Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)))
    (hHPDE : ∀ p ∈ Ioo (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
      SatisfiesInverseHeightEquation H p)
    (hHSlope : ∀ p ∈ Ioo (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
      (1 / 8 : ℝ) ≤ -inverseHeightPartialY H p ∧ -inverseHeightPartialY H p ≤ 8)
    (hHNorm : ∀ k : ℕ, 1 ≤ k → k ≤ 36 →
      ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16),
        ‖iteratedFDerivWithin ℝ k H
          (Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) p‖ ≤
          C_36 * L ^ (k - 1)) :
    let L_box : ℝ := (7 / 4 : ℝ) * L
    let S_box : Set (ℝ × ℝ) := Icc (0 : ℝ) L_box⁻¹ ×ˢ Icc (0 - (1 / 28 : ℝ)) (0 + 1 + 1 / 28)
    let S_box_open : Set (ℝ × ℝ) := Ioo (0 : ℝ) L_box⁻¹ ×ˢ Ioo (0 - (1 / 28 : ℝ)) (0 + 1 + 1 / 28)
    let H_box (p : ℝ × ℝ) : ℝ := (4 / 7 : ℝ) * H (-(1 / (2 * L)) + (7 / 4 : ℝ) * p.1, -(7 / 8 : ℝ) + (7 / 4 : ℝ) * p.2)
    ContDiffOn ℝ 36 H_box S_box ∧
    (∀ p ∈ S_box_open, SatisfiesInverseHeightEquation H_box p) ∧
    (∀ p ∈ S_box_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY H_box p ∧ -inverseHeightPartialY H_box p ≤ 8) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_box,
      ‖iteratedFDerivWithin ℝ k H_box S_box p‖ ≤ C_36 * L_box ^ (k - 1)) := by
  intro L_box S_box S_box_open H_box
  have hLPos : 0 < L := by linarith
  have hLboxPos : 0 < L_box := by dsimp only [L_box]; positivity
  let w_t : ℝ := 1 / (2 * L)
  let S_1516 : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)
  let S_1516_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16)
  let φ (p : ℝ × ℝ) : ℝ × ℝ := (-w_t + (7 / 4 : ℝ) * p.1, -(7 / 8 : ℝ) + (7 / 4 : ℝ) * p.2)
  have h74Lbox : (7 / 4 : ℝ) * L_box⁻¹ = 2 * w_t := by
    dsimp only [L_box, w_t]; field_simp [hLPos.ne']
  have hφMaps : MapsTo φ S_box S_1516 := fun p hp => by
    dsimp only [φ, S_1516]
    have h1 : (7 / 4 : ℝ) * p.1 ≤ 2 * w_t := by
      calc (7 / 4 : ℝ) * p.1 ≤ (7 / 4 : ℝ) * L_box⁻¹ := mul_le_mul_of_nonneg_left hp.1.2 (by norm_num)
        _ = 2 * w_t := h74Lbox
    exact ⟨⟨by linarith [hp.1.1], by linarith [h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hφMapsOpen : MapsTo φ S_box_open S_1516_open := fun p hp => by
    dsimp only [φ, S_1516_open]
    have h1 : (7 / 4 : ℝ) * p.1 < 2 * w_t := by
      calc (7 / 4 : ℝ) * p.1 < (7 / 4 : ℝ) * L_box⁻¹ := mul_lt_mul_of_pos_left hp.1.2 (by norm_num)
        _ = 2 * w_t := h74Lbox
    exact ⟨⟨by linarith [hp.1.1], by linarith [h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hφCD : ContDiff ℝ 36 φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have hHboxCD : ContDiffOn ℝ 36 H_box S_box :=
    contDiffOn_const.mul (hHCD.comp hφCD.contDiffOn hφMaps)
  have hS15Open : IsOpen S_1516_open := isOpen_Ioo.prod isOpen_Ioo
  have hSboxOpen : IsOpen S_box_open := isOpen_Ioo.prod isOpen_Ioo
  have hHopenCD2 : ContDiffOn ℝ 2 H S_1516_open :=
    (hHCD.of_le (by norm_num)).mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hResc (p : ℝ × ℝ) (hp : p ∈ S_box_open) :=
    inverseHeight_rescale_derivs_cis hS15Open hSboxOpen (t₀ := -w_t) (y₀ := -(7 / 8 : ℝ)) (s := 7 / 4)
      (by norm_num) (fun q hq => hφMapsOpen hq) hHopenCD2 p hp
  have hEqResc : (fun r : ℝ × ℝ => (7 / 4 : ℝ)⁻¹ * H (-w_t + (7 / 4 : ℝ) * r.1, -(7 / 8 : ℝ) + (7 / 4 : ℝ) * r.2)) =
      H_box := by funext r; dsimp only [H_box, w_t]; norm_num
  have hPDE : ∀ p ∈ S_box_open, SatisfiesInverseHeightEquation H_box p := fun p hp => by
    have ⟨h1, h2, h3⟩ := hResc p hp
    rw [hEqResc] at h1 h2 h3
    unfold SatisfiesInverseHeightEquation at *
    rw [h1, h2, h3]
    linear_combination (7 / 4 : ℝ) * hHPDE (φ p) (hφMapsOpen hp)
  have hSlope : ∀ p ∈ S_box_open,
      (1 / 8 : ℝ) ≤ -inverseHeightPartialY H_box p ∧ -inverseHeightPartialY H_box p ≤ 8 := fun p hp => by
    have h1 := (hResc p hp).1
    rw [hEqResc] at h1; rw [h1]
    exact hHSlope (φ p) (hφMapsOpen hp)
  refine ⟨hHboxCD, hPDE, hSlope, fun k hk1 hk36 p hp => ?_⟩
  let S_lin : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofContinuousLinearMap
    ((7 / 4 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    ((4 / 7 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (by
      apply ContinuousLinearMap.ext
      intro r
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_smul]
      norm_num)
    (by
      apply ContinuousLinearMap.ext
      intro r
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_smul]
      norm_num)
  let c₀ : ℝ × ℝ := (-w_t, -(7 / 8 : ℝ))
  let S_shift : Set (ℝ × ℝ) := (fun w : ℝ × ℝ => c₀ + w) ⁻¹' S_1516
  have hwtPos : 0 < w_t := by dsimp only [w_t]; positivity
  have hUDS15 : UniqueDiffOn ℝ S_1516 :=
    (uniqueDiffOn_Icc (by linarith [hwtPos])).prod (uniqueDiffOn_Icc (by norm_num))
  have hUDShift : UniqueDiffOn ℝ S_shift := by
    have hEq : S_shift = Icc (0 : ℝ) (2 * w_t) ×ˢ Icc (-(1 / 16 : ℝ)) (29 / 16) := by
      ext w
      simp only [S_shift, S_1516, c₀, mem_preimage, Prod.fst_add, Prod.snd_add, mem_prod, mem_Icc]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [hEq]
    exact (uniqueDiffOn_Icc (by linarith [hwtPos])).prod (uniqueDiffOn_Icc (by norm_num))
  have hUDSbox : UniqueDiffOn ℝ S_box :=
    (uniqueDiffOn_Icc (inv_pos.mpr hLboxPos)).prod (uniqueDiffOn_Icc (by norm_num))
  have hSlinApp (q : ℝ × ℝ) : S_lin q = ((7 / 4 : ℝ) * q.1, (7 / 4 : ℝ) * q.2) := by
    rfl
  have hPreS : (S_lin : (ℝ × ℝ) → (ℝ × ℝ)) ⁻¹' S_shift = S_box := by
    ext q
    simp only [mem_preimage, S_shift, S_1516, S_box, c₀, hSlinApp,
      Prod.mk_add_mk, mem_prod, mem_Icc]
    have h2wt : 2 * w_t = (7 / 4 : ℝ) * L_box⁻¹ := h74Lbox.symm
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, by linarith⟩⟩
      have hMul : (7 / 4 : ℝ) * q.1 ≤ (7 / 4 : ℝ) * L_box⁻¹ := by linarith
      linarith
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, by linarith⟩⟩
      have hMul : (7 / 4 : ℝ) * q.1 ≤ (7 / 4 : ℝ) * L_box⁻¹ := mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith
  have hEqH : H_box = (4 / 7 : ℝ) • ((fun w : ℝ × ℝ => H (c₀ + w)) ∘ (S_lin : (ℝ × ℝ) → (ℝ × ℝ))) := by
    funext q
    change (4 / 7 : ℝ) * H (-w_t + (7 / 4 : ℝ) * q.1, -(7 / 8 : ℝ) + (7 / 4 : ℝ) * q.2) =
      (4 / 7 : ℝ) * H (c₀ + S_lin q)
    rw [hSlinApp]; rfl
  have hShiftCD : ContDiffOn ℝ k (fun w : ℝ × ℝ => H (c₀ + w)) S_shift :=
    (hHCD.of_le (by exact_mod_cast hk36)).comp (contDiffOn_const.add contDiffOn_id) fun _ hw => hw
  have hCompCD : ContDiffWithinAt ℝ k ((fun w : ℝ × ℝ => H (c₀ + w)) ∘ (S_lin : (ℝ × ℝ) → (ℝ × ℝ))) S_box p :=
    (hShiftCD.comp S_lin.contDiff.contDiffOn (fun q hq => by rwa [← hPreS] at hq)) p hp
  have hCompS : iteratedFDerivWithin ℝ k ((fun w : ℝ × ℝ => H (c₀ + w)) ∘ (S_lin : (ℝ × ℝ) → (ℝ × ℝ))) S_box p =
      (iteratedFDerivWithin ℝ k (fun w : ℝ × ℝ => H (c₀ + w)) S_shift (S_lin p)).compContinuousLinearMap
        (fun _ => (S_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) := by
    rw [← hPreS]
    exact S_lin.iteratedFDerivWithin_comp_right (fun w => H (c₀ + w)) hUDShift (by rwa [← hPreS] at hp) k
  have hShiftDeriv : iteratedFDerivWithin ℝ k (fun w : ℝ × ℝ => H (c₀ + w)) S_shift (S_lin p) =
      iteratedFDerivWithin ℝ k H S_1516 (φ p) := by
    have hVadd : c₀ +ᵥ S_shift = S_1516 := by
      ext y; simp only [Set.mem_vadd_set, vadd_eq_add, S_shift, mem_preimage]
      exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
        fun hy => ⟨y - c₀, by simpa only [add_sub_cancel] using hy, add_sub_cancel c₀ y⟩⟩
    have hEq := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) k c₀ (f := H) (s := S_shift) (x := S_lin p)
    have hPt : c₀ + S_lin p = φ p := by rw [hSlinApp]; rfl
    simpa only [hVadd, hPt] using hEq
  rw [hEqH, iteratedFDerivWithin_const_smul_apply hCompCD hUDSbox hp, hCompS, hShiftDeriv,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 7)]
  have hOp : ‖(iteratedFDerivWithin ℝ k H S_1516 (φ p)).compContinuousLinearMap
      (fun _ => (S_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))‖ ≤
      (7 / 4 : ℝ) ^ k * ‖iteratedFDerivWithin ℝ k H S_1516 (φ p)‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hN (j : Fin k) : ‖(S_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (v j)‖ = (7 / 4 : ℝ) * ‖v j‖ := by
      change ‖(7 / 4 : ℝ) • v j‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp_rw [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linarith
  have hNormH := hHNorm k hk1 hk36 (φ p) (hφMaps hp)
  calc (4 / 7 : ℝ) * ‖(iteratedFDerivWithin ℝ k H S_1516 (φ p)).compContinuousLinearMap _‖
      ≤ (4 / 7 : ℝ) * ((7 / 4 : ℝ) ^ k * (C_36 * L ^ (k - 1))) :=
        mul_le_mul_of_nonneg_left (hOp.trans (mul_le_mul_of_nonneg_left hNormH (by positivity))) (by norm_num)
    _ = C_36 * L_box ^ (k - 1) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        dsimp only [L_box]; rw [Nat.succ_sub_one, pow_succ', mul_pow]; ring

set_option maxHeartbeats 1600000 in
/-- **Single-Step Disjoint-History Box Concentration (`curvatureStep_oneBox_concentration`):**
Given a regularity constant `C_36 ≥ 8`, returns `N₀ ≥ 2` such that for ANY block `m` (`n = m + 1`),
`A > 0`, exterior `L`, center index `j : Fin n`, sub-block half-width `h_sub` with `0 < j - h_sub`
and `j + h_sub + 1 < n` (`N_sub := 2 * h_sub + 1 ≥ N₀`), exact height `w̃ := (4/7) * (N_sub / n)`,
aspect ratio `L_step ∈ [1, (4/7) * N_sub^{1/4000}]`, time cut `a_cut < b_cut` with
`(b_cut : ℝ) - a_cut = w̃ / (2 * A * L_step)`, and ANY finite family `H` of pairwise-disjoint
exterior-measurable events `G_ext h` with deterministic barrier pairs `(F_up h, F_lo h)` on `S_1516`:
the `V L`-probability that for SOME `h : H`, the exterior lies in `G_ext h`, the two sub-block wall
curves `j ± (h_sub + 1)` stay sandwiched between `F_lo h(·, ±7/8) - ε_side` and
`F_up h(·, ±7/8) + ε_side` on `[a_cut, b_cut]`, AND some sub-block curve `j - h_sub + i` exits
`[F_lo h - ε_side - (7/2) N_sub^{-9/10}, F_up h + ε_side + (7/2) N_sub^{-9/10}]` on `[a_cut, b_cut]`,
is at most `2 * ENNReal.ofReal (N_sub^{-23})` — **with ZERO factor of `|H|`**! -/
theorem curvatureStep_oneBox_concentration {C_36 : ℝ} (hC36 : 8 ≤ C_36) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {m : ℕ} {A L_step ε_side : ℝ} {L : Ensemble}
        {j : Fin (m + 1)} {h_sub : ℕ} {a_cut b_cut : UnitTime},
        let n : ℕ := m + 1
        let T : ℝ := A * onScaleTime n
        let N_sub : ℕ := 2 * h_sub + 1
        let w_tilde : ℝ := (4 / 7 : ℝ) * ((N_sub : ℝ) / (n : ℝ))
        let w_t : ℝ := 1 / (2 * L_step)
        let S_1516 : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)
        let S_1516_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16)
        let y_sub (i : Fin N_sub) : ℝ := -(7 / 8 : ℝ) + (7 / 4 : ℝ) * (((i.val : ℝ) + 1 / 2) / (N_sub : ℝ))
        0 < A → 1 ≤ L_step → 0 ≤ ε_side →
        N₀ ≤ N_sub → (7 / 4 : ℝ) * L_step ≤ (N_sub : ℝ) ^ ((1 : ℝ) / 4000) →
        ∀ (hhLo : h_sub < j.val) (hhHi : j.val + h_sub + 1 < n) (habCut : a_cut < b_cut),
        (b_cut : ℝ) - (a_cut : ℝ) = w_tilde / (2 * A * L_step) →
        IsProbabilityMeasure (avoidanceBlockMeasure 1 (-T) T n m L) →
        ∀ {H : Type*} [Fintype H]
          (G_ext : H → Set (ExteriorBridgeFamily n))
          (F_up F_lo : H → ℝ × ℝ → ℝ),
          (∀ h : H, MeasurableSet (G_ext h)) →
          Pairwise (fun h₁ h₂ => Disjoint (G_ext h₁) (G_ext h₂)) →
          -- PDE barrier properties for each `h : H`:
          (∀ h : H,
            ContDiffOn ℝ 36 (F_up h) S_1516 ∧
            (∀ p ∈ S_1516_open, SatisfiesInverseHeightEquation (F_up h) p) ∧
            (∀ p ∈ S_1516_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY (F_up h) p ∧ -inverseHeightPartialY (F_up h) p ≤ 8) ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k (F_up h) S_1516 p‖ ≤ C_36 * L_step ^ (k - 1)) ∧
            ContDiffOn ℝ 36 (F_lo h) S_1516 ∧
            (∀ p ∈ S_1516_open, SatisfiesInverseHeightEquation (F_lo h) p) ∧
            (∀ p ∈ S_1516_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY (F_lo h) p ∧ -inverseHeightPartialY (F_lo h) p ≤ 8) ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k (F_lo h) S_1516 p‖ ≤ C_36 * L_step ^ (k - 1))) →
          -- On `G_ext h`, endpoints at `a_cut` and `b_cut` are sandwiched between `F_lo h - ε_side` and `F_up h + ε_side`:
          (∀ h : H, ∀ o ∈ G_ext h, ∀ i : Fin N_sub,
            let idx : Fin n := ⟨(j.val - h_sub) + i.val, by omega⟩
            F_lo h (-w_t, y_sub i) - ε_side ≤ w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorLeftEndpoint o idx) ∧
            w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorLeftEndpoint o idx) ≤ F_up h (-w_t, y_sub i) + ε_side ∧
            F_lo h (w_t, y_sub i) - ε_side ≤ w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorRightEndpoint o idx) ∧
            w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorRightEndpoint o idx) ≤ F_up h (w_t, y_sub i) + ε_side) →
          let idxTop : Fin n := ⟨j.val - h_sub - 1, by omega⟩
          let idxBot : Fin n := ⟨j.val + h_sub + 1, by omega⟩
          avoidanceBlockMeasure 1 (-T) T n m L
            (⋃ h : H, {Z : Block m |
              bridgeFamilyExterior a_cut b_cut Z ∈ G_ext h ∧
              (∀ u : UnitTime,
                let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
                let cut_u : UnitTime := bridgeCutTime a_cut b_cut habCut.le u
                F_lo h (t_u, -(7 / 8 : ℝ)) - ε_side ≤ w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxTop cut_u) ∧
                w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxTop cut_u) ≤ F_up h (t_u, -(7 / 8 : ℝ)) + ε_side ∧
                F_lo h (t_u, 7 / 8) - ε_side ≤ w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxBot cut_u) ∧
                w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxBot cut_u) ≤ F_up h (t_u, 7 / 8) + ε_side) ∧
              (∃ i : Fin N_sub, ∃ u : UnitTime,
                let idx : Fin n := ⟨(j.val - h_sub) + i.val, by omega⟩
                let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
                let cut_u : UnitTime := bridgeCutTime a_cut b_cut habCut.le u
                F_up h (t_u, y_sub i) + ε_side + (7 / 2 : ℝ) * (N_sub : ℝ) ^ (-(9 / 10 : ℝ)) <
                  w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idx cut_u) ∨
                w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idx cut_u) <
                  F_lo h (t_u, y_sub i) - ε_side - (7 / 2 : ℝ) * (N_sub : ℝ) ^ (-(9 / 10 : ℝ)))}) ≤
            2 * ENNReal.ofReal ((N_sub : ℝ) ^ (-(23 : ℝ))) := by
  have hB2 : 2 ≤ C_36 := by linarith
  obtain ⟨N₁, hN₁, hUpClosed⟩ := avoidingBridge_quantitative_upper_of_closedStripPDE hB2
  obtain ⟨N₂, hN₂, hLoClosed⟩ := avoidingBridge_quantitative_lower_of_closedStripPDE hB2
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro m A L_step ε_side L j h_sub a_cut b_cut n T N_sub w_tilde w_t S_1516 S_1516_open y_sub
    hAPos hLstep1 hεSideNN hNsubGe hLboxHi hhLo hhHi habCut hWidth hProb H _ G_ext F_up F_lo
    hGextM hDisj hBarriers hEndBd idxTop idxBot
  have hnPos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; positivity
  have hrPos : 0 < onScaleTime n := onScaleTime_pos (Nat.succ_pos m)
  have hTPos : 0 < T := mul_pos hAPos hrPos
  have habT : -T < T := by linarith
  have hNsubPos : (0 : ℝ) < (N_sub : ℝ) := by dsimp only [N_sub]; positivity
  have hLstepPos : 0 < L_step := by linarith
  have hwTildePos : 0 < w_tilde := by dsimp only [w_tilde]; positivity
  have hwtPos : 0 < w_t := by dsimp only [w_t]; positivity
  let L_box : ℝ := (7 / 4 : ℝ) * L_step
  have hLboxPos : 0 < L_box := by dsimp only [L_box]; positivity
  have hLboxLo : C_36⁻¹ ≤ L_box := by
    have h1 : C_36⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact h1.trans (by dsimp only [L_box]; linarith)
  let σ : ℝ := Real.sqrt (T - -T)
  have hσPos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  let d_cut : ℝ := (b_cut : ℝ) - (a_cut : ℝ)
  have hdCutPos : 0 < d_cut := sub_pos.mpr habCut
  let c_cut : ℝ := Real.sqrt d_cut
  have hcCutPos : 0 < c_cut := Real.sqrt_pos.mpr hdCutPos
  let s_sc_box : ℝ := Real.sqrt (L_box⁻¹ / (N_sub : ℝ))
  have hsScPos : 0 < s_sc_box := Real.sqrt_pos.mpr (div_pos (inv_pos.mpr hLboxPos) hNsubPos)
  -- Exact identity: `s_sc_box = (4 / 7) * w_tilde⁻¹ * (onScaleTime n ^ 2)⁻¹ * (σ * c_cut)`!
  have hScaleId : s_sc_box = (4 / 7 : ℝ) * w_tilde⁻¹ * (onScaleTime n ^ 2)⁻¹ * (σ * c_cut) := by
    have hSq : s_sc_box ^ 2 = ((4 / 7 : ℝ) * w_tilde⁻¹ * (onScaleTime n ^ 2)⁻¹ * (σ * c_cut)) ^ 2 := by
      have hσSq : σ ^ 2 = 2 * A * onScaleTime n := by
        dsimp only [σ, T]; rw [Real.sq_sqrt (by linarith)]; ring
      have hcSq : c_cut ^ 2 = w_tilde / (2 * A * L_step) := by
        dsimp only [c_cut]; rw [Real.sq_sqrt hdCutPos.le]; exact hWidth
      have hr3 : onScaleTime n ^ 3 = (n : ℝ) := by
        unfold onScaleTime; rw [← Real.rpow_mul_natCast hnPos.le]; norm_num
      have hr4 : (onScaleTime n ^ 2) ^ 2 = (n : ℝ) * onScaleTime n := by
        rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_succ, hr3]
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
        hσSq, hcSq, hr4]
      dsimp only [L_box, w_tilde]
      field_simp [hAPos.ne', hLstepPos.ne', hnPos.ne', hNsubPos.ne', hrPos.ne']
    exact (pow_left_inj₀ hsScPos.le (by positivity) (by decide : 2 ≠ 0)).mp hSq
  -- Express `avoidanceBlockMeasure 1 (-T) T n m L` as pushforward by `scaleBridgeFamily σ`:
  let x₀ : Fin n → ℝ := fun i => σ⁻¹ * L (n + i.val) (-T)
  let y₀ : Fin n → ℝ := fun i => σ⁻¹ * L (n + i.val) T
  let l₀ : UnitTime → EReal := fun t => ((σ⁻¹ * L (n + m + 1) (physicalTime (-T) T t) : ℝ) : EReal)
  let u₀ : UnitTime → EReal := fun t => ((σ⁻¹ * L (n - 1) (physicalTime (-T) T t) : ℝ) : EReal)
  have hVeq := avoidanceBlockMeasure_eq_map_scale habT (k := n) (m := m) (Nat.succ_pos m) L
  have hl₀Cont : Continuous l₀ :=
    continuous_coe_real_ereal.comp (continuous_const.mul ((L (n + m + 1)).continuous.comp (physicalTime (-T) T).continuous))
  have hu₀Cont : Continuous u₀ :=
    continuous_coe_real_ereal.comp (continuous_const.mul ((L (n - 1)).continuous.comp (physicalTime (-T) T).continuous))
  -- Define `r₁ := j.val - h_sub`, `m' := 2 * h_sub` (`m' + 1 = N_sub`), `hrSub : r₁ + m' < n`:
  let r₁ : ℕ := j.val - h_sub
  let m' : ℕ := 2 * h_sub
  have hrSub : r₁ + m' < n := by dsimp only [r₁, m']; omega
  have hPickEq (i : Fin N_sub) : (subblockPick hrSub i : Fin n) = ⟨(j.val - h_sub) + i.val, by omega⟩ := rfl
  -- Pull back exterior/interior sets through `scaleBridgeFamily σ`:
  let scaleExt (o : ExteriorBridgeFamily n) : ExteriorBridgeFamily n := fun k => (σ • (o k).1, σ • (o k).2)
  have hScaleExtCont : Continuous scaleExt :=
    continuous_pi fun k => ((continuous_fst.comp (continuous_apply k)).const_smul σ).prodMk
      ((continuous_snd.comp (continuous_apply k)).const_smul σ)
  have hExtScale (p : BridgeFamily n) :
      bridgeFamilyExterior a_cut b_cut (scaleBridgeFamily σ p) = scaleExt (bridgeFamilyExterior a_cut b_cut p) := by
    funext k; ext t <;> simp [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, scaleBridgeFamily, scaleExt]
  let G_ext_p (h : H) : Set (ExteriorBridgeFamily n) := scaleExt ⁻¹' G_ext h
  have hGextPMeas (h : H) : MeasurableSet (G_ext_p h) := hScaleExtCont.measurable (hGextM h)
  have hGextPDisj : Pairwise fun h₁ h₂ => Disjoint (G_ext_p h₁) (G_ext_p h₂) :=
    fun h₁ h₂ hne => (hDisj hne).preimage scaleExt
  -- Wall and interior bad sets in `p_int` coordinates (where `Z_int = scaleBridgeFamily σ p_int`):
  let G_wall_p (h : H) : Set (BridgeFamily n) :=
    {p | ∀ u : UnitTime,
      let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
      F_lo h (t_u, -(7 / 8 : ℝ)) - ε_side ≤ w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxTop u)) ∧
      w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxTop u)) ≤ F_up h (t_u, -(7 / 8 : ℝ)) + ε_side ∧
      F_lo h (t_u, 7 / 8) - ε_side ≤ w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxBot u)) ∧
      w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxBot u)) ≤ F_up h (t_u, 7 / 8) + ε_side}
  let Bad_int_p (h : H) : Set (BridgeFamily n) :=
    {p | ∃ i : Fin N_sub, ∃ u : UnitTime,
      let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
      F_up h (t_u, y_sub i) + ε_side + (7 / 2 : ℝ) * (N_sub : ℝ) ^ (-(9 / 10 : ℝ)) <
        w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p (subblockPick hrSub i) u)) ∨
      w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p (subblockPick hrSub i) u)) <
        F_lo h (t_u, y_sub i) - ε_side - (7 / 2 : ℝ) * (N_sub : ℝ) ^ (-(9 / 10 : ℝ))}
  have hGwallPMeas (h : H) : MeasurableSet (G_wall_p h) := by
    have hEq : G_wall_p h = ⋂ u : UnitTime,
        {p : BridgeFamily n |
          F_lo h (-w_t + 2 * w_t * (u : ℝ), -(7 / 8 : ℝ)) - ε_side ≤
            w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxTop u))} ∩
        {p : BridgeFamily n |
          w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxTop u)) ≤
            F_up h (-w_t + 2 * w_t * (u : ℝ), -(7 / 8 : ℝ)) + ε_side} ∩
        {p : BridgeFamily n |
          F_lo h (-w_t + 2 * w_t * (u : ℝ), 7 / 8) - ε_side ≤
            w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxBot u))} ∩
        {p : BridgeFamily n |
          w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxBot u)) ≤
            F_up h (-w_t + 2 * w_t * (u : ℝ), 7 / 8) + ε_side} := by
      ext p; simp only [G_wall_p, mem_setOf_eq, mem_iInter, mem_inter_iff]
      refine forall_congr' fun u => by tauto
    rw [hEq]
    refine (isClosed_iInter fun u => ?_).measurableSet
    have hTopC : Continuous fun p : BridgeFamily n => w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxTop u)) :=
      continuous_const.mul (continuous_const.mul (continuous_const.mul
        ((continuous_eval_const u).comp (continuous_apply idxTop))))
    have hBotC : Continuous fun p : BridgeFamily n => w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p idxBot u)) :=
      continuous_const.mul (continuous_const.mul (continuous_const.mul
        ((continuous_eval_const u).comp (continuous_apply idxBot))))
    exact (((isClosed_le continuous_const hTopC).inter (isClosed_le hTopC continuous_const)).inter
      (isClosed_le continuous_const hBotC)).inter (isClosed_le hBotC continuous_const)
  have hBadIntPMeas (h : H) : MeasurableSet (Bad_int_p h) := by
    have hEq : Bad_int_p h = ⋃ i : Fin N_sub, ⋃ u : UnitTime,
        {p : BridgeFamily n |
          F_up h (-w_t + 2 * w_t * (u : ℝ), y_sub i) + ε_side + (7 / 2 : ℝ) * (N_sub : ℝ) ^ (-(9 / 10 : ℝ)) <
            w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p (subblockPick hrSub i) u))} ∪
        {p : BridgeFamily n |
          w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p (subblockPick hrSub i) u)) <
            F_lo h (-w_t + 2 * w_t * (u : ℝ), y_sub i) - ε_side - (7 / 2 : ℝ) * (N_sub : ℝ) ^ (-(9 / 10 : ℝ))} := by
      ext p; simp only [Bad_int_p, mem_setOf_eq, mem_iUnion, mem_union]
    rw [hEq]
    refine MeasurableSet.iUnion fun i => (isOpen_iUnion fun u => ?_).measurableSet
    have hC : Continuous fun p : BridgeFamily n =>
        w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * p (subblockPick hrSub i) u)) :=
      continuous_const.mul (continuous_const.mul (continuous_const.mul
        ((continuous_eval_const u).comp (continuous_apply (subblockPick hrSub i)))))
    exact (isOpen_lt continuous_const hC).union (isOpen_lt hC continuous_const)
  -- Product event `G_pair` on `ExteriorBridgeFamily n × BridgeFamily n`:
  let G_pair : Set (ExteriorBridgeFamily n × BridgeFamily n) :=
    ⋃ h : H, G_ext_p h ×ˢ (G_wall_p h ∩ Bad_int_p h)
  have hGpairM : MeasurableSet G_pair :=
    MeasurableSet.iUnion fun h => (hGextPMeas h).prod ((hGwallPMeas h).inter (hBadIntPMeas h))
  -- Target event in `Z` coordinates pulls back to `{p | (exterior p, interior p) ∈ G_pair}`:
  let TargetZ : Set (Block m) := ⋃ h : H, {Z : Block m |
    bridgeFamilyExterior a_cut b_cut Z ∈ G_ext h ∧
    (∀ u : UnitTime,
      let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
      let cut_u : UnitTime := bridgeCutTime a_cut b_cut habCut.le u
      F_lo h (t_u, -(7 / 8 : ℝ)) - ε_side ≤ w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxTop cut_u) ∧
      w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxTop cut_u) ≤ F_up h (t_u, -(7 / 8 : ℝ)) + ε_side ∧
      F_lo h (t_u, 7 / 8) - ε_side ≤ w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxBot cut_u) ∧
      w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxBot cut_u) ≤ F_up h (t_u, 7 / 8) + ε_side) ∧
    (∃ i : Fin N_sub, ∃ u : UnitTime,
      let idx : Fin n := ⟨(j.val - h_sub) + i.val, by omega⟩
      let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
      let cut_u : UnitTime := bridgeCutTime a_cut b_cut habCut.le u
      F_up h (t_u, y_sub i) + ε_side + (7 / 2 : ℝ) * (N_sub : ℝ) ^ (-(9 / 10 : ℝ)) <
        w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idx cut_u) ∨
      w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idx cut_u) <
        F_lo h (t_u, y_sub i) - ε_side - (7 / 2 : ℝ) * (N_sub : ℝ) ^ (-(9 / 10 : ℝ)))}
  have hTargetPre : scaleBridgeFamily σ ⁻¹' TargetZ =
      {p : BridgeFamily n | (bridgeFamilyExterior a_cut b_cut p, bridgeFamilyInterior a_cut b_cut habCut.le p) ∈ G_pair} := by
    ext p
    simp only [mem_preimage, TargetZ, G_pair, mem_iUnion, mem_setOf_eq, mem_prod, mem_inter_iff,
      G_ext_p, G_wall_p, Bad_int_p, hExtScale, scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul,
      bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply, hPickEq]; rfl
  have hTargetM : MeasurableSet TargetZ := by
    let invSc : Block m → Block m := scaleBridgeFamily σ⁻¹
    have hInvEq : TargetZ = invSc ⁻¹' {p | (bridgeFamilyExterior a_cut b_cut p,
        bridgeFamilyInterior a_cut b_cut habCut.le p) ∈ G_pair} := by
      ext Z
      have hId : scaleBridgeFamily σ (invSc Z) = Z := by
        funext k; ext t; simp [invSc, scaleBridgeFamily, mul_inv_cancel_left₀ hσPos.ne']
      rw [mem_preimage, ← hTargetPre, mem_preimage, hId]
    rw [hInvEq]
    exact ((continuous_bridgeFamilyExterior a_cut b_cut).measurable.prodMk
      (continuous_bridgeFamilyInterior a_cut b_cut habCut.le).measurable).comp
      (continuous_scaleBridgeFamily σ⁻¹).measurable hGpairM
  change avoidanceBlockMeasure 1 (-T) T n m L TargetZ ≤ _
  rw [hVeq, Measure.map_apply (continuous_scaleBridgeFamily σ).measurable hTargetM, hTargetPre]
  -- Apply two-wall time-cut disintegration on `[a_cut, b_cut]`!
  refine avoidingUnitBridge_twoWall_cut_event_le_of_ae x₀ y₀ habCut hl₀Cont hu₀Cont hGpairM
    (Eventually.of_forall fun o _ hPosSeg => ?_)
  by_cases hEx : ∃ h : H, o ∈ G_ext_p h
  · obtain ⟨h, hoH⟩ := hEx
    -- By pairwise disjointness, the fiber `{p | (o, p) ∈ G_pair}` collapses to the SINGLE history `h`!
    have hSec : {p : BridgeFamily n | (o, p) ∈ G_pair} = G_wall_p h ∩ Bad_int_p h := by
      ext p
      simp only [G_pair, mem_setOf_eq, mem_iUnion, mem_prod, mem_inter_iff]
      constructor
      · rintro ⟨h', ho', hp⟩
        have hEq : h' = h := by
          by_contra hne
          exact (Set.disjoint_left.mp (hGextPDisj hne) ho') hoH
        subst hEq; exact hp
      · intro hp; exact ⟨h, hoH, hp⟩
    rw [hSec, twoWallAvoidingSegmentBridge_map_scale hdCutPos o
      (continuous_bridgeCutWall habCut.le hl₀Cont) (continuous_bridgeCutWall habCut.le hu₀Cont),
      Measure.map_apply (continuous_scaleBridgeFamily c_cut).measurable ((hGwallPMeas h).inter (hBadIntPMeas h))]
    let x_o := segmentEndpointNormalizer c_cut o
    let y_o := segmentRightEndpointNormalizer c_cut o
    let l_o := scaleERealWall c_cut⁻¹ (bridgeCutWall a_cut b_cut habCut.le l₀)
    let u_o := scaleERealWall c_cut⁻¹ (bridgeCutWall a_cut b_cut habCut.le u₀)
    have hl_o : Continuous l_o :=
      continuous_scaleERealWall (inv_pos.mpr hcCutPos) (continuous_bridgeCutWall habCut.le hl₀Cont)
    have hu_o : Continuous u_o :=
      continuous_scaleERealWall (inv_pos.mpr hcCutPos) (continuous_bridgeCutWall habCut.le hu₀Cont)
    have hAccO : 0 < independentUnitBridges x_o y_o (unitBridgeAvoidanceEvent l_o u_o) := by
      have hPre : scaleBridgeFamily c_cut ⁻¹'
          unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a_cut b_cut habCut.le l₀) (bridgeCutWall a_cut b_cut habCut.le u₀) =
          unitBridgeAvoidanceEvent l_o u_o := by
        ext p
        simp only [mem_preimage, unitBridgeAvoidanceEvent, mem_setOf_eq, scaleBridgeFamily,
          ContinuousMap.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hcCutPos, l_o, u_o,
          scaleERealWall_lt_coe hcCutPos, coe_lt_scaleERealWall hcCutPos]
      rw [← hPre, ← Measure.map_apply (continuous_scaleBridgeFamily c_cut).measurable
        (measurableSet_unitBridgeAvoidanceEvent (continuous_bridgeCutWall habCut.le hl₀Cont)
          (continuous_bridgeCutWall habCut.le hu₀Cont)),
        ← segmentIndependentBridgeMeasure_map_scale hdCutPos o]
      exact hPosSeg
    -- Rescale `F_up h` and `F_lo h` to `S_box = [0, L_box⁻¹] × [-1/28, 1 + 1/28]`!
    obtain ⟨hUpCD, hUpPDE, hUpSlope, hUpNorm, hLoCD, hLoPDE, hLoSlope, hLoNorm⟩ := hBarriers h
    obtain ⟨hUpBoxCD, hUpBoxPDE, hUpBoxSlope, hUpBoxNorm⟩ :=
      rescale_closedStrip_barrier hLstep1 (by linarith) hUpCD hUpPDE hUpSlope hUpNorm
    obtain ⟨hLoBoxCD, hLoBoxPDE, hLoBoxSlope, hLoBoxNorm⟩ :=
      rescale_closedStrip_barrier hLstep1 (by linarith) hLoCD hLoPDE hLoSlope hLoNorm
    let F_up_box (p : ℝ × ℝ) : ℝ :=
      (4 / 7 : ℝ) * F_up h (-w_t + (7 / 4 : ℝ) * p.1, -(7 / 8 : ℝ) + (7 / 4 : ℝ) * p.2)
    let F_lo_box (p : ℝ × ℝ) : ℝ :=
      (4 / 7 : ℝ) * F_lo h (-w_t + (7 / 4 : ℝ) * p.1, -(7 / 8 : ℝ) + (7 / 4 : ℝ) * p.2)
    -- Exact time coordinate match: `-w_t + (7/4) * (u * L_box⁻¹) = -w_t + 2 * w_t * u`!
    have hTimeEq (u : UnitTime) : -w_t + (7 / 4 : ℝ) * ((u : ℝ) * L_box⁻¹) = -w_t + 2 * w_t * (u : ℝ) := by
      dsimp only [L_box, w_t]; field_simp [hLstepPos.ne']
    -- Exact scaling identity for `q`: `s_sc_box * q k u = (4 / 7) * (w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * (c_cut * q k u))))`!
    have hScQ (v : ℝ) : s_sc_box * v = (4 / 7 : ℝ) * (w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * (c_cut * v)))) := by
      rw [hScaleId]; ring
    -- Express `scaleBridgeFamily c_cut ⁻¹' (G_wall_p h ∩ Bad_int_p h)` as `G_sc ∩ {q | subblock q ∈ B_sub}`!
    let G_sc : Set (BridgeFamily n) := scaleBridgeFamily c_cut ⁻¹' G_wall_p h
    have hGscM : MeasurableSet G_sc := (continuous_scaleBridgeFamily c_cut).measurable (hGwallPMeas h)
    have hGscExt : ∀ p z, replaceBridgeSubset (subblockPick hrSub) p z ∈ G_sc ↔ p ∈ G_sc := by
      intro p z
      have hTopOff : replaceBridgeSubset (subblockPick hrSub) p z idxTop = p idxTop :=
        replaceSubblock_off hrSub p z (Or.inl (by dsimp only [idxTop, r₁]; omega))
      have hBotOff : replaceBridgeSubset (subblockPick hrSub) p z idxBot = p idxBot :=
        replaceSubblock_off hrSub p z (Or.inr (by dsimp only [idxBot, r₁, m']; omega))
      simp only [G_sc, mem_preimage, G_wall_p, mem_setOf_eq, scaleBridgeFamily,
        ContinuousMap.smul_apply, smul_eq_mul, hTopOff, hBotOff]
    let B_up : Set (Block m') :=
      {z : Block m' | ∃ i : Fin N_sub, ∃ u : UnitTime,
        F_up_box ((u : ℝ) * L_box⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (N_sub : ℝ)) +
          (4 / 7 : ℝ) * ε_side + 2 * (N_sub : ℝ) ^ (-(9 / 10 : ℝ)) < s_sc_box * z i u}
    let B_lo : Set (Block m') :=
      {z : Block m' | ∃ i : Fin N_sub, ∃ u : UnitTime,
        s_sc_box * z i u <
          F_lo_box ((u : ℝ) * L_box⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (N_sub : ℝ)) -
            (4 / 7 : ℝ) * ε_side - 2 * (N_sub : ℝ) ^ (-(9 / 10 : ℝ))}
    have hBupM : MeasurableSet B_up := by
      have hEq : B_up = ⋃ i : Fin N_sub, ⋃ u : UnitTime,
          {z : Block m' | F_up_box ((u : ℝ) * L_box⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (N_sub : ℝ)) +
            (4 / 7 : ℝ) * ε_side + 2 * (N_sub : ℝ) ^ (-(9 / 10 : ℝ)) < s_sc_box * z i u} := by
        ext z; simp only [B_up, mem_iUnion, mem_setOf_eq]
      rw [hEq]
      exact MeasurableSet.iUnion fun i => (isOpen_iUnion fun u =>
        isOpen_lt continuous_const (continuous_const.mul ((continuous_eval_const u).comp (continuous_apply i)))).measurableSet
    have hBloM : MeasurableSet B_lo := by
      have hEq : B_lo = ⋃ i : Fin N_sub, ⋃ u : UnitTime,
          {z : Block m' | s_sc_box * z i u <
            F_lo_box ((u : ℝ) * L_box⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (N_sub : ℝ)) -
              (4 / 7 : ℝ) * ε_side - 2 * (N_sub : ℝ) ^ (-(9 / 10 : ℝ))} := by
        ext z; simp only [B_lo, mem_iUnion, mem_setOf_eq]
      rw [hEq]
      exact MeasurableSet.iUnion fun i => (isOpen_iUnion fun u =>
        isOpen_lt (continuous_const.mul ((continuous_eval_const u).comp (continuous_apply i))) continuous_const).measurableSet
    have hPreEq : scaleBridgeFamily c_cut ⁻¹' (G_wall_p h ∩ Bad_int_p h) =
        G_sc ∩ {q : BridgeFamily n | (fun i => q (subblockPick hrSub i)) ∈ B_up ∪ B_lo} := by
      ext q
      simp only [mem_preimage, mem_inter_iff, G_sc, Bad_int_p, mem_setOf_eq, mem_union, B_up, B_lo,
        scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, F_up_box, F_lo_box, hTimeEq, zero_add]
      refine and_congr_right fun _ => ?_
      have hLHS (i : Fin N_sub) (u : UnitTime) :
          s_sc_box * q (subblockPick hrSub i) u =
            (4 / 7 : ℝ) * (w_tilde⁻¹ * ((onScaleTime n ^ 2)⁻¹ * (σ * (c_cut * q (subblockPick hrSub i) u)))) := hScQ _
      simp_rw [hLHS]
      constructor
      · rintro ⟨i, u, hUpOrLo⟩
        rcases hUpOrLo with hgt | hlt
        · left; refine ⟨i, u, ?_⟩
          dsimp only [y_sub] at hgt
          linarith
        · right; refine ⟨i, u, ?_⟩
          dsimp only [y_sub] at hlt
          linarith
      · rintro (⟨i, u, hgt⟩ | ⟨i, u, hlt⟩)
        · refine ⟨i, u, Or.inl ?_⟩
          dsimp only [y_sub]; linarith
        · refine ⟨i, u, Or.inr ?_⟩
          dsimp only [y_sub]; linarith
    rw [hPreEq]
    -- Apply `twoWall_subblock_event_le_of_ae`!
    refine twoWall_subblock_event_le_of_ae hrSub hl_o hu_o hAccO hGscM hGscExt (hBupM.union hBloM) fun p hpG hPosSub => ?_
    let x_m := fun i : Fin N_sub => x_o (subblockPick hrSub i)
    let y_m := fun i : Fin N_sub => y_o (subblockPick hrSub i)
    let l_p := subblockLowerWall hrSub l_o p
    let u_p := subblockUpperWall hrSub u_o p
    have hl_p : Continuous l_p := continuous_subblockLowerWall hrSub hl_o p
    have hu_p : Continuous u_p := continuous_subblockUpperWall hrSub hu_o p
    -- Identify `u_p` with curve `idxTop` and `l_p` with curve `idxBot`!
    have hu_pEq (u : UnitTime) : u_p u = (p idxTop u : EReal) := by
      dsimp only [u_p, subblockUpperWall]
      rw [dif_pos (by dsimp only [r₁]; omega)]
    have hl_pEq (u : UnitTime) : l_p u = (p idxBot u : EReal) := by
      dsimp only [l_p, subblockLowerWall]
      rw [dif_pos (by dsimp only [r₁, m']; omega)]
      have hFinBot : (⟨r₁ + m' + 1, by dsimp only [r₁, m']; omega⟩ : Fin n) = idxBot :=
        Fin.ext (by dsimp only [idxBot, r₁, m']; omega)
      rw [hFinBot]
    -- Verify endpoints of `(x_m, y_m)` from `hEndBd h (scaleExt o) hoH`!
    have hEndO (i : Fin N_sub) := hEndBd h (scaleExt o) hoH i
    have hLeftEq (i : Fin N_sub) :
        exteriorLeftEndpoint (scaleExt o) ⟨(j.val - h_sub) + i.val, by omega⟩ =
          σ * (c_cut * x_m i) := by
      simp only [exteriorLeftEndpoint, scaleExt, x_m, x_o, segmentEndpointNormalizer, subblockPick, r₁,
        ContinuousMap.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hcCutPos.ne']
      rfl
    have hRightEq (i : Fin N_sub) :
        exteriorRightEndpoint (scaleExt o) ⟨(j.val - h_sub) + i.val, by omega⟩ =
          σ * (c_cut * y_m i) := by
      simp only [exteriorRightEndpoint, scaleExt, y_m, y_o, segmentRightEndpointNormalizer, subblockPick, r₁,
        ContinuousMap.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hcCutPos.ne']
      rfl
    have hxUp (i : Fin N_sub) :
        s_sc_box * x_m i ≤ F_up_box (0, 0 + ((i.val : ℝ) + 1 / 2) / (N_sub : ℝ)) + (4 / 7 : ℝ) * ε_side := by
      have h1 := (hEndO i).2.1
      rw [hLeftEq i] at h1
      rw [hScQ (x_m i)]
      dsimp only [F_up_box, y_sub] at h1 ⊢
      rw [mul_zero, add_zero, zero_add]; linarith
    have hxLo (i : Fin N_sub) :
        F_lo_box (0, 0 + ((i.val : ℝ) + 1 / 2) / (N_sub : ℝ)) - (4 / 7 : ℝ) * ε_side ≤ s_sc_box * x_m i := by
      have h1 := (hEndO i).1
      rw [hLeftEq i] at h1
      rw [hScQ (x_m i)]
      dsimp only [F_lo_box, y_sub] at h1 ⊢
      rw [mul_zero, add_zero, zero_add]; linarith
    have hyUp (i : Fin N_sub) :
        s_sc_box * y_m i ≤ F_up_box (L_box⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (N_sub : ℝ)) + (4 / 7 : ℝ) * ε_side := by
      have h1 := (hEndO i).2.2.2
      rw [hRightEq i] at h1
      rw [hScQ (y_m i)]
      dsimp only [F_up_box, y_sub] at h1 ⊢
      have hEndT : -w_t + (7 / 4 : ℝ) * L_box⁻¹ = w_t := by
        dsimp only [L_box, w_t]; field_simp [hLstepPos.ne']; ring
      rw [hEndT, zero_add]; linarith
    have hyLo (i : Fin N_sub) :
        F_lo_box (L_box⁻¹, 0 + ((i.val : ℝ) + 1 / 2) / (N_sub : ℝ)) - (4 / 7 : ℝ) * ε_side ≤ s_sc_box * y_m i := by
      have h1 := (hEndO i).2.2.1
      rw [hRightEq i] at h1
      rw [hScQ (y_m i)]
      dsimp only [F_lo_box, y_sub] at h1 ⊢
      have hEndT : -w_t + (7 / 4 : ℝ) * L_box⁻¹ = w_t := by
        dsimp only [L_box, w_t]; field_simp [hLstepPos.ne']; ring
      rw [hEndT, zero_add]; linarith
    -- Verify walls `(u_p, l_p)` from `hpG : scaleBridgeFamily c_cut p ∈ G_wall_p h`!
    have huUp (u : UnitTime) :
        scaleERealWall s_sc_box u_p u ≤ ((F_up_box ((u : ℝ) * L_box⁻¹, 0) + (4 / 7 : ℝ) * ε_side : ℝ) : EReal) := by
      simp only [scaleERealWall, hu_pEq u, ← EReal.coe_mul, EReal.coe_le_coe_iff, hScQ, F_up_box, hTimeEq u, mul_zero, add_zero]
      have hW := (hpG u).2.1
      simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul] at hW
      linarith
    have huLo (u : UnitTime) :
        ((F_lo_box ((u : ℝ) * L_box⁻¹, 0) - (4 / 7 : ℝ) * ε_side : ℝ) : EReal) ≤ scaleERealWall s_sc_box u_p u := by
      simp only [scaleERealWall, hu_pEq u, ← EReal.coe_mul, EReal.coe_le_coe_iff, hScQ, F_lo_box, hTimeEq u, mul_zero, add_zero]
      have hW := (hpG u).1
      simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul] at hW
      linarith
    have hlUp (u : UnitTime) :
        scaleERealWall s_sc_box l_p u ≤ ((F_up_box ((u : ℝ) * L_box⁻¹, 0 + 1) + (4 / 7 : ℝ) * ε_side : ℝ) : EReal) := by
      simp only [scaleERealWall, hl_pEq u, ← EReal.coe_mul, EReal.coe_le_coe_iff, hScQ, F_up_box, hTimeEq u, zero_add, mul_one,
        show -(7 / 8 : ℝ) + 7 / 4 = 7 / 8 by norm_num]
      have hW := (hpG u).2.2.2
      simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul] at hW
      linarith
    have hlLo (u : UnitTime) :
        ((F_lo_box ((u : ℝ) * L_box⁻¹, 0 + 1) - (4 / 7 : ℝ) * ε_side : ℝ) : EReal) ≤ scaleERealWall s_sc_box l_p u := by
      simp only [scaleERealWall, hl_pEq u, ← EReal.coe_mul, EReal.coe_le_coe_iff, hScQ, F_lo_box, hTimeEq u, zero_add, mul_one,
        show -(7 / 8 : ℝ) + 7 / 4 = 7 / 8 by norm_num]
      have hW := (hpG u).2.2.1
      simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul] at hW
      linarith
    -- Apply closed-strip upper + lower concentration and combine via union bound!
    have hUpper := hUpClosed (m := m') (L := L_box) (a := 0) (δ_y := 1 / 28) (ε_bd := (4 / 7 : ℝ) * ε_side)
      ((le_max_left _ _).trans hNsubGe) hLboxLo hLboxHi (by norm_num) (by positivity)
      hUpBoxCD hUpBoxPDE
      (fun q hq => ⟨((inv_anti₀ (by norm_num) hC36).trans_eq (one_div 8).symm).trans (hUpBoxSlope q hq).1, (hUpBoxSlope q hq).2.trans hC36⟩)
      hUpBoxNorm hl_p hu_p hPosSub hxUp hyUp huUp hlUp
    have hLower := hLoClosed (m := m') (L := L_box) (a := 0) (δ_y := 1 / 28) (ε_bd := (4 / 7 : ℝ) * ε_side)
      ((le_max_right _ _).trans hNsubGe) hLboxLo hLboxHi (by norm_num) (by positivity)
      hLoBoxCD hLoBoxPDE
      (fun q hq => ⟨((inv_anti₀ (by norm_num) hC36).trans_eq (one_div 8).symm).trans (hLoBoxSlope q hq).1, (hLoBoxSlope q hq).2.trans hC36⟩)
      hLoBoxNorm hl_p hu_p hPosSub hxLo hyLo huLo hlLo
    calc normalizedRestriction (independentUnitBridges x_m y_m) (unitBridgeAvoidanceEvent l_p u_p) (B_up ∪ B_lo)
        ≤ normalizedRestriction (independentUnitBridges x_m y_m) (unitBridgeAvoidanceEvent l_p u_p) B_up +
          normalizedRestriction (independentUnitBridges x_m y_m) (unitBridgeAvoidanceEvent l_p u_p) B_lo :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ((N_sub : ℝ) ^ (-(23 : ℝ))) + ENNReal.ofReal ((N_sub : ℝ) ^ (-(23 : ℝ))) :=
          add_le_add hUpper hLower
      _ = 2 * ENNReal.ofReal ((N_sub : ℝ) ^ (-(23 : ℝ))) := (two_mul _).symm
  · have hSec : {p : BridgeFamily n | (o, p) ∈ G_pair} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨h, hoH, _⟩ := mem_iUnion.mp hp
      exact hEx ⟨h, hoH⟩
    rw [hSec, measure_empty]; exact bot_le

end

end AggarwalHuang

