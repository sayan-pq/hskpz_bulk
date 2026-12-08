import AHMeasureCompat
import AggarwalHuang.RecenteringHeightComparison
import AggarwalHuang.BridgeHeightPathComparison
import SixVertexJams.BrownianBlockWall

/-!
# Comparing arbitrary ranked bridge blocks

The same normalized bridge law handles a finite upper neighbor and
the absent upper neighbor of a top block.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set TopologicalSpace
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology BigOperators

noncomputable section

private def blockEndpoint (a b s : ℝ) (k m : ℕ) (L : Ensemble) : Fin (m + 1) → ℝ :=
  fun i => L (k + i) s / Real.sqrt (b-a)

private def blockFloor (a b : ℝ) (k m : ℕ) (L : Ensemble) (t : UnitTime) : EReal :=
  ((L (k+m+1) (physicalTime a b t) / Real.sqrt (b-a) : ℝ) : EReal)

private def blockRoof (a b : ℝ) (k : ℕ) (L : Ensemble) (t : UnitTime) : EReal :=
  if 0 < k then ((L (k-1) (physicalTime a b t) / Real.sqrt (b-a) : ℝ) : EReal) else ⊤

private theorem continuous_blockFloor (a b : ℝ) (k m : ℕ) (L : Ensemble) :
    Continuous (blockFloor a b k m L) :=
  continuous_coe_real_ereal.comp
    (((L (k+m+1)).continuous.comp (physicalTime a b).continuous).div_const _)

private theorem continuous_blockRoof (a b : ℝ) (k : ℕ) (L : Ensemble) :
    Continuous (blockRoof a b k L) := by
  by_cases hk : 0 < k
  · have h : blockRoof a b k L = fun t =>
        ((L (k-1) (physicalTime a b t) / Real.sqrt (b-a) : ℝ) : EReal) :=
      funext fun t => if_pos hk
    rw [h]
    exact continuous_coe_real_ereal.comp
      (((L (k-1)).continuous.comp (physicalTime a b).continuous).div_const _)
  · have h : blockRoof a b k L = fun _ => ⊤ := funext fun t => if_neg hk
    rw [h]
    exact continuous_const

private theorem blockBridgeMeasure_map_normalizeBlock {a b : ℝ} (hab : a < b) (k m : ℕ) (L : Ensemble) :
    (blockBridgeMeasure 1 a b k m L).map (normalizeTopBlock a b 0) =
      independentUnitBridges (blockEndpoint a b a k m L) (blockEndpoint a b b k m L) := by
  let V : Ensemble := fun i => L (k + i)
  have hEq : blockBridgeMeasure 1 a b k m L = blockBridgeMeasure 1 a b 0 m V := by
    rw [blockBridgeMeasure_eq_pi, blockBridgeMeasure_eq_pi]
    simp only [V, zero_add]
  rw [hEq, blockBridgeMeasure_map_normalizeTopBlock hab 0 m V]
  congr 1 <;> (funext i; simp only [normalizedEndpoint, blockEndpoint, V, sub_zero])

private theorem acceptsBlock_normalizedBlock_iff {a b : ℝ} (hab : a < b) (k m : ℕ)
    (L : Ensemble) (Z : Block m) :
    AcceptsBlock a b k m L Z ↔
      normalizeTopBlock a b 0 Z ∈ unitBridgeAvoidanceEvent (blockFloor a b k m L)
        (blockRoof a b k L) := by
  let Y := normalizeTopBlock a b 0 Z
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hY (i j : Fin (m+1)) (t : UnitTime) : Y j t < Y i t ↔ Z j t < Z i t := by
    simp only [Y, normalizeTopBlock_apply, sub_zero, div_lt_div_iff_of_pos_right hs]
  have hFloor (i : Fin (m+1)) (t : UnitTime) :
      blockFloor a b k m L t < (Y i t : EReal) ↔ L (k+m+1) (physicalTime a b t) < Z i t := by
    simp only [blockFloor, Y, normalizeTopBlock_apply, sub_zero, EReal.coe_lt_coe_iff,
      div_lt_div_iff_of_pos_right hs]
  have hRoof (i : Fin (m+1)) (t : UnitTime) :
      (Y i t : EReal) < blockRoof a b k L t ↔ (0 < k → Z i t < L (k-1) (physicalTime a b t)) := by
    by_cases hk : 0 < k
    · have he : blockRoof a b k L t =
          ((L (k-1) (physicalTime a b t) / Real.sqrt (b-a) : ℝ) : EReal) := if_pos hk
      simp only [he, hk, true_implies, Y, normalizeTopBlock_apply, sub_zero,
        EReal.coe_lt_coe_iff, div_lt_div_iff_of_pos_right hs]
    · have he : blockRoof a b k L t = ⊤ := if_neg hk
      simp only [he, hk, false_implies, EReal.coe_lt_top]
  constructor
  · rintro ⟨hOrder, hL, hU⟩ t
    have hAnti : StrictAnti (fun j : Fin (m+1) => Z j t) :=
      Fin.strictAnti_iff_succ_lt.mpr (fun j => hOrder j t)
    refine ⟨fun i j hij => (hY i j t).mpr (hAnti hij), fun i => ?_⟩
    exact ⟨(hFloor i t).mpr ((hL t).trans_le (hAnti.antitone (Fin.le_last i))),
      (hRoof i t).mpr (fun hk => (hAnti.antitone (Fin.zero_le i)).trans_lt (hU hk t))⟩
  · intro h
    exact ⟨fun i t => (hY _ _ t).mp ((h t).1 _ _ (Fin.castSucc_lt_succ (i := i))),
      fun t => (hFloor _ _).mp ((h t).2 _).1,
      fun hk t => (hRoof _ _).mp ((h t).2 _).2 hk⟩

private theorem blockBridgeMass_eq_normalized {a b : ℝ} (hab : a < b) (k m : ℕ) (L : Ensemble) :
    let μ := independentUnitBridges (blockEndpoint a b a k m L) (blockEndpoint a b b k m L)
    let E := unitBridgeAvoidanceEvent (n := m+1) (blockFloor a b k m L) (blockRoof a b k L)
    blockBridgeMeasure 1 a b k m L {Z | AcceptsBlock a b k m L Z} = μ E := by
  intro μ E
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent
    (continuous_blockFloor a b k m L) (continuous_blockRoof a b k L)
  have he : {Z | AcceptsBlock a b k m L Z} = normalizeTopBlock a b 0 ⁻¹' E :=
    Set.ext (acceptsBlock_normalizedBlock_iff hab k m L)
  rw [he, ← Measure.map_apply (continuous_normalizeTopBlock a b 0 m).measurable hE,
    blockBridgeMeasure_map_normalizeBlock hab k m L]

private theorem avoidanceBlockMeasure_map_normalizeBlock {a b : ℝ} (hab : a < b) (k m : ℕ)
    (L : Ensemble) :
    let μ := independentUnitBridges (blockEndpoint a b a k m L) (blockEndpoint a b b k m L)
    let E := unitBridgeAvoidanceEvent (n := m+1) (blockFloor a b k m L) (blockRoof a b k L)
    (avoidanceBlockMeasure 1 a b k m L).map (normalizeTopBlock a b 0) = (μ E)⁻¹ • μ.restrict E := by
  intro μ E
  let μ₀ := blockBridgeMeasure 1 a b k m L
  let A := {Z | AcceptsBlock a b k m L Z}
  let norm : Block m → Block m := normalizeTopBlock a b 0
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent
    (continuous_blockFloor a b k m L) (continuous_blockRoof a b k L)
  have hA : A = norm ⁻¹' E := Set.ext (acceptsBlock_normalizedBlock_iff hab k m L)
  have hn : Measurable norm := (continuous_normalizeTopBlock a b 0 m).measurable
  have hm : μ₀.map norm = μ := blockBridgeMeasure_map_normalizeBlock hab k m L
  change ((μ₀ A)⁻¹ • μ₀.restrict A).map norm = _
  rw [hA, Measure.map_smul _ hn.aemeasurable, ← Measure.map_apply hn hE, ← Measure.restrict_map hn hE, hm]

/-- Expectation order for arbitrary vertical rank intervals. A roof is
compared only when the upper block has a finite roof. -/
theorem avoidanceBlock_expectation_compare {a b : ℝ} (hab : a < b) {m k l j : ℕ}
    {L U : Ensemble}
    (ha : ∀ i : Fin (m+1), L (k+i) a ≤ U (l+i) a)
    (hb : ∀ i : Fin (m+1), L (k+i) b ≤ U (l+i) b)
    (hf : ∀ t ∈ Icc a b, L (k+m+1) t ≤ U (l+m+1) t)
    (hr : 0 < l → 0 < k ∧ ∀ t ∈ Icc a b, L (k-1) t ≤ U (l-1) t)
    (hL : 0 < blockBridgeMeasure 1 a b k m L {Z | AcceptsBlock a b k m L Z})
    (hU : 0 < blockBridgeMeasure 1 a b l m U {Z | AcceptsBlock a b l m U Z})
    (sites : Fin j → Fin (m+1) × UnitTime)
    (F : (Fin j → ℝ) → ℝ) (hF : Continuous F) (hFm : Monotone F)
    (hFI : ∀ z, F z ∈ Icc 0 1) :
    (∫ Z, F (bridgeSites sites Z) ∂avoidanceBlockMeasure 1 a b k m L) ≤
      ∫ Z, F (bridgeSites sites Z) ∂avoidanceBlockMeasure 1 a b l m U := by
  let σ := Real.sqrt (b-a)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  let N : Block m → Block m := normalizeTopBlock a b 0
  let G (v : Fin j → ℝ) := F (fun i => σ * v i)
  have hG : Continuous G := hF.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  have hGm : Monotone G := fun v w H => hFm fun i => mul_le_mul_of_nonneg_left (H i) hσ.le
  have hGi : ∀ v, G v ∈ Icc 0 1 := fun v => hFI _
  have he (s : ℝ) (hs : ∀ i : Fin (m+1), L (k+i) s ≤ U (l+i) s) :
      blockEndpoint a b s k m L ≤ blockEndpoint a b s l m U :=
    fun i => div_le_div_of_nonneg_right (hs i) hσ.le
  have hTime (t : UnitTime) : physicalTime a b t ∈ Icc a b := by
    simp only [physicalTime_apply]
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr hab.le) t.property.1]
    · linarith only [mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hab.le)]
  have hl : blockFloor a b k m L ≤ blockFloor a b l m U :=
    fun t => EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (hf _ (hTime t)) hσ.le)
  have hu : blockRoof a b k L ≤ blockRoof a b l U := by
    intro t
    by_cases h : 0 < l
    · simp only [blockRoof, if_pos h, if_pos (hr h).1, EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right ((hr h).2 _ (hTime t)) hσ.le
    · have he : blockRoof a b l U t = ⊤ := if_neg h
      rw [he]
      exact le_top
  let μ (v : ℕ) (V : Ensemble) := independentUnitBridges (blockEndpoint a b a v m V)
    (blockEndpoint a b b v m V)
  let E (v : ℕ) (V : Ensemble) := unitBridgeAvoidanceEvent (n := m+1)
    (blockFloor a b v m V) (blockRoof a b v V)
  have hMeas : Measurable (fun Z : Block m => G (bridgeSites sites Z)) :=
    (hG.comp (continuous_bridgeSites sites)).measurable
  have hI (v : ℕ) (V : Ensemble) :
      (∫ Z, F (bridgeSites sites Z) ∂avoidanceBlockMeasure 1 a b v m V) =
      (∫ Z in E v V, G (bridgeSites sites Z) ∂μ v V) / (μ v V).real (E v V) := by
    have hEq (Z : Block m) : F (bridgeSites sites Z) = G (bridgeSites sites (N Z)) := by
      congr 1
      funext i
      change _ = σ * normalizeTopBlock a b 0 Z (sites i).1 (sites i).2
      rw [normalizeTopBlock_apply, sub_zero, mul_div_cancel₀ _ hσ.ne']
      rfl
    simp_rw [hEq]
    rw [← integral_map (continuous_normalizeTopBlock a b 0 m).measurable.aemeasurable
      hMeas.aestronglyMeasurable, avoidanceBlockMeasure_map_normalizeBlock hab,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rfl
  rw [hI k L, hI l U]
  have hPos (v : ℕ) (V : Ensemble) (hV : 0 < blockBridgeMeasure 1 a b v m V
      {Z | AcceptsBlock a b v m V Z}) : 0 < (μ v V).real (E v V) := by
    rw [measureReal_def]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [← blockBridgeMass_eq_normalized hab v m V]
    exact hV.ne'
  apply (div_le_div_iff₀ (hPos k L hL) (hPos l U hU)).mpr
  have h := unitBridgeAvoidance_expectation_compare (he a ha) (he b hb)
    (continuous_blockFloor _ _ _ _ _) (continuous_blockFloor _ _ _ _ _)
    (continuous_blockRoof _ _ _ _) (continuous_blockRoof _ _ _ _)
    hl hu sites G hG hGm hGi
  have h' : (∫ Z in E k L, G (bridgeSites sites Z) ∂μ k L) * (μ l U).real (E l U) ≤
      (μ k L).real (E k L) * (∫ Z in E l U, G (bridgeSites sites Z) ∂μ l U) := by
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply MeasurableSet.univ,
      univ_inter] using h
  simpa only [mul_comm ((μ k L).real (E k L))] using h'


/-- A finite test of the heights simultaneously above or below a profile. -/
def bridgeProfileSites {j m : ℕ} (above : Bool) (sites : Fin j → Fin (m+1) × UnitTime)
    (profile : Fin j → ℝ) : Set (Block m) :=
  {Z | ∀ i, if above then profile i ≤ bridgeSites sites Z i else bridgeSites sites Z i ≤ profile i}

theorem measurableSet_bridgeProfileSites {j m : ℕ} (above : Bool)
    (sites : Fin j → Fin (m+1) × UnitTime) (profile : Fin j → ℝ) :
    MeasurableSet (bridgeProfileSites above sites profile) := by
  have hCont (i : Fin j) : Continuous (fun Z => bridgeSites sites Z i) :=
    (continuous_apply i).comp (continuous_bridgeSites sites)
  cases above
  · have h : bridgeProfileSites false sites profile =
        ⋂ i, {Z | bridgeSites sites Z i ≤ profile i} := by ext Z; simp [bridgeProfileSites]
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_le (hCont i).measurable measurable_const
  · have h : bridgeProfileSites true sites profile =
        ⋂ i, {Z | profile i ≤ bridgeSites sites Z i} := by ext Z; simp [bridgeProfileSites]
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hCont i).measurable

private theorem finiteProfile_comparison
    {j m : ℕ} {μ ν : Measure (Block m)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (sites : Fin j → Fin (m+1) × UnitTime) (r : Fin j → ℝ)
    (hOrder : ∀ F : (Fin j → ℝ) → ℝ, Continuous F → Monotone F → (∀ z, F z ∈ Icc 0 1) →
      (∫ Z, F (bridgeSites sites Z) ∂μ) ≤ ∫ Z, F (bridgeSites sites Z) ∂ν) :
    μ (bridgeProfileSites true sites r) ≤ ν (bridgeProfileSites true sites r) ∧
    ν (bridgeProfileSites false sites r) ≤ μ (bridgeProfileSites false sites r) := by
  classical
  let feature (above : Bool) (n : ℕ) (v : Fin j → ℝ) :=
    ∏ i, closedRamp n (if above then v i - r i else r i - v i)
  have hF (above : Bool) (n : ℕ) : Continuous (feature above n) := by
    apply continuous_finsetProd
    intro i _
    have hb : Continuous (fun v : Fin j → ℝ => if above then v i - r i else r i - v i) := by
      cases above
      · exact continuous_const.sub (continuous_apply i)
      · exact (continuous_apply i).sub continuous_const
    exact continuous_const.min (continuous_const.max (continuous_const.add (continuous_const.mul hb)))
  have hFm (n : ℕ) : Monotone (feature true n) := by
    intro v w h
    apply Finset.prod_le_prod₀ (fun _ _ => clipUnit_nonneg _)
    intro i _
    exact clipUnit_mono (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (h i) _) (Nat.cast_nonneg n)) _)
  have hFa (n : ℕ) : Antitone (feature false n) := by
    intro v w h
    apply Finset.prod_le_prod₀ (fun _ _ => clipUnit_nonneg _)
    intro i _
    exact clipUnit_mono (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (h i) _) (Nat.cast_nonneg n)) _)
  have hFI (above : Bool) (n : ℕ) (v : Fin j → ℝ) : feature above n v ∈ Icc 0 1 :=
    ⟨Finset.prod_nonneg fun _ _ => clipUnit_nonneg _,
      Finset.prod_le_one₀ (fun _ _ => clipUnit_nonneg _) (fun _ _ => clipUnit_le_one _)⟩
  have hfLim (ρ : Measure (Block m)) [IsProbabilityMeasure ρ] (above : Bool) :
      Tendsto (fun n => ∫ Z, feature above n (bridgeSites sites Z) ∂ρ) atTop
        (𝓝 (ρ.real (bridgeProfileSites above sites r))) := by
    rw [← integral_indicator_one (measurableSet_bridgeProfileSites above sites r)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hF above n).comp (continuous_bridgeSites sites)).measurable.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun Z => ?_) ?_
    · have h := hFI above n (bridgeSites sites Z)
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    · apply ae_of_all
      intro Z
      let v := bridgeSites sites Z
      let test (i : Fin j) := if above then v i - r i else r i - v i
      have hProd := tendsto_finsetProd (Finset.univ : Finset (Fin j)) (fun i _ => tendsto_closedRamp (test i))
      have hMem : Z ∈ bridgeProfileSites above sites r ↔ ∀ i, 0 ≤ test i := by
        cases above <;> simp [bridgeProfileSites, test, v, sub_nonneg]
      have hEq : (∏ i, if 0 ≤ test i then (1 : ℝ) else 0) =
          (bridgeProfileSites above sites r).indicator 1 Z := by
        by_cases h : Z ∈ bridgeProfileSites above sites r
        · rw [indicator_of_mem h, Pi.one_apply]
          exact Finset.prod_eq_one fun i _ => if_pos (hMem.mp h i)
        · rw [indicator_of_notMem h]
          obtain ⟨i, hi⟩ := not_forall.mp (mt hMem.mpr h)
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      rwa [hEq] at hProd
  have hMass (ρ : Measure (Block m)) [IsProbabilityMeasure ρ] (above : Bool) :
      ρ (bridgeProfileSites above sites r) ≠ ∞ := measure_ne_top _ _
  constructor
  · apply (ENNReal.toReal_le_toReal (hMass μ true) (hMass ν true)).mp
    exact le_of_tendsto_of_tendsto (hfLim μ true) (hfLim ν true)
      (Eventually.of_forall fun n => hOrder _ (hF true n) (hFm n) (hFI true n))
  · apply (ENNReal.toReal_le_toReal (hMass ν false) (hMass μ false)).mp
    apply le_of_tendsto_of_tendsto (hfLim ν false) (hfLim μ false)
    apply Eventually.of_forall
    intro n
    let G (v : Fin j → ℝ) := 1 - feature false n v
    have hG : Continuous G := continuous_const.sub (hF false n)
    have hGm : Monotone G := fun x y h => sub_le_sub_left (hFa n h) _
    have hGi (v : Fin j → ℝ) : G v ∈ Icc 0 1 :=
      ⟨sub_nonneg.mpr ((hFI false n v).2), sub_le_self _ ((hFI false n v).1)⟩
    have hInt (ρ : Measure (Block m)) [IsProbabilityMeasure ρ] :
        (∫ Z, G (bridgeSites sites Z) ∂ρ) = 1 - ∫ Z, feature false n (bridgeSites sites Z) ∂ρ := by
      have hi : Integrable (fun Z => feature false n (bridgeSites sites Z)) ρ :=
        (integrable_const (1 : ℝ)).mono'
          ((hF false n).comp (continuous_bridgeSites sites)).measurable.aestronglyMeasurable
          (ae_of_all _ fun Z => by
            have h := hFI false n (bridgeSites sites Z)
            simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
      change (∫ Z, 1 - feature false n (bridgeSites sites Z) ∂ρ) = _
      rw [integral_sub (integrable_const _) hi, integral_const, measureReal_univ_eq_one, one_smul]
    have h := hOrder G hG hGm hGi
    rw [hInt μ, hInt ν] at h
    linarith only [h]

/-- The whole path at one selected rank is above or below a continuous profile. -/
def bridgeProfile {m : ℕ} (above : Bool) (i : Fin (m+1)) (g : UnitPath) : Set (Block m) :=
  {Z | ∀ t, if above then g t ≤ Z i t else Z i t ≤ g t}

theorem measurableSet_bridgeProfile {m : ℕ} (above : Bool) (i : Fin (m+1)) (g : UnitPath) :
    MeasurableSet (bridgeProfile above i g) := by
  have hCont (t : UnitTime) : Continuous (fun Z : Block m => Z i t) :=
    (continuous_eval_const t).comp (continuous_apply i)
  cases above
  · have h : bridgeProfile false i g = ⋂ t : UnitTime, {Z | Z i t ≤ g t} := by
      ext Z; simp [bridgeProfile]
    rw [h]
    exact (isClosed_iInter fun t => isClosed_le (hCont t) continuous_const).measurableSet
  · have h : bridgeProfile true i g = ⋂ t : UnitTime, {Z | g t ≤ Z i t} := by
      ext Z; simp [bridgeProfile]
    rw [h]
    exact (isClosed_iInter fun t => isClosed_le continuous_const (hCont t)).measurableSet

/-- Increasing tests at finitely many sites compare the two one-sided
path events, by continuity on a common countable dense set. -/
theorem bridgeProfile_comparison
    {m : ℕ} {μ ν : Measure (Block m)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (i : Fin (m+1)) (g : UnitPath)
    (hOrder : ∀ (j : ℕ) (sites : Fin j → Fin (m+1) × UnitTime)
      (F : (Fin j → ℝ) → ℝ), Continuous F → Monotone F → (∀ z, F z ∈ Icc 0 1) →
      (∫ Z, F (bridgeSites sites Z) ∂μ) ≤ ∫ Z, F (bridgeSites sites Z) ∂ν) :
    μ (bridgeProfile true i g) ≤ ν (bridgeProfile true i g) ∧
    ν (bridgeProfile false i g) ≤ μ (bridgeProfile false i g) := by
  let t := denseSeq UnitTime
  let sites (j : ℕ) (l : Fin j) := (i, t l.val)
  let r (j : ℕ) (l : Fin j) := g (t l.val)
  let A (above : Bool) (j : ℕ) := bridgeProfileSites above (sites j) (r j)
  have hA (above : Bool) (j : ℕ) : MeasurableSet (A above j) :=
    measurableSet_bridgeProfileSites above (sites j) (r j)
  have hAnti (above : Bool) : Antitone (A above) := by
    intro j k hjk Z hZ l
    exact hZ (Fin.castLE hjk l)
  have hEq (above : Bool) : (⋂ j, A above j) = bridgeProfile above i g := by
    ext Z
    constructor
    · intro h
      let C : Set UnitTime := {u | if above then g u ≤ Z i u else Z i u ≤ g u}
      have hClosed : IsClosed C := by
        cases above
        · exact isClosed_le (Z i).continuous g.continuous
        · exact isClosed_le g.continuous (Z i).continuous
      have ht : range t ⊆ C := by
        rintro _ ⟨j, rfl⟩
        exact mem_iInter.mp h (j + 1) ⟨j, Nat.lt_succ_self _⟩
      have hAll := closure_minimal ht hClosed
      rw [(denseRange_denseSeq _).closure_range] at hAll
      exact fun u => hAll (mem_univ u)
    · intro h
      exact mem_iInter.mpr fun j l => h (t l.val)
  have hT (ρ : Measure (Block m)) [IsProbabilityMeasure ρ] (above : Bool) :
      Tendsto (fun j => ρ (A above j)) atTop (𝓝 (ρ (bridgeProfile above i g))) := by
    rw [← hEq above]
    exact tendsto_measure_iInter_atTop (fun j => (hA above j).nullMeasurableSet)
      (hAnti above) ⟨0, measure_ne_top _ _⟩
  have h (j : ℕ) := finiteProfile_comparison (sites j) (r j) (hOrder j (sites j))
  exact ⟨le_of_tendsto_of_tendsto (hT μ true) (hT ν true) (Eventually.of_forall fun j => (h j).1),
    le_of_tendsto_of_tendsto (hT ν false) (hT μ false) (Eventually.of_forall fun j => (h j).2)⟩

/-- The physical bridge comparison for the two one-sided path events. -/
theorem avoidanceBlock_profile_compare {a b : ℝ} (hab : a < b) {m k l : ℕ}
    {L U : Ensemble}
    (ha : ∀ i : Fin (m+1), L (k+i) a ≤ U (l+i) a)
    (hb : ∀ i : Fin (m+1), L (k+i) b ≤ U (l+i) b)
    (hf : ∀ t ∈ Icc a b, L (k+m+1) t ≤ U (l+m+1) t)
    (hr : 0 < l → 0 < k ∧ ∀ t ∈ Icc a b, L (k-1) t ≤ U (l-1) t)
    (hL : 0 < blockBridgeMeasure 1 a b k m L {Z | AcceptsBlock a b k m L Z})
    (hU : 0 < blockBridgeMeasure 1 a b l m U {Z | AcceptsBlock a b l m U Z})
    (i : Fin (m+1)) (g : UnitPath) :
    (avoidanceBlockMeasure 1 a b k m L) (bridgeProfile true i g) ≤
      (avoidanceBlockMeasure 1 a b l m U) (bridgeProfile true i g) ∧
    (avoidanceBlockMeasure 1 a b l m U) (bridgeProfile false i g) ≤
      (avoidanceBlockMeasure 1 a b k m L) (bridgeProfile false i g) := by
  letI := avoidanceBlockMeasure_isProbability 1 a b k m L hL
  letI := avoidanceBlockMeasure_isProbability 1 a b l m U hU
  exact bridgeProfile_comparison i g (fun _ sites F hF hFm hFI =>
    avoidanceBlock_expectation_compare hab ha hb hf hr hL hU sites F hF hFm hFI)

end

end AggarwalHuang
