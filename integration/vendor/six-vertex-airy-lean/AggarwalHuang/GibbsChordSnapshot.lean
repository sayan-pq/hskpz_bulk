import AggarwalHuang.AiryWatermelonSnapshot
import AggarwalHuang.LowPointIntervalGibbs
import AggarwalHuang.RecenteringOnePairRegularity

/-!
# Brownian Gibbs downward deviations from a chord

The bottom line of a top Gibbs block dominates a strict approximation
to the zero-endpoint Brownian watermelon after centering its endpoints.
The fixed-time tail keeps the bridge variance at the tested time.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem bridgePointDeviation_pos {t : UnitTime}
    (ht : (t : ℝ) ∈ Ioo 0 1) : 0 < bridgePointDeviation t :=
  Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))

theorem exists_referenceSnapshot {m : ℕ} (t : UnitTime) {R g d δ : ℝ}
    (hG : g < -bridgePointDeviation t * R)
    (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hTail : hermitianBridgeEigenMeasure (m+1)
        {p | bridgePointDeviation t * R < ‖p t‖} ≤ ENNReal.ofReal δ) :
    ∃ (v : Fin (m+1) → ℝ) (hv : StrictAnti v), (∀ i, v i ∈ Ico 0 d) ∧
      ENNReal.ofReal (1-2*δ) <
        (freeBrownianBlockLaw v v hv hv : Measure (Block m)) {p | g < p (Fin.last m) t} := by
  let j := (finCongr (Fintype.card_fin (m+1)).symm (Fin.last m).rev).rev
  let E : Set (HermitianEigenPath (m+1)) := {p | g < p t j}
  let G : Set (Block m) := {p | g < p (Fin.last m) t}
  let W : Set (HermitianEigenPath (m+1)) := {p | bridgePointDeviation t * R < ‖p t‖}
  have hEval : Continuous (fun p : HermitianEigenPath (m+1) => p t j) :=
    (continuous_apply j).comp (continuous_eval_const t)
  have hE : MeasurableSet E := (isOpen_lt continuous_const hEval).measurableSet
  have hW : MeasurableSet W :=
    (isOpen_lt continuous_const (continuous_eval_const t).norm).measurableSet
  have hOpen : IsOpen G := isOpen_lt continuous_const
    ((continuous_eval_const t).comp (continuous_apply (Fin.last m)))
  have hPre : reverseBlock ⁻¹' G = bridgeFamilyToDescendingEigenPath ⁻¹' E := by
    ext p
    have hj : finCongr (Fintype.card_fin (m+1)) j.rev = (Fin.last m).rev := by
      dsimp only [j]
      rw [Fin.rev_rev]
      apply Fin.ext
      rfl
    simp only [mem_preimage,mem_setOf_eq,G,E,reverseBlock,
      bridgeFamilyToDescendingEigenPath,ContinuousMap.coe_mk,hj]
  have hWE : Wᶜ ⊆ E := by
    intro p hp
    change ¬ bridgePointDeviation t * R < ‖p t‖ at hp
    have hLe := (norm_le_pi_norm (p t) j).trans (le_of_not_gt hp)
    rw [Real.norm_eq_abs] at hLe
    rw [neg_mul] at hG
    exact hG.trans_le (neg_le.mp ((neg_le_abs _).trans hLe))
  have hGood : ENNReal.ofReal (1-δ) ≤ hermitianBridgeEigenMeasure (m+1) E := by
    rw [ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
    exact (tsub_le_tsub_left hTail 1).trans ((prob_compl_eq_one_sub hW).ge.trans
      (measure_mono hWE))
  have hq : ENNReal.ofReal (1-2*δ) < hermitianBridgeEigenMeasure (m+1) E := by
    apply lt_of_lt_of_le _ hGood
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hδ'] : 0 < 1-δ)).mpr
      (by linarith only [hδ])
  exact exists_smallPositiveReferenceEndpoints_open_prob hd hOpen hE hPre hq

/-- A centered top-block kernel inherits the one-time watermelon
lower tail at any threshold strictly beyond the reference radius.
The strict margin permits a positive offset of the reference endpoints. -/
theorem avoidanceBlockMeasure_bottom_snapshot_tail_of_gap {m : ℕ} {a b : ℝ} (hab : a < b)
    {L : Ensemble} (hOrder : StrictlyOrdered L) (ha : L m a = 0) (hb : L m b = 0)
    (hAcc : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    (t : UnitTime) {r R δ : ℝ} (hGap : bridgePointDeviation t*R < r) (hδ : 0 < δ)
    (hTail : hermitianBridgeEigenMeasure (m+1)
      {p | bridgePointDeviation t*R < ‖p t‖} ≤ ENNReal.ofReal δ) :
    avoidanceBlockMeasure 1 a b 0 m L
      {Z | Z (Fin.last m) t < -Real.sqrt (b-a)*r} ≤ ENNReal.ofReal (2*δ) := by
  let σ := Real.sqrt (b-a)
  let η := (r - bridgePointDeviation t*R)/2
  let c := -(σ*η)
  let g := -r+η
  let V : Set (Block m) := {Z | Z (Fin.last m) t < -σ*r}
  let ν := avoidanceBlockMeasure 1 a b 0 m L
  haveI : IsProbabilityMeasure ν := avoidanceBlockMeasure_isProbability _ _ _ _ _ _ hAcc
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hη : 0 < η := div_pos (sub_pos.mpr hGap) (by norm_num)
  change ν V ≤ _
  by_cases hδ' : δ < 1/2
  · have hG : g < -bridgePointDeviation t*R := by
      dsimp only [g,η]
      linarith only [hGap]
    obtain ⟨v,hv,hvS,hRef⟩ := exists_referenceSnapshot t hG hη hδ hδ' hTail
    let x := normalizedEndpoint a b c a m L
    let y := normalizedEndpoint a b c b m L
    let f := normalizedFloor a b c m L
    have hEndpoint (s : ℝ) (h : L m s = 0) (i : Fin (m+1)) :
        η ≤ normalizedEndpoint a b c s m L i := by
      have hEnds : Antitone (fun i : Fin (m+1) => L i.val s) :=
        (Fin.strictAnti_iff_succ_lt.mpr fun i : Fin m => hOrder i.val s).antitone
      have hLi : 0 ≤ L i.val s := h ▸ hEnds (Fin.le_last i)
      change η ≤ (L i.val s - c)/σ
      apply (le_div_iff₀ hσ).mpr
      dsimp only [c]
      linarith only [hLi]
    let H : Set (Block m) := {Z | g ≤ Z (Fin.last m) t}
    have hH : MeasurableSet H := measurableSet_le measurable_const
      ((continuous_eval_const t).comp (continuous_apply (Fin.last m))).measurable
    have hActualPos : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent f (fun _ => ⊤)) :=
      normalizedTopBridge_pos hab c m L hAcc
    have hFreePos : 0 < independentUnitBridges v v
        (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
      rw [unitBridgeAvoidance_noWalls_eq]
      exact independentUnitBridges_freeBlockOrdered_pos hv hv
    have hCmp := unitBridgeAvoidance_finite_above_compare
      (fun i => (hvS i).2.le.trans (hEndpoint a ha i))
      (fun i => (hvS i).2.le.trans (hEndpoint b hb i))
      (l := fun _ => ⊥) (l' := f) (u := fun _ => ⊤) (u' := fun _ => ⊤)
      continuous_const (continuous_normalizedFloor a b c m L) continuous_const
      continuous_const (fun _ => bot_le) (fun _ => le_rfl)
      (fun _ : Fin 1 => (Fin.last m,t)) (fun _ => g) hFreePos hActualPos
    let H' : Set (Block m) := {Z | ∀ _ : Fin 1, g ≤ Z (Fin.last m) t}
    change independentUnitBridges v v (H' ∩ unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) /
        independentUnitBridges v v (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) ≤
      independentUnitBridges x y (H' ∩ unitBridgeAvoidanceEvent f (fun _ => ⊤)) /
        independentUnitBridges x y (unitBridgeAvoidanceEvent f (fun _ => ⊤)) at hCmp
    rw [show H' = H by ext Z; simp [H',H]] at hCmp
    let P := normalizeTopBlock a b c ⁻¹' H
    have hP : MeasurableSet P := (continuous_normalizeTopBlock a b c m).measurable hH
    have hGood : (freeBrownianBlockLaw v v hv hv : Measure (Block m)) H ≤ ν P := by
      change (freeBrownianBlockLaw v v hv hv : Measure (Block m)) H ≤
        avoidanceBlockMeasure 1 a b 0 m L (normalizeTopBlock a b c ⁻¹' H)
      rw [avoidanceBlockMeasure_normalized_preimage hab c m L hH, freeBrownianBlockLaw_apply_ratio hv hv hH,
        ← unitBridgeAvoidance_noWalls_eq]
      exact hCmp
    have hSub : V ⊆ Pᶜ := by
      intro Z hz hZ
      change g ≤ normalizeTopBlock a b c Z (Fin.last m) t at hZ
      rw [normalizeTopBlock_apply] at hZ
      have hLe := (le_div_iff₀ hσ).mp hZ
      change Z (Fin.last m) t < -σ*r at hz
      dsimp only [g,c] at hLe
      nlinarith only [hLe,hz]
    have hHG : {Z : Block m | g < Z (Fin.last m) t} ⊆ H := by
      intro Z h
      change g ≤ Z (Fin.last m) t
      exact (show g < Z (Fin.last m) t from h).le
    have hRefGood : ENNReal.ofReal (1-2*δ) ≤ ν P :=
      hRef.le.trans ((measure_mono hHG).trans hGood)
    calc
      ν V ≤ ν Pᶜ := measure_mono hSub
      _ = 1 - ν P := prob_compl_eq_one_sub hP
      _ ≤ 1 - ENNReal.ofReal (1-2*δ) := tsub_le_tsub_left hRefGood 1
      _ = ENNReal.ofReal (2*δ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith only [hδ'])]
        congr 1
        ring
  · calc
      ν V ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (2*δ) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith only [le_of_not_gt hδ'])


/-- A centered top-block kernel has the watermelon lower tail at any
strictly interior test time, with its exact Brownian bridge scale. -/
theorem avoidanceBlockMeasure_bottom_snapshot_tail {m : ℕ} {a b : ℝ} (hab : a < b)
    {L : Ensemble} (hOrder : StrictlyOrdered L) (ha : L m a = 0) (hb : L m b = 0)
    (hAcc : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    (t : UnitTime) (ht : (t : ℝ) ∈ Ioo 0 1) {R : ℝ} (hR : 0 < R) :
    avoidanceBlockMeasure 1 a b 0 m L
      {Z | Z (Fin.last m) t < -Real.sqrt (b-a) * bridgePointDeviation t * R} ≤
        ENNReal.ofReal (4 * Real.exp (5*((m+1 : ℕ) : ℝ) - (9/200)*R^2)) := by
  let r := bridgePointDeviation t * R
  let δ := 2 * Real.exp (5*((m+1 : ℕ) : ℝ) - (9/200)*R^2)
  have hr : 0 < r := mul_pos (bridgePointDeviation_pos ht) hR
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hGap : bridgePointDeviation t * (R/2) < r := by
    rw [← mul_div_assoc]
    linarith only [hr]
  have hTail := hermitianBridgeEigenMeasure_snapshot_tail (m+1) t (R := R/2)
    (by positivity)
  have hTail' : hermitianBridgeEigenMeasure (m+1)
      {p | bridgePointDeviation t*(R/2) < ‖p t‖} ≤ ENNReal.ofReal δ := by
    convert hTail using 2
    dsimp only [δ]
    congr 2
    ring
  have h := avoidanceBlockMeasure_bottom_snapshot_tail_of_gap hab hOrder ha hb hAcc
    t hGap hδ hTail'
  convert h using 2
  · ext Z
    dsimp only [r, mem_setOf_eq]
    rw [mul_assoc]
  · dsimp only [δ]
    ring

/-- An integrated Gibbs sample satisfies the same downward estimate from
the chord of its own bottom line. -/
theorem gibbs_chordCentered_snapshot_tail {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (i : ℕ) {a b : ℝ} (hab : a < b)
    (t : UnitTime) (ht : (t : ℝ) ∈ Ioo 0 1) {R : ℝ} (hR : 0 < R) :
    μ {L | chordCentered i a b L i (physicalTime a b t) <
          -Real.sqrt (b-a) * bridgePointDeviation t * R} ≤
      ENNReal.ofReal (4 * Real.exp (5*((i+1 : ℕ) : ℝ) - (9/200)*R^2)) := by
  let p := removeChordSlope i a b
  let q := removeChordIntercept i a b
  have hp : Measurable[exteriorSigma 0 i a b] p :=
    ((measurable_eval_exterior 0 i i a b a (by simp)).sub
      (measurable_eval_exterior 0 i i a b b (by simp))).div_const _
  have hq : Measurable[exteriorSigma 0 i a b] q :=
    (measurable_eval_exterior 0 i i a b a (by simp)).neg.sub (hp.mul_const a)
  let x := -Real.sqrt (b-a) * bridgePointDeviation t * R
  let F : Set (Block i) := {Z | Z (Fin.last i) t < x}
  have hF : MeasurableSet F := measurableSet_lt
    ((continuous_eval_const t).measurable.comp (measurable_pi_apply _)) measurable_const
  have hL := (hG.conditional_affineShift hab 0 i hp hq hF).2 univ MeasurableSet.univ
  rw [univ_inter, Measure.restrict_univ] at hL
  have hSet : (fun L => extractBlock a b 0 i (affineShift (p L) (q L) L)) ⁻¹' F =
      {L | chordCentered i a b L i (physicalTime a b t) < x} := by
    ext L
    simp [F, extractBlock, chordCentered, p, q]
  rw [hSet] at hL
  change μ {L | chordCentered i a b L i (physicalTime a b t) < x} ≤ _
  rw [hL]
  have hPos := (hG.2.2 a b 0 i hab).1
  have hTail : ∀ᵐ L ∂μ, avoidanceBlockMeasure 1 a b 0 i (affineShift (p L) (q L) L) F ≤
      ENNReal.ofReal (4 * Real.exp (5*((i+1 : ℕ) : ℝ) - (9/200)*R^2)) := by
    filter_upwards [hPos,hG.2.1] with L hP hO
    obtain ⟨ha,hb⟩ := chordCentered_endpoints i hab L
    have hR' : StrictlyOrdered (chordCentered i a b L) := fun j s => by
      simpa only [chordCentered, affineShift_apply, add_lt_add_iff_right] using hO j s
    have hA : 0 < blockBridgeMeasure 1 a b 0 i (chordCentered i a b L)
        {Z | AcceptsBlock a b 0 i (chordCentered i a b L) Z} := by
      simpa only [chordCentered, blockBridgeMeasure_acceptance_affineShift] using hP
    exact avoidanceBlockMeasure_bottom_snapshot_tail hab hR' ha hb hA t ht hR
  exact (lintegral_mono_ae hTail).trans_eq (by simp)

end

end AggarwalHuang
