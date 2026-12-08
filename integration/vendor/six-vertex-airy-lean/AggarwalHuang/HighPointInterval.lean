import AggarwalHuang.HighPointChordBound
import AggarwalHuang.LowPointIntervalGibbs

/-!
# The Gibbs step of Lemma 6.6

A high point on each side supplies two endpoint lower bounds.
After subtracting their chord, one top eigenvalue of a zero-endpoint
Hermitian bridge is enough to bar the TOP event.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

private theorem topBlock_compl_probability (a b : ℝ) (m : ℕ) (L : Ensemble)
    (hAcc : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    {F : Set (Block m)} (hF : MeasurableSet F) :
    avoidanceBlockMeasure 1 a b 0 m L Fᶜ = 1 - avoidanceBlockMeasure 1 a b 0 m L F := by
  let μ := blockBridgeMeasure 1 a b 0 m L
  let E := {Z | AcceptsBlock a b 0 m L Z}
  let ν := avoidanceBlockMeasure 1 a b 0 m L
  haveI : IsProbabilityMeasure ν := ⟨by
    change (μ E)⁻¹ * (μ.restrict E) univ = 1
    rw [Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hAcc.ne' (measure_ne_top _ _)]⟩
  exact prob_compl_eq_one_sub hF

/-- Chord subtraction, portmanteau and height comparison for one top
evaluation. The reference bridge starts and ends at zero. -/
theorem avoidanceBlockMeasure_topBelow_le_of_hermitian {m : ℕ} {a b u v x : ℝ}
    (hab : a < b) (L : Ensemble) (hOrder : StrictlyOrdered L)
    (hu : u < L m a) (hv : v < L m b) (τ : UnitTime) {q : ℝ≥0∞}
    (hTail : 1-q < hermitianBridgeEigenMeasure (m+1) {p | x < p τ 0}) :
    avoidanceBlockMeasure 1 a b 0 m L
      {Z | Z 0 τ < unitChord u v τ + Real.sqrt (b-a)*x} ≤ q := by
  let s := (u-v)/(b-a)
  let c := -u-s*a
  let X := affineShift s c L
  let A := normalizedEndpoint a b 0 a m X
  let B := normalizedEndpoint a b 0 b m X
  let σ := Real.sqrt (b-a)
  let ℓ := normalizedFloor a b 0 m X
  let H : Set (Block m) := {p | x ≤ p 0 τ}
  let J : Set (Block m) := {p | unitChord u v τ + σ*x ≤ p 0 τ}
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hs (t : UnitTime) :
      s*physicalTime a b t+c = -(unitChord u v t) := by
    simp only [physicalTime_apply, unitChord_apply, s, c]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring
  have hD (t : ℝ) : StrictAnti (fun i : Fin (m+1) => L i t) :=
    Fin.strictAnti_iff_succ_lt.mpr (by intro i; exact hOrder i t)
  have hA (i : Fin (m+1)) : (L m a-u)/σ ≤ A i := by
    apply (div_le_div_iff_of_pos_right hσ).mpr
    simp only [X, affineShift_apply, c, sub_zero]
    exact (sub_le_sub_right ((hD a).antitone (Fin.le_last i)) _).trans_eq (by ring)
  have hB (i : Fin (m+1)) : (L m b-v)/σ ≤ B i := by
    apply (div_le_div_iff_of_pos_right hσ).mpr
    have hsb : s*b+c = -v := by
      have he := hs unitTimeOne
      rw [unitChord_one] at he
      simpa [physicalTime_apply, unitTimeOne] using he
    simp only [X, affineShift_apply, hsb, sub_zero]
    exact sub_le_sub_right ((hD b).antitone (Fin.le_last i)) _
  let d := min ((L m a-u)/σ) ((L m b-v)/σ)
  have hd : 0 < d := lt_min (div_pos (sub_pos.mpr hu) hσ) (div_pos (sub_pos.mpr hv) hσ)
  obtain ⟨y,hy,hyD,hyMass⟩ := exists_smallPositiveReferenceEndpoints_top_prob hd τ hTail
  have hyA : y ≤ A := fun i => (hyD i).2.le.trans ((min_le_left _ _).trans (hA i))
  have hyB : y ≤ B := fun i => (hyD i).2.le.trans ((min_le_right _ _).trans (hB i))
  have hHm : MeasurableSet H :=
    measurableSet_le measurable_const ((continuous_eval_const τ).comp (continuous_apply 0)).measurable
  have hJm : MeasurableSet J :=
    measurableSet_le measurable_const ((continuous_eval_const τ).comp (continuous_apply 0)).measurable
  have hAcc := blockBridgeMeasure_acceptance_pos (by norm_num : (0:ℝ)<1) hab 0 m L hOrder
  have hAccX := blockBridgeMeasure_acceptance_affineShift s c 1 a b 0 m L ▸ hAcc
  have hPos := normalizedTopBridge_pos hab 0 m X hAccX
  have hRef : 0 < independentUnitBridges y y
      (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidance_noWalls_eq]
    exact independentUnitBridges_freeBlockOrdered_pos hy hy
  have hCompare := unitBridgeAvoidance_upperTail_compare hyA hyB
    (l := fun _ => ⊥) (l' := ℓ) (u := fun _ => ⊤) (u' := fun _ => ⊤)
    continuous_const (continuous_normalizedFloor a b 0 m X) continuous_const continuous_const
    (fun _ => bot_le) le_rfl 0 τ x hRef hPos
  dsimp only at hCompare
  change independentUnitBridges y y (H ∩ _) / independentUnitBridges y y _ ≤ _ at hCompare
  rw [unitBridgeAvoidance_noWalls_eq, ← freeBrownianBlockLaw_apply_ratio hy hy hHm,
    ← avoidanceBlockMeasure_normalized_preimage hab 0 m X hHm] at hCompare
  rw [show X = affineShift s c L by rfl,
    avoidanceBlockMeasure_affineShift s c 1 a b 0 m L _ ((continuous_normalizeTopBlock a b 0 m).measurable hHm)]
    at hCompare
  have hJ : affineShiftBlock s c a b ⁻¹' (normalizeTopBlock a b 0 ⁻¹' H) = J := by
    ext p
    change x ≤ normalizeTopBlock a b 0 (affineShiftBlock s c a b p) 0 τ ↔ _
    rw [normalizeTopBlock_apply, affineShiftBlock_apply, hs]
    change x ≤ (p 0 τ + -unitChord u v τ - 0)/σ ↔ unitChord u v τ + σ*x ≤ p 0 τ
    rw [le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith only [h]
  rw [hJ] at hCompare
  have hHbound : 1-q ≤ (freeBrownianBlockLaw y y hy hy : Measure (Block m)) H :=
    hyMass.le.trans (measure_mono (show {p : Block m | x < p 0 τ} ⊆ H from
      fun p (hp : x < p 0 τ) => show x ≤ p 0 τ from hp.le))
  have he : {Z : Block m | Z 0 τ < unitChord u v τ + σ*x} = Jᶜ := by
    ext p
    change (p 0 τ < unitChord u v τ + σ*x) ↔ ¬ unitChord u v τ + σ*x ≤ p 0 τ
    exact not_le.symm
  rw [he, topBlock_compl_probability a b m L hAcc hJm]
  exact (tsub_le_tsub_left (hHbound.trans hCompare) 1).trans tsub_tsub_le

/-- A high point in each side window is very unlikely on TOP, given
the fixed-time estimate for the top Hermitian bridge eigenvalue. -/
theorem topEvent_with_highPoints_le_of_hermitian {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (m : ℕ) (T : ℝ) {q : ℝ≥0∞}
    (hTail : 1-q < hermitianBridgeEigenMeasure (m+1)
      {p | (5/4)*Real.sqrt (highPointFraction*(1-highPointFraction))*
            Real.sqrt ((m+1 : ℕ) : ℝ) < p highPointUnitTime 0}) :
    let r := onScaleTime (m+1)
    let S := 8*r
    μ {L | L ∈ topEvent (r^2/200) (Icc T (T+4*S)) ∧
      (∃ a ∈ Icc T (T+S), L ∈ bottomAboveFloor m (r^2/100) a) ∧
      (∃ b ∈ Icc (T+3*S) (T+4*S), L ∈ bottomAboveFloor m (20*r^2) b)} ≤ q := by
  intro r S
  have hr : 0 < r := onScaleTime_pos (Nat.succ_pos m)
  have hS : 0 < S := mul_pos (by norm_num) hr
  let β := highPointFraction
  let z := (5/4)*Real.sqrt (β*(1-β))*Real.sqrt ((m+1 : ℕ) : ℝ)
  let U (a b : ℝ) := unitChord (parabolicFloor (r^2/100) a)
    (parabolicFloor (20*r^2) b) highPointUnitTime + Real.sqrt (b-a)*z
  let F (a b : ℝ) : Set (Block m) := {P | P 0 highPointUnitTime < U a b}
  have hLen (a : ℝ) (ha : a ∈ Icc T (T+S))
      (b : ℝ) (hb : b ∈ Icc (T+3*S) (T+4*S)) : 16*r ≤ b-a ∧ b-a ≤ 32*r := by
    constructor
    · change 16*r ≤ b-a
      linarith only [ha.2, hb.1, show S = 8*r from rfl]
    · change b-a ≤ 32*r
      linarith only [ha.1, hb.2, show S = 8*r from rfl]
  have hSep (a : ℝ) (ha : a ∈ Icc T (T+S))
      (b : ℝ) (hb : b ∈ Icc (T+3*S) (T+4*S)) : a < b :=
    sub_pos.mp ((mul_pos (by norm_num) hr).trans_le (hLen a ha b hb).1)
  have hLeft : (Icc T (T+S)).Nonempty := ⟨T, le_rfl, le_add_of_nonneg_right hS.le⟩
  have hRight : (Icc (T+3*S) (T+4*S)).Nonempty :=
    ⟨T+3*S, le_rfl, by linarith only [hS]⟩
  apply measure_with_sideHits_le (F := F) hG hLeft hRight hSep
  · intro a _ b _
    exact measurableSet_lt ((continuous_eval_const highPointUnitTime).measurable.comp
      (measurable_pi_apply 0)) measurable_const
  · intro a ha b hb L hL
    let t := physicalTime a b highPointUnitTime
    have ht : t = (1-β)*a+β*b := by
      change a+(b-a)*β = _
      ring
    have hab := hSep a ha b hb
    have hAt : a ≤ t := by
      change a ≤ a+(b-a)*β
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le)
        (by norm_num [β, highPointFraction]))
    have hBt : t ≤ b := by
      change a+(b-a)*β ≤ b
      have hz := mul_le_mul_of_nonneg_left
        (show β ≤ 1 by norm_num [β, highPointFraction]) (sub_nonneg.mpr hab.le)
      rw [mul_one] at hz
      linarith only [hz]
    have htI : t ∈ Icc T (T+4*S) := ⟨ha.1.trans hAt, hBt.trans hb.2⟩
    have hTopAbs : |L 0 t - parabolicHeight t| ≤ r^2/200 := by
      simpa only [parabolicResidual_eq_sub] using (mem_topEvent.mp hL t htI)
    have hTop := (abs_le.mp hTopAbs).2
    have hChord := highPoint_chord_lower_bound (u := parabolicFloor (r^2/100) a)
      (v := parabolicFloor (20*r^2) b) (Nat.succ_pos m)
      (hLen a ha b hb).1 (hLen a ha b hb).2
      (by simp only [parabolicFloor, parabolicHeight, neg_div, r]; rfl)
      (by simp only [parabolicFloor, parabolicHeight, neg_div, r]; rfl)
    change parabolicHeight ((1-β)*a+β*b) + r^2/170 ≤ U a b at hChord
    rw [← ht] at hChord
    change L 0 t < U a b
    have hP : 0 < r^2 := sq_pos_of_pos hr
    linarith only [hTop, hChord, hP]
  · intro a ha b hb
    filter_upwards [hG.2.1] with L hOrder hA hB
    exact avoidanceBlockMeasure_topBelow_le_of_hermitian (hSep a ha b hb)
      L hOrder hA hB highPointUnitTime hTail

/-- The snapshot estimate needed for Lemma 6.6. -/
def HasHermitianTopSnapshotBound : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ m : ℕ,
    hermitianBridgeEigenMeasure (m+1)
      {p | p highPointUnitTime 0 ≤ (5/4)*Real.sqrt (highPointFraction*(1-highPointFraction))*
        Real.sqrt ((m+1 : ℕ) : ℝ)} ≤ ENNReal.ofReal (C*Real.exp (-c*((m+1 : ℕ) : ℝ)))

def highPointIntervalEvent (m : ℕ) (T : ℝ) : Set Ensemble :=
  let r := onScaleTime (m+1)
  let S := 8*r
  {L | L ∈ topEvent (r^2/200) (Icc T (T+4*S)) ∧
      (∃ a ∈ Icc T (T+S), L ∈ bottomAboveFloor m (r^2/100) a) ∧
      (∃ b ∈ Icc (T+3*S) (T+4*S), L ∈ bottomAboveFloor m (20*r^2) b)}

/-- Lemma 6.6 follows from an exponential Hermitian snapshot bound
at the fixed time used in the chord calculation. -/
theorem exists_highPointInterval_logCubeTail_of_snapshot (hSnap : HasHermitianTopSnapshotBound) :
    ∃ C > 1, ∀ (μ : Measure Ensemble) [IsProbabilityMeasure μ],
      HasBrownianGibbs 1 μ → ∀ (m : ℕ) (T : ℝ),
        μ (highPointIntervalEvent m T) ≤
          ENNReal.ofReal (C*Real.exp (-(Real.log ((m+1 : ℕ) : ℝ))^3)) := by
  obtain ⟨C,hC,c,hc,hTail⟩ := hSnap
  obtain ⟨K,hK,hLog⟩ := exists_exp_le_exp_neg_logCube_tail hc
  let D := 1+2*C*K
  have hD : 1 < D := lt_add_of_pos_right _ (by positivity)
  refine ⟨D,hD,?_⟩
  intro μ _ hG m T
  let ε := C*Real.exp (-c*((m+1 : ℕ) : ℝ))
  have hε : 0 < ε := mul_pos hC (Real.exp_pos _)
  have hBound : μ (highPointIntervalEvent m T) ≤ ENNReal.ofReal (2*ε) := by
    by_cases hEps : ε < 1/2
    · let ν := hermitianBridgeEigenMeasure (m+1)
      let x := (5/4)*Real.sqrt (highPointFraction*(1-highPointFraction))*
        Real.sqrt ((m+1 : ℕ) : ℝ)
      let E : Set (HermitianEigenPath (m+1)) := {p | p highPointUnitTime 0 ≤ x}
      have hEval : Continuous (fun p : HermitianEigenPath (m+1) => p highPointUnitTime 0) :=
        (continuous_apply 0).comp (continuous_eval_const highPointUnitTime)
      have hMeas : MeasurableSet E := measurableSet_le hEval.measurable measurable_const
      have hComp : ENNReal.ofReal (1-ε) ≤ ν Eᶜ := by
        rw [prob_compl_eq_one_sub hMeas, ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
        exact tsub_le_tsub_left (hTail m) 1
      have hQ : 1-ENNReal.ofReal (2*ε) < ν Eᶜ := by
        apply lt_of_lt_of_le _ hComp
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
        apply (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hEps] : 0 < 1-ε)).mpr
        linarith only [hε]
      apply topEvent_with_highPoints_le_of_hermitian hG m T
      have hSet : Eᶜ = {p : HermitianEigenPath (m+1) | x < p highPointUnitTime 0} := by
        ext p
        simp [E, not_le]
      rw [hSet] at hQ
      exact hQ
    · apply (prob_le_one : μ (highPointIntervalEvent m T) ≤ 1).trans
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith only [le_of_not_gt hEps])
  refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    2*ε ≤ (2*C)*(K*Real.exp (-(Real.log ((m+1 : ℕ) : ℝ))^3)) := by
      dsimp only [ε]
      rw [← mul_assoc 2 C]
      exact mul_le_mul_of_nonneg_left (hLog (m+1)) (by positivity)
    _ ≤ D*Real.exp (-(Real.log ((m+1 : ℕ) : ℝ))^3) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _)

end

end AggarwalHuang
