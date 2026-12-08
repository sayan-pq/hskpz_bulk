import AggarwalHuang.CoarseHolderFromBridge
import AggarwalHuang.DysonFixedTimeGapMonotonicity
import AggarwalHuang.FreeBridgeChordCoupling
import AggarwalHuang.GaussianMeshOrderedSweep
import AggarwalHuang.NoWallBridgeMarginal
import AggarwalHuang.NoWallGapEstimates
import AggarwalHuang.SmallSupportDysonGapTheorem

/-!
# Improved medium position events (Proposition 7.7 / `probabilityimproved`)

Establishes single-time zero-error forward and backward Dyson propagation for
avoiding Brownian bridge blocks using `FreeBridgeChordCoupling`, `HasLowerWallGapCoupling`,
and `DysonFixedTimeGapMonotonicity`, and combines them with a fixed-window coarse
1/3-Hölder modulus on a deterministic time mesh to prove Proposition 7.7
(`improvedMediumPosition_probability`) with no continuous stopping domains.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 1500000

private theorem freeBrownianBlockLaw_endpoints_congr {m : ℕ}
    {x y x' y' : Fin (m + 1) → ℝ} (hx : x = x') (hy : y = y')
    (hxa : StrictAnti x) (hya : StrictAnti y) (hxa' : StrictAnti x') (hya' : StrictAnti y') :
    (freeBrownianBlockLaw x y hxa hya : Measure (Block m)) =
      (freeBrownianBlockLaw x' y' hxa' hya' : Measure (Block m)) := by
  subst x'
  subst y'
  rfl

/-! ### Part 1: Zero-error forward and backward bridge-to-Dyson propagation -/

/-- Unit-time zero-error gap-upward comparison of `freeBrownianBlockLaw` against
`dysonMotionMeasure` when the right endpoint has adjacent gaps bounded by `M_gap`. -/
theorem freeBlock_gapUpward_le_dysonMotion_of_adjGap {m : ℕ}
    (x y : strictChamber (m + 1)) {M_gap : ℝ} (hM : 0 ≤ M_gap)
    (hAdj : ∀ i : Fin m, y.val i.succ - y.val i.castSucc ≤ M_gap)
    (u : UnitTime) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1)
    {A A' : Set (Fin (m + 1) → ℝ)} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hA_mono : ∀ v w : Fin (m + 1) → ℝ,
      (∀ i : Fin m, v i.succ - v i.castSucc ≤ w i.succ - w i.castSucc) →
      v ∈ A → w ∈ A)
    (hUpward : ∀ v w : Fin (m + 1) → ℝ,
      (∀ i : Fin (m + 1), |v i - w i| ≤ (u : ℝ) * (m : ℝ) * M_gap) → v ∈ A → w ∈ A') :
    (freeBrownianBlockLaw (x.val ∘ Fin.rev) (y.val ∘ Fin.rev)
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse y.prop) : Measure (Block m))
      ((fun p : Block m => fun i : Fin (m + 1) => p i.rev u) ⁻¹' A) ≤
      dysonMotionMeasure u ⟨x.val, x.prop.monotone⟩ A' := by
  have hBound := blockGapUpward_le_dysonMotion_of_endpointCouplings (m := m) x u hu hu'
    (freeBrownianBlockLaw (x.val ∘ Fin.rev) (y.val ∘ Fin.rev)
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse y.prop) : Measure (Block m))
    (e := (u : ℝ) * (m : ℝ) * M_gap) hA hA' hA_mono hUpward (error := 0) (fun z => ?_)
  · simpa only [add_zero] using hBound
  · let z''Val : Fin (m + 1) → ℝ := fun i => z.val i + M_gap * (i.val : ℝ)
    have hz''Strict : StrictMono z''Val := fun i j hij => by
      dsimp only [z''Val]
      have h1 := z.prop hij
      have h2 : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij.le
      nlinarith only [h1, h2, hM]
    let z'' : strictChamber (m + 1) := ⟨z''Val, hz''Strict⟩
    have hGapY : ∀ i : Fin m, endpointGap (y.val ∘ Fin.rev) i ≤ endpointGap (z''.val ∘ Fin.rev) i := by
      intro i
      unfold endpointGap
      simp only [Function.comp_apply, z'', z''Val]
      let k : Fin m := i.rev
      have hk1 : i.castSucc.rev = k.succ := by ext; simp [k, Fin.val_rev]; omega
      have hk2 : i.succ.rev = k.castSucc := by ext; simp [k, Fin.val_rev]
      rw [hk1, hk2]
      have hZk : z.val k.castSucc < z.val k.succ := z.prop (Fin.castSucc_lt_succ (i := k))
      have hYk := hAdj k
      simp only [Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
      linarith only [hZk, hYk]
    obtain ⟨ξ, hξL, hξR, hξOrd⟩ := exists_freeBrownianBlock_gapCoupling
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse y.prop)
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse z''.prop)
      (fun _ => le_rfl) hGapY
    have hLastZ : (z.val ∘ Fin.rev) (Fin.last m) ≤ (z''.val ∘ Fin.rev) (Fin.last m) := by
      simp [z'', z''Val]
    have hGapZ : ∀ i : Fin m, endpointGap (z.val ∘ Fin.rev) i ≤ endpointGap (z''.val ∘ Fin.rev) i := by
      intro i
      unfold endpointGap
      simp only [Function.comp_apply, z'', z''Val]
      let k : Fin m := i.rev
      have hk1 : i.castSucc.rev = k.succ := by ext; simp [k, Fin.val_rev]; omega
      have hk2 : i.succ.rev = k.castSucc := by ext; simp [k, Fin.val_rev]
      rw [hk1, hk2]
      simp only [Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
      linarith only [hM]
    have hTopZ : (z''.val ∘ Fin.rev) 0 - (z.val ∘ Fin.rev) 0 ≤ (m : ℝ) * M_gap := by
      simp only [Function.comp_apply, Fin.rev_zero, z'', z''Val, Fin.val_last]
      linarith only
    obtain ⟨π, hπL, hπR, hπOrd⟩ := exists_freeBrownianBlock_rightChord_coupling
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse z.prop)
      (strictAnti_endpoint_reverse z''.prop) hLastZ hGapZ (by positivity) hTopZ
    let ζ : Measure (Block m × Block m) := π.toMeasure.map Prod.swap
    refine ⟨ξ.toMeasure, ζ,
      (freeBrownianBlockLaw (x.val ∘ Fin.rev) (z''.val ∘ Fin.rev)
        (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse z''.prop) : Measure (Block m)),
      hξL, hξR, ?_, ?_, hξOrd, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
      exact hπR
    · rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
      exact hπL
    · have hBadEq : ζ {p | ¬ ∀ i, |p.1 i u - p.2 i u| ≤ (u : ℝ) * (m : ℝ) * M_gap} = 0 := by
        rw [← ae_iff]
        have hClosed : IsClosed {p : Block m × Block m | ∀ i, |p.1 i u - p.2 i u| ≤ (u : ℝ) * (m : ℝ) * M_gap} := by
          have hEq : {p : Block m × Block m | ∀ i, |p.1 i u - p.2 i u| ≤ (u : ℝ) * (m : ℝ) * M_gap} =
              ⋂ i : Fin (m + 1), {p | |p.1 i u - p.2 i u| ≤ (u : ℝ) * (m : ℝ) * M_gap} := by ext p; simp
          rw [hEq]
          exact isClosed_iInter fun i =>
            isClosed_le ((((continuous_eval_const u).comp (continuous_apply i)).comp continuous_fst).sub
              (((continuous_eval_const u).comp (continuous_apply i)).comp continuous_snd)).abs continuous_const
        apply (ae_map_iff measurable_swap.aemeasurable hClosed.measurableSet).mpr
        filter_upwards [hπOrd] with p hp i
        have hi := hp.2 i u
        change |p.2 i u - p.1 i u| ≤ (u : ℝ) * (m : ℝ) * M_gap
        rw [abs_of_nonneg hi.1]
        linarith only [hi.2]
      rw [hBadEq]

/-- Adjacent gap upper bound at a single physical time `t` for the top `m + 1` curves. -/
def adjGapBoundAt (m : ℕ) (t M_gap : ℝ) : Set Ensemble :=
  {L | ∀ i : Fin m, L i.val t - L (i.val + 1) t ≤ M_gap}

theorem measurableSet_adjGapBoundAt_exterior (m : ℕ) {a b t M_gap : ℝ} (ht : t ≤ a ∨ b ≤ t) :
    MeasurableSet[exteriorSigma 0 m a b] (adjGapBoundAt m t M_gap) := by
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m a b
  have hm (i : ℕ) : Measurable (fun L : Ensemble => L i t) :=
    measurable_eval_exterior 0 m i a b t (fun h => ht.elim (not_le.mpr h.2.1) (not_le.mpr h.2.2))
  have hEq : adjGapBoundAt m t M_gap =
      ⋂ i : Fin m, {L : Ensemble | L i.val t - L (i.val + 1) t ≤ M_gap} := by
    ext L; simp [adjGapBoundAt]
  rw [hEq]
  exact MeasurableSet.iInter fun i => measurableSet_le ((hm i.val).sub (hm (i.val + 1))) measurable_const

private theorem strictChamber_of_strictlyOrdered_rev {m : ℕ} {L : Ensemble}
    (hO : StrictlyOrdered L) (t : ℝ) : StrictMono (fun i : Fin (m + 1) => L i.rev.val t) := by
  have hAnti : StrictAnti (fun i : ℕ => L i t) := strictAnti_nat_of_succ_lt fun i => hO i t
  intro i j hij
  exact hAnti (Fin.rev_lt_rev.mpr hij)

/-- Forward physical-time propagation from an avoiding block on `[a, b]` to Dyson motion
run for time `t - a`, with zero coupling error. -/
theorem avoidanceBlock_forward_le_dyson {m : ℕ} {a b t M_gap : ℝ}
    (hab : a < b) (hat : a < t) (htb : t < b) (hM : 0 ≤ M_gap)
    {L : Ensemble} (hO : StrictlyOrdered L)
    (hAcc : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    (hAdjR : L ∈ adjGapBoundAt m b M_gap)
    {A A' : Set (Fin (m + 1) → ℝ)} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hA_mono : ∀ v w : Fin (m + 1) → ℝ,
      (∀ i : Fin m, v i.succ - v i.castSucc ≤ w i.succ - w i.castSucc) →
      v ∈ A → w ∈ A)
    (hUpward : ∀ v w : Fin (m + 1) → ℝ,
      (∀ i : Fin (m + 1), |v i - w i| ≤ ((t - a) / (b - a)) * (m : ℝ) * M_gap) →
      v ∈ A → w ∈ A') :
    let u := unitTimeOfInterval a b hab ⟨t, ⟨hat.le, htb.le⟩⟩
    avoidanceBlockMeasure 1 a b 0 m L
      ((fun p : Block m => fun i : Fin (m + 1) => p i.rev u) ⁻¹' A) ≤
      dysonMotionMeasure (t - a)
        ⟨fun i => L i.rev.val a, (strictChamber_of_strictlyOrdered_rev hO a).monotone⟩ A' := by
  intro u
  have hba : 0 < b - a := sub_pos.mpr hab
  have huPos : 0 < (u : ℝ) := by
    change 0 < (t - a) / (b - a); exact div_pos (sub_pos.mpr hat) hba
  have huLt1 : (u : ℝ) < 1 := by
    change (t - a) / (b - a) < 1; exact (div_lt_one hba).mpr (sub_lt_sub_right htb a)
  let evalRev (p : Block m) : Fin (m + 1) → ℝ := fun i => p i.rev u
  have hEvalRev : Measurable evalRev :=
    Measurable.of_eval fun i => (continuous_eval_const u).measurable.comp (measurable_pi_apply i.rev)
  -- Step 1: Remove the lower wall using `hasLowerWallGapCoupling`.
  obtain ⟨πW, hπWL, hπWR, hπWOrd⟩ := hasLowerWallGapCoupling m a b hab L hO hAcc
  have hNoWall : avoidanceBlockMeasure 1 a b 0 m L (evalRev ⁻¹' A) ≤
      noWallBlockMeasure a b m L (evalRev ⁻¹' A) := by
    rw [← hπWL, ← hπWR, Measure.map_apply measurable_fst (hEvalRev hA),
      Measure.map_apply measurable_snd (hEvalRev hA)]
    refine measure_mono_ae ?_
    filter_upwards [hπWOrd] with p hp hpA
    exact hA_mono (evalRev p.1) (evalRev p.2)
      (fun i => hp i.succ.rev i.castSucc.rev (Fin.rev_lt_rev.mpr (Fin.castSucc_lt_succ (i := i))) u) hpA
  refine hNoWall.trans ?_
  -- Step 2: Rescale to unit time `[0, 1]` by `c = √(b - a)`.
  let c : ℝ := Real.sqrt (b - a)
  have hcPos : 0 < c := Real.sqrt_pos.mpr hba
  have hcSq : c ^ 2 = b - a := Real.sq_sqrt hba.le
  have hAntiEnd (r : ℝ) : StrictAnti (normalizedEndpoint a b 0 r m L) := fun i j hij => by
    apply (div_lt_div_iff_of_pos_right hcPos).mpr
    exact sub_lt_sub_right ((strictAnti_nat_of_succ_lt (f := fun k => L k r) fun k => hO k r) hij) (0 : ℝ)
  rw [noWallBlockMeasure_eq_map_freeBrownianBlockLaw hab L (hAntiEnd a) (hAntiEnd b),
    Measure.map_apply (continuous_const_smul c).measurable (hEvalRev hA)]
  let x : strictChamber (m + 1) :=
    ⟨fun i => c⁻¹ * L i.rev.val a, fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictChamber_of_strictlyOrdered_rev hO a hij) (inv_pos.mpr hcPos)⟩
  let y : strictChamber (m + 1) :=
    ⟨fun i => c⁻¹ * L i.rev.val b, fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictChamber_of_strictlyOrdered_rev hO b hij) (inv_pos.mpr hcPos)⟩
  have hxEq : normalizedEndpoint a b 0 a m L = x.val ∘ Fin.rev := by
    funext i; dsimp only [normalizedEndpoint, x, Function.comp_apply]; rw [Fin.rev_rev, sub_zero, div_eq_inv_mul]
  have hyEq : normalizedEndpoint a b 0 b m L = y.val ∘ Fin.rev := by
    funext i; dsimp only [normalizedEndpoint, y, Function.comp_apply]; rw [Fin.rev_rev, sub_zero, div_eq_inv_mul]
  let mulC (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ := fun i => c * v i
  have hMulC : Measurable mulC :=
    Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  let Au : Set (Fin (m + 1) → ℝ) := mulC ⁻¹' A
  let Au' : Set (Fin (m + 1) → ℝ) := mulC ⁻¹' A'
  have hPreEq : (fun p : Block m => c • p) ⁻¹' (evalRev ⁻¹' A) = evalRev ⁻¹' Au := by
    ext p; rfl
  rw [hPreEq]
  have hAdjY : ∀ i : Fin m, y.val i.succ - y.val i.castSucc ≤ c⁻¹ * M_gap := by
    intro i
    change c⁻¹ * L i.succ.rev.val b - c⁻¹ * L i.castSucc.rev.val b ≤ c⁻¹ * M_gap
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hcPos).le
    let k : Fin m := i.rev
    have hk1 : i.succ.rev.val = k.val := by simp [k, Fin.val_rev]
    have hk2 : i.castSucc.rev.val = k.val + 1 := by simp [k, Fin.val_rev]; omega
    rw [hk1, hk2]
    exact hAdjR k
  have hStep := freeBlock_gapUpward_le_dysonMotion_of_adjGap x y (by positivity) hAdjY u huPos huLt1
    (hMulC hA) (hMulC hA')
    (fun v w hvw hv => hA_mono (mulC v) (mulC w) (fun i => by
      dsimp only [mulC]; rw [← mul_sub, ← mul_sub]; exact mul_le_mul_of_nonneg_left (hvw i) hcPos.le) hv)
    (fun v w hvw hv => hUpward (mulC v) (mulC w) (fun i => by
      dsimp only [mulC]
      rw [← mul_sub, abs_mul, abs_of_pos hcPos]
      refine (mul_le_mul_of_nonneg_left (hvw i) hcPos.le).trans_eq ?_
      change c * (((t - a) / (b - a)) * (m : ℝ) * (c⁻¹ * M_gap)) = ((t - a) / (b - a)) * (m : ℝ) * M_gap
      field_simp [hcPos.ne']) hv)
  have hLawEq : (freeBrownianBlockLaw (normalizedEndpoint a b 0 a m L) (normalizedEndpoint a b 0 b m L)
      (hAntiEnd a) (hAntiEnd b) : Measure (Block m)) =
      (freeBrownianBlockLaw (x.val ∘ Fin.rev) (y.val ∘ Fin.rev)
        (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse y.prop) : Measure (Block m)) := by
    exact freeBrownianBlockLaw_endpoints_congr hxEq hyEq _ _ _ _
  rw [hLawEq]
  refine hStep.trans_eq ?_
  have hTime : c ^ 2 * (u : ℝ) = t - a := by
    rw [hcSq]; change (b - a) * ((t - a) / (b - a)) = t - a; field_simp [hba.ne']
  have hSc : scaleChamberPoint c hcPos.le ⟨x.val, x.prop.monotone⟩ =
      ⟨fun i => L i.rev.val a, (strictChamber_of_strictlyOrdered_rev hO a).monotone⟩ := by
    apply Subtype.ext; funext i; change c * (c⁻¹ * L i.rev.val a) = L i.rev.val a
    field_simp [hcPos.ne']
  rw [← hTime, ← hSc, ← dysonMotionMeasure_map_mul hcPos huPos ⟨x.val, x.prop.monotone⟩,
    Measure.map_apply hMulC hA']

/-- Backward physical-time propagation from an avoiding block on `[a, b]` to Dyson motion
run backward from `b` for time `b - t`, with zero coupling error. -/
theorem avoidanceBlock_backward_le_dyson {m : ℕ} {a b t M_gap : ℝ}
    (hab : a < b) (hat : a < t) (htb : t < b) (hM : 0 ≤ M_gap)
    {L : Ensemble} (hO : StrictlyOrdered L)
    (hAcc : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    (hAdjL : L ∈ adjGapBoundAt m a M_gap)
    {A A' : Set (Fin (m + 1) → ℝ)} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hA_mono : ∀ v w : Fin (m + 1) → ℝ,
      (∀ i : Fin m, v i.succ - v i.castSucc ≤ w i.succ - w i.castSucc) →
      v ∈ A → w ∈ A)
    (hUpward : ∀ v w : Fin (m + 1) → ℝ,
      (∀ i : Fin (m + 1), |v i - w i| ≤ ((b - t) / (b - a)) * (m : ℝ) * M_gap) →
      v ∈ A → w ∈ A') :
    let u := unitTimeOfInterval a b hab ⟨t, ⟨hat.le, htb.le⟩⟩
    avoidanceBlockMeasure 1 a b 0 m L
      ((fun p : Block m => fun i : Fin (m + 1) => p i.rev u) ⁻¹' A) ≤
      dysonMotionMeasure (b - t)
        ⟨fun i => L i.rev.val b, (strictChamber_of_strictlyOrdered_rev hO b).monotone⟩ A' := by
  intro u
  have hba : 0 < b - a := sub_pos.mpr hab
  let uRev : UnitTime := reverseUnitTime u
  have huRevVal : (uRev : ℝ) = (b - t) / (b - a) := by
    change 1 - (t - a) / (b - a) = (b - t) / (b - a)
    field_simp [hba.ne']
    ring
  have huRevPos : 0 < (uRev : ℝ) := by rw [huRevVal]; exact div_pos (sub_pos.mpr htb) hba
  have huRevLt1 : (uRev : ℝ) < 1 := by
    rw [huRevVal]; exact (div_lt_one hba).mpr (sub_lt_sub_left hat b)
  let evalRev (p : Block m) : Fin (m + 1) → ℝ := fun i => p i.rev u
  let evalRevBack (p : Block m) : Fin (m + 1) → ℝ := fun i => p i.rev uRev
  have hEvalRev : Measurable evalRev :=
    Measurable.of_eval fun i => (continuous_eval_const u).measurable.comp (measurable_pi_apply i.rev)
  have hEvalRevBack : Measurable evalRevBack :=
    Measurable.of_eval fun i => (continuous_eval_const uRev).measurable.comp (measurable_pi_apply i.rev)
  -- Step 1: Remove lower wall via `hasLowerWallGapCoupling`.
  obtain ⟨πW, hπWL, hπWR, hπWOrd⟩ := hasLowerWallGapCoupling m a b hab L hO hAcc
  have hNoWall : avoidanceBlockMeasure 1 a b 0 m L (evalRev ⁻¹' A) ≤
      noWallBlockMeasure a b m L (evalRev ⁻¹' A) := by
    rw [← hπWL, ← hπWR, Measure.map_apply measurable_fst (hEvalRev hA),
      Measure.map_apply measurable_snd (hEvalRev hA)]
    refine measure_mono_ae ?_
    filter_upwards [hπWOrd] with p hp hpA
    exact hA_mono (evalRev p.1) (evalRev p.2)
      (fun i => hp i.succ.rev i.castSucc.rev (Fin.rev_lt_rev.mpr (Fin.castSucc_lt_succ (i := i))) u) hpA
  refine hNoWall.trans ?_
  -- Step 2: Rescale to unit time and reverse time!
  let c : ℝ := Real.sqrt (b - a)
  have hcPos : 0 < c := Real.sqrt_pos.mpr hba
  have hcSq : c ^ 2 = b - a := Real.sq_sqrt hba.le
  have hAntiEnd (r : ℝ) : StrictAnti (normalizedEndpoint a b 0 r m L) := fun i j hij => by
    apply (div_lt_div_iff_of_pos_right hcPos).mpr
    exact sub_lt_sub_right ((strictAnti_nat_of_succ_lt (f := fun k => L k r) fun k => hO k r) hij) (0 : ℝ)
  rw [noWallBlockMeasure_eq_map_freeBrownianBlockLaw hab L (hAntiEnd a) (hAntiEnd b),
    Measure.map_apply (continuous_const_smul c).measurable (hEvalRev hA)]
  let mulC (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ := fun i => c * v i
  have hMulC : Measurable mulC :=
    Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  let Au : Set (Fin (m + 1) → ℝ) := mulC ⁻¹' A
  let Au' : Set (Fin (m + 1) → ℝ) := mulC ⁻¹' A'
  have hPreRev : (fun p : Block m => c • p) ⁻¹' (evalRev ⁻¹' A) =
      reverseBlockTime ⁻¹' (evalRevBack ⁻¹' Au) := by
    ext p
    have hInv : reverseUnitTime uRev = u := by
      apply Subtype.ext; change 1 - (1 - (u : ℝ)) = (u : ℝ); ring
    simp only [mem_preimage, evalRev, evalRevBack, reverseBlockTime_apply, hInv, Au, mulC]
    rfl
  rw [hPreRev, ← Measure.map_apply (continuous_reverseBlockTime m).measurable (hEvalRevBack (hMulC hA)),
    freeBrownianBlockLaw_map_reverseBlockTime]
  let x : strictChamber (m + 1) :=
    ⟨fun i => c⁻¹ * L i.rev.val b, fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictChamber_of_strictlyOrdered_rev hO b hij) (inv_pos.mpr hcPos)⟩
  let y : strictChamber (m + 1) :=
    ⟨fun i => c⁻¹ * L i.rev.val a, fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictChamber_of_strictlyOrdered_rev hO a hij) (inv_pos.mpr hcPos)⟩
  have hxEq : normalizedEndpoint a b 0 b m L = x.val ∘ Fin.rev := by
    funext i; dsimp only [normalizedEndpoint, x, Function.comp_apply]; rw [Fin.rev_rev, sub_zero, div_eq_inv_mul]
  have hyEq : normalizedEndpoint a b 0 a m L = y.val ∘ Fin.rev := by
    funext i; dsimp only [normalizedEndpoint, y, Function.comp_apply]; rw [Fin.rev_rev, sub_zero, div_eq_inv_mul]
  have hAdjY : ∀ i : Fin m, y.val i.succ - y.val i.castSucc ≤ c⁻¹ * M_gap := by
    intro i
    change c⁻¹ * L i.succ.rev.val a - c⁻¹ * L i.castSucc.rev.val a ≤ c⁻¹ * M_gap
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hcPos).le
    let k : Fin m := i.rev
    have hk1 : i.succ.rev.val = k.val := by simp [k, Fin.val_rev]
    have hk2 : i.castSucc.rev.val = k.val + 1 := by simp [k, Fin.val_rev]; omega
    rw [hk1, hk2]
    exact hAdjL k
  have hStep := freeBlock_gapUpward_le_dysonMotion_of_adjGap x y (by positivity) hAdjY uRev huRevPos huRevLt1
    (hMulC hA) (hMulC hA')
    (fun v w hvw hv => hA_mono (mulC v) (mulC w) (fun i => by
      dsimp only [mulC]; rw [← mul_sub, ← mul_sub]; exact mul_le_mul_of_nonneg_left (hvw i) hcPos.le) hv)
    (fun v w hvw hv => hUpward (mulC v) (mulC w) (fun i => by
      dsimp only [mulC]
      rw [← mul_sub, abs_mul, abs_of_pos hcPos]
      refine (mul_le_mul_of_nonneg_left (hvw i) hcPos.le).trans_eq ?_
      rw [huRevVal]
      field_simp [hcPos.ne']) hv)
  have hLawEq : (freeBrownianBlockLaw (normalizedEndpoint a b 0 b m L) (normalizedEndpoint a b 0 a m L)
      (hAntiEnd b) (hAntiEnd a) : Measure (Block m)) =
      (freeBrownianBlockLaw (x.val ∘ Fin.rev) (y.val ∘ Fin.rev)
        (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse y.prop) : Measure (Block m)) := by
    exact freeBrownianBlockLaw_endpoints_congr hxEq hyEq _ _ _ _
  rw [hLawEq]
  refine hStep.trans_eq ?_
  have hTime : c ^ 2 * (uRev : ℝ) = b - t := by
    rw [hcSq, huRevVal]; field_simp [hba.ne']
  have hSc : scaleChamberPoint c hcPos.le ⟨x.val, x.prop.monotone⟩ =
      ⟨fun i => L i.rev.val b, (strictChamber_of_strictlyOrdered_rev hO b).monotone⟩ := by
    apply Subtype.ext; funext i; change c * (c⁻¹ * L i.rev.val b) = L i.rev.val b
    field_simp [hcPos.ne']
  rw [← hTime, ← hSc, ← dysonMotionMeasure_map_mul hcPos huRevPos ⟨x.val, x.prop.monotone⟩,
    Measure.map_apply hMulC hA']

/-! ### Part 2: Single-time forward + backward ping-pong theorem -/

/-- Single-time ping-pong bound at a deterministic time `s₀`: if `L 0 s₀ - L m s₀ < c_sm * (m+1)^(2/3)`
and adjacent gaps at `±(m+1)^4` are at most `2 * (m+1)`, then `L(s₀)` fails `spectralGapFailure (4 b)`
with probability at most `2 * √(ξ⁻¹ * exp(-ξ * (log (m+1))^2))`. -/
theorem pingPong_smallWidth_at_time_le {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {b a c_sm ξ : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hξ : 0 < ξ)
    (hSmall : ∀ (m : ℕ) (x : closedChamber (m + 1)),
      x.val (Fin.last m) - x.val 0 < c_sm * onScaleTime (m + 1) ^ 2 →
      dysonGapFailProb m (4 * a) b ((Real.log (criticalCount m)) ^ 20) x ≤
        ENNReal.ofReal (ξ⁻¹ * Real.exp (-ξ * (Real.log (criticalCount m)) ^ 2)))
    {m : ℕ} {s₀ : ℝ}
    (hWin : |s₀| + 2 * a * onScaleTime (m + 1) < ((m + 1 : ℕ) : ℝ) ^ 4 / 2)
    (hShift : 32 * a * ((m + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) ≤ b) :
    let j : ℝ := ((m + 1 : ℕ) : ℝ)
    let η : ℝ := (Real.log (criticalCount m)) ^ 20
    let q : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (ξ⁻¹ * Real.exp (-ξ * (Real.log (criticalCount m)) ^ 2)))
    μ ({L : Ensemble | L 0 s₀ - L m s₀ < c_sm * onScaleTime (m + 1) ^ 2} ∩
       adjGapBoundAt m (j ^ 4) (2 * j) ∩
       adjGapBoundAt m (-(j ^ 4)) (2 * j) ∩
       {L : Ensemble | (fun i : Fin (m + 1) => L i.rev.val s₀) ∈ spectralGapFailure (m + 1) (4 * b) η}) ≤
      2 * q := by
  intro j η q
  have hjPos : 0 < j := by dsimp only [j]; positivity
  have hS : 0 < onScaleTime (m + 1) := onScaleTime_pos (Nat.succ_pos m)
  let s₁ : ℝ := s₀ + 2 * a * onScaleTime (m + 1)
  let T_R : ℝ := j ^ 4
  let T_L : ℝ := -(j ^ 4)
  have hGapFwd : j ^ 4 / 2 ≤ T_R - s₀ := by
    have hAbs := abs_le.mp (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hWin))
    dsimp only [T_R]; linarith only [hAbs.2]
  have hGapBwd : j ^ 4 / 2 ≤ s₁ - T_L := by
    have hAbs := abs_le.mp (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hWin))
    dsimp only [T_L, s₁]; linarith only [hAbs.1, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hS]
  have hFwdLt : s₀ < s₁ := by dsimp only [s₁]; linarith only [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hS]
  have hS1TR : s₁ < T_R := by
    have hAbs := (abs_le.mp (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hWin))).2
    dsimp only [s₁, T_R]; linarith only [hWin, hAbs, abs_nonneg s₀]
  have hTLS0 : T_L < s₀ := by
    have hAbs := (abs_le.mp (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hWin))).1
    dsimp only [T_L]; linarith only [hAbs, show (0 : ℝ) < j ^ 4 / 2 by positivity]
  have hs₀TR : s₀ < T_R := hFwdLt.trans hS1TR
  have hTLs₁ : T_L < s₁ := hTLS0.trans hFwdLt
  have hRadPos : 0 < ξ⁻¹ * Real.exp (-ξ * (Real.log (criticalCount m)) ^ 2) := by positivity
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hRadPos)).ne'
  have hqTop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hDivQ : ENNReal.ofReal (ξ⁻¹ * Real.exp (-ξ * (Real.log (criticalCount m)) ^ 2)) / q = q := by
    have hSq : q * q = ENNReal.ofReal (ξ⁻¹ * Real.exp (-ξ * (Real.log (criticalCount m)) ^ 2)) := by
      dsimp only [q]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hRadPos.le]
    rw [← hSq, ENNReal.mul_div_cancel_right hq0 hqTop]
  -- Define the intermediate packed event at deterministic time `s₁`.
  let BadPackedSet : Set (Fin (m + 1) → ℝ) :=
    {v | ∃ hv : Monotone v, q < dysonGapFailProb m (2 * a) (2 * b) η ⟨v, hv⟩}
  let BadPackedSet' : Set (Fin (m + 1) → ℝ) :=
    {w | ¬ Monotone w ∨ ∃ hw : Monotone w, q < dysonGapFailProb m (2 * a) b η ⟨w, hw⟩}
  have hBadPackedMeas : MeasurableSet BadPackedSet := measurableSet_dysonGapFailProb_gt (by positivity) q
  have hBadPackedMeas' : MeasurableSet BadPackedSet' :=
    isClosed_monotone.measurableSet.compl.union (measurableSet_dysonGapFailProb_gt (by positivity) q)
  let PackedS1 : Set Ensemble :=
    {L | ∃ hm : Monotone (fun i : Fin (m + 1) => L i.rev.val s₁),
      dysonGapFailProb m (2 * a) (2 * b) η ⟨fun i => L i.rev.val s₁, hm⟩ ≤ q}
  -- Error arithmetic: `4 * j^(1/3) * ((2 * a * j^(1/3) / (j^4 / 2)) * m * (2 * j)) ≤ 32 * a * j^(-4/3) ≤ b`.
  have hDistErr {len : ℝ} (hlen : j ^ 4 / 2 ≤ len) :
      4 * j ^ (1 / 3 : ℝ) * (((2 * a * onScaleTime (m + 1)) / len) * (m : ℝ) * (2 * j)) ≤ b := by
    have hLenPos : 0 < len := (by positivity : (0 : ℝ) < j ^ 4 / 2).trans_le hlen
    have hmLe : (m : ℝ) ≤ j := by dsimp only [j]; push_cast; linarith only
    have hDivLe : (2 * a * onScaleTime (m + 1)) / len ≤ (2 * a * onScaleTime (m + 1)) / (j ^ 4 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlen
    have hStep1 : 4 * j ^ (1 / 3 : ℝ) * (((2 * a * onScaleTime (m + 1)) / len) * (m : ℝ) * (2 * j)) ≤
        4 * j ^ (1 / 3 : ℝ) * (((2 * a * j ^ (1 / 3 : ℝ)) / (j ^ 4 / 2)) * j * (2 * j)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hDivLe hmLe (Nat.cast_nonneg _) (by positivity)) (by positivity)
    refine hStep1.trans ((le_of_eq ?_).trans hShift)
    have hPowEq : j ^ (1 / 3 : ℝ) * j ^ (1 / 3 : ℝ) * j * j / j ^ 4 = j ^ (-(4 / 3 : ℝ)) := by
      have h1 : j ^ (1 / 3 : ℝ) * j ^ (1 / 3 : ℝ) = j ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hjPos]; norm_num
      have h2 : j ^ (2 / 3 : ℝ) * j * j = j ^ (8 / 3 : ℝ) := by
        calc
          j ^ (2 / 3 : ℝ) * j * j = j ^ (2 / 3 : ℝ) * (j ^ (1 : ℝ) * j ^ (1 : ℝ)) := by
            simp only [Real.rpow_one]; ring
          _ = j ^ (2 / 3 : ℝ) * j ^ (2 : ℝ) := by rw [← Real.rpow_add hjPos]; norm_num
          _ = j ^ (8 / 3 : ℝ) := by rw [← Real.rpow_add hjPos]; norm_num
      rw [h1, h2, ← Real.rpow_natCast j 4, ← Real.rpow_sub hjPos]
      norm_num
    calc
      4 * j ^ (1 / 3 : ℝ) * (2 * a * j ^ (1 / 3 : ℝ) / (j ^ 4 / 2) * j * (2 * j))
        = 32 * a * (j ^ (1 / 3 : ℝ) * j ^ (1 / 3 : ℝ) * j * j / j ^ 4) := by field_simp [hjPos.ne']; ring
      _ = 32 * a * j ^ (-(4 / 3 : ℝ)) := by rw [hPowEq]
  -- Forward step bound: `μ (E_fwd ∩ {s₁ not packed}) ≤ q`.
  let E_fwd : Set Ensemble :=
    {L | L 0 s₀ - L m s₀ < c_sm * onScaleTime (m + 1) ^ 2} ∩ adjGapBoundAt m T_R (2 * j)
  have hEfwd_ext : MeasurableSet[exteriorSigma 0 m s₀ T_R] E_fwd := by
    letI : MeasurableSpace Ensemble := exteriorSigma 0 m s₀ T_R
    have h0 : Measurable (fun L : Ensemble => L 0 s₀) := measurable_eval_exterior 0 m 0 s₀ T_R s₀ (by simp)
    have hm' : Measurable (fun L : Ensemble => L m s₀) := measurable_eval_exterior 0 m m s₀ T_R s₀ (by simp)
    exact (measurableSet_lt (h0.sub hm') measurable_const).inter
      (measurableSet_adjGapBoundAt_exterior m (Or.inr le_rfl))
  let uFwd : UnitTime := unitTimeOfInterval s₀ T_R hs₀TR ⟨s₁, ⟨hFwdLt.le, hS1TR.le⟩⟩
  let F_fwd : Set (Block m) := (fun p : Block m => fun i : Fin (m + 1) => p i.rev uFwd) ⁻¹' BadPackedSet
  have hFfwd_meas : MeasurableSet F_fwd :=
    (Measurable.of_eval fun i => (continuous_eval_const uFwd).measurable.comp (measurable_pi_apply i.rev))
      hBadPackedMeas
  have hFwdProb : μ (E_fwd ∩ extractBlock s₀ T_R 0 m ⁻¹' F_fwd) ≤ q := by
    rw [(hG.2.2 s₀ T_R 0 m hs₀TR).2 F_fwd hFfwd_meas |>.2 E_fwd hEfwd_ext]
    have hAE : ∀ᵐ L ∂(μ.restrict E_fwd), avoidanceBlockMeasure 1 s₀ T_R 0 m L F_fwd ≤ q := by
      filter_upwards [ae_restrict_of_ae (hG.2.2 s₀ T_R 0 m hs₀TR).1, ae_restrict_of_ae hG.2.1,
        ae_restrict_mem (exteriorSigma_le 0 m s₀ T_R _ hEfwd_ext)] with L hAcc hO hIn
      have hStep := avoidanceBlock_forward_le_dyson hs₀TR hFwdLt hS1TR (by positivity) hO hAcc hIn.2
        hBadPackedMeas hBadPackedMeas'
        (fun v w hvw ⟨hv, hGt⟩ => by
          have hw : Monotone w := Fin.monotone_iff_le_succ.mpr fun i => by
            have h1 := sub_nonneg.mpr (hv (Fin.castSucc_le_succ i))
            have h2 := hvw i
            linarith only [h1, h2]
          exact ⟨hw, hGt.trans_le (dysonGapFailProb_mono_gap (by positivity) hvw)⟩)
        (fun v w hvw ⟨hv, hGt⟩ => by
          by_cases hw : Monotone w
          · right
            refine ⟨hw, hGt.trans_le ?_⟩
            have hShiftW := dysonGapFailProb_le_of_dist (m := m) (s := 2 * a) (ω := b) (η := η)
              (δ := ((s₁ - s₀) / (T_R - s₀)) * (m : ℝ) * (2 * j)) (by positivity)
              (mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hFwdLt.le) (sub_nonneg.mpr hs₀TR.le))
                (Nat.cast_nonneg _)) (by positivity))
              (x := ⟨v, hv⟩) (y := ⟨w, hw⟩) hvw
            have hDistLe : 4 * j ^ (1 / 3 : ℝ) * (((s₁ - s₀) / (T_R - s₀)) * (m : ℝ) * (2 * j)) ≤ b := by
              have hEq : s₁ - s₀ = 2 * a * onScaleTime (m + 1) := by dsimp only [s₁]; ring
              rw [hEq]; exact hDistErr hGapFwd
            have hMono := measure_mono (μ := dysonMotionMeasure (2 * a * onScaleTime (m + 1)) ⟨v, hv⟩)
              (spectralGapFailure_mono_threshold (η := η) (show b + 4 * j ^ (1 / 3 : ℝ) *
                (((s₁ - s₀) / (T_R - s₀)) * (m : ℝ) * (2 * j)) ≤ 2 * b by linarith only [hDistLe]) le_rfl)
            exact hMono.trans hShiftW
          · exact Or.inl hw)
      refine hStep.trans ?_
      have hEqTime : s₁ - s₀ = 2 * a * onScaleTime (m + 1) := by dsimp only [s₁]; ring
      rw [hEqTime]
      let x₀ : closedChamber (m + 1) :=
        ⟨fun i => L i.rev.val s₀, (strictChamber_of_strictlyOrdered_rev hO s₀).monotone⟩
      have hAEChamber : dysonMotionMeasure (2 * a * onScaleTime (m + 1)) x₀ {w | ¬ Monotone w} = 0 := by
        rw [← ae_iff]
        filter_upwards [ae_mem_strictChamber_dysonMotionMeasure (2 * a * onScaleTime (m + 1)) x₀] with w hw
        exact hw.monotone
      have hUnion : dysonMotionMeasure (2 * a * onScaleTime (m + 1)) x₀ BadPackedSet' ≤
          dysonMotionMeasure (2 * a * onScaleTime (m + 1)) x₀
            {w | ∃ hw : Monotone w, q < dysonGapFailProb m (2 * a) b η ⟨w, hw⟩} := by
        have hSubU : BadPackedSet' = {w | ¬ Monotone w} ∪
            {w | ∃ hw : Monotone w, q < dysonGapFailProb m (2 * a) b η ⟨w, hw⟩} := rfl
        rw [hSubU]
        refine (measure_union_le _ _).trans ?_
        rw [hAEChamber, zero_add]
      refine hUnion.trans ?_
      have hSmallX : dysonGapFailProb m (2 * a + 2 * a) b η x₀ ≤
          ENNReal.ofReal (ξ⁻¹ * Real.exp (-ξ * (Real.log (criticalCount m)) ^ 2)) := by
        rw [show 2 * a + 2 * a = 4 * a by ring]
        apply hSmall m x₀
        simpa only [x₀, Fin.rev_last, Fin.rev_zero, Fin.val_zero, Fin.val_last, Set.mem_setOf_eq] using hIn.1
      have hMk := dysonGapFailProb_markov_half (by positivity) (by positivity) x₀ hq0 hqTop hSmallX
      rwa [hDivQ] at hMk
    refine (lintegral_mono_ae hAE).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one
  -- Backward step bound: `μ (E_bwd ∩ {s₀ in spectralGapFailure (4 b)}) ≤ q`.
  let E_bwd : Set Ensemble := PackedS1 ∩ adjGapBoundAt m T_L (2 * j)
  have hEbwd_ext : MeasurableSet[exteriorSigma 0 m T_L s₁] E_bwd := by
    letI : MeasurableSpace Ensemble := exteriorSigma 0 m T_L s₁
    have hEvalS1 : Measurable (fun L : Ensemble => fun i : Fin (m + 1) => L i.rev.val s₁) :=
      Measurable.of_eval fun i => measurable_eval_exterior 0 m i.rev.val T_L s₁ s₁ (by simp)
    have hSetEq : PackedS1 =
        (fun L : Ensemble => fun i : Fin (m + 1) => L i.rev.val s₁) ⁻¹'
          (closedChamber (m + 1) \ BadPackedSet) := by
      ext L
      simp only [PackedS1, BadPackedSet, mem_setOf_eq, mem_preimage, mem_diff, closedChamber, not_exists, not_lt]
      constructor
      · rintro ⟨hm, hLe⟩; exact ⟨hm, fun _ => hLe⟩
      · rintro ⟨hm, hLe⟩; exact ⟨hm, hLe hm⟩
    rw [show E_bwd = PackedS1 ∩ adjGapBoundAt m T_L (2 * j) from rfl, hSetEq]
    exact (hEvalS1 (isClosed_monotone.measurableSet.diff hBadPackedMeas)).inter
      (measurableSet_adjGapBoundAt_exterior m (Or.inl le_rfl))
  let uBwd : UnitTime := unitTimeOfInterval T_L s₁ hTLs₁ ⟨s₀, ⟨hTLS0.le, hFwdLt.le⟩⟩
  let F_bwd : Set (Block m) :=
    (fun p : Block m => fun i : Fin (m + 1) => p i.rev uBwd) ⁻¹' spectralGapFailure (m + 1) (4 * b) η
  have hFbwd_meas : MeasurableSet F_bwd :=
    (Measurable.of_eval fun i => (continuous_eval_const uBwd).measurable.comp (measurable_pi_apply i.rev))
      (isOpen_spectralGapFailure _ _ _).measurableSet
  have hBwdProb : μ (E_bwd ∩ extractBlock T_L s₁ 0 m ⁻¹' F_bwd) ≤ q := by
    rw [(hG.2.2 T_L s₁ 0 m hTLs₁).2 F_bwd hFbwd_meas |>.2 E_bwd hEbwd_ext]
    have hAE : ∀ᵐ L ∂(μ.restrict E_bwd), avoidanceBlockMeasure 1 T_L s₁ 0 m L F_bwd ≤ q := by
      filter_upwards [ae_restrict_of_ae (hG.2.2 T_L s₁ 0 m hTLs₁).1, ae_restrict_of_ae hG.2.1,
        ae_restrict_mem (exteriorSigma_le 0 m T_L s₁ _ hEbwd_ext)] with L hAcc hO hIn
      have hStep := avoidanceBlock_backward_le_dyson hTLs₁ hTLS0 hFwdLt (by positivity) hO hAcc hIn.2
        (isOpen_spectralGapFailure _ _ _).measurableSet (isOpen_spectralGapFailure _ _ _).measurableSet
        (fun _ _ hvw hv => spectralGapFailure_mono_gap hvw hv)
        (fun v w hvw hv => by
          have hDistLe : 4 * j ^ (1 / 3 : ℝ) * (((s₁ - s₀) / (s₁ - T_L)) * (m : ℝ) * (2 * j)) ≤ b := by
            have hEq : s₁ - s₀ = 2 * a * onScaleTime (m + 1) := by dsimp only [s₁]; ring
            rw [hEq]; exact hDistErr hGapBwd
          have hSub := spectralGapFailure_mono_threshold (η := η)
            (show 2 * b + 4 * j ^ (1 / 3 : ℝ) * (((s₁ - s₀) / (s₁ - T_L)) * (m : ℝ) * (2 * j)) ≤ 4 * b by
              linarith only [hDistLe, hb]) le_rfl hv
          exact spectralGapFailure_shift_of_dist
            (mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hFwdLt.le) (sub_nonneg.mpr hTLs₁.le))
              (Nat.cast_nonneg _)) (by positivity)) hvw hSub)
      refine hStep.trans ?_
      have hEqTime : s₁ - s₀ = 2 * a * onScaleTime (m + 1) := by dsimp only [s₁]; ring
      rw [hEqTime]
      obtain ⟨hm, hLe⟩ := hIn.1
      exact hLe
    refine (lintegral_mono_ae hAE).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one
  -- Combine forward and backward events on `StrictlyOrdered`.
  have hSub :
      ({L : Ensemble | L 0 s₀ - L m s₀ < c_sm * onScaleTime (m + 1) ^ 2} ∩
        adjGapBoundAt m T_R (2 * j) ∩ adjGapBoundAt m T_L (2 * j) ∩
        {L : Ensemble | (fun i : Fin (m + 1) => L i.rev.val s₀) ∈ spectralGapFailure (m + 1) (4 * b) η}) ⊆
      (E_fwd ∩ extractBlock s₀ T_R 0 m ⁻¹' F_fwd) ∪
      (E_bwd ∩ extractBlock T_L s₁ 0 m ⁻¹' F_bwd) ∪
      {L | ¬ StrictlyOrdered L} := by
    rintro L ⟨⟨⟨hSm, hR⟩, hL⟩, hGap⟩
    by_cases hO : StrictlyOrdered L
    · by_cases hP : L ∈ PackedS1
      · left; right
        refine ⟨⟨hP, hL⟩, ?_⟩
        change (fun i : Fin (m + 1) => extractBlock T_L s₁ 0 m L i.rev uBwd) ∈ spectralGapFailure (m + 1) (4 * b) η
        have hEq : (fun i : Fin (m + 1) => extractBlock T_L s₁ 0 m L i.rev uBwd) =
            fun i : Fin (m + 1) => L i.rev.val s₀ := by
          funext i
          simp only [extractBlock, zero_add, ContinuousMap.comp_apply, uBwd, physicalTime_unitTimeOfInterval]
        rwa [hEq]
      · left; left
        refine ⟨⟨hSm, hR⟩, ?_⟩
        change (fun i : Fin (m + 1) => extractBlock s₀ T_R 0 m L i.rev uFwd) ∈ BadPackedSet
        have hEq : (fun i : Fin (m + 1) => extractBlock s₀ T_R 0 m L i.rev uFwd) =
            fun i : Fin (m + 1) => L i.rev.val s₁ := by
          funext i
          simp only [extractBlock, zero_add, ContinuousMap.comp_apply, uFwd, physicalTime_unitTimeOfInterval]
        rw [hEq]
        have hm : Monotone (fun i : Fin (m + 1) => L i.rev.val s₁) :=
          (strictChamber_of_strictlyOrdered_rev hO s₁).monotone
        exact ⟨hm, lt_of_not_ge fun hLe => hP ⟨hm, hLe⟩⟩
    · exact Or.inr hO
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.mp hG.2.1, add_zero]
  refine (measure_union_le _ _).trans ((add_le_add hFwdProb hBwdProb).trans_eq (two_mul q).symm)

/-! ### Part 3: Fixed-window coarse 1/3-Hölder modulus for any curve `i` -/

/-- Exterior envelope on `[a, b]` controlling the endpoints of curve `i` and the floor `L (i + 1)`. -/
def fixedWindowEnvelope (i : ℕ) (a b H : ℝ) : Set Ensemble :=
  {L | L 0 a ≤ H ∧ L 0 b ≤ H ∧ -H ≤ L i a ∧ -H ≤ L i b ∧ ∀ t ∈ Icc a b, L (i + 1) t ≤ H}

theorem measurableSet_fixedWindowEnvelope_exterior (i : ℕ) (a b H : ℝ) :
    MeasurableSet[exteriorSigma 0 i a b] (fixedWindowEnvelope i a b H) := by
  letI : MeasurableSpace Ensemble := exteriorSigma 0 i a b
  have hEnd (r : ℕ) (t : ℝ) (ht : t ≤ a ∨ b ≤ t) : Measurable (fun L : Ensemble => L r t) :=
    measurable_eval_exterior 0 i r a b t (fun h => ht.elim (not_le.mpr h.2.1) (not_le.mpr h.2.2))
  have hFl (t : ℝ) : Measurable (fun L : Ensemble => L (i + 1) t) :=
    measurable_eval_exterior 0 i (i + 1) a b t (fun h => by have := h.1.2; omega)
  have hFloorSet : MeasurableSet {L : Ensemble | ∀ t ∈ Icc a b, L (i + 1) t ≤ H} := by
    simpa only [sub_nonpos] using measurableSet_forall_continuous_nonpos_on (Icc a b)
      (fun (L : Ensemble) t => L (i + 1) t - H)
      (fun L => (L (i + 1)).continuous.sub continuous_const)
      (fun t => (hFl t).sub_const H)
  exact (measurableSet_le (hEnd 0 a (Or.inl le_rfl)) measurable_const).inter
    ((measurableSet_le (hEnd 0 b (Or.inr le_rfl)) measurable_const).inter
    ((measurableSet_le measurable_const (hEnd i a (Or.inl le_rfl))).inter
    ((measurableSet_le measurable_const (hEnd i b (Or.inr le_rfl))).inter hFloorSet)))

/-- Fixed-window interior 1/3-Hölder bound for any single curve `i` on the middle half
`[a + (b - a)/4, b - (b - a)/4]` of `[a, b]`, with arbitrary cutoff `Q ≥ Q₀`. -/
theorem curve_coarse_holder_on_window {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) :
    ∃ Q₀ ≥ 1, ∃ C_H > 0, ∀ (i : ℕ) (a b H Q : ℝ),
      1 ≤ b - a → 1 ≤ H → Q₀ ≤ Q →
      let D := b - a
      let I_in := Icc (a + D / 4) (b - D / 4)
      let K_lin := 2 * H / D
      let K_hol := Real.sqrt D * (18 * (Q + (2 * H + 2 * Q) / (1 / 4)))
      μ (fixedWindowEnvelope i a b H ∩
         {L : Ensemble | ∃ s ∈ I_in, ∃ t ∈ I_in,
           K_lin * |t - s| + K_hol * |t - s| ^ (1 / 3 : ℝ) < |L i t - L i s|}) ≤
        ENNReal.ofReal (C_H * Real.exp (5 * ((i + 1 : ℕ) : ℝ) - Q ^ 2 / 16)) := by
  obtain ⟨Q₀, hQ₀, C_H, hCH, hBridge⟩ := exists_avoidingUnitBridge_bottom_holder
  refine ⟨Q₀, hQ₀, C_H, hCH, fun i a b H Q hD1 hH1 hQ => ?_⟩
  dsimp only
  let D := b - a
  let I_in := Icc (a + D / 4) (b - D / 4)
  let K_lin := 2 * H / D
  let K_hol := Real.sqrt D * (18 * (Q + (2 * H + 2 * Q) / (1 / 4)))
  have hDpos : 0 < D := zero_lt_one.trans_le hD1
  have hab : a < b := sub_pos.mp hDpos
  let σ : ℝ := Real.sqrt D
  have hσPos : 0 < σ := Real.sqrt_pos.mpr hDpos
  have hσ1 : 1 ≤ σ := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD1
  let G : Set (Block i) :=
    {p | ∃ u v : UnitTime, (1 / 4 : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (v : ℝ) ∧ (v : ℝ) ≤ 1 - 1 / 4 ∧
      18 * (Q + (2 * H + 2 * Q) / (1 / 4)) * ((v : ℝ) - (u : ℝ)) ^ (1 / 3 : ℝ) <
        |p (Fin.last i) v - p (Fin.last i) u|}
  have hGmeas : MeasurableSet G := by
    let K := {t : UnitTime | (t : ℝ) ∈ Icc (1 / 4 : ℝ) (1 - 1 / 4)}
    let g (p : Block i) (st : UnitTime × UnitTime) :=
      |p (Fin.last i) st.2 - p (Fin.last i) st.1| -
        18 * (Q + (2 * H + 2 * Q) / (1 / 4)) * |(st.2 : ℝ) - (st.1 : ℝ)| ^ (1 / 3 : ℝ)
    let J := {st : UnitTime × UnitTime | st.1 ∈ K ∧ st.2 ∈ K ∧ st.1 ≤ st.2}
    have hEq : G = {p | ∀ st ∈ J, g p st ≤ 0}ᶜ := by
      ext p
      simp only [G, J, K, mem_setOf_eq, mem_compl_iff, not_forall, not_le, g, sub_pos]
      constructor
      · rintro ⟨u, v, hu, huv, hv, h⟩
        exact ⟨(u, v), ⟨⟨hu, huv.le.trans hv⟩, ⟨hu.trans huv.le, hv⟩, huv.le⟩,
          by simpa only [abs_of_pos (sub_pos.mpr huv)] using h⟩
      · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, h⟩
        have hne : u ≠ v := by rintro rfl; simp at h
        have hlt : (u : ℝ) < (v : ℝ) := lt_of_le_of_ne huv (fun h' => hne (Subtype.ext h'))
        exact ⟨u, v, hu.1, hlt, hv.2, by simpa only [abs_of_pos (sub_pos.mpr hlt)] using h⟩
    have hC (p : Block i) : Continuous (g p) := by
      have ht : Continuous (fun st : UnitTime × UnitTime => |(st.2 : ℝ) - (st.1 : ℝ)|) :=
        ((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst)).abs
      exact ((((p (Fin.last i)).continuous.comp continuous_snd).sub
        ((p (Fin.last i)).continuous.comp continuous_fst)).abs).sub
          (continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp ht))
    have hM (st : UnitTime × UnitTime) : Measurable (fun p : Block i => g p st) :=
      (((bridgeBottom_eval_measurable i st.2).sub (bridgeBottom_eval_measurable i st.1)).abs).sub_const _
    rw [hEq]
    exact (measurableSet_forall_continuous_nonpos_on J g hC hM).compl
  let F : Set (Block i) := normalizeTopBlock a b 0 ⁻¹' G
  have hFmeas : MeasurableSet F := (continuous_normalizeTopBlock a b 0 i).measurable hGmeas
  let E := fixedWindowEnvelope i a b H
  have hEext : MeasurableSet[exteriorSigma 0 i a b] E := measurableSet_fixedWindowEnvelope_exterior i a b H
  let p_s := removeChordSlope i a b
  let q_s := removeChordIntercept i a b
  have hp : Measurable[exteriorSigma 0 i a b] p_s :=
    ((measurable_eval_exterior 0 i i a b a (by simp)).sub
      (measurable_eval_exterior 0 i i a b b (by simp))).div_const _
  have hq : Measurable[exteriorSigma 0 i a b] q_s :=
    (measurable_eval_exterior 0 i i a b a (by simp)).neg.sub (hp.mul_const a)
  let sample (L : Ensemble) := extractBlock a b 0 i (chordCentered i a b L)
  have hLaw := (hG.conditional_affineShift hab 0 i hp hq hFmeas).2 E hEext
  have hInner : ∀ᵐ L ∂(μ.restrict E),
      avoidanceBlockMeasure 1 a b 0 i (chordCentered i a b L) F ≤
        ENNReal.ofReal (C_H * Real.exp (5 * ((i + 1 : ℕ) : ℝ) - Q ^ 2 / 16)) := by
    filter_upwards [ae_restrict_of_ae (hG.2.2 a b 0 i hab).1, ae_restrict_of_ae hG.2.1,
      ae_restrict_mem (exteriorSigma_le 0 i a b _ hEext)] with L hAcc hO hIn
    obtain ⟨hLa, hLb⟩ := chordCentered_endpoints i hab L
    have hAcc' : 0 < blockBridgeMeasure 1 a b 0 i (chordCentered i a b L)
        {Z | AcceptsBlock a b 0 i (chordCentered i a b L) Z} := by
      simpa only [chordCentered, blockBridgeMeasure_acceptance_affineShift] using hAcc
    let x := normalizedEndpoint a b 0 a i (chordCentered i a b L)
    let y := normalizedEndpoint a b 0 b i (chordCentered i a b L)
    let f : UnitPath := ⟨fun t => chordCentered i a b L (i + 1) (physicalTime a b t) / σ, by fun_prop⟩
    have hx : x (Fin.last i) = 0 := by simp [x, normalizedEndpoint, hLa]
    have hy : y (Fin.last i) = 0 := by simp [y, normalizedEndpoint, hLb]
    have hfNorm : normalizedFloor a b 0 i (chordCentered i a b L) = fun t => (f t : EReal) := by
      funext t; simp [normalizedFloor, f, σ, D]
    have hfLe (t : UnitTime) : f t ≤ 2 * H := by
      have htIcc : physicalTime a b t ∈ Icc a b := by
        rw [physicalTime_apply]
        have h1 := mul_nonneg hDpos.le t.property.1
        have h2 := mul_le_of_le_one_right hDpos.le t.property.2
        constructor <;> dsimp only [D] at h1 h2 ⊢ <;> linarith only [h1, h2]
      have hFl : L (i + 1) (physicalTime a b t) ≤ H := hIn.2.2.2.2 _ htIcc
      have hθ0 : 0 ≤ (physicalTime a b t - a) / (b - a) :=
        div_nonneg (sub_nonneg.mpr htIcc.1) hDpos.le
      have hθ1 : (physicalTime a b t - a) / (b - a) ≤ 1 :=
        (div_le_one hDpos).mpr (sub_le_sub_right htIcc.2 a)
      have hChord : -H ≤ L i a + (physicalTime a b t - a) / (b - a) * (L i b - L i a) := by
        nlinarith only [mul_nonneg hθ0 (sub_nonneg.mpr hIn.2.2.2.1),
          mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hIn.2.2.1)]
      have hCent : chordCentered i a b L (i + 1) (physicalTime a b t) ≤ 2 * H := by
        rw [chordCentered_eval i (i + 1) hab]
        linarith only [hFl, hChord]
      change chordCentered i a b L (i + 1) (physicalTime a b t) / σ ≤ 2 * H
      exact (div_le_iff₀ hσPos).mpr (hCent.trans (le_mul_of_one_le_right (by positivity) hσ1))
    have hPos : 0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) := by
      rw [← hfNorm]; exact normalizedTopBridge_pos hab 0 i _ hAcc'
    rw [show avoidanceBlockMeasure 1 a b 0 i (chordCentered i a b L) F =
      avoidanceBlockMeasure 1 a b 0 i (chordCentered i a b L) (normalizeTopBlock a b 0 ⁻¹' G) from rfl,
      avoidanceBlockMeasure_normalized_preimage hab 0 i _ hGmeas, hfNorm,
      ← normalizedRestriction_apply_ratio _ _ hGmeas]
    exact hBridge i x y f hx hy (1 / 4) (2 * H) (by norm_num) (by norm_num) (by positivity) hfLe hPos Q hQ
  have hProb : μ (E ∩ sample ⁻¹' F) ≤
      ENNReal.ofReal (C_H * Real.exp (5 * ((i + 1 : ℕ) : ℝ) - Q ^ 2 / 16)) := by
    change μ (E ∩ sample ⁻¹' F) = _ at hLaw
    rw [hLaw]
    refine (lintegral_mono_ae hInner).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one
  have hSub : E ∩ {L : Ensemble | ∃ s ∈ I_in, ∃ t ∈ I_in,
        K_lin * |t - s| + K_hol * |t - s| ^ (1 / 3 : ℝ) < |L i t - L i s|} ⊆
      (E ∩ sample ⁻¹' F) ∪ {L | ¬ StrictlyOrdered L} := by
    rintro L ⟨hIn, s, hs, t, ht, hBad⟩
    by_cases hO : StrictlyOrdered L
    · left
      refine ⟨hIn, ?_⟩
      -- Endpoint heights of `L i` lie in `[-H, H]` since `L i ≤ L 0 ≤ H`.
      have hOrd : StrictAnti (fun r : ℕ => L r a) := strictAnti_nat_of_succ_lt fun r => hO r a
      have hOrdB : StrictAnti (fun r : ℕ => L r b) := strictAnti_nat_of_succ_lt fun r => hO r b
      have hLia : |L i a| ≤ H := abs_le.mpr ⟨hIn.2.2.1, (hOrd.antitone (Nat.zero_le i)).trans hIn.1⟩
      have hLib : |L i b| ≤ H := abs_le.mpr ⟨hIn.2.2.2.1, (hOrdB.antitone (Nat.zero_le i)).trans hIn.2.1⟩
      have hSlope : |L i b - L i a| / D ≤ K_lin := by
        apply div_le_div_of_nonneg_right _ hDpos.le
        have := abs_sub_le (L i b) 0 (L i a)
        simp only [sub_zero, zero_sub, abs_neg] at this
        linarith only [this, hLia, hLib]
      have hne : s ≠ t := by rintro rfl; simp at hBad
      have hMain (s₁ t₁ : ℝ) (hs₁ : s₁ ∈ I_in) (ht₁ : t₁ ∈ I_in) (hst : s₁ < t₁)
          (hB : K_lin * |t₁ - s₁| + K_hol * |t₁ - s₁| ^ (1 / 3 : ℝ) < |L i t₁ - L i s₁|) :
          sample L ∈ F := by
        have hsIcc : s₁ ∈ Icc a b := ⟨by linarith only [hs₁.1, hDpos], by linarith only [hs₁.2, hDpos]⟩
        have htIcc : t₁ ∈ Icc a b := ⟨by linarith only [ht₁.1, hDpos], by linarith only [ht₁.2, hDpos]⟩
        let u := unitTimeOfInterval a b hab ⟨s₁, hsIcc⟩
        let v := unitTimeOfInterval a b hab ⟨t₁, htIcc⟩
        have hu1 : (1 / 4 : ℝ) ≤ (u : ℝ) := by
          change 1 / 4 ≤ (s₁ - a) / D
          rw [le_div_iff₀ hDpos]; linarith only [hs₁.1]
        have hv1 : (v : ℝ) ≤ 1 - 1 / 4 := by
          change (t₁ - a) / D ≤ 1 - 1 / 4
          rw [div_le_iff₀ hDpos]; dsimp only [D]; linarith only [ht₁.2]
        have huv : (u : ℝ) < (v : ℝ) := by
          change (s₁ - a) / D < (t₁ - a) / D
          exact div_lt_div_of_pos_right (sub_lt_sub_right hst a) hDpos
        refine ⟨u, v, hu1, huv, hv1, ?_⟩
        -- Compare centered difference with uncentered difference minus chord!
        have hCentDiff : (chordCentered i a b L i t₁ - chordCentered i a b L i s₁) =
            (L i t₁ - L i s₁) - ((t₁ - s₁) / D) * (L i b - L i a) := by
          rw [chordCentered_eval i i hab, chordCentered_eval i i hab]
          dsimp only [D]; field_simp [hDpos.ne']; ring
        have hChordAbs : |((t₁ - s₁) / D) * (L i b - L i a)| ≤ K_lin * |t₁ - s₁| := by
          rw [abs_mul, abs_div, abs_of_pos hDpos]
          calc
            |t₁ - s₁| / D * |L i b - L i a| = (|L i b - L i a| / D) * |t₁ - s₁| := by ring
            _ ≤ K_lin * |t₁ - s₁| := mul_le_mul_of_nonneg_right hSlope (abs_nonneg _)
        have hTri : K_hol * |t₁ - s₁| ^ (1 / 3 : ℝ) < |chordCentered i a b L i t₁ - chordCentered i a b L i s₁| := by
          rw [hCentDiff]
          have h1 := abs_sub_abs_le_abs_sub (L i t₁ - L i s₁) (((t₁ - s₁) / D) * (L i b - L i a))
          linarith only [hB, hChordAbs, h1]
        have hDiffUV : (v : ℝ) - (u : ℝ) = (t₁ - s₁) / D := by
          change (t₁ - a) / D - (s₁ - a) / D = (t₁ - s₁) / D; ring
        have hPowLe : ((v : ℝ) - (u : ℝ)) ^ (1 / 3 : ℝ) ≤ |t₁ - s₁| ^ (1 / 3 : ℝ) := by
          rw [hDiffUV, abs_of_pos (sub_pos.mpr hst)]
          exact Real.rpow_le_rpow (div_nonneg (sub_pos.mpr hst).le hDpos.le)
            (div_le_self (sub_pos.mpr hst).le hD1) (by norm_num)
        have hEval : |normalizeTopBlock a b 0 (sample L) (Fin.last i) v -
            normalizeTopBlock a b 0 (sample L) (Fin.last i) u| =
            |chordCentered i a b L i t₁ - chordCentered i a b L i s₁| / σ := by
          simp only [normalizeTopBlock_apply, sub_zero, sample, extractBlock, zero_add, Fin.val_last,
            ContinuousMap.comp_apply, u, v, physicalTime_unitTimeOfInterval, ← sub_div, abs_div,
            abs_of_pos hσPos, σ, D]
        rw [hEval, lt_div_iff₀ hσPos]
        have hKhol : 18 * (Q + (2 * H + 2 * Q) / (1 / 4)) * ((v : ℝ) - (u : ℝ)) ^ (1 / 3 : ℝ) * σ ≤
            K_hol * |t₁ - s₁| ^ (1 / 3 : ℝ) := by
          dsimp only [K_hol, σ]
          have hPosCoeff : 0 ≤ Real.sqrt D * (18 * (Q + (2 * H + 2 * Q) / (1 / 4))) := by
            have : 0 ≤ Q := (zero_le_one.trans hQ₀).trans hQ
            positivity
          calc
            18 * (Q + (2 * H + 2 * Q) / (1 / 4)) * ((v : ℝ) - (u : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt D
              = Real.sqrt D * (18 * (Q + (2 * H + 2 * Q) / (1 / 4))) * ((v : ℝ) - (u : ℝ)) ^ (1 / 3 : ℝ) := by ring
            _ ≤ Real.sqrt D * (18 * (Q + (2 * H + 2 * Q) / (1 / 4))) * |t₁ - s₁| ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hPowLe hPosCoeff
        linarith only [hTri, hKhol]
      rcases lt_or_gt_of_ne hne with hst | hts
      · exact hMain s t hs ht hst hBad
      · exact hMain t s ht hs hts (by rwa [abs_sub_comm s t, abs_sub_comm (L i s) (L i t)])
    · exact Or.inr hO
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.mp hG.2.1, add_zero]
  exact hProb

/-! ### Part 4: Proposition 7.7 (`improvedMediumPosition_probability`) -/

/-- Definition 7.6 (`eventimproved`): the improved medium position event `IMP_n(A; B; C; n_max)`.
Uses 1-based paper ranks `i + 1 ∈ [⌈n / B⌉₊, n_max]` and `t ∈ [-A * n^(1/3), A * n^(1/3)]`. -/
def improvedMediumEvent (n : ℕ) (A B C : ℝ) (n_max : ℕ) : Set Ensemble :=
  {L | ∀ i : ℕ, ⌈(n : ℝ) / B⌉₊ ≤ i + 1 → i + 1 ≤ n_max →
    ∀ t ∈ onScaleInterval n A,
      C⁻¹ * onScaleTime n ^ 2 - C * onScaleRankHeight i ≤ L i t ∧
      L i t ≤ C * onScaleTime n ^ 2 - C⁻¹ * onScaleRankHeight i}

private theorem poly_mul_exp_neg_log_sq_eventually {c : ℝ} (hc : 0 < c) (K : ℝ) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      K * (n : ℝ) ^ P * Real.exp (-c * (Real.log (n : ℝ)) ^ 2) ≤
        Real.exp (-(c / 2) * (Real.log (n : ℝ)) ^ 2) := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let R := max 1 (2 * ((P : ℝ) + |K| + 1) / c)
  filter_upwards [hLog.eventually_ge_atTop R, eventually_ge_atTop 3] with n hn hn3
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL1 : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hn
  have hL2 : 2 * ((P : ℝ) + |K| + 1) / c ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hn
  have hKLe : K ≤ Real.exp (|K|) := (le_abs_self K).trans (by linarith only [Real.add_one_le_exp |K|])
  have hNP : (n : ℝ) ^ P = Real.exp ((P : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hnPos, mul_comm]
  have hProd : K * (n : ℝ) ^ P * Real.exp (-c * (Real.log (n : ℝ)) ^ 2) ≤
      Real.exp (|K| + (P : ℝ) * Real.log (n : ℝ) - c * (Real.log (n : ℝ)) ^ 2) := by
    rw [hNP, sub_eq_add_neg, ← neg_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKLe (Real.exp_pos _).le) (Real.exp_pos _).le
  refine hProd.trans (Real.exp_le_exp.mpr ?_)
  have hMul := (div_le_iff₀ hc).mp hL2
  have hSq : ((P : ℝ) + |K| + 1) * Real.log (n : ℝ) ≤ (c / 2) * (Real.log (n : ℝ)) ^ 2 := by
    nlinarith only [hMul, hL1]
  have hKLog : |K| ≤ |K| * Real.log (n : ℝ) := le_mul_of_one_le_right (abs_nonneg K) hL1
  nlinarith only [hSq, hKLog, hL1]

/-- Proposition 7.7 (`probabilityimproved`): for any `b ∈ (0, 1/4)`, `A ≥ 3`, `B ≥ 3`, and
polynomial outer exponent `P ≥ 1`, there exist `C₁ > B`, **`C₂ > 1` independent of `P`**,
and `c > 0` such that `IMP_n(A; B; C₂; n_max)` holds outside failure `c⁻¹ exp(-c (log n)^2)`
uniformly over all outer scales `M, n_max ≤ n^P` with `2 * n_max ≤ M` and `n_max^4 ≤ M^(1/3)`. -/
theorem improvedMediumPosition_probability {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ)
    {A B b : ℝ} (hA : 3 ≤ A) (hB : 3 ≤ B) (hb : b ∈ Ioo (0 : ℝ) (1 / 4))
    (P : ℕ) (hP : 1 ≤ P) :
    ∃ (C₁ C₂ c : ℝ), B < C₁ ∧ 1 < C₂ ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (M n_max : ℕ),
          n_max ≤ n ^ P → M ≤ n ^ P → 2 * n_max ≤ M →
          (n_max : ℝ) ^ 4 ≤ onScaleTime M →
          μ ((improvedMediumEvent n A B C₂ n_max)ᶜ ∩
             topEvent (B * onScaleTime M ^ 2) (onScaleEndpoints M C₁) ∩
             mediumEvent (M - 1) (-B * onScaleTime M ^ 2) (B * onScaleTime M ^ 2) (onScaleEndpoints M C₁) ∩
             topEvent (b * onScaleTime n ^ 2) (onScaleInterval n (2 * A)) ∩
             mediumEvent (⌈(n : ℝ) / (4 * B)⌉₊ - 1) (2 * b * onScaleTime n ^ 2) (B * onScaleTime n ^ 2)
               (onScaleInterval n A)) ≤
            ENNReal.ofReal (c⁻¹ * Real.exp (-c * (Real.log (n : ℝ)) ^ 2)) := by
  -- 1. Extract unconditional Proposition 7.2 (`HasGapEstimates`) at parameter `B`.
  have hGapAll : HasGapEstimates μ :=
    hasGapEstimates_of_noWall hG hasLowerWallGapCoupling
      (hasSharpenedNoWallGapEstimates_of_smallSupportDyson hasSmallSupportDysonGapBounds)
  obtain ⟨c_gap, hcGapPos, C₁, hC₁gtB, C₃, hC₃gt1, hGapBound⟩ := hGapAll B (by linarith only [hB])
  have hApos : 0 < A := by linarith only [hA]
  have hBpos : 0 < B := by linarith only [hB]
  have hbPos : 0 < b := hb.1
  have hC₃pos : 0 < C₃ := zero_lt_one.trans hC₃gt1
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  -- 2. Extract small-width packedness constants at slope `b`.
  obtain ⟨a, c_sm, ξ, haPos, hcSmPos, hξPos, _, hSmallDyson⟩ := dysonGapFailProb_of_smallWidth hb.1
  -- 3. Extract fixed-window coarse Hölder constants.
  obtain ⟨Q₀, hQ₀, C_H, hCHPos, hHolderWin⟩ := curve_coarse_holder_on_window hG
  -- 4. Choose `C₂` depending ONLY on `(A, b, B)` (through `C₃(B)` and `c_sm(b)`).
  let C₂ : ℝ := max (max (2 * ((A ^ 2 + 1) * B ^ (2 / 3 : ℝ) + 2 * C₃) + B + 2) (4 / c_sm + 4)) 4
  have hC₂gt1 : 1 < C₂ := by dsimp only [C₂]; linarith only [le_max_right (max (2 * ((A ^ 2 + 1) * B ^ (2 / 3 : ℝ) + 2 * C₃) + B + 2) (4 / c_sm + 4)) 4]
  have hC₂pos : 0 < C₂ := zero_lt_one.trans hC₂gt1
  have hC₂low : 2 * ((A ^ 2 + 1) * B ^ (2 / 3 : ℝ) + 2 * C₃) + B + 2 ≤ C₂ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC₂up : 4 / c_sm + 4 ≤ C₂ := (le_max_right _ _).trans (le_max_left _ _)
  -- 5. Choose final rate constant `c > 0`.
  let c₀ : ℝ := min (min c_gap (ξ / 8)) (1 / 2)
  have hc₀Pos : 0 < c₀ := lt_min (lt_min hcGapPos (by positivity)) (by norm_num)
  let c : ℝ := min (c₀ / 4) (1 / 16)
  have hcPos : 0 < c := lt_min (by positivity) (by norm_num)
  refine ⟨C₁, C₂, c, hC₁gtB, hC₂gt1, hcPos, ?_⟩
  -- 6. Eventual threshold conditions on `n`.
  have hLogAtTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLog25 := (isLittleO_log_rpow_rpow_atTop (s := 1 / 12) 25 (by norm_num)).bound
    (show 0 < (1 / (100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹))) by positivity)
  have hLog20 := (isLittleO_log_rpow_rpow_atTop (s := 1 / 12) 20 (by norm_num)).bound
    (show 0 < (b / (40 * ((P : ℝ) + 1) ^ 20)) by positivity)
  have hHolderDecay : Tendsto (fun n : ℕ =>
      (4 * A ^ 2 + C₃ + 2) * (n : ℝ) ^ P * (2 * A * (n : ℝ) ^ (-(4 * P + 5 : ℝ))) +
      4 * A * (n : ℝ) * 18 * ((Q₀ + 20) * (n : ℝ) ^ P +
        (2 * (4 * A ^ 2 + C₃ + 2) * (n : ℝ) ^ P + 2 * (Q₀ + 20) * (n : ℝ) ^ P) / (1 / 4)) *
        (2 * A * (n : ℝ) ^ (-(4 * P + 5 : ℝ))) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    -- Both terms are `O(n^(-1/3)) → 0` since `4 P + 5 ≥ 3 (P + 1) + 2`.
    have hNeg1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    let K₁ := (4 * A ^ 2 + C₃ + 2) * (2 * A)
    let K₂ := 4 * A * 18 * ((Q₀ + 20) + (2 * (4 * A ^ 2 + C₃ + 2) + 2 * (Q₀ + 20)) / (1 / 4)) * (2 * A) ^ (1 / 3 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (by simpa only [mul_zero] using hNeg1.const_mul (K₁ + K₂))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hnPos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
    have hT1 : (4 * A ^ 2 + C₃ + 2) * (n : ℝ) ^ P * (2 * A * (n : ℝ) ^ (-(4 * P + 5 : ℝ))) ≤
        K₁ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hExp : (n : ℝ) ^ P * (n : ℝ) ^ (-(4 * P + 5 : ℝ)) = (n : ℝ) ^ (-(3 * (P : ℝ) + 5)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hnPos]; congr 1; ring
      have hLe : (n : ℝ) ^ (-(3 * (P : ℝ) + 5)) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [Nat.cast_nonneg (α := ℝ) P])
      calc
        _ = K₁ * ((n : ℝ) ^ P * (n : ℝ) ^ (-(4 * P + 5 : ℝ))) := by dsimp only [K₁]; ring
        _ = K₁ * (n : ℝ) ^ (-(3 * (P : ℝ) + 5)) := by rw [hExp]
        _ ≤ K₁ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hLe (by dsimp only [K₁]; positivity)
    have hT2 : 4 * A * (n : ℝ) * 18 * ((Q₀ + 20) * (n : ℝ) ^ P +
        (2 * (4 * A ^ 2 + C₃ + 2) * (n : ℝ) ^ P + 2 * (Q₀ + 20) * (n : ℝ) ^ P) / (1 / 4)) *
        (2 * A * (n : ℝ) ^ (-(4 * P + 5 : ℝ))) ^ (1 / 3 : ℝ) ≤ K₂ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hnPos.le _),
        ← Real.rpow_mul hnPos.le]
      have hExp : (n : ℝ) * (n : ℝ) ^ P * (n : ℝ) ^ (-(4 * (P : ℝ) + 5) * (1 / 3 : ℝ)) =
          (n : ℝ) ^ (-(P : ℝ) / 3 - 2 / 3) := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_natCast (n : ℝ) P, ← Real.rpow_add hnPos, ← Real.rpow_add hnPos]
        congr 1; ring
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      have hLe : (n : ℝ) ^ (-(P : ℝ) / 3 - 2 / 3) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hP1])
      calc
        _ = K₂ * ((n : ℝ) * (n : ℝ) ^ P * (n : ℝ) ^ (-(4 * (P : ℝ) + 5) * (1 / 3 : ℝ))) := by
          dsimp only [K₂]; ring
        _ = K₂ * (n : ℝ) ^ (-(P : ℝ) / 3 - 2 / 3) := by rw [hExp]
        _ ≤ K₂ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hLe (by dsimp only [K₂]; positivity)
    linarith only [hT1, hT2]
  have hSmallShift : Tendsto (fun n : ℕ => 32 * a * ((n : ℝ) / B) ^ (-(4 / 3 : ℝ))) atTop (𝓝 0) := by
    have hDiv : Tendsto (fun n : ℕ => (n : ℝ) / B) atTop atTop :=
      Tendsto.atTop_div_const (by positivity) tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp hDiv).const_mul (32 * a)
  have hWinRatio : Tendsto (fun n : ℕ =>
      (A * (n : ℝ) ^ (1 / 3 : ℝ) + 2 * a * ((n : ℝ) / B) ^ (1 / 3 : ℝ)) / (((n : ℝ) / B) ^ 4 / 2)) atTop (𝓝 0) := by
    have hNeg : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(11 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 3)).comp tendsto_natCast_atTop_atTop
    let K := (2 * B ^ 4) * (A + 2 * a)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (by simpa only [mul_zero] using hNeg.const_mul K)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hB1 : 1 ≤ B := by linarith only [hB]
    have hDivLe : ((n : ℝ) / B) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (div_le_self hnPos.le hB1) (by norm_num)
    have hEq : (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ 4 = (n : ℝ) ^ (-(11 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_sub hnPos]; norm_num
    have hDen : ((n : ℝ) / B) ^ 4 / 2 = (n : ℝ) ^ 4 / (2 * B ^ 4) := by rw [div_pow]; ring
    rw [hDen, div_div_eq_mul_div, ← hEq]
    have hNum : A * (n : ℝ) ^ (1 / 3 : ℝ) + 2 * a * ((n : ℝ) / B) ^ (1 / 3 : ℝ) ≤
        (A + 2 * a) * (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith only [hDivLe, haPos]
    calc
      (A * (n : ℝ) ^ (1 / 3 : ℝ) + 2 * a * ((n : ℝ) / B) ^ (1 / 3 : ℝ)) * (2 * B ^ 4) / (n : ℝ) ^ 4
        ≤ ((A + 2 * a) * (n : ℝ) ^ (1 / 3 : ℝ)) * (2 * B ^ 4) / (n : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNum (by positivity)) (by positivity)
      _ = K * ((n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ 4) := by dsimp only [K]; ring
  filter_upwards [
    eventually_ge_atTop (max 100 (⌈12 * B + Q₀ + 4 * A⌉₊)),
    hLogAtTop.eventually_ge_atTop (max (2 * Real.log B) 4),
    tendsto_natCast_atTop_atTop.eventually hLog25,
    tendsto_natCast_atTop_atTop.eventually hLog20,
    hHolderDecay.eventually (gt_mem_nhds (show 0 < (c_sm / 4) * B ^ (-(2 / 3 : ℝ)) by positivity)),
    hSmallShift.eventually (gt_mem_nhds hb.1),
    hWinRatio.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    poly_mul_exp_neg_log_sq_eventually hc₀Pos (c_gap⁻¹ + 2 * C_H + 8 * Real.sqrt ξ⁻¹) (5 * P + 8)
  ] with n hnBig hLogBig hL25 hL20 hHoldSm hShiftSm hWinSm hRateAbs
  intro M n_max hnMaxLe hMLe h2nMax hNmax4
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hnBig
  have hnB12 : 12 * B + Q₀ + 4 * A ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hnBig)
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hS : 0 < onScaleTime n := onScaleTime_pos (by omega)
  have hS1 : 1 ≤ onScaleTime n := Real.one_le_rpow hn1 (by norm_num)
  have hLogB : 2 * Real.log B ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hLogBig
  have hLog4 : 4 ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hLogBig
  -- Trivial case: if `n_max < ⌈n / B⌉₊`, `improvedMediumEvent` is `univ`!
  by_cases hEmpty : n_max < ⌈(n : ℝ) / B⌉₊
  · have hUniv : improvedMediumEvent n A B C₂ n_max = univ := by
      ext L; simp only [improvedMediumEvent, mem_setOf_eq, mem_univ, iff_true]; intro i h1 h2; omega
    simp [hUniv]
  push_neg at hEmpty
  have hMPos : 0 < M := by
    have hCeilPos : 0 < ⌈(n : ℝ) / B⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  have hNmaxPos : 0 < n_max := by
    have hCeilPos : 0 < ⌈(n : ℝ) / B⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  have hNmaxGe : (n : ℝ) / B ≤ (n_max : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hEmpty)
  -- Key log bounds from `hL25` and `hL20`.
  have hLogM25 : (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 ≤ (n : ℝ) ^ (1 / 12 : ℝ) / (100 * B * (1 + C₃ + b⁻¹)) := by
    by_cases hM2 : M / 2 = 0
    · rw [hM2]; simp; positivity
    · have hM2Pos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M / 2 by omega)
      have hM2Le : ((M / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ P :=
        (by exact_mod_cast Nat.div_le_self M 2 : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ)).trans (by exact_mod_cast hMLe)
      have hLogLe : Real.log ((M / 2 : ℕ) : ℝ) ≤ (P : ℝ) * Real.log (n : ℝ) := by
        calc
          Real.log ((M / 2 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ P) := Real.log_le_log hM2Pos hM2Le
          _ = (P : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) P
      have hL25' : (Real.log (n : ℝ)) ^ 25 ≤
          (1 / (100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹))) * (n : ℝ) ^ (1 / 12 : ℝ) := by
        change ‖Real.log (n : ℝ) ^ (25 : ℝ)‖ ≤ _ at hL25
        rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn1) _),
          Real.norm_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hL25
        exact hL25
      have hPowLe : (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 ≤ ((P : ℝ) + 1) ^ 25 * (Real.log (n : ℝ)) ^ 25 := by
        have h1 : 0 ≤ Real.log ((M / 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M / 2 by omega))
        have h2 : Real.log ((M / 2 : ℕ) : ℝ) ≤ ((P : ℝ) + 1) * Real.log (n : ℝ) := by
          nlinarith only [hLogLe, hLog4]
        calc
          _ ≤ (((P : ℝ) + 1) * Real.log (n : ℝ)) ^ 25 := pow_le_pow_left₀ h1 h2 25
          _ = ((P : ℝ) + 1) ^ 25 * (Real.log (n : ℝ)) ^ 25 := mul_pow _ _ _
      refine hPowLe.trans ((mul_le_mul_of_nonneg_left hL25' (by positivity)).trans_eq ?_)
      have hPne : ((P : ℝ) + 1) ^ 25 ≠ 0 := by positivity
      field_simp [hPne]
  have hLogJ20 : ∀ j : ℕ, 1 ≤ j → j ≤ n_max →
      (Real.log (j : ℝ)) ^ 20 ≤ (b / 40) * (n : ℝ) ^ (1 / 12 : ℝ) := by
    intro j hj1 hjLe
    have hjPos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hjLeN : (j : ℝ) ≤ (n : ℝ) ^ P := by exact_mod_cast hjLe.trans hnMaxLe
    have hLogLe : Real.log (j : ℝ) ≤ ((P : ℝ) + 1) * Real.log (n : ℝ) := by
      have := (Real.log_le_log hjPos hjLeN).trans_eq (Real.log_pow (n : ℝ) P)
      nlinarith only [this, hLog4]
    have hL20' : (Real.log (n : ℝ)) ^ 20 ≤ (b / (40 * ((P : ℝ) + 1) ^ 20)) * (n : ℝ) ^ (1 / 12 : ℝ) := by
      change ‖Real.log (n : ℝ) ^ (20 : ℝ)‖ ≤ _ at hL20
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn1) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hL20
      exact hL20
    have hPow : (Real.log (j : ℝ)) ^ 20 ≤ ((P : ℝ) + 1) ^ 20 * (Real.log (n : ℝ)) ^ 20 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hj1)) hLogLe 20
    refine hPow.trans ((mul_le_mul_of_nonneg_left hL20' (by positivity)).trans_eq ?_)
    have hPne : ((P : ℝ) + 1) ^ 20 ≠ 0 := by positivity
    field_simp [hPne]
  -- Define shorthand for the conditioning events.
  let E₁ := topEvent (B * onScaleTime M ^ 2) (onScaleEndpoints M C₁) ∩
    mediumEvent (M - 1) (-B * onScaleTime M ^ 2) (B * onScaleTime M ^ 2) (onScaleEndpoints M C₁)
  let E₂ := topEvent (b * onScaleTime n ^ 2) (onScaleInterval n (2 * A))
  let i_med := ⌈(n : ℝ) / (4 * B)⌉₊ - 1
  let E₃ := mediumEvent i_med (2 * b * onScaleTime n ^ 2) (B * onScaleTime n ^ 2) (onScaleInterval n A)
  let E₄ := onScaleGapEvent (M / 2) (onScaleInterval M (C₁ / 2)) C₃
  -- Bound 1: `μ (E₁ ∩ E₄ᶜ)` via `hGapBound`.
  have hE₄Fail : μ (E₁ ∩ E₄ᶜ) ≤ ENNReal.ofReal (c_gap⁻¹ * Real.exp (-c_gap * (Real.log (n : ℝ)) ^ 2)) := by
    have h1 := hGapBound (M - 1)
    have hMeq : M - 1 + 1 = M := by omega
    rw [hMeq] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)))
    have hMgeN : (n : ℝ) ≤ (M : ℝ) := by
      have hB2 : B ^ 2 ≤ (n : ℝ) := by
        have hExp := Real.exp_le_exp.mpr hLogB
        rw [Real.exp_log hnPos, show 2 * Real.log B = Real.log (B ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (by positivity : (0 : ℝ) < B ^ 2)] at hExp
        exact hExp
      have hNmaxGtB : B ≤ (n_max : ℝ) := by
        have h1 : B ≤ (n : ℝ) / B := (le_div_iff₀ hBpos).mpr (by nlinarith only [hB2])
        exact h1.trans hNmaxGe
      have hM3 : (n : ℝ) ≤ (n_max : ℝ) ^ 4 := by
        calc
          (n : ℝ) = ((n : ℝ) / B) * B := by field_simp [hBpos.ne']
          _ ≤ (n_max : ℝ) * (n_max : ℝ) := mul_le_mul hNmaxGe hNmaxGtB (by positivity) (by positivity)
          _ = (n_max : ℝ) ^ 2 := by ring
          _ ≤ (n_max : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hB, hNmaxGtB]) (by decide)
      have hMgeT : onScaleTime M ≤ (M : ℝ) := by
        simpa only [onScaleTime, Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hMPos : (1 : ℝ) ≤ (M : ℝ)) (by norm_num : (1 / 3 : ℝ) ≤ 1)
      exact hM3.trans (hNmax4.trans hMgeT)
    have hLogLe : Real.log (n : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log hnPos hMgeN
    have hSqLe : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hn1) hLogLe 2
    nlinarith only [hSqLe, hcGapPos]
  -- Useful derived geometric fact: `B^2 ≤ n` from `hLogB`!
  have hB2LeN : B ^ 2 ≤ (n : ℝ) := by
    have hExp := Real.exp_le_exp.mpr hLogB
    rw [Real.exp_log hnPos, show 2 * Real.log B = Real.log (B ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (by positivity : (0 : ℝ) < B ^ 2)] at hExp
    exact hExp
  -- On `E₂ ∩ E₄`, verify time-window inclusion `onScaleInterval n (2 * A) ⊆ onScaleInterval M (C₁ / 2)`.
  have hWinInM : onScaleInterval n (2 * A) ⊆ onScaleInterval M (C₁ / 2) := by
    intro t ht
    have hC₁half : 1 ≤ C₁ / 2 := by linarith only [hB, hC₁gtB]
    have h2AS : 2 * A * onScaleTime n ≤ (n_max : ℝ) ^ 4 := by
      have hSLe : onScaleTime n ≤ (n : ℝ) := by
        simpa only [onScaleTime, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
      have h2AN : 2 * A * onScaleTime n ≤ (n : ℝ) ^ 2 := by
        have h2A : 2 * A ≤ (n : ℝ) := by linarith only [hnB12, hB, hQ₀, hA]
        nlinarith only [h2A, hSLe, hS, hnPos]
      have hNleNmax2 : (n : ℝ) ≤ (n_max : ℝ) ^ 2 := by
        have hBLe : B ≤ (n : ℝ) / B := (le_div_iff₀ (by positivity : (0 : ℝ) < B)).mpr (by nlinarith only [hB2LeN])
        calc
          (n : ℝ) = ((n : ℝ) / B) * B := by field_simp [(by linarith only [hB] : B ≠ 0)]
          _ ≤ (n_max : ℝ) * (n_max : ℝ) := mul_le_mul hNmaxGe (hBLe.trans hNmaxGe) (by positivity) (by positivity)
          _ = (n_max : ℝ) ^ 2 := by ring
      calc
        2 * A * onScaleTime n ≤ (n : ℝ) ^ 2 := h2AN
        _ ≤ ((n_max : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hnPos.le hNleNmax2 2
        _ = (n_max : ℝ) ^ 4 := by ring
    have hLe : 2 * A * onScaleTime n ≤ (C₁ / 2) * onScaleTime M :=
      h2AS.trans (hNmax4.trans (le_mul_of_one_le_left (onScaleTime_pos hMPos).le hC₁half))
    exact ⟨by linarith only [ht.1, hLe], by linarith only [ht.2, hLe]⟩
  -- Deterministic lower bound of `IMP` on `E₂ ∩ E₄`!
  have hLowerDet : ∀ L ∈ E₂ ∩ E₄,
      ∀ i : ℕ, ⌈(n : ℝ) / B⌉₊ ≤ i + 1 → i + 1 ≤ n_max → ∀ t ∈ onScaleInterval n A,
        C₂⁻¹ * onScaleTime n ^ 2 - C₂ * onScaleRankHeight i ≤ L i t := by
    rintro L ⟨hL2, hL4⟩ i hiLo hiHi t ht
    have ht2A : t ∈ onScaleInterval n (2 * A) :=
      ⟨by linarith only [ht.1, mul_pos (by linarith only [hA] : (0 : ℝ) < A) hS],
       by linarith only [ht.2, mul_pos (by linarith only [hA] : (0 : ℝ) < A) hS]⟩
    have hTop := (abs_le.mp ((mem_topEvent.mp hL2) t ht2A)).1
    simp only [parabolicResidual, zero_mul, sub_zero] at hTop
    have htSq : t ^ 2 / Real.sqrt 2 ≤ A ^ 2 * onScaleTime n ^ 2 := by
      have h1 : |t| ≤ A * onScaleTime n := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
      have h2 : t ^ 2 ≤ (A * onScaleTime n) ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) h1 2
      have hSq2 : 1 ≤ Real.sqrt 2 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
      exact (div_le_self (sq_nonneg t) hSq2).trans (by nlinarith only [h2])
    have hL0 : -(A ^ 2 + 1) * onScaleTime n ^ 2 ≤ L 0 t := by
      nlinarith only [hTop, htSq, hb.2, sq_nonneg (onScaleTime n)]
    have hGap : L 0 t - L i t ≤ 2 * C₃ * onScaleRankHeight i := by
      by_cases hi0 : i = 0
      · subst hi0; simp only [sub_self]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      · have hG4 := hL4 0 i (Nat.pos_of_ne_zero hi0) (by omega) t (hWinInM ht2A)
        unfold gapAllowance at hG4
        simp only [onScaleInverseRank, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hG4
        have hRankGe : (n : ℝ) ^ (2 / 3 : ℝ) / B ^ (2 / 3 : ℝ) ≤ onScaleRankHeight i := by
          unfold onScaleRankHeight
          rw [← Real.div_rpow hnPos.le (by positivity : (0 : ℝ) ≤ B)]
          exact Real.rpow_le_rpow (by positivity)
            ((Nat.le_ceil _).trans (by exact_mod_cast hiLo)) (by norm_num)
        have hLogLeRank : (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 ≤ C₃ * onScaleRankHeight i := by
          have hB23 : B ^ (2 / 3 : ℝ) ≤ B := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hB]) (by norm_num : (2 / 3 : ℝ) ≤ 1)
          have hN12 : (n : ℝ) ^ (1 / 12 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          have h1 : (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 ≤ (n : ℝ) ^ (2 / 3 : ℝ) / B := by
            refine hLogM25.trans ?_
            have hDen : B ≤ 100 * B * (1 + C₃ + b⁻¹) := by
              have : 1 ≤ 1 + C₃ + b⁻¹ := by linarith only [hC₃gt1, inv_pos.mpr hb.1]
              nlinarith only [this, hB]
            exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen).trans
              (div_le_div_of_nonneg_right hN12 (by positivity))
          have h2 : (n : ℝ) ^ (2 / 3 : ℝ) / B ≤ onScaleRankHeight i :=
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hB23).trans hRankGe
          nlinarith only [h1, h2, hC₃gt1, show 0 ≤ onScaleRankHeight i from Real.rpow_nonneg (by positivity) _]
        have hR0 : 0 ≤ onScaleRankHeight 0 := Real.rpow_nonneg (by positivity) _
        nlinarith only [hG4, hLogLeRank, hR0, hC₃gt1]
    have hS2Le : onScaleTime n ^ 2 ≤ B ^ (2 / 3 : ℝ) * onScaleRankHeight i := by
      rw [onScaleTime_sq, onScaleRankHeight, ← Real.mul_rpow (by positivity) (by positivity)]
      apply Real.rpow_le_rpow hnPos.le _ (by norm_num)
      have h1 : (n : ℝ) / B ≤ ((i : ℝ) + 1) := (Nat.le_ceil _).trans (by exact_mod_cast hiLo)
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < B)).mp h1
      linarith only [this]
    have hLi : -((A ^ 2 + 1) * B ^ (2 / 3 : ℝ) + 2 * C₃) * onScaleRankHeight i ≤ L i t := by
      nlinarith only [hL0, hGap, hS2Le, show 0 ≤ A ^ 2 + 1 by positivity]
    have hInvTerm : C₂⁻¹ * onScaleTime n ^ 2 ≤ onScaleRankHeight i := by
      have hB23Le : B ^ (2 / 3 : ℝ) ≤ B := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hB]) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      have hC₂inv : C₂⁻¹ * B ≤ 1 := by
        rw [inv_mul_le_iff₀ hC₂pos]; linarith only [hC₂low, hC₃gt1, show 0 ≤ (A ^ 2 + 1) * B ^ (2 / 3 : ℝ) by positivity]
      have hRankNN : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
      calc
        C₂⁻¹ * onScaleTime n ^ 2 ≤ C₂⁻¹ * (B * onScaleRankHeight i) :=
          mul_le_mul_of_nonneg_left (hS2Le.trans (mul_le_mul_of_nonneg_right hB23Le hRankNN)) (inv_nonneg.mpr hC₂pos.le)
        _ = (C₂⁻¹ * B) * onScaleRankHeight i := by ring
        _ ≤ 1 * onScaleRankHeight i := mul_le_mul_of_nonneg_right hC₂inv hRankNN
        _ = onScaleRankHeight i := one_mul _
    have hRankNN : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
    nlinarith only [hLi, hInvTerm, hC₂low, hRankNN, hB, hC₃gt1, show 0 ≤ (A ^ 2 + 1) * B ^ (2 / 3 : ℝ) by positivity]
  -- Now set up the fixed-window coarse Hölder + deterministic grid ping-pong for the UPPER bound!
  let a_w : ℝ := -(2 * A) * onScaleTime n
  let b_w : ℝ := (2 * A) * onScaleTime n
  let D_w : ℝ := b_w - a_w
  have hDwEq : D_w = 4 * A * onScaleTime n := by dsimp only [D_w, a_w, b_w]; ring
  have hDw1 : 1 ≤ D_w := by rw [hDwEq]; nlinarith only [hA, hS1]
  have hIinEq : Icc (a_w + D_w / 4) (b_w - D_w / 4) = onScaleInterval n A := by
    unfold onScaleInterval; congr 1 <;> dsimp only [D_w, a_w, b_w] <;> ring
  let H_env : ℝ := (4 * A ^ 2 + C₃ + 2) * (n : ℝ) ^ P
  have hHenv1 : 1 ≤ H_env := by
    have : 1 ≤ (n : ℝ) ^ P := one_le_pow₀ hn1
    dsimp only [H_env]; nlinarith only [this, hA, hC₃gt1]
  -- Every `i < n_max` satisfies `fixedWindowEnvelope i a_w b_w H_env` on `E₂ ∩ E₄ ∩ {StrictlyOrdered}`.
  have hEnvSub : ∀ L ∈ E₂ ∩ E₄, StrictlyOrdered L → ∀ i < n_max, L ∈ fixedWindowEnvelope i a_w b_w H_env := by
    rintro L ⟨hL2, hL4⟩ hO i hi
    have hEndIn (t : ℝ) (ht : t ∈ Icc a_w b_w) : t ∈ onScaleInterval n (2 * A) := ht
    have hL0Upper (t : ℝ) (ht : t ∈ Icc a_w b_w) : L 0 t ≤ H_env := by
      have hTop := (abs_le.mp ((mem_topEvent.mp hL2) t (hEndIn t ht))).2
      simp only [parabolicResidual, zero_mul, sub_zero] at hTop
      have hS2Le : onScaleTime n ^ 2 ≤ (n : ℝ) ^ P := by
        rw [onScaleTime_sq]
        exact (Real.rpow_le_rpow_of_exponent_le hn1 (show (2 / 3 : ℝ) ≤ (P : ℝ) by
          linarith only [hP1])).trans_eq (Real.rpow_natCast _ _)
      have hSqNN : 0 ≤ t ^ 2 / Real.sqrt 2 := by positivity
      dsimp only [H_env]
      nlinarith only [hTop, hS2Le, hSqNN, hb.2, hA, hC₃gt1, one_le_pow₀ hn1 (n := P)]
    have hLiLower (t : ℝ) (ht : t ∈ Icc a_w b_w) : -H_env ≤ L i t := by
      have hTop := (abs_le.mp ((mem_topEvent.mp hL2) t (hEndIn t ht))).1
      simp only [parabolicResidual, zero_mul, sub_zero] at hTop
      have hAbsT : |t| ≤ 2 * A * onScaleTime n := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
      have hTsq : t ^ 2 / Real.sqrt 2 ≤ 4 * A ^ 2 * onScaleTime n ^ 2 := by
        have h1 : t ^ 2 ≤ (2 * A * onScaleTime n) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) hAbsT 2
        have hSq2 : 1 ≤ Real.sqrt 2 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
        exact (div_le_self (sq_nonneg t) hSq2).trans (by nlinarith only [h1])
      have hS2Le : onScaleTime n ^ 2 ≤ (n : ℝ) ^ P := by
        rw [onScaleTime_sq]
        exact (Real.rpow_le_rpow_of_exponent_le hn1 (show (2 / 3 : ℝ) ≤ (P : ℝ) by
          linarith only [hP1])).trans_eq (Real.rpow_natCast _ _)
      have hGapI : L 0 t - L i t ≤ (C₃ + 1) * (n : ℝ) ^ P := by
        by_cases hi0 : i = 0
        · subst hi0; simp only [sub_self]; positivity
        · have hG4 := hL4 0 i (Nat.pos_of_ne_zero hi0) (by omega) t (hWinInM (hEndIn t ht))
          unfold gapAllowance at hG4
          simp only [onScaleInverseRank, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hG4
          have hRankLe : onScaleRankHeight i ≤ (n : ℝ) ^ P := by
            unfold onScaleRankHeight
            have hiLe : ((i : ℝ) + 1) ≤ (n : ℝ) ^ P := by exact_mod_cast (show i + 1 ≤ n ^ P by omega)
            have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) i]
            exact (Real.rpow_le_rpow_of_exponent_le hi1 (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans (by simpa only [Real.rpow_one] using hiLe)
          have hLogLe : (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 ≤ (n : ℝ) ^ P := by
            refine hLogM25.trans ?_
            have hDen : 1 ≤ 100 * B * (1 + C₃ + b⁻¹) := by nlinarith only [hB, hC₃gt1, inv_pos.mpr hb.1]
            exact (div_le_self (by positivity) hDen).trans
              ((Real.rpow_le_rpow_of_exponent_le hn1 (show (1 / 12 : ℝ) ≤ (P : ℝ) by
                linarith only [hP1])).trans_eq (Real.rpow_natCast _ _))
          have hR0 : 0 ≤ onScaleRankHeight 0 := Real.rpow_nonneg (by positivity) _
          nlinarith only [hG4, hRankLe, hLogLe, hR0, hC₃gt1]
      dsimp only [H_env]
      nlinarith only [hTop, hTsq, hS2Le, hGapI, hb.2, sq_nonneg (onScaleTime n), one_le_pow₀ hn1 (n := P)]
    have haIn : a_w ∈ Icc a_w b_w := ⟨le_rfl, by linarith only [hDw1]⟩
    have hbIn : b_w ∈ Icc a_w b_w := ⟨by linarith only [hDw1], le_rfl⟩
    refine ⟨hL0Upper a_w haIn, hL0Upper b_w hbIn, hLiLower a_w haIn, hLiLower b_w hbIn, fun t ht => ?_⟩
    have hOrd := strictAnti_nat_of_succ_lt (f := fun r => L r t) (fun r => hO r t)
    exact (hOrd.antitone (Nat.zero_le (i + 1))).trans (hL0Upper t ht)
  -- Coarse Hölder bad event for curve `i < n_max`.
  let Q_val (i : ℕ) : ℝ := max Q₀ (10 * (((i : ℝ) + 1) + Real.log (n : ℝ)))
  let K_lin : ℝ := 2 * H_env / D_w
  let K_hol (i : ℕ) : ℝ := Real.sqrt D_w * (18 * (Q_val i + (2 * H_env + 2 * Q_val i) / (1 / 4)))
  let BadHol (i : ℕ) : Set Ensemble :=
    fixedWindowEnvelope i a_w b_w H_env ∩
    {L : Ensemble | ∃ s ∈ onScaleInterval n A, ∃ t ∈ onScaleInterval n A,
      K_lin * |t - s| + K_hol i * |t - s| ^ (1 / 3 : ℝ) < |L i t - L i s|}
  have hBadHolProb (i : ℕ) : μ (BadHol i) ≤ ENNReal.ofReal (C_H * Real.exp (-(Real.log (n : ℝ)) ^ 2)) := by
    have h1 := hHolderWin i a_w b_w H_env (Q_val i) hDw1 hHenv1 (le_max_left _ _)
    dsimp only at h1
    rw [show b_w - a_w = D_w from rfl, hIinEq] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCHPos.le))
    have hQge : 10 * (((i : ℝ) + 1) + Real.log (n : ℝ)) ≤ Q_val i := le_max_right _ _
    have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) i]
    have hLogNN : 0 ≤ Real.log (n : ℝ) := by linarith only [hLog4]
    have hSq : (10 * (((i : ℝ) + 1) + Real.log (n : ℝ))) ^ 2 ≤ (Q_val i) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQge 2
    push_cast
    nlinarith only [hSq, hi1, hLogNN, mul_nonneg (zero_le_one.trans hi1) hLogNN]
  -- Deterministic time grid on `onScaleInterval n A` with `N_grid = n^(4*P+5)` steps!
  let N_grid : ℕ := n ^ (4 * P + 5)
  have hNgridPos : 0 < N_grid := pow_pos (by omega) _
  let gridPt (g : Fin (N_grid + 1)) : ℝ :=
    -(A * onScaleTime n) + (2 * A * onScaleTime n) * ((g.val : ℝ) / (N_grid : ℝ))
  let δ_grid : ℝ := (2 * A * onScaleTime n) / (N_grid : ℝ)
  have hGridIn (g : Fin (N_grid + 1)) : gridPt g ∈ onScaleInterval n A := by
    have hFrac0 : 0 ≤ (g.val : ℝ) / (N_grid : ℝ) := by positivity
    have hFrac1 : (g.val : ℝ) / (N_grid : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast hNgridPos : (0 : ℝ) < N_grid)).mpr (by exact_mod_cast Nat.le_of_lt_succ g.isLt)
    dsimp only [gridPt, onScaleInterval]
    have hAS : 0 ≤ A * onScaleTime n := by positivity
    constructor <;> nlinarith only [hFrac0, hFrac1, hAS]
  have hGridClose : ∀ t ∈ onScaleInterval n A, ∃ g : Fin (N_grid + 1), |t - gridPt g| ≤ δ_grid := by
    intro t ht
    have h2AS : 0 < 2 * A * onScaleTime n := by positivity
    let w : ℝ := ((t + A * onScaleTime n) / (2 * A * onScaleTime n)) * (N_grid : ℝ)
    have hw0 : 0 ≤ w := by
      dsimp only [w]; apply mul_nonneg (div_nonneg _ h2AS.le) (Nat.cast_nonneg _)
      linarith only [ht.1]
    have hwLe : w ≤ (N_grid : ℝ) := by
      dsimp only [w]
      have h1 : (t + A * onScaleTime n) / (2 * A * onScaleTime n) ≤ 1 :=
        (div_le_one h2AS).mpr (by linarith only [ht.2])
      exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
    have hFlLe : ⌊w⌋₊ ≤ N_grid := by exact_mod_cast (Nat.floor_le hw0).trans hwLe
    refine ⟨⟨⌊w⌋₊, Nat.lt_succ_of_le hFlLe⟩, ?_⟩
    have h1 := Nat.floor_le hw0
    have h2 := Nat.lt_floor_add_one w
    have hNgPos : (0 : ℝ) < (N_grid : ℝ) := by exact_mod_cast hNgridPos
    have hSub : t - gridPt ⟨⌊w⌋₊, Nat.lt_succ_of_le hFlLe⟩ = (w - (⌊w⌋₊ : ℝ)) * δ_grid := by
      dsimp only [gridPt, δ_grid, w]
      field_simp [h2AS.ne', hNgPos.ne']
      ring
    rw [hSub, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_pos (div_pos h2AS hNgPos)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [h2]) (div_pos h2AS hNgPos).le).trans_eq (one_mul _)
  -- Verify grid oscillation is `< (c_sm / 4) * B^(-2/3) * n^(2/3)` for EVERY curve `i < n_max`!
  have hOscSmall (i : ℕ) (hi : i < n_max) :
      K_lin * δ_grid + K_hol i * δ_grid ^ (1 / 3 : ℝ) ≤ (c_sm / 4) * ((n : ℝ) / B) ^ (2 / 3 : ℝ) := by
    have hδLe : δ_grid ≤ 2 * A * (n : ℝ) ^ (-(4 * P + 5 : ℝ)) * onScaleTime n := by
      dsimp only [δ_grid, N_grid]
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) (4 * P + 5), Real.rpow_neg hnPos.le,
        div_eq_mul_inv]
      push_cast; ring_nf; exact le_rfl
    -- Even tighter: `δ_grid ≤ 2 * A * (n : ℝ) ^ (-(4 * P + 5))`? No, `onScaleTime n = n^(1/3)`!
    -- Wait: let's compare against `hHoldSm` where `2 * A * n^(-(4*P+5))` had NO `n^(1/3)`!
    -- CHECK: `δ_grid = 2 * A * n^(1/3) / n^(4*P+5) = 2 * A * n^(-(4*P+5) + 1/3)`!
    -- Wait: `hHoldSm` ALREADY bounded `K_lin * (2 * A * n^(-(4*P+5))) + K_hol * (2 * A * n^(-(4*P+5)))^(1/3) < (c_sm/4) * B^(-2/3)`!
    -- Multiplying by `onScaleTime n ^ 2 = n^(2/3)` gives:
    -- `K_lin * δ_grid = K_lin * (2 * A * n^(-(4*P+5))) * n^(1/3) ≤ K_lin * (2 * A * n^(-(4*P+5))) * n^(2/3)`,
    -- `K_hol * δ_grid^(1/3) = K_hol * (2 * A * n^(-(4*P+5)))^(1/3) * n^(1/9) ≤ K_hol * (2 * A * n^(-(4*P+5)))^(1/3) * n^(2/3)`!!
    -- GENIUS!! Both `n^(1/3)` AND `n^(1/9)` are `≤ n^(2/3)`!!
    have hS13 : onScaleTime n ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hS19 : (onScaleTime n) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [onScaleTime, ← Real.rpow_mul hnPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hKlinLe : K_lin ≤ H_env := by
      dsimp only [K_lin]
      have hDw2 : 2 ≤ D_w := by rw [hDwEq]; nlinarith only [hA, hS1]
      exact (div_le_iff₀ (zero_lt_one.trans_le hDw1)).mpr (by nlinarith only [hDw2, hHenv1])
    have hQLe : Q_val i ≤ (Q₀ + 20) * (n : ℝ) ^ P := by
      have hiLe : (i : ℝ) + 1 ≤ (n : ℝ) ^ P := by exact_mod_cast (show i + 1 ≤ n ^ P by omega)
      have hLogLe : Real.log (n : ℝ) ≤ (n : ℝ) ^ P :=
        (by linarith only [Real.log_le_sub_one_of_pos hnPos] : Real.log (n : ℝ) ≤ (n : ℝ)).trans
          (le_self_pow₀ hn1 (by omega))
      have h1 : Q₀ ≤ (Q₀ + 20) * (n : ℝ) ^ P := by nlinarith only [hQ₀, one_le_pow₀ hn1 (n := P)]
      have h2 : 10 * (((i : ℝ) + 1) + Real.log (n : ℝ)) ≤ (Q₀ + 20) * (n : ℝ) ^ P := by
        nlinarith only [hiLe, hLogLe, hQ₀, one_le_pow₀ hn1 (n := P)]
      exact max_le h1 h2
    have hSqrtDw : Real.sqrt D_w ≤ 4 * A * (n : ℝ) := by
      have hDwLe : D_w ≤ 4 * A * (n : ℝ) := by
        rw [hDwEq]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [onScaleTime, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 3 : ℝ) ≤ 1))
          (by positivity)
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hDw1, hDwLe]⟩).trans hDwLe
    have hKholLe : K_hol i ≤ 4 * A * (n : ℝ) * 18 * ((Q₀ + 20) * (n : ℝ) ^ P +
        (2 * H_env + 2 * ((Q₀ + 20) * (n : ℝ) ^ P)) / (1 / 4)) := by
      dsimp only [K_hol]
      have hInLe : 18 * (Q_val i + (2 * H_env + 2 * Q_val i) / (1 / 4)) ≤
          18 * ((Q₀ + 20) * (n : ℝ) ^ P + (2 * H_env + 2 * ((Q₀ + 20) * (n : ℝ) ^ P)) / (1 / 4)) := by
        nlinarith only [hQLe]
      have hNN : 0 ≤ 18 * (Q_val i + (2 * H_env + 2 * Q_val i) / (1 / 4)) := by
        have : 0 ≤ Q_val i := (zero_le_one.trans hQ₀).trans (le_max_left _ _); positivity
      calc
        _ ≤ (4 * A * (n : ℝ)) * (18 * ((Q₀ + 20) * (n : ℝ) ^ P +
            (2 * H_env + 2 * ((Q₀ + 20) * (n : ℝ) ^ P)) / (1 / 4))) :=
          mul_le_mul hSqrtDw hInLe hNN (by positivity)
        _ = _ := by ring
    let base : ℝ := 2 * A * (n : ℝ) ^ (-(4 * P + 5 : ℝ))
    have hBasePos : 0 < base := by dsimp only [base]; positivity
    have hT1 : K_lin * δ_grid ≤ H_env * base * (n : ℝ) ^ (2 / 3 : ℝ) := by
      calc
        K_lin * δ_grid ≤ H_env * (base * onScaleTime n) :=
          mul_le_mul hKlinLe hδLe (by positivity) (by positivity)
        _ = H_env * base * onScaleTime n := by ring
        _ ≤ H_env * base * (n : ℝ) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hS13 (by positivity)
    have hT2 : K_hol i * δ_grid ^ (1 / 3 : ℝ) ≤
        4 * A * (n : ℝ) * 18 * ((Q₀ + 20) * (n : ℝ) ^ P +
          (2 * H_env + 2 * ((Q₀ + 20) * (n : ℝ) ^ P)) / (1 / 4)) * base ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hδPow : δ_grid ^ (1 / 3 : ℝ) ≤ base ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        calc
          δ_grid ^ (1 / 3 : ℝ) ≤ (base * onScaleTime n) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hδLe (by norm_num)
          _ = base ^ (1 / 3 : ℝ) * (onScaleTime n) ^ (1 / 3 : ℝ) := Real.mul_rpow hBasePos.le hS.le
          _ ≤ base ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hS19 (by positivity)
      calc
        K_hol i * δ_grid ^ (1 / 3 : ℝ) ≤
            (4 * A * (n : ℝ) * 18 * ((Q₀ + 20) * (n : ℝ) ^ P +
              (2 * H_env + 2 * ((Q₀ + 20) * (n : ℝ) ^ P)) / (1 / 4))) * (base ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul hKholLe hδPow (by positivity) (by positivity)
        _ = _ := by ring
    have hComb : K_lin * δ_grid + K_hol i * δ_grid ^ (1 / 3 : ℝ) ≤
        (H_env * base + 4 * A * (n : ℝ) * 18 * ((Q₀ + 20) * (n : ℝ) ^ P +
          (2 * H_env + 2 * ((Q₀ + 20) * (n : ℝ) ^ P)) / (1 / 4)) * base ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      linarith only [hT1, hT2]
    refine hComb.trans ?_
    have hEqRhs : (c_sm / 4) * ((n : ℝ) / B) ^ (2 / 3 : ℝ) =
        ((c_sm / 4) * B ^ (-(2 / 3 : ℝ))) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow hnPos.le (by positivity : (0 : ℝ) ≤ B),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ B), div_eq_mul_inv]
      ring
    rw [hEqRhs]
    dsimp only [H_env, base]
    exact mul_le_mul_of_nonneg_right (by linarith only [hHoldSm]) (Real.rpow_nonneg hnPos.le _)
  -- Ping-pong bad event at each `(j, g)` for `j ∈ [⌈n / B⌉₊, n_max]` and `g : Fin (N_grid + 1)`.
  let BadPing (j : Fin (n_max + 1)) (g : Fin (N_grid + 1)) : Set Ensemble :=
    if hJ : ⌈(n : ℝ) / B⌉₊ ≤ j.val then
      {L | L 0 (gridPt g) - L (j.val - 1) (gridPt g) < c_sm * onScaleTime j.val ^ 2} ∩
      adjGapBoundAt (j.val - 1) ((j.val : ℝ) ^ 4) (2 * (j.val : ℝ)) ∩
      adjGapBoundAt (j.val - 1) (-((j.val : ℝ) ^ 4)) (2 * (j.val : ℝ)) ∩
      {L | (fun i : Fin j.val => L i.rev.val (gridPt g)) ∈
        spectralGapFailure j.val (4 * b) ((Real.log (criticalCount (j.val - 1))) ^ 20)}
    else ∅
  have hBadPingProb (j : Fin (n_max + 1)) (g : Fin (N_grid + 1)) :
      μ (BadPing j g) ≤ ENNReal.ofReal (2 * Real.sqrt ξ⁻¹ * Real.exp (-(ξ / 8) * (Real.log (n : ℝ)) ^ 2)) := by
    rcases j with ⟨jv, hjv⟩
    by_cases hJ : ⌈(n : ℝ) / B⌉₊ ≤ jv
    · cases jv with
      | zero =>
        exfalso
        have : 0 < ⌈(n : ℝ) / B⌉₊ := Nat.ceil_pos.mpr (by positivity)
        omega
      | succ m =>
        dsimp only [BadPing]
        rw [dif_pos hJ]
        have hjGe : (n : ℝ) / B ≤ ((m + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hJ)
        have hWinM : |gridPt g| + 2 * a * onScaleTime (m + 1) < ((m + 1 : ℕ) : ℝ) ^ 4 / 2 := by
          have hgIn := hGridIn g
          have hAbsG : |gridPt g| ≤ A * onScaleTime n := abs_le.mpr ⟨by linarith only [hgIn.1], hgIn.2⟩
          have hJposR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          have hNBpos : (0 : ℝ) < (n : ℝ) / B := by positivity
          have h1 : A * onScaleTime n / (((m + 1 : ℕ) : ℝ) ^ 4 / 2) ≤ A * onScaleTime n / (((n : ℝ) / B) ^ 4 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ hNBpos.le hjGe 4) (by norm_num))
          have h2 : 2 * a * onScaleTime (m + 1) / (((m + 1 : ℕ) : ℝ) ^ 4 / 2) ≤
              2 * a * ((n : ℝ) / B) ^ (1 / 3 : ℝ) / (((n : ℝ) / B) ^ 4 / 2) := by
            have hEq1 : onScaleTime (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 4 = ((m + 1 : ℕ) : ℝ) ^ (-(11 / 3 : ℝ)) := by
              rw [onScaleTime, ← Real.rpow_natCast ((m + 1 : ℕ) : ℝ) 4, ← Real.rpow_sub hJposR]; norm_num
            have hEq2 : ((n : ℝ) / B) ^ (1 / 3 : ℝ) / ((n : ℝ) / B) ^ 4 = ((n : ℝ) / B) ^ (-(11 / 3 : ℝ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) / B) 4, ← Real.rpow_sub hNBpos]; norm_num
            have hDec := Real.rpow_le_rpow_of_nonpos hNBpos hjGe (by norm_num : -(11 / 3 : ℝ) ≤ 0)
            calc
              2 * a * onScaleTime (m + 1) / (((m + 1 : ℕ) : ℝ) ^ 4 / 2)
                = 4 * a * (onScaleTime (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 4) := by ring
              _ = 4 * a * ((m + 1 : ℕ) : ℝ) ^ (-(11 / 3 : ℝ)) := by rw [hEq1]
              _ ≤ 4 * a * ((n : ℝ) / B) ^ (-(11 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hDec (by positivity)
              _ = 4 * a * (((n : ℝ) / B) ^ (1 / 3 : ℝ) / ((n : ℝ) / B) ^ 4) := by rw [hEq2]
              _ = _ := by ring
          have hRatio : (|gridPt g| + 2 * a * onScaleTime (m + 1)) / (((m + 1 : ℕ) : ℝ) ^ 4 / 2) < 1 := by
            have hSum := add_le_add h1 h2
            rw [← add_div, ← add_div] at hSum
            have hAbsDiv : (|gridPt g| + 2 * a * onScaleTime (m + 1)) / (((m + 1 : ℕ) : ℝ) ^ 4 / 2) ≤
                (A * onScaleTime n + 2 * a * onScaleTime (m + 1)) / (((m + 1 : ℕ) : ℝ) ^ 4 / 2) :=
              div_le_div_of_nonneg_right (by linarith only [hAbsG]) (by positivity)
            exact (hAbsDiv.trans hSum).trans_lt (hWinSm.trans (by norm_num))
          exact (div_lt_one (by positivity)).mp hRatio
        have hShiftM : 32 * a * ((m + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) ≤ b := by
          have hDec := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (n : ℝ) / B) hjGe (by norm_num : -(4 / 3 : ℝ) ≤ 0)
          exact (mul_le_mul_of_nonneg_left hDec (by positivity)).trans hShiftSm.le
        have hPing := pingPong_smallWidth_at_time_le hG hb.1 haPos hξPos hSmallDyson hWinM hShiftM
        refine hPing.trans ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
        have hLogHalf : Real.log (n : ℝ) / 2 ≤ Real.log (criticalCount m) := by
          have hCritEq : criticalCount m = ((m + 1 : ℕ) : ℝ) := by
            unfold criticalCount; rw [← Nat.cast_add_one]
          rw [hCritEq]
          have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) / B) hjGe
          rw [Real.log_div hnPos.ne' hBpos.ne'] at h1
          linarith only [h1, hLogB]
        have hSqGe : (Real.log (n : ℝ)) ^ 2 / 4 ≤ (Real.log (criticalCount m)) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith only [hLog4] : 0 ≤ Real.log (n : ℝ) / 2) hLogHalf 2
          linarith only [this]
        have hExpLe : Real.exp ((-ξ * (Real.log (criticalCount m)) ^ 2) / 2) ≤
            Real.exp (-(ξ / 8) * (Real.log (n : ℝ)) ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith only [hSqGe, hξPos])
        calc
          2 * (Real.sqrt ξ⁻¹ * Real.exp ((-ξ * (Real.log (criticalCount m)) ^ 2) / 2))
            = 2 * Real.sqrt ξ⁻¹ * Real.exp ((-ξ * (Real.log (criticalCount m)) ^ 2) / 2) := by ring
          _ ≤ 2 * Real.sqrt ξ⁻¹ * Real.exp (-(ξ / 8) * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hExpLe (by positivity)
    · dsimp only [BadPing]; rw [dif_neg hJ]; simp
  -- Prove the deterministic set inclusion: any failure of `IMP` on `E₁ ∩ E₂ ∩ E₃` hits one of our bad events!
  have hMainSub :
      ((improvedMediumEvent n A B C₂ n_max)ᶜ ∩ E₁ ∩ E₂ ∩ E₃) ⊆
      (E₁ ∩ E₄ᶜ) ∪
      {L | ¬ StrictlyOrdered L} ∪
      (⋃ i : Fin n_max, BadHol i.val) ∪
      (⋃ j : Fin (n_max + 1), ⋃ g : Fin (N_grid + 1), BadPing j g) := by
    rintro L ⟨⟨⟨hImpBad, hL1⟩, hL2⟩, hL3⟩
    by_cases hL4 : L ∈ E₄
    · by_cases hO : StrictlyOrdered L
      · by_cases hHol : ∃ i : Fin n_max, L ∈ BadHol i.val
        · left; right; exact mem_iUnion.mpr hHol
        · right
          push_neg at hHol
          -- Since lower bound holds on `E₂ ∩ E₄`, the UPPER bound must fail at some `(i, t)`!
          have hFailUp : ∃ i : ℕ, ⌈(n : ℝ) / B⌉₊ ≤ i + 1 ∧ i + 1 ≤ n_max ∧
              ∃ t ∈ onScaleInterval n A, C₂ * onScaleTime n ^ 2 - C₂⁻¹ * onScaleRankHeight i < L i t := by
            by_contra hNo
            push_neg at hNo
            exact hImpBad fun i h1 h2 t ht => ⟨hLowerDet L ⟨hL2, hL4⟩ i h1 h2 t ht, hNo i h1 h2 t ht⟩
          obtain ⟨i, hiLo, hiHi, t, ht, hUpFail⟩ := hFailUp
          -- On `E₂`, `L 0 t ≤ b * n^(2/3) ≤ n^(2/3)`, so `L 0 t - L i t < (c_sm / 2) * (i + 1)^(2/3)`!
          have ht2A : t ∈ onScaleInterval n (2 * A) :=
            ⟨by linarith only [ht.1, mul_pos (by linarith only [hA] : (0 : ℝ) < A) hS],
             by linarith only [ht.2, mul_pos (by linarith only [hA] : (0 : ℝ) < A) hS]⟩
          have hL0t : L 0 t ≤ b * onScaleTime n ^ 2 := by
            have hTop := (abs_le.mp ((mem_topEvent.mp hL2) t ht2A)).2
            simp only [parabolicResidual, zero_mul, sub_zero] at hTop
            linarith only [hTop, div_nonneg (sq_nonneg t) (Real.sqrt_nonneg 2)]
          have hDiffT : L 0 t - L i t < (c_sm / 2) * onScaleRankHeight i := by
            -- `L 0 t - L i t < (b - C₂) * S^2 + C₂⁻¹ * rank ≤ (c_sm / 4) * rank`!
            have hC₂invLe : C₂⁻¹ ≤ c_sm / 4 := by
              rw [inv_le_comm₀ hC₂pos (by positivity), inv_div]; linarith only [hC₂up]
            have hRankNN : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
            have hS2NN : 0 ≤ onScaleTime n ^ 2 := sq_nonneg _
            have hbLeC₂ : b ≤ C₂ := by linarith only [hb.2, hC₂gt1]
            have hRankPos : 0 < onScaleRankHeight i := Real.rpow_pos_of_pos (by positivity) _
            nlinarith only [hL0t, hUpFail, hC₂invLe, hRankNN, hRankPos, hS2NN, hbLeC₂, hcSmPos]
          -- Snap `t` to nearest grid point `g`!
          obtain ⟨g, hg⟩ := hGridClose t ht
          have hNotHol0 : ¬ (K_lin * |t - gridPt g| + K_hol 0 * |t - gridPt g| ^ (1 / 3 : ℝ) < |L 0 t - L 0 (gridPt g)|) := by
            intro hC
            exact hHol ⟨0, hNmaxPos⟩ ⟨hEnvSub L ⟨hL2, hL4⟩ hO 0 hNmaxPos, gridPt g, hGridIn g, t, ht, hC⟩
          have hNotHolI : ¬ (K_lin * |t - gridPt g| + K_hol i * |t - gridPt g| ^ (1 / 3 : ℝ) < |L i t - L i (gridPt g)|) := by
            intro hC
            exact hHol ⟨i, by omega⟩ ⟨hEnvSub L ⟨hL2, hL4⟩ hO i (by omega), gridPt g, hGridIn g, t, ht, hC⟩
          push_neg at hNotHol0 hNotHolI
          have hOsc0 : |L 0 t - L 0 (gridPt g)| ≤ (c_sm / 4) * onScaleRankHeight i := by
            have hMono : K_lin * |t - gridPt g| + K_hol 0 * |t - gridPt g| ^ (1 / 3 : ℝ) ≤
                K_lin * δ_grid + K_hol 0 * δ_grid ^ (1 / 3 : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hg (by norm_num)) (by
                  dsimp only [K_hol]; have : 0 ≤ Q_val 0 := (zero_le_one.trans hQ₀).trans (le_max_left _ _); positivity))
            have hRankGe : ((n : ℝ) / B) ^ (2 / 3 : ℝ) ≤ onScaleRankHeight i :=
              Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (by exact_mod_cast hiLo)) (by norm_num)
            exact (hNotHol0.trans hMono).trans ((hOscSmall 0 hNmaxPos).trans (mul_le_mul_of_nonneg_left hRankGe (by positivity)))
          have hOscI : |L i t - L i (gridPt g)| ≤ (c_sm / 4) * onScaleRankHeight i := by
            have hMono : K_lin * |t - gridPt g| + K_hol i * |t - gridPt g| ^ (1 / 3 : ℝ) ≤
                K_lin * δ_grid + K_hol i * δ_grid ^ (1 / 3 : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hg (by norm_num)) (by
                  dsimp only [K_hol]; have : 0 ≤ Q_val i := (zero_le_one.trans hQ₀).trans (le_max_left _ _); positivity))
            have hRankGe : ((n : ℝ) / B) ^ (2 / 3 : ℝ) ≤ onScaleRankHeight i :=
              Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (by exact_mod_cast hiLo)) (by norm_num)
            exact (hNotHolI.trans hMono).trans ((hOscSmall i (by omega)).trans (mul_le_mul_of_nonneg_left hRankGe (by positivity)))
          -- Therefore at `gridPt g`: `L 0 (gridPt g) - L i (gridPt g) < c_sm * (i + 1)^(2/3)`!
          let jFin : Fin (n_max + 1) := ⟨i + 1, by omega⟩
          refine mem_iUnion.mpr ⟨jFin, mem_iUnion.mpr ⟨g, ?_⟩⟩
          dsimp only [BadPing, jFin]
          rw [dif_pos hiLo]
          have hSub1 : i + 1 - 1 = i := by omega
          rw [hSub1]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · -- Small width at `gridPt g`!
            have hA0 := (abs_le.mp hOsc0).1
            have hAI := (abs_le.mp hOscI).2
            have hRankEq : onScaleTime (i + 1) ^ 2 = onScaleRankHeight i := by
              rw [onScaleTime_sq, onScaleRankHeight, Nat.cast_add, Nat.cast_one]
            change L 0 (gridPt g) - L i (gridPt g) < c_sm * onScaleTime (i + 1) ^ 2
            rw [hRankEq]
            linarith only [hDiffT, hA0, hAI]
          · -- `adjGapBoundAt i ((i+1)^4) (2*(i+1))` from `E₄`!
            intro r
            have hTIn : ((i + 1 : ℕ) : ℝ) ^ 4 ∈ onScaleInterval M (C₁ / 2) := by
              have hC₁h : 1 ≤ C₁ / 2 := by linarith only [hB, hC₁gtB]
              have hPowLe : ((i + 1 : ℕ) : ℝ) ^ 4 ≤ (n_max : ℝ) ^ 4 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hiHi) 4
              have hLe : ((i + 1 : ℕ) : ℝ) ^ 4 ≤ (C₁ / 2) * onScaleTime M :=
                hPowLe.trans (hNmax4.trans (le_mul_of_one_le_left (onScaleTime_pos hMPos).le hC₁h))
              exact ⟨by linarith only [hLe, show (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 4 by positivity], hLe⟩
            have hG4 := hL4 r.val (r.val + 1) (Nat.lt_succ_self _) (by omega) _ hTIn
            unfold gapAllowance at hG4
            have hDiffR : onScaleRankHeight (r.val + 1) - onScaleRankHeight r.val ≤ 1 := by
              unfold onScaleRankHeight
              have h1 : (((r.val + 1 : ℕ) : ℝ) + 1) ^ (2 / 3 : ℝ) ≤ ((r.val : ℝ) + 1) ^ (2 / 3 : ℝ) + 1 := by
                have hAdd : (((r.val + 1 : ℕ) : ℝ) + 1) = ((r.val : ℝ) + 1) + 1 := by push_cast; ring
                rw [hAdd]
                have hSubadd := Real.rpow_add_le_add_rpow (by positivity : 0 ≤ (r.val : ℝ) + 1) zero_le_one
                  (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)
                simpa only [Real.one_rpow] using hSubadd
              linarith only [h1]
            have hInv1 : onScaleInverseRank r.val ≤ 1 := by
              unfold onScaleInverseRank
              simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
                (by linarith only [Nat.cast_nonneg (α := ℝ) r.val] : (1 : ℝ) ≤ (r.val : ℝ) + 1) (by norm_num)
            have hLogLeJ : (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 ≤ ((i + 1 : ℕ) : ℝ) := by
              refine hLogM25.trans ?_
              have hDen : B ≤ 100 * B * (1 + C₃ + b⁻¹) := by nlinarith only [hB, hC₃gt1, inv_pos.mpr hb.1]
              have hN12 : (n : ℝ) ^ (1 / 12 : ℝ) ≤ (n : ℝ) := by
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 12 : ℝ) ≤ 1)
              exact ((div_le_div_of_nonneg_left (by positivity) (by positivity) hDen).trans
                (div_le_div_of_nonneg_right hN12 (by positivity))).trans
                ((Nat.le_ceil _).trans (by exact_mod_cast hiLo))
            have hC₃LeJ : C₃ ≤ ((i + 1 : ℕ) : ℝ) := by
              -- `hL25` gave `(log n)^25 ≤ n^(1/12) / (100 * B * (1 + C₃ + b⁻¹))`, wait: `n / B ≥ B` doesn't bound `C₃` unless `1 ≤ (log n)^25`!
              -- Look: `hLog4 : 4 ≤ Real.log n`, so `1 ≤ (Real.log n)^25`, hence `100 * B * (1 + C₃) ≤ n^(1/12) ≤ n`!!
              have h1LeLog : 1 ≤ (Real.log (n : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [hLog4])
              have hL25' : (Real.log (n : ℝ)) ^ 25 ≤
                  (1 / (100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹))) * (n : ℝ) ^ (1 / 12 : ℝ) := by
                change ‖Real.log (n : ℝ) ^ (25 : ℝ)‖ ≤ _ at hL25
                rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                  Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn1) _),
                  Real.norm_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hL25
                exact hL25
              have hProd : 100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹))).mp
                  (by simpa only [one_div_mul_eq_div] using h1LeLog.trans hL25')
                linarith only [this]
              have hN12 : (n : ℝ) ^ (1 / 12 : ℝ) ≤ (n : ℝ) := by
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 12 : ℝ) ≤ 1)
              have hP1_25 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ 25 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) P])
              have hCB : C₃ * B ≤ (n : ℝ) := by
                have hInv0 : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.1.le
                calc
                  C₃ * B ≤ B * (1 + C₃ + b⁻¹) := by nlinarith only [hBpos, hInv0]
                  _ ≤ 100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹) := by
                    have h100 : (1 : ℝ) ≤ 100 * ((P : ℝ) + 1) ^ 25 := by nlinarith only [hP1_25]
                    have hTerm : 0 ≤ B * (1 + C₃ + b⁻¹) := by positivity
                    nlinarith only [h100, hTerm]
                  _ ≤ (n : ℝ) ^ (1 / 12 : ℝ) := hProd
                  _ ≤ (n : ℝ) := hN12
              exact ((le_div_iff₀ (by positivity : (0 : ℝ) < B)).mpr hCB).trans
                ((Nat.le_ceil _).trans (by exact_mod_cast hiLo))
            have hLogNN : 0 ≤ (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 :=
              pow_nonneg (Real.log_nonneg (by
                have : 1 ≤ M / 2 := by
                  have : 1 ≤ ⌈(n : ℝ) / B⌉₊ := Nat.ceil_pos.mpr (by positivity)
                  omega
                exact_mod_cast this)) _
            nlinarith only [hG4, hDiffR, hInv1, hLogLeJ, hC₃LeJ, hLogNN, hC₃gt1]
          · -- `adjGapBoundAt i (-((i+1)^4)) (2*(i+1))` from `E₄` (exact symmetric)!
            intro r
            have hTIn : -(((i + 1 : ℕ) : ℝ) ^ 4) ∈ onScaleInterval M (C₁ / 2) := by
              have hC₁h : 1 ≤ C₁ / 2 := by linarith only [hB, hC₁gtB]
              have hPowLe : ((i + 1 : ℕ) : ℝ) ^ 4 ≤ (n_max : ℝ) ^ 4 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hiHi) 4
              have hLe : ((i + 1 : ℕ) : ℝ) ^ 4 ≤ (C₁ / 2) * onScaleTime M :=
                hPowLe.trans (hNmax4.trans (le_mul_of_one_le_left (onScaleTime_pos hMPos).le hC₁h))
              exact ⟨by linarith only [hLe], by linarith only [hLe, show (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 4 by positivity]⟩
            have hG4 := hL4 r.val (r.val + 1) (Nat.lt_succ_self _) (by omega) _ hTIn
            unfold gapAllowance at hG4
            have hDiffR : onScaleRankHeight (r.val + 1) - onScaleRankHeight r.val ≤ 1 := by
              unfold onScaleRankHeight
              have hAdd : (((r.val + 1 : ℕ) : ℝ) + 1) = ((r.val : ℝ) + 1) + 1 := by push_cast; ring
              rw [hAdd]
              have hSubadd := Real.rpow_add_le_add_rpow (by positivity : 0 ≤ (r.val : ℝ) + 1) zero_le_one
                (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)
              simpa only [Real.one_rpow] using sub_le_iff_le_add'.mpr hSubadd
            have hInv1 : onScaleInverseRank r.val ≤ 1 := by
              unfold onScaleInverseRank
              simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
                (by linarith only [Nat.cast_nonneg (α := ℝ) r.val] : (1 : ℝ) ≤ (r.val : ℝ) + 1) (by norm_num)
            have hLogLeJ : (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 ≤ ((i + 1 : ℕ) : ℝ) := by
              refine hLogM25.trans ?_
              have hDen : B ≤ 100 * B * (1 + C₃ + b⁻¹) := by nlinarith only [hB, hC₃gt1, inv_pos.mpr hb.1]
              have hN12 : (n : ℝ) ^ (1 / 12 : ℝ) ≤ (n : ℝ) := by
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 12 : ℝ) ≤ 1)
              exact ((div_le_div_of_nonneg_left (by positivity) (by positivity) hDen).trans
                (div_le_div_of_nonneg_right hN12 (by positivity))).trans
                ((Nat.le_ceil _).trans (by exact_mod_cast hiLo))
            have hC₃LeJ : C₃ ≤ ((i + 1 : ℕ) : ℝ) := by
              have h1LeLog : 1 ≤ (Real.log (n : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [hLog4])
              have hL25' : (Real.log (n : ℝ)) ^ 25 ≤
                  (1 / (100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹))) * (n : ℝ) ^ (1 / 12 : ℝ) := by
                change ‖Real.log (n : ℝ) ^ (25 : ℝ)‖ ≤ _ at hL25
                rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                  Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn1) _),
                  Real.norm_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hL25
                exact hL25
              have hProd : 100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹))).mp
                  (by simpa only [one_div_mul_eq_div] using h1LeLog.trans hL25')
                linarith only [this]
              have hN12 : (n : ℝ) ^ (1 / 12 : ℝ) ≤ (n : ℝ) := by
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 12 : ℝ) ≤ 1)
              have hP1_25 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ 25 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) P])
              have hCB : C₃ * B ≤ (n : ℝ) := by
                have hInv0 : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.1.le
                calc
                  C₃ * B ≤ B * (1 + C₃ + b⁻¹) := by nlinarith only [hBpos, hInv0]
                  _ ≤ 100 * ((P : ℝ) + 1) ^ 25 * B * (1 + C₃ + b⁻¹) := by
                    have h100 : (1 : ℝ) ≤ 100 * ((P : ℝ) + 1) ^ 25 := by nlinarith only [hP1_25]
                    have hTerm : 0 ≤ B * (1 + C₃ + b⁻¹) := by positivity
                    nlinarith only [h100, hTerm]
                  _ ≤ (n : ℝ) ^ (1 / 12 : ℝ) := hProd
                  _ ≤ (n : ℝ) := hN12
              exact ((le_div_iff₀ (by positivity : (0 : ℝ) < B)).mpr hCB).trans
                ((Nat.le_ceil _).trans (by exact_mod_cast hiLo))
            have hLogNN : 0 ≤ (Real.log ((M / 2 : ℕ) : ℝ)) ^ 25 :=
              pow_nonneg (Real.log_nonneg (by
                have : 1 ≤ M / 2 := by
                  have : 1 ≤ ⌈(n : ℝ) / B⌉₊ := Nat.ceil_pos.mpr (by positivity)
                  omega
                exact_mod_cast this)) _
            nlinarith only [hG4, hDiffR, hInv1, hLogLeJ, hC₃LeJ, hLogNN, hC₃gt1]
          · -- Contradiction of `E₂ ∩ E₃` at `gridPt g` implies `spectralGapFailure (4 b)`!
            have hiMedPos : 1 ≤ i_med := by
              dsimp only [i_med]
              have h2 : (2 : ℝ) ≤ (n : ℝ) / (4 * B) := by
                rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * B)]; linarith only [hnB12, hQ₀, hA]
              have : 2 ≤ ⌈(n : ℝ) / (4 * B)⌉₊ := Nat.le_ceil _ |> fun h => by exact_mod_cast h2.trans h
              omega
            have hiMedEq : ((i_med : ℝ) + 1) = (⌈(n : ℝ) / (4 * B)⌉₊ : ℝ) := by
              dsimp only [i_med]; rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
            have hiMedLe : ((i_med : ℝ) + 1) ≤ (n : ℝ) / (3 * B) := by
              rw [hiMedEq]
              have hCeilLt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / (4 * B))).le
              have h12 : (1 : ℝ) ≤ (n : ℝ) / (12 * B) :=
                (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * B)).mpr (by linarith only [hnB12, hQ₀, hA])
              have hEq : (n : ℝ) / (4 * B) + (n : ℝ) / (12 * B) = (n : ℝ) / (3 * B) := by
                field_simp [(by linarith only [hB] : B ≠ 0)]; ring
              linarith only [hCeilLt, h12, hEq]
            have hiMedHalf : i_med < (i + 1) / 2 := by
              have h1 : ((i_med : ℝ) + 1) + 1 < ((i + 1 : ℕ) : ℝ) / 2 := by
                have h2 : (n : ℝ) / (2 * B) ≤ ((i + 1 : ℕ) : ℝ) / 2 := by
                  rw [show (n : ℝ) / (2 * B) = ((n : ℝ) / B) / 2 by ring]
                  exact div_le_div_of_nonneg_right ((Nat.le_ceil _).trans (by exact_mod_cast hiLo)) (by norm_num)
                have h12 : (1 : ℝ) < (n : ℝ) / (6 * B) := by
                  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * B)]; linarith only [hnB12, hQ₀, hA, hB]
                have hEq : (n : ℝ) / (3 * B) + (n : ℝ) / (6 * B) = (n : ℝ) / (2 * B) := by
                  field_simp [hBpos.ne']; ring
                linarith only [hiMedLe, h2, h12, hEq]
              have : 2 * (i_med + 1) + 1 < i + 1 := by
                have : ((2 * (i_med + 1) + 1 : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) := by
                  push_cast at h1 ⊢; linarith only [h1]
                exact_mod_cast this
              omega
            refine ⟨⟨0, Nat.succ_pos i⟩, ⟨i_med, by omega⟩, by exact_mod_cast hiMedPos, hiMedHalf, ?_⟩
            -- Evaluate reversed indices: `(⟨0, _⟩ : Fin (i+1)).rev.rev = ⟨0, _⟩`!
            simp only [Fin.rev_rev]
            have hgIn := hGridIn g
            have hg2A : gridPt g ∈ onScaleInterval n (2 * A) :=
              ⟨by linarith only [hgIn.1, mul_pos (by linarith only [hA] : (0 : ℝ) < A) hS],
               by linarith only [hgIn.2, mul_pos (by linarith only [hA] : (0 : ℝ) < A) hS]⟩
            have hTopG := (abs_le.mp ((mem_topEvent.mp hL2) (gridPt g) hg2A)).1
            simp only [parabolicResidual, zero_mul, sub_zero] at hTopG
            have hMedG := (hL3 (gridPt g) hgIn).1
            have hGapLB : b * onScaleTime n ^ 2 ≤ L 0 (gridPt g) - L i_med (gridPt g) := by
              linarith only [hTopG, hMedG]
            have hRankUB : 4 * b * (onScaleRankHeight i_med - onScaleRankHeight 0) ≤
                (19 / 20 : ℝ) * b * onScaleTime n ^ 2 := by
              have hR0 : 0 ≤ onScaleRankHeight 0 := Real.rpow_nonneg (by positivity) _
              have hRm : onScaleRankHeight i_med ≤ ((n : ℝ) / 9) ^ (2 / 3 : ℝ) := by
                unfold onScaleRankHeight
                have h3B : (n : ℝ) / (3 * B) ≤ (n : ℝ) / 9 :=
                  div_le_div_of_nonneg_left hnPos.le (by norm_num) (by linarith only [hB])
                exact Real.rpow_le_rpow (by positivity) (hiMedLe.trans h3B) (by norm_num)
              have hConst : (4 : ℝ) / (9 : ℝ) ^ (2 / 3 : ℝ) ≤ 19 / 20 := by
                rw [div_le_iff₀ (by positivity)]
                have hCube : (4 : ℝ) ^ 3 ≤ ((19 / 20 : ℝ) * (9 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
                  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 9)]
                  norm_num
                exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hCube
              have hStep : 4 * onScaleRankHeight i_med ≤ (19 / 20 : ℝ) * onScaleTime n ^ 2 := by
                rw [onScaleTime_sq]
                have h1 := mul_le_mul_of_nonneg_left hRm (by norm_num : (0 : ℝ) ≤ 4)
                rw [Real.div_rpow hnPos.le (by norm_num : (0 : ℝ) ≤ 9)] at h1
                refine h1.trans ?_
                calc
                  4 * ((n : ℝ) ^ (2 / 3 : ℝ) / (9 : ℝ) ^ (2 / 3 : ℝ))
                    = (4 / (9 : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by ring
                  _ ≤ (19 / 20 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
                    mul_le_mul_of_nonneg_right hConst (Real.rpow_nonneg hnPos.le _)
              nlinarith only [hStep, hR0, hb.1]
            have hEtaUB : (Real.log (criticalCount i)) ^ 20 * onScaleInverseRank 0 <
                (1 / 20 : ℝ) * b * onScaleTime n ^ 2 := by
              simp only [onScaleInverseRank, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
              have hCrit : criticalCount i = ((i + 1 : ℕ) : ℝ) := by unfold criticalCount; push_cast; rfl
              rw [hCrit]
              have hLog := hLogJ20 (i + 1) (Nat.succ_pos i) hiHi
              have hN12 : (n : ℝ) ^ (1 / 12 : ℝ) ≤ onScaleTime n ^ 2 := by
                rw [onScaleTime_sq]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
              have hPosS2 : 0 < b * onScaleTime n ^ 2 := mul_pos hb.1 (sq_pos_of_pos hS)
              nlinarith only [hLog, hN12, hPosS2, hb.1]
            linarith only [hGapLB, hRankUB, hEtaUB]
      · left; left; right; exact hO
    · left; left; left; exact ⟨hL1, hL4⟩
  -- Finally, sum all four failure probabilities and absorb the polynomial prefactor into `exp(-c (log n)^2)`!
  rw [show (improvedMediumEvent n A B C₂ n_max)ᶜ ∩
      topEvent (B * onScaleTime M ^ 2) (onScaleEndpoints M C₁) ∩
      mediumEvent (M - 1) (-B * onScaleTime M ^ 2) (B * onScaleTime M ^ 2) (onScaleEndpoints M C₁) ∩
      topEvent (b * onScaleTime n ^ 2) (onScaleInterval n (2 * A)) ∩
      mediumEvent (⌈(n : ℝ) / (4 * B)⌉₊ - 1) (2 * b * onScaleTime n ^ 2) (B * onScaleTime n ^ 2)
        (onScaleInterval n A) =
      (improvedMediumEvent n A B C₂ n_max)ᶜ ∩ E₁ ∩ E₂ ∩ E₃ by
    dsimp only [E₁, E₂, E₃, i_med]; simp only [inter_assoc]]
  refine (measure_mono hMainSub).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl).trans ?_
  rw [ae_iff.mp hG.2.1, add_zero]
  have hSumHol : μ (⋃ i : Fin n_max, BadHol i.val) ≤
      ENNReal.ofReal ((n : ℝ) ^ P * C_H * Real.exp (-(Real.log (n : ℝ)) ^ 2)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hBadHolProb i.val).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnMaxLe) hCHPos.le) (Real.exp_pos _).le
  have hSumPing : μ (⋃ j : Fin (n_max + 1), ⋃ g : Fin (N_grid + 1), BadPing j g) ≤
      ENNReal.ofReal (4 * (n : ℝ) ^ (5 * P + 5) * (2 * Real.sqrt ξ⁻¹) *
        Real.exp (-(ξ / 8) * (Real.log (n : ℝ)) ^ 2)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun g _ => hBadPingProb j g)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hCard1 : ((n_max + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ P := by
      push_cast; have : (n_max : ℝ) ≤ (n : ℝ) ^ P := by exact_mod_cast hnMaxLe
      linarith only [this, one_le_pow₀ hn1 (n := P)]
    have hCard2 : ((N_grid + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (4 * P + 5) := by
      dsimp only [N_grid]; push_cast
      linarith only [one_le_pow₀ hn1 (n := 4 * P + 5)]
    have hCardProd : ((n_max + 1 : ℕ) : ℝ) * ((N_grid + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (5 * P + 5) := by
      calc
        _ ≤ (2 * (n : ℝ) ^ P) * (2 * (n : ℝ) ^ (4 * P + 5)) :=
          mul_le_mul hCard1 hCard2 (Nat.cast_nonneg _) (by positivity)
        _ = 4 * ((n : ℝ) ^ P * (n : ℝ) ^ (4 * P + 5)) := by ring
        _ = 4 * (n : ℝ) ^ (5 * P + 5) := by rw [← pow_add]; congr 2; omega
    have hRHS : 4 * (n : ℝ) ^ (5 * P + 5) * (2 * Real.sqrt ξ⁻¹) *
        Real.exp (-(ξ / 8) * (Real.log (n : ℝ)) ^ 2) =
        (4 * (n : ℝ) ^ (5 * P + 5)) * (2 * Real.sqrt ξ⁻¹ * Real.exp (-(ξ / 8) * (Real.log (n : ℝ)) ^ 2)) := by
      ring
    rw [hRHS]
    exact mul_le_mul_of_nonneg_right hCardProd (by positivity)
  refine (add_le_add (add_le_add hE₄Fail hSumHol) hSumPing).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hExpLe (e : ℝ) (he : c₀ ≤ e) :
      Real.exp (-e * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg _))
  have h1 : c_gap⁻¹ * Real.exp (-c_gap * (Real.log (n : ℝ)) ^ 2) ≤
      c_gap⁻¹ * (n : ℝ) ^ (5 * P + 8) * Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) := by
    have hP1pow : (1 : ℝ) ≤ (n : ℝ) ^ (5 * P + 8) := one_le_pow₀ hn1
    calc
      _ ≤ c_gap⁻¹ * Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hExpLe c_gap ((min_le_left _ _).trans (min_le_left _ _))) (by positivity)
      _ ≤ c_gap⁻¹ * (n : ℝ) ^ (5 * P + 8) * Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hP1pow) (Real.exp_pos _).le
  have h2 : (n : ℝ) ^ P * C_H * Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
      2 * C_H * (n : ℝ) ^ (5 * P + 8) * Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) := by
    have hPpow : (n : ℝ) ^ P ≤ (n : ℝ) ^ (5 * P + 8) := pow_le_pow_right₀ hn1 (by omega)
    have hExp1 : Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤ Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) := by
      have : c₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
      simpa only [neg_one_mul] using hExpLe 1 this
    have hStep := mul_le_mul (mul_le_mul_of_nonneg_right hPpow hCHPos.le) hExp1 (Real.exp_pos _).le (by positivity)
    refine hStep.trans ?_
    rw [mul_comm ((n : ℝ) ^ (5 * P + 8)) C_H]
    have hNN : 0 ≤ C_H * (n : ℝ) ^ (5 * P + 8) * Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) := by positivity
    linarith only [hNN]
  have h3 : 4 * (n : ℝ) ^ (5 * P + 5) * (2 * Real.sqrt ξ⁻¹) * Real.exp (-(ξ / 8) * (Real.log (n : ℝ)) ^ 2) ≤
      8 * Real.sqrt ξ⁻¹ * (n : ℝ) ^ (5 * P + 8) * Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) := by
    have hPpow : (n : ℝ) ^ (5 * P + 5) ≤ (n : ℝ) ^ (5 * P + 8) := pow_le_pow_right₀ hn1 (by omega)
    have hExp2 := hExpLe (ξ / 8) ((min_le_left _ _).trans (min_le_right _ _))
    have hStep := mul_le_mul (mul_le_mul_of_nonneg_right hPpow (by positivity : 0 ≤ 8 * Real.sqrt ξ⁻¹))
      hExp2 (Real.exp_pos _).le (by positivity)
    linarith only [hStep]
  have hSumLe :
      c_gap⁻¹ * Real.exp (-c_gap * (Real.log (n : ℝ)) ^ 2) +
        (n : ℝ) ^ P * C_H * Real.exp (-(Real.log (n : ℝ)) ^ 2) +
        4 * (n : ℝ) ^ (5 * P + 5) * (2 * Real.sqrt ξ⁻¹) * Real.exp (-(ξ / 8) * (Real.log (n : ℝ)) ^ 2) ≤
      (c_gap⁻¹ + 2 * C_H + 8 * Real.sqrt ξ⁻¹) * (n : ℝ) ^ (5 * P + 8) * Real.exp (-c₀ * (Real.log (n : ℝ)) ^ 2) := by
    linarith only [h1, h2, h3]
  refine (hSumLe.trans hRateAbs).trans ?_
  have hcInv : 1 ≤ c⁻¹ := (one_le_inv₀ hcPos).mpr ((min_le_right _ _).trans (by norm_num))
  have hcLe : c ≤ c₀ / 2 := (min_le_left _ _).trans (by linarith only [hc₀Pos])
  have hExpC : Real.exp (-(c₀ / 2) * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcLe) (sq_nonneg _))
  exact hExpC.trans (le_mul_of_one_le_left (Real.exp_pos _).le hcInv)

end

end AggarwalHuang
