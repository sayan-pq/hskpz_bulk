import AggarwalHuang.RecenteringCoarseHolder
import SixVertexJams.FreeBrownianBlockLaw

/-!
# From no-floor bridge gaps to Proposition 7.2

The floor is removed using the gap ordering of Proposition 5.1.
The endpoint centering turns TOP and MED into the bounded endpoint
condition of Corollary 4.30. Its proof gives the sharper slack
(2(log k)^{24}) before rounding up to ((log k)^{25}).
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

abbrev orderedBridgeBlock {m : ℕ} : Set (Block m) := freeBlockOrdered m

/-- The non-intersecting bridges with no lower or upper boundary. -/
def noWallBlockMeasure (a b : ℝ) (m : ℕ) (L : Ensemble) : Measure (Block m) :=
  let μ := blockBridgeMeasure 1 a b 0 m L
  (μ orderedBridgeBlock)⁻¹ • μ.restrict orderedBridgeBlock

theorem noWallBlockMeasure_isProbability (a b : ℝ) (m : ℕ) (L : Ensemble)
    (h : 0 < blockBridgeMeasure 1 a b 0 m L orderedBridgeBlock) :
    IsProbabilityMeasure (noWallBlockMeasure a b m L) := by
  constructor
  rw [noWallBlockMeasure,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)

def blockGapsLe {m : ℕ} (Z W : Block m) : Prop :=
  ∀ (p q : Fin (m+1)), p < q → ∀ u : UnitTime, Z p u - Z q u ≤ W p u - W q u

/-- Proposition 5.1 specialized to removing the lower wall with identical endpoints. -/
def HasLowerWallGapCoupling : Prop :=
  ∀ (m : ℕ) (a b : ℝ), a < b → ∀ L : Ensemble, StrictlyOrdered L →
    0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z} →
    ∃ coupling : Measure (Block m × Block m),
      coupling.map Prod.fst = avoidanceBlockMeasure 1 a b 0 m L ∧
      coupling.map Prod.snd = noWallBlockMeasure a b m L ∧
      (∀ᵐ z ∂coupling, blockGapsLe z.1 z.2)

def blockGapEvent (m k : ℕ) (a b : ℝ) (D : Set ℝ) (R η : ℝ) : Set (Block m) :=
  {Z | ∀ p q : Fin (m+1), p < q → q.val < k →
    ∀ w : UnitTime, physicalTime a b w ∈ D →
      Z p w - Z q w ≤ R*(onScaleRankHeight q - onScaleRankHeight p)+η*onScaleInverseRank p}

theorem measurableSet_blockGapEvent (m k : ℕ) (a b : ℝ) (D : Set ℝ) (R η : ℝ) :
    MeasurableSet (blockGapEvent m k a b D R η) := by
  let E (p q : Fin (m+1)) := {Z : Block m | p < q → q.val < k →
    ∀ w : UnitTime, physicalTime a b w ∈ D →
      Z p w-Z q w ≤ R*(onScaleRankHeight q-onScaleRankHeight p)+η*onScaleInverseRank p}
  have hE (p q : Fin (m+1)) : MeasurableSet (E p q) := by
    by_cases hp : p < q
    · by_cases hq : q.val < k
      · have h := measurableSet_forall_continuous_nonpos_on (physicalTime a b ⁻¹' D)
          (fun (Z : Block m) u => Z p u-Z q u-(R*(onScaleRankHeight q-onScaleRankHeight p)+η*onScaleInverseRank p))
          (fun Z => ((Z p).continuous.sub (Z q).continuous).sub continuous_const)
          (fun u => (((continuous_eval_const u).measurable.comp (measurable_pi_apply p)).sub
            ((continuous_eval_const u).measurable.comp (measurable_pi_apply q))).sub_const _)
        simpa only [E,hp,hq,true_implies,mem_preimage,sub_nonpos] using h
      · simp [E,hq]
    · simp [E,hp]
  have hEq : blockGapEvent m k a b D R η = ⋂ p, ⋂ q, E p q := by ext Z; simp [blockGapEvent,E]
  rw [hEq]
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter (hE p)

theorem blockGapEvent_removeWall_failure_le {m k : ℕ} {a b R η : ℝ} {D : Set ℝ}
    (h : HasLowerWallGapCoupling) (hab : a<b) {L : Ensemble} (hO : StrictlyOrdered L)
    (hP : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z}) :
    avoidanceBlockMeasure 1 a b 0 m L (blockGapEvent m k a b D R η)ᶜ ≤
      noWallBlockMeasure a b m L (blockGapEvent m k a b D R η)ᶜ := by
  obtain ⟨π,hπ₁,hπ₂,hOrder⟩ := h m a b hab L hO hP
  let E := blockGapEvent m k a b D R η
  have hE : MeasurableSet Eᶜ := (measurableSet_blockGapEvent _ _ _ _ _ _ _).compl
  rw [← hπ₁, ← hπ₂, Measure.map_apply measurable_fst hE,Measure.map_apply measurable_snd hE]
  apply measure_mono_ae
  filter_upwards [hOrder] with zw hzw hBad hGood
  apply hBad
  exact fun p q hp hq t ht => (hzw p q hp t).trans (hGood p q hp hq t ht)

theorem blockGapEvent_mono_slack {m k : ℕ} {a b R η η' : ℝ} {D : Set ℝ} (h : η ≤ η') :
    blockGapEvent m k a b D R η ⊆ blockGapEvent m k a b D R η' := by
  intro Z hZ p q hp hq t ht
  refine (hZ p q hp hq t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_right h ?_) _)
  exact Real.rpow_nonneg (by positivity) _

theorem extractBlock_affineShift_mem_gapEvent_iff {m k : ℕ} (hk : k ≤ m+1)
    {a b : ℝ} (hab : a < b) {D : Set ℝ} (hD : D ⊆ Icc a b) (L : Ensemble) (p q R : ℝ) :
    extractBlock a b 0 m (affineShift p q L) ∈ blockGapEvent m k a b D R ((Real.log k)^25) ↔
      L ∈ onScaleGapEvent k D R := by
  constructor
  · intro h i j hij hj t ht
    let u := unitTimeOfInterval a b hab ⟨t,hD ht⟩
    have hu : physicalTime a b u = t := physicalTime_unitTimeOfInterval hab ⟨t,hD ht⟩
    let i' : Fin (m+1) := ⟨i,hij.trans (hj.trans_le hk)⟩
    let j' : Fin (m+1) := ⟨j,hj.trans_le hk⟩
    have hP := h i' j' hij hj u (by rwa [hu])
    simp only [extractBlock,zero_add,ContinuousMap.comp_apply,affineShift_apply,hu,add_sub_add_right_eq_sub] at hP
    exact hP
  · intro h i j hij hj u hu
    have hP := h (i : ℕ) (j : ℕ) hij hj (physicalTime a b u) hu
    simpa only [gapAllowance,extractBlock,zero_add,ContinuousMap.comp_apply,affineShift_apply,
      add_sub_add_right_eq_sub] using hP

/-- Corollary 4.30 in the form supplied by (21.8) and its mesh proof. -/
def HasSharpenedNoWallGapEstimates : Prop :=
  ∀ A > 1, ∀ B > 1, ∃ c > 0, ∃ C₁ > 1, ∃ C₂ > 1, ∀ᶠ m : ℕ in atTop,
    ∀ T ∈ Icc C₁ (A*C₁), ∀ (a b : ℝ), b-a = T*onScaleTime (m+1) →
    ∀ L : Ensemble, StrictlyOrdered L →
      (∀ j ≤ m, |L j a| ≤ B*onScaleTime (m+1)^2 ∧ |L j b| ≤ B*onScaleTime (m+1)^2) →
      0 < blockBridgeMeasure 1 a b 0 m L orderedBridgeBlock →
      noWallBlockMeasure a b m L
        (blockGapEvent m ((m+1)/2) a b (Icc (a+(b-a)/4) (b-(b-a)/4)) C₂
          (2*(Real.log (m+1 : ℕ))^24))ᶜ ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-c*(Real.log (m+1 : ℕ))^2))

private theorem eventual_log_half_slack_le :
    ∀ᶠ m : ℕ in atTop, 2*(Real.log (m+1 : ℕ))^24 ≤ (Real.log (((m+1)/2 : ℕ) : ℝ))^25 := by
  have hLog : Tendsto (fun m : ℕ => Real.log ((m : ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [hLog.eventually_ge_atTop (2*Real.log 3),
    hLog.eventually_ge_atTop ((2 : ℝ)^26), eventually_ge_atTop (2 : ℕ)]
    with m hLg hLarge hm
  let k := m+1
  let l := Real.log (k : ℝ)
  have hk : 0 < k := by dsimp [k]; omega
  have h : k ≤ 3*(k/2) := by dsimp [k]; omega
  have h₀ : 0 < (k/2 : ℕ) := by dsimp [k]; omega
  have hL := Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr h)
  push_cast at hL
  rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr h₀.ne')] at hL
  have hl : 2*Real.log 3 ≤ l := by simpa only [l,k,Nat.cast_add,Nat.cast_one] using hLg
  have hBig : (2 : ℝ)^26 ≤ l := by simpa only [l,k,Nat.cast_add,Nat.cast_one] using hLarge
  have hl₀ : 0 ≤ l := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  have hHalf : l/2 ≤ Real.log (((k/2 : ℕ) : ℝ)) := by change _ ≤ Real.log _; linarith only [hL,hl]
  change 2*l^24 ≤ (Real.log (((k/2 : ℕ) : ℝ)))^25
  apply le_trans _ (pow_le_pow_left₀ (div_nonneg hl₀ (by norm_num)) hHalf 25)
  rw [div_pow,le_div_iff₀ (by positivity : 0 < (2 : ℝ)^25),pow_succ l 24]
  have hAux := mul_le_mul_of_nonneg_left hBig (pow_nonneg hl₀ 24)
  calc
    _ = l^24*(2:ℝ)^26 := by rw [pow_succ]; ring
    _ ≤ _ := hAux

private def gapEndpointExterior (m : ℕ) (A B : ℝ) : Set Ensemble :=
  topEvent (B*onScaleTime (m+1)^2) (onScaleEndpoints (m+1) A) ∩
    mediumEvent m (-B*onScaleTime (m+1)^2) (B*onScaleTime (m+1)^2) (onScaleEndpoints (m+1) A)

private theorem measurableSet_gapEndpointExterior (m : ℕ) (A B : ℝ) :
    MeasurableSet[exteriorSigma 0 m (-A*onScaleTime (m+1)) (A*onScaleTime (m+1))]
      (gapEndpointExterior m A B) := by
  let S := onScaleTime (m+1)
  let a := -A*S
  let b := A*S
  let R := B*S^2
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m a b
  have hEval (i : ℕ) (t : ℝ) (ht : t ∈ ({a,b} : Set ℝ)) :
      Measurable (fun L : Ensemble => L i t+t^2/Real.sqrt 2) := by
    apply Measurable.add_const
    apply measurable_eval_exterior
    rw [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> simp
  let X (j : ℕ) := {L : Ensemble | |L j a+a^2/Real.sqrt 2| ≤ R} ∩
    {L : Ensemble | |L j b+b^2/Real.sqrt 2| ≤ R}
  have hX (j : ℕ) : MeasurableSet (X j) :=
    (measurableSet_le (hEval j a (mem_insert _ _)).abs measurable_const).inter
      (measurableSet_le (hEval j b (mem_insert_of_mem _ (mem_singleton _))).abs measurable_const)
  have hEq : gapEndpointExterior m A B = X 0 ∩ X m := by
    ext L
    simp only [gapEndpointExterior,mem_inter_iff,mem_topEvent,parabolicResidual,zero_mul,sub_zero,
      X,mem_setOf_eq,onScaleEndpoints,mediumEvent,mem_Icc,abs_le,S,a,b,R]
    constructor
    · intro h
      refine ⟨⟨h.1 _ (mem_insert _ _),h.1 _ (mem_insert_of_mem _ (mem_singleton _))⟩,?_⟩
      have ha := h.2 _ (mem_insert _ _)
      have hb := h.2 _ (mem_insert_of_mem _ (mem_singleton _))
      exact ⟨⟨by linarith only [ha.2],by linarith only [ha.1]⟩,
        ⟨by linarith only [hb.2],by linarith only [hb.1]⟩⟩
    · intro h
      refine ⟨fun t ht => ?_,fun t ht => ?_⟩ <;> rw [mem_insert_iff,mem_singleton_iff] at ht
      · rcases ht with rfl | rfl
        · exact h.1.1
        · exact h.1.2
      · rcases ht with rfl | rfl
        · exact ⟨by linarith only [h.2.1.2],by linarith only [h.2.1.1]⟩
        · exact ⟨by linarith only [h.2.2.2],by linarith only [h.2.2.1]⟩
  rw [hEq]
  exact (hX 0).inter (hX m)

private theorem gapEndpoint_height {m : ℕ} {A B : ℝ} {L : Ensemble}
    (hO : StrictlyOrdered L) (hE : L ∈ gapEndpointExterior m A B)
    {j : ℕ} (hj : j ≤ m) {t : ℝ} (ht : t ∈ onScaleEndpoints (m+1) A) :
    |L j t + t^2 / Real.sqrt 2| ≤ B*onScaleTime (m+1)^2 := by
  have hTop := (abs_le.mp ((mem_topEvent.mp hE.1) t ht)).2
  have hBot := hE.2 t ht
  have hOrd : StrictAnti (fun j => L j t) := strictAnti_nat_of_succ_lt fun j => hO j t
  have h₁ := hOrd.antitone (Nat.zero_le j)
  have h₂ := hOrd.antitone hj
  simp only [parabolicResidual,zero_mul,sub_zero] at hTop
  change -B*onScaleTime (m+1)^2 ≤ -L m t-t^2/Real.sqrt 2 ∧
    -L m t-t^2/Real.sqrt 2 ≤ B*onScaleTime (m+1)^2 at hBot
  exact abs_le.mpr ⟨by linarith only [hBot.2,h₂],by linarith only [hTop,h₁]⟩

set_option maxHeartbeats 2300000 in
private theorem eventually_gapEstimate_of_noWall {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (hCouple : HasLowerWallGapCoupling)
    (hNW : HasSharpenedNoWallGapEstimates) {B : ℝ} (hB : 1 ≤ B) :
    ∃ c > 0, ∃ A > B, ∃ R > 1, ∀ᶠ m : ℕ in atTop,
      μ (gapEndpointExterior m A B ∩
        (onScaleGapEvent ((m+1)/2) (onScaleInterval (m+1) (A/2)) R)ᶜ) ≤
        ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log (m+1 : ℕ))^2)) := by
  obtain ⟨c,hc,C₁,hC₁,R,hR,hBound⟩ := hNW (2*(B+1)) (by linarith) (B+1) (by linarith)
  let A := (B+1)*C₁
  have hA : B < A := by
    have h := mul_lt_mul_of_pos_left hC₁ (by linarith : 0 < B+1)
    dsimp [A]
    linarith
  refine ⟨c,hc,A,hA,R,hR,?_⟩
  filter_upwards [hBound,eventual_log_half_slack_le] with m hNWm hSlack
  let k := m+1
  let S := onScaleTime k
  let a := -A*S
  let b := A*S
  let D := onScaleInterval k (A/2)
  let q := (A*S)^2/Real.sqrt 2
  let E := gapEndpointExterior m A B
  let F := (blockGapEvent m (k/2) a b D R ((Real.log (k/2 : ℕ))^25))ᶜ
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos m)
  have hAS : 0 < A*S := by positivity
  have hab : a < b := by dsimp [a,b]; linarith
  have hT : b-a = (2*A)*S := by dsimp [a,b]; ring
  have hTime : 2*A ∈ Icc C₁ ((2*(B+1))*C₁) := by
    dsimp [A]
    refine ⟨?_,by ring_nf; exact le_rfl⟩
    nlinarith only [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ C₁ by linarith), hC₁]
  have hQuarter : D = Icc (a+(b-a)/4) (b-(b-a)/4) := by
    unfold D onScaleInterval
    congr 1 <;> dsimp [a,b,S] <;> ring
  have hD : D ⊆ Icc a b := by
    intro t ht
    exact ⟨by linarith only [ht.1,hAS],by linarith only [ht.2,hAS]⟩
  have hE : MeasurableSet[exteriorSigma 0 m a b] E := measurableSet_gapEndpointExterior m A B
  have hE' : MeasurableSet E := exteriorSigma_le 0 m a b _ hE
  have hF : MeasurableSet F := (measurableSet_blockGapEvent _ _ _ _ _ _ _).compl
  let sample (L : Ensemble) := extractBlock a b 0 m (affineShift 0 q L)
  have hLaw := (hG.conditional_affineShift hab 0 m (p := fun _ => 0) (q := fun _ => q)
    measurable_const measurable_const hF).2 E hE
  have hPre : sample ⁻¹' F = (onScaleGapEvent (k/2) D R)ᶜ := by
    ext L
    change (sample L ∉ _) ↔ (L ∉ _)
    exact not_congr (extractBlock_affineShift_mem_gapEvent_iff (by dsimp [k]; omega) hab hD L 0 q R)
  have hInner : ∀ᵐ L ∂(μ.restrict E), avoidanceBlockMeasure 1 a b 0 m (affineShift 0 q L) F ≤
      ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log k)^2)) := by
    filter_upwards [ae_restrict_of_ae (hG.2.2 a b 0 m hab).1, ae_restrict_of_ae hG.2.1,
      ae_restrict_mem hE'] with L hP hO hIn
    let L' := affineShift 0 q L
    have hO' : StrictlyOrdered L' := fun j t => by simpa only [L',affineShift_apply,add_lt_add_iff_right] using hO j t
    have hP' : 0 < blockBridgeMeasure 1 a b 0 m L' {Z | AcceptsBlock a b 0 m L' Z} := by
      simpa only [L',blockBridgeMeasure_acceptance_affineShift] using hP
    have hPos' : 0 < blockBridgeMeasure 1 a b 0 m L' orderedBridgeBlock :=
      hP'.trans_le (measure_mono (fun _ h => mem_freeBlockOrdered.mpr h.1))
    have hHeight (j : ℕ) (hj : j ≤ m) : |L' j a| ≤ (B+1)*S^2 ∧ |L' j b| ≤ (B+1)*S^2 := by
      have hEa := gapEndpoint_height hO hIn hj (t := a) (mem_insert _ _)
      have hEb := gapEndpoint_height hO hIn hj (t := b) (mem_insert_of_mem _ (mem_singleton _))
      have ha2 : a^2/Real.sqrt 2 = q := by dsimp [a,q]; ring
      have hb2 : b^2/Real.sqrt 2 = q := rfl
      rw [ha2] at hEa
      rw [hb2] at hEb
      have hh : B*S^2 ≤ (B+1)*S^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact ⟨by simpa only [L',affineShift_apply,zero_mul,zero_add] using hEa.trans hh,
        by simpa only [L',affineShift_apply,zero_mul,zero_add] using hEb.trans hh⟩
    have hFree := hNWm (2*A) hTime a b hT L' hO' hHeight hPos'
    rw [← hQuarter] at hFree
    exact (blockGapEvent_removeWall_failure_le hCouple hab hO' hP').trans
      ((measure_mono (compl_subset_compl.mpr (blockGapEvent_mono_slack hSlack))).trans hFree)
  change μ (E ∩ _) ≤ _
  rw [← hPre]
  change μ (E ∩ sample ⁻¹' F) = _ at hLaw
  rw [hLaw]
  refine (lintegral_mono_ae hInner).trans ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' prob_le_one

set_option maxHeartbeats 1200000 in
/-- Proposition 7.2 from Corollary 4.30 and the no-floor comparison. -/
theorem hasGapEstimates_of_noWall {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (hCouple : HasLowerWallGapCoupling)
    (hNW : HasSharpenedNoWallGapEstimates) : HasGapEstimates μ := by
  intro B hB
  obtain ⟨c,hc,A,hA,R,hR,h⟩ := eventually_gapEstimate_of_noWall hG hCouple hNW hB
  let p (k : ℕ) := μ (gapEndpointExterior (k-1) A B ∩
    (onScaleGapEvent (((k-1)+1)/2) (onScaleInterval ((k-1)+1) (A/2)) R)ᶜ)
  have hk : Tendsto (fun n : ℕ => n-1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b+1,fun n hn => by omega⟩
  have he : ∀ᶠ k : ℕ in atTop, p k ≤ ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log k)^2)) := by
    filter_upwards [hk.eventually h,eventually_gt_atTop (0 : ℕ)] with k hK kpos
    have hkEq : k-1+1 = k := by omega
    simpa only [p,Function.comp_apply,hkEq] using hK
  obtain ⟨c',hc',hTail⟩ := absorb_constants_in_exp_log_tail (fun _ => prob_le_one) (inv_pos.mpr hc) hc he
  refine ⟨c',hc',A,hA,R,hR,?_⟩
  intro i
  simpa only [p,Nat.add_sub_cancel,gapEndpointExterior] using hTail (i+1) (Nat.succ_pos i)

/-- Theorem 3.8 reduced to the bridge estimates and Proposition 6.3. -/
theorem hasOnScaleEstimates_of_bridge_bounds {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (hMedium : HasMediumScaleEstimates μ)
    (hTail : HasCenteredBottomBridgeTails) (hHolder : HasCenteredBridgeInteriorHolder)
    (hCouple : HasLowerWallGapCoupling) (hNW : HasSharpenedNoWallGapEstimates) :
    HasOnScaleEstimates μ :=
  hasOnScaleEstimates_of_parts hMedium (hasRegularEstimates_of_bridge_bounds hG hTail hHolder)
    (hasGapEstimates_of_noWall hG hCouple hNW)

end

end AggarwalHuang
