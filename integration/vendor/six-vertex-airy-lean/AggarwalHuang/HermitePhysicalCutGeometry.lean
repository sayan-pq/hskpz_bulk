import AggarwalHuang.HermitePhysicalEdgeLimit
import AggarwalHuang.FiniteBridgeOrderSection
import SixVertexJams.BrownianGibbsTestFunctions

/-!
# Match the physical cut with a normalized-time finite bridge segment
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped Topology

noncomputable section

theorem continuous_affineSegmentEnsemble {n : ℕ} (a b c v : ℝ) :
    Continuous (affineSegmentEnsemble (n := n) a b c v) := by
  apply continuous_pi
  intro j
  by_cases hj : j < n
  · simp only [affineSegmentEnsemble,dif_pos hj]
    exact (((ContinuousMap.continuous_precomp
      ⟨localSegmentParameter a b,continuous_localSegmentParameter a b⟩).comp
      (continuous_apply (Fin.rev ⟨j,hj⟩))).const_smul c).add continuous_const
  · simpa only [affineSegmentEnsemble,dif_neg hj] using
      (continuous_const : Continuous (fun _ : BridgeFamily n => (0 : Probe.ContinuousPath)))

theorem physicalTime_mem_Icc {a b : ℝ} (hab : a ≤ b) (u : UnitTime) :
    physicalTime a b u ∈ Icc a b := by
  rw [physicalTime_apply]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hab) u.property.1]
  · linarith only [mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr hab)]

private theorem physicalTime_localSegmentParameter {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) : physicalTime a b (localSegmentParameter a b t) = t := by
  have hd := sub_pos.mpr hab
  have h₀ : 0 ≤ (t-a)/(b-a) := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have h₁ : (t-a)/(b-a) ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right ht.2 a)
  rw [physicalTime_apply]
  change a+(b-a)*min 1 (max 0 ((t-a)/(b-a))) = t
  rw [max_eq_right h₀,min_eq_right h₁,← mul_div_assoc,mul_div_cancel_left₀ _ hd.ne']
  ring

private theorem bridgeCutPath_eval_localSegmentParameter {a b t : UnitTime}
    (hab : a < b) (ht : t ∈ Icc a b) (p : UnitPath) :
    bridgeCutPath a b hab.le p (localSegmentParameter a b t) = p t := by
  change p (bridgeCutTime a b hab.le (localSegmentParameter a b t)) = p t
  congr 1
  apply Subtype.ext
  rw [bridgeCutTime_coe]
  exact physicalTime_localSegmentParameter (show (a:ℝ) < b from hab) ⟨ht.1,ht.2⟩

theorem physicalBridgeTime_strictMono_of_unclipped {h a b : ℝ}
    (hh : 0 < h) (hab : a < b) (ha : |h*a| ≤ 1/2) (hb : |h*b| ≤ 1/2) :
    physicalBridgeTime h a < physicalBridgeTime h b := by
  change (physicalBridgeTime h a : ℝ) < physicalBridgeTime h b
  rw [physicalBridgeTime_affine ha,physicalBridgeTime_affine hb]
  linarith only [mul_lt_mul_of_pos_left hab hh]

theorem physicalBridgeTime_cutTime {h a b : ℝ}
    (hab : a < b) (hClip : ∀ t ∈ Icc a b, |h*t| ≤ 1/2)
    (hu : physicalBridgeTime h a ≤ physicalBridgeTime h b) (s : UnitTime) :
    physicalBridgeTime h (physicalTime a b s) =
      bridgeCutTime (physicalBridgeTime h a) (physicalBridgeTime h b) hu s := by
  apply Subtype.ext
  rw [physicalBridgeTime_affine (hClip _ (physicalTime_mem_Icc hab.le s)),bridgeCutTime_coe,
    physicalBridgeTime_affine (hClip a ⟨le_rfl,hab.le⟩),
    physicalBridgeTime_affine (hClip b ⟨hab.le,le_rfl⟩),physicalTime_apply]
  ring

theorem affineSegmentEnsemble_eq_physicalEdgeEnsemble_on_cut
    {n : ℕ} {a b : ℝ} (hab : a < b) (hClip : ∀ t ∈ Icc a b, |hermiteEdgeStep n*t| ≤ 1/2)
    (hub : physicalBridgeTime (hermiteEdgeStep n) a ≤ physicalBridgeTime (hermiteEdgeStep n) b)
    (p : BridgeFamily n) {j : ℕ} (hj : j < n) (s : UnitTime) :
    affineSegmentEnsemble a b (physicalEdgeHeightScale n) (physicalEdgeHeightOffset n)
      (bridgeFamilyInterior (physicalBridgeTime (hermiteEdgeStep n) a)
        (physicalBridgeTime (hermiteEdgeStep n) b) hub p) j (physicalTime a b s) =
      physicalEdgeEnsemble n p j (physicalTime a b s) := by
  rw [affineSegmentEnsemble_apply_physical hab _ _ _ hj,physicalEdgeEnsemble_apply_of_lt hj,
    physicalBridgeTime_cutTime hab hClip hub]
  rfl

theorem avoidanceBlockMeasure_eq_of_local_agreement
    {a b d : ℝ} {k m : ℕ} {L L' : Ensemble}
    (h : ∀ j ≤ k+m+1, ∀ s : UnitTime, L j (physicalTime a b s) = L' j (physicalTime a b s)) :
    avoidanceBlockMeasure d a b k m L = avoidanceBlockMeasure d a b k m L' := by
  have h₀ : physicalTime a b unitTimeZero = a := by simp [physicalTime_apply,unitTimeZero]
  have h₁ : physicalTime a b unitTimeOne = b := by simp [physicalTime_apply,unitTimeOne]
  have hBridge : blockBridgeMeasure d a b k m L = blockBridgeMeasure d a b k m L' := by
    rw [blockBridgeMeasure_eq_pi,blockBridgeMeasure_eq_pi]
    congr 1
    funext i
    have hJ : k+i.val ≤ k+m+1 := by have := i.isLt; omega
    have ha := h (k+i.val) hJ unitTimeZero
    have hb := h (k+i.val) hJ unitTimeOne
    rw [h₀] at ha
    rw [h₁] at hb
    rw [ha,hb]
  have hA : {z | AcceptsBlock a b k m L z} = {z | AcceptsBlock a b k m L' z} := by
    ext z
    simp only [mem_setOf_eq,AcceptsBlock]
    simp_rw [h (k+m+1) le_rfl, h (k-1) (by omega)]
  unfold avoidanceBlockMeasure
  rw [hBridge,hA]

def physicalExteriorFromCut {n k m : ℕ} {a b : ℝ} (I : Finset (ExteriorIndex k m a b))
    (hI : ∀ i : I, i.val.val.1 < n)
    (o : ExteriorBridgeFamily n) (z : BridgeFamily n) : I → ℝ := fun i =>
  let h := hermiteEdgeStep n
  let s := i.val.val.2
  let j := i.val.val.1
  let u := physicalBridgeTime h s
  let A := physicalBridgeTime h a
  let B := physicalBridgeTime h b
  let r := Fin.rev ⟨j,hI i⟩
  physicalEdgeHeightScale n *
    (if s ≤ a then (o r).1 (localSegmentParameter 0 A u)
      else if b ≤ s then (o r).2 (localSegmentParameter B 1 u)
      else z r (localSegmentParameter a b s)) + physicalEdgeHeightOffset n

theorem measurable_physicalExteriorFromCut {n k m : ℕ} {a b : ℝ}
    (I : Finset (ExteriorIndex k m a b)) (hI : ∀ i : I, i.val.val.1 < n) :
    Measurable (fun p : ExteriorBridgeFamily n × BridgeFamily n => physicalExteriorFromCut I hI p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  unfold physicalExteriorFromCut
  apply Measurable.add_const
  apply Measurable.const_mul
  split_ifs
  · exact (continuous_eval_const _).measurable.comp
      (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst))
  · exact (continuous_eval_const _).measurable.comp
      (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst))
  · exact (continuous_eval_const _).measurable.comp ((measurable_pi_apply _).comp measurable_snd)

theorem physicalExteriorFromCut_replaceSubset {n k m : ℕ} {a b : ℝ}
    {I : Finset (ExteriorIndex k m a b)} (hI : ∀ i : I, i.val.val.1 < n)
    (hK : k+m < n) (o : ExteriorBridgeFamily n) (z : BridgeFamily n) (Q : Block m) :
    physicalExteriorFromCut I hI o (replaceBridgeSubset (consecutiveRankEmbedding k hK) z Q) =
      physicalExteriorFromCut I hI o z := by
  funext i
  dsimp only [physicalExteriorFromCut]
  split_ifs with h₁ h₂
  · rfl
  · rfl
  · have h : i.val.val.1 ∉ Icc k (k+m) := fun h =>
      i.val.property ⟨h,lt_of_not_ge h₁,lt_of_not_ge h₂⟩
    have he := replaceBridgeSubset_rank_out hK z Q (hI i) h
    simp only [descendingBridgeRank] at he
    rw [he]

theorem physicalExteriorFromCut_eval {n k m : ℕ} {a b : ℝ}
    (hn : 0 < n) (hab : a < b)
    (hClip : ∀ t ∈ Icc a b, |hermiteEdgeStep n*t| ≤ 1/2)
    (hub : physicalBridgeTime (hermiteEdgeStep n) a ≤ physicalBridgeTime (hermiteEdgeStep n) b)
    {I : Finset (ExteriorIndex k m a b)} (hI : ∀ i : I, i.val.val.1 < n)
    (hIC : ∀ i : I, |hermiteEdgeStep n*i.val.val.2| ≤ 1/2)
    (p : BridgeFamily n) :
    physicalExteriorFromCut I hI
      (bridgeFamilyExterior (physicalBridgeTime (hermiteEdgeStep n) a)
        (physicalBridgeTime (hermiteEdgeStep n) b) p)
      (bridgeFamilyInterior (physicalBridgeTime (hermiteEdgeStep n) a)
        (physicalBridgeTime (hermiteEdgeStep n) b) hub p)
      = exteriorEvaluations I (physicalEdgeEnsemble n p) := by
  funext i
  let h := hermiteEdgeStep n
  let A := physicalBridgeTime h a
  let B := physicalBridgeTime h b
  let t := i.val.val.2
  let U := physicalBridgeTime h t
  let r := Fin.rev ⟨i.val.val.1,hI i⟩
  have hA := physicalBridgeTime_interior h a
  have hB := physicalBridgeTime_interior h b
  have hU := physicalBridgeTime_interior h t
  have hStep : 0 ≤ h := (hermiteEdgeStep_pos hn).le
  have hAc := physicalBridgeTime_affine (hClip a ⟨le_rfl,hab.le⟩)
  have hBc := physicalBridgeTime_affine (hClip b ⟨hab.le,le_rfl⟩)
  have hUc := physicalBridgeTime_affine (hIC i)
  change _ = physicalEdgeEnsemble n p i.val.val.1 t
  rw [physicalEdgeEnsemble_apply_of_lt (hI i)]
  dsimp only [physicalExteriorFromCut]
  split_ifs with hta hbt
  · have hup : U ≤ A := by
      change (U:ℝ) ≤ (A:ℝ)
      change (U:ℝ) = (1+h*t)/2 at hUc
      change (A:ℝ) = (1+h*a)/2 at hAc
      rw [hUc,hAc]
      linarith only [mul_le_mul_of_nonneg_left hta hStep]
    have he := bridgeCutPath_eval_localSegmentParameter (show unitTimeZero < A from hA.1)
      (show U ∈ Icc unitTimeZero A from ⟨U.property.1,hup⟩) (p r)
    change physicalEdgeHeightScale n * bridgeCutPath unitTimeZero A A.property.1
      (p r) (localSegmentParameter (unitTimeZero : ℝ) A U) + _ = _
    rw [he]
  · have hup : B ≤ U := by
      change (B:ℝ) ≤ (U:ℝ)
      change (U:ℝ) = (1+h*t)/2 at hUc
      change (B:ℝ) = (1+h*b)/2 at hBc
      rw [hUc,hBc]
      linarith only [mul_le_mul_of_nonneg_left hbt hStep]
    have he := bridgeCutPath_eval_localSegmentParameter (show B < unitTimeOne from hB.2)
      (show U ∈ Icc B unitTimeOne from ⟨hup,U.property.2⟩) (p r)
    change physicalEdgeHeightScale n * bridgeCutPath B unitTimeOne B.property.2
      (p r) (localSegmentParameter B (unitTimeOne : ℝ) U) + _ = _
    rw [he]
  · have ht : t ∈ Icc a b := ⟨le_of_not_ge hta,le_of_not_ge hbt⟩
    have he := physicalBridgeTime_cutTime hab hClip hub (localSegmentParameter a b t)
    rw [physicalTime_localSegmentParameter hab ht] at he
    change physicalEdgeHeightScale n *
      p r (bridgeCutTime A B hub (localSegmentParameter a b t)) + _ = _
    rw [← he]

end

end AggarwalHuang
