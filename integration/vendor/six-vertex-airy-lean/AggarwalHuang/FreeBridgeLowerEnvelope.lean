import AggarwalHuang.FreeBridgeEnvelope
import AggarwalHuang.FreeBridgeHeightComparison
import AggarwalHuang.TopBridgeNormalization

/-!
# A lower envelope for the bottom curve of an avoidance block

Reflection gives the lower envelope of a free bridge. Adding the
actual floor can only increase its bottom path.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

theorem freeBridge_lowerEnvelope_tail {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) {M r R ε : ℝ}
    (hX : ∀ i, -M ≤ x i) (hY : ∀ i, -M ≤ y i)
    (hr : r < R) (hε : 0 < ε) (hε' : ε < 1/4)
    (hTail : hermitianBridgeEigenMeasure (m+1) {p | r < ‖p‖} ≤ ENNReal.ofReal ε) :
    freeOrderedBridgeMeasure x y {p | ∃ t : UnitTime, p (Fin.last m) t < -(M+1+R)} ≤
      ENNReal.ofReal (2*ε) := by
  let u (i : Fin (m+1)) := -x i.rev
  let v (i : Fin (m+1)) := -y i.rev
  have hu : StrictAnti u := fun _ _ h => neg_lt_neg (hx (Fin.rev_lt_rev.mpr h))
  have hv : StrictAnti v := fun _ _ h => neg_lt_neg (hy (Fin.rev_lt_rev.mpr h))
  have hU (i : Fin (m+1)) : u i ≤ M := neg_le.mp (hX i.rev)
  have hV (i : Fin (m+1)) : v i ≤ M := neg_le.mp (hY i.rev)
  have h := freeBridge_upperEnvelope_tail hu hv hU hV hr hε hε' hTail
  let E : Set (Block m) := {p | ∃ t : UnitTime, M+1+R < p 0 t}
  have hE : MeasurableSet E := by
    apply IsOpen.measurableSet
    have he : E = ⋃ t : UnitTime, {p : Block m | M+1+R < p 0 t} := by ext p; simp [E]
    rw [he]
    exact isOpen_iUnion fun t => isOpen_lt continuous_const
      ((continuous_eval_const t).comp (continuous_apply 0))
  change (freeBrownianBlockLaw u v hu hv : Measure (Block m)) E ≤ _ at h
  rw [← freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hu hv] at h
  change freeOrderedBridgeMeasure (fun i => -x i.rev) (fun i => -y i.rev) E ≤ _ at h
  rw [← freeOrderedBridgeMeasure_map_reflect,Measure.map_apply
    (continuous_reflectBridgeGroup _).measurable hE] at h
  have he : reflectBridgeGroup ⁻¹' E =
      {p : Block m | ∃ t : UnitTime, p (Fin.last m) t < -(M+1+R)} := by
    ext p
    simp only [mem_setOf_eq,mem_preimage,E,reflectBridgeGroup_apply,Fin.rev_zero]
    exact exists_congr fun t => by constructor <;> intro h <;> linarith only [h]
  exact he ▸ h

/-- The bottom curve of a physical top block has a lower envelope
controlled by the free Hermitian-bridge reference. -/
theorem avoidanceBlockMeasure_bottom_pathLowerTail
    {a b : ℝ} (hab : a < b) (m : ℕ) {X : Ensemble} (hOX : StrictlyOrdered X)
    (hX : 0 < blockBridgeMeasure 1 a b 0 m X {Z | AcceptsBlock a b 0 m X Z})
    {M r R ε : ℝ}
    (ha : ∀ i : Fin (m+1), -M ≤ X i.val a / Real.sqrt (b-a))
    (hb : ∀ i : Fin (m+1), -M ≤ X i.val b / Real.sqrt (b-a))
    (hr : r < R) (hε : 0 < ε) (hε' : ε < 1/4)
    (hTail : hermitianBridgeEigenMeasure (m+1) {p | r < ‖p‖} ≤ ENNReal.ofReal ε) :
    avoidanceBlockMeasure 1 a b 0 m X
      {p | ∃ t : UnitTime, p (Fin.last m) t < -Real.sqrt (b-a)*(M+1+R)} ≤
        ENNReal.ofReal (2*ε) := by
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  let x := normalizedEndpoint a b 0 a m X
  let y := normalizedEndpoint a b 0 b m X
  let f : UnitPath := d⁻¹ • (X (m+1)).comp (physicalTime a b)
  have hf : normalizedFloor a b 0 m X = fun t => (f t : EReal) := by
    funext t
    simp only [normalizedFloor,sub_zero,f,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.comp_apply,div_eq_inv_mul,d]
  have hEnd (s : ℝ) : StrictAnti (normalizedEndpoint a b 0 s m X) :=
    Fin.strictAnti_iff_succ_lt.mpr fun i =>
      (div_lt_div_iff_of_pos_right hd).mpr (by simpa [sub_zero] using hOX i.val s)
  have hP := normalizedTopBridge_pos hab 0 m X hX
  rw [hf] at hP
  obtain ⟨π,hπL,hπR,hπ⟩ := exists_freeBridge_below_wall (hEnd a) (hEnd b) f hP
  let F : Set (Block m) := {p | ∃ t : UnitTime, p (Fin.last m) t < -(M+1+R)}
  have hF : MeasurableSet F := by
    apply IsOpen.measurableSet
    have hEq : F = ⋃ t : UnitTime, {p : Block m | p (Fin.last m) t < -(M+1+R)} := by ext p; simp [F]
    rw [hEq]
    exact isOpen_iUnion fun t =>
      isOpen_lt ((continuous_eval_const t).comp (continuous_apply (Fin.last m))) continuous_const
  have hμ : avoidanceBlockMeasure 1 a b 0 m X (normalizeTopBlock a b 0 ⁻¹' F) =
      π.toMeasure (Prod.snd ⁻¹' F) := by
    rw [avoidanceBlockMeasure_normalized_preimage hab 0 m X hF,hf,
      ← Measure.map_apply measurable_snd hF,← Measure.snd,hπR]
    rw [normalizedRestriction,Measure.smul_apply,Measure.restrict_apply hF,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hPre : normalizeTopBlock a b 0 ⁻¹' F =
      {p | ∃ t : UnitTime, p (Fin.last m) t < -d*(M+1+R)} := by
    ext p
    change (∃ t : UnitTime, normalizeTopBlock a b 0 p (Fin.last m) t < -(M+1+R)) ↔ _
    simp only [normalizeTopBlock_apply,sub_zero,mem_setOf_eq,d,div_lt_iff₀ hd]
    exact exists_congr fun t => by rw [neg_mul,neg_mul,mul_comm (M+1+R)]
  rw [← hPre,hμ]
  have hComp : π.toMeasure (Prod.snd ⁻¹' F) ≤ π.toMeasure (Prod.fst ⁻¹' F) := by
    apply measure_mono_ae
    filter_upwards [hπ] with p hp
    rintro ⟨t,ht⟩
    exact ⟨t,(hp (Fin.last m) t).trans_lt ht⟩
  refine hComp.trans ?_
  rw [← Measure.map_apply measurable_fst hF,← Measure.fst,hπL]
  exact freeBridge_lowerEnvelope_tail (hEnd a) (hEnd b)
    (by simpa [normalizedEndpoint] using ha) (by simpa [normalizedEndpoint] using hb) hr hε hε' hTail

end
end AggarwalHuang
