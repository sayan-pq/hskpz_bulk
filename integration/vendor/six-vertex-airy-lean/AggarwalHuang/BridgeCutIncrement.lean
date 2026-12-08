import AggarwalHuang.BridgeSectionBottomTail
import SixVertexJams.IndependentBridgeMesh

/-!
# Bottom increments of a bridge above a wall

Cut before or after the two observation times. The bottom curve is
unlikely to lie far below the chord in the cut segment. The opposite
endpoint of the chord is pinned by the original bridge.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem mem_bridgeExteriorAvoidance_order {m : ℕ} {a b : UnitTime}
    {f : UnitTime → EReal} {o : ExteriorBridgeFamily (m+1)}
    (ho : o ∈ bridgeExteriorAvoidance a b f) :
    Antitone (exteriorLeftEndpoint o) ∧ Antitone (exteriorRightEndpoint o) := by
  have hl : StrictAnti (exteriorLeftEndpoint o) :=
    fun i j hij => (ho.1 unitTimeOne).1 i j hij
  have hr : StrictAnti (exteriorRightEndpoint o) :=
    fun i j hij => (ho.2 unitTimeZero).1 i j hij
  exact ⟨hl.antitone,hr.antitone⟩

private theorem scale_deviation_le_of_cut {a b u : UnitTime} (hab : a < b) :
    Real.sqrt ((b:ℝ)-a)*bridgePointDeviation u ≤ Real.sqrt ((b:ℝ)-bridgeCutTime a b hab.le u) ∧
    Real.sqrt ((b:ℝ)-a)*bridgePointDeviation u ≤ Real.sqrt ((bridgeCutTime a b hab.le u:ℝ)-a) := by
  have hd : 0 ≤ (b:ℝ)-(a:ℝ) := sub_nonneg.mpr hab.le
  have hU : (u:ℝ)*(1-(u:ℝ)) ≤ 1-(u:ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right u.property.2 (sub_nonneg.mpr u.property.2)
  have hV : (u:ℝ)*(1-(u:ℝ)) ≤ (u:ℝ) := by
    have hh : 1-(u:ℝ) ≤ 1 := sub_le_self _ u.property.1
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh u.property.1
  have hσ : 0 ≤ (u:ℝ)*(1-(u:ℝ)) := mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2)
  change Real.sqrt ((b:ℝ)-a)*Real.sqrt ((u:ℝ)*(1-(u:ℝ))) ≤ _ ∧
    Real.sqrt ((b:ℝ)-a)*Real.sqrt ((u:ℝ)*(1-(u:ℝ))) ≤ _
  rw [← Real.sqrt_mul hd]
  constructor
  · apply Real.sqrt_le_sqrt
    rw [bridgeCutTime_coe, show (b:ℝ)-((a:ℝ)+((b:ℝ)-a)*(u:ℝ)) = ((b:ℝ)-a)*(1-(u:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hU hd
  · apply Real.sqrt_le_sqrt
    rw [bridgeCutTime_coe, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hV hd

set_option maxHeartbeats 900000 in
/-- A bottom curve in any deterministic subinterval has the same
lower tail below its exterior chord, even when the interval touches
a pinned endpoint. -/
theorem avoidingUnitBridge_cut_bottom_tail {m : ℕ} (x y : Fin (m+1) → ℝ)
    (f : UnitPath) {a b : UnitTime} (hab : a < b) (u : UnitTime) {R : ℝ} (hR : 0 < R) :
    let j := Fin.last m
    let s := bridgeCutTime a b hab.le u
    normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤))
      {p | p j s-unitChord (p j a) (p j b) u <
        -Real.sqrt ((b:ℝ)-a)*bridgePointDeviation u*R} ≤
      ENNReal.ofReal (4*Real.exp (5*((m+1:ℕ):ℝ)-(529/5000)*R^2)) := by
  intro j s
  let v := bridgePointDeviation u
  let d := (b:ℝ)-(a:ℝ)
  let δ := 2*Real.exp (5*((m+1:ℕ):ℝ)-(529/5000)*R^2)
  let G : Set (ExteriorBridgeFamily (m+1) × Block m) :=
    {z | z.2 j u-unitChord (exteriorLeftEndpoint z.1 j) (exteriorRightEndpoint z.1 j) u <
      -Real.sqrt d*v*R}
  have hd : 0 < d := sub_pos.mpr hab
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hG : MeasurableSet G := by
    let a₀ (z : ExteriorBridgeFamily (m+1) × Block m) := exteriorLeftEndpoint z.1 j
    let a₁ (z : ExteriorBridgeFamily (m+1) × Block m) := exteriorRightEndpoint z.1 j
    have h₀ : Continuous a₀ := (continuous_eval_const unitTimeOne).comp
      (continuous_fst.comp ((continuous_apply j).comp continuous_fst))
    have h₁ : Continuous a₁ := (continuous_eval_const unitTimeZero).comp
      (continuous_snd.comp ((continuous_apply j).comp continuous_fst))
    have hC := (continuous_eval_const u).comp (continuous_unitChord.comp (h₀.prodMk h₁))
    exact measurableSet_lt
      (((continuous_eval_const u).comp ((continuous_apply j).comp continuous_snd)).sub hC).measurable
      measurable_const
  have hEq : {p : Block m | p j s-unitChord (p j a) (p j b) u < -Real.sqrt d*v*R} =
      {p | (bridgeFamilyExterior a b p,bridgeFamilyInterior a b hab.le p) ∈ G} := by
    ext p
    simp only [G, mem_setOf_eq, exteriorLeftEndpoint, exteriorRightEndpoint, bridgeFamilyExterior,
      bridgeCutExterior, bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply,
      s]
    rw [bridgeCutTime_one unitTimeZero a a.2.1, bridgeCutTime_zero b unitTimeOne b.2.2]
  rw [hEq]
  have he : 4*Real.exp (5*((m+1:ℕ):ℝ)-(529/5000)*R^2) = 2*δ := by dsimp only [δ]; ring
  rw [he]
  apply avoidingUnitBridge_cut_event_le x y hab (continuous_coe_real_ereal.comp f.continuous) hG
  intro o ho ν I hAcc
  let f' := f.comp (bridgeCutTime a b hab.le)
  obtain ⟨hx,hy⟩ := mem_bridgeExteriorAvoidance_order ho
  by_cases hV : 0 < v
  · have hGap : bridgePointDeviation u*(R/2) < v*R := by
      change v*(R/2) < v*R
      apply mul_lt_mul_of_pos_left _ hV
      linarith only [hR]
    have hTail := hermitianBridgeEigenMeasure_snapshot_tail_quadratic (m+1) u
      (R := R/2) (by positivity)
    have hTail' : hermitianBridgeEigenMeasure (m+1) {p | v*(R/2) < ‖p u‖} ≤ ENNReal.ofReal δ := by
      refine hTail.trans_eq ?_
      apply congrArg (fun x : ℝ => ENNReal.ofReal (2 * Real.exp x))
      ring
    have h := avoidingSegmentBridge_bottom_chord_tail hd o f' hx hy hAcc u hGap hδ hTail'
    have hEvent : {p | (o, p) ∈ G} =
        {p : Block m | p j u - unitChord (exteriorLeftEndpoint o j) (exteriorRightEndpoint o j) u <
          -Real.sqrt d * (v * R)} := by
      ext p
      change _ < -Real.sqrt d * v * R ↔ _ < -Real.sqrt d * (v * R)
      rw [mul_assoc]
    rw [hEvent]
    exact h
  · have hv : v = 0 := le_antisymm (le_of_not_gt hV) (Real.sqrt_nonneg _)
    have hProd : (u:ℝ)*(1-(u:ℝ)) = 0 := by
      have h := Real.sq_sqrt (mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2))
      change v^2 = _ at h
      rwa [hv,zero_pow (by decide : 2 ≠ 0),eq_comm] at h
    have hEnds : ∀ᵐ p ∂segmentIndependentBridgeMeasure d o,
        p j unitTimeZero = exteriorLeftEndpoint o j ∧ p j unitTimeOne = exteriorRightEndpoint o j := by
      rw [segmentIndependentBridgeMeasure_map_scale hd]
      have hh : ∀ᵐ p ∂independentUnitBridges
          (segmentEndpointNormalizer (Real.sqrt d) o) (segmentRightEndpointNormalizer (Real.sqrt d) o),
          p j unitTimeZero = exteriorLeftEndpoint o j/Real.sqrt d ∧
          p j unitTimeOne = exteriorRightEndpoint o j/Real.sqrt d := by
        filter_upwards [independentUnitBridges_endpoints_ae
          (segmentEndpointNormalizer (Real.sqrt d) o) (segmentRightEndpointNormalizer (Real.sqrt d) o)] with p hp
        exact ⟨congrFun hp.1 j,congrFun hp.2 j⟩
      have he : MeasurableSet {p : Block m |
          p j unitTimeZero = exteriorLeftEndpoint o j ∧ p j unitTimeOne = exteriorRightEndpoint o j} :=
        (measurableSet_eq_fun (bridgeBottom_eval_measurable _ _) measurable_const).inter
          (measurableSet_eq_fun (bridgeBottom_eval_measurable _ _) measurable_const)
      rw [ae_map_iff (continuous_scaleBridgeFamily (n := m+1) _).measurable.aemeasurable he]
      filter_upwards [hh] with p hp
      simp only [scaleBridgeFamily,ContinuousMap.smul_apply,smul_eq_mul,hp.1,hp.2]
      constructor <;> field_simp [(Real.sqrt_pos.mpr hd).ne']
    have hU : u = unitTimeZero ∨ u = unitTimeOne := by
      rcases mul_eq_zero.mp hProd with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (by change (u:ℝ) = 1; linarith only [h]))
    have hBad : segmentIndependentBridgeMeasure d o {p | (o,p) ∈ G} = 0 := by
      have hA : ∀ᵐ p ∂segmentIndependentBridgeMeasure d o, (o,p) ∉ G := by
        filter_upwards [hEnds] with p hp hP
        change p j u-unitChord (exteriorLeftEndpoint o j) (exteriorRightEndpoint o j) u <
          -Real.sqrt d*v*R at hP
        rw [hv,mul_zero,zero_mul] at hP
        rcases hU with rfl | rfl
        · rw [unitChord_zero,hp.1,sub_self] at hP
          exact (lt_irrefl (0:ℝ) hP)
        · rw [unitChord_one,hp.2,sub_self] at hP
          exact (lt_irrefl (0:ℝ) hP)
      simpa only [not_not] using ae_iff.mp hA
    have hzero : normalizedRestriction (segmentIndependentBridgeMeasure d o)
        (unitBridgeAvoidanceEvent (fun t => (f' t:EReal)) (fun _ => ⊤)) {p | (o,p) ∈ G} = 0 := by
      have hMeas : MeasurableSet {p : Block m | (o,p) ∈ G} := measurable_prodMk_left hG
      rw [normalizedRestriction_apply_ratio _ _ hMeas,
        measure_mono_null inter_subset_left hBad, ENNReal.zero_div]
    change normalizedRestriction (segmentIndependentBridgeMeasure d o)
      (unitBridgeAvoidanceEvent (fun t => (f' t:EReal)) (fun _ => ⊤)) {p | (o,p) ∈ G} ≤ _
    rw [hzero]
    exact bot_le

/-- Moving to the dyadic chaining argument needs only a one-sided upper
bound at the two test times. The other side of the chord is pinned at
zero by the endpoints of the full bridge. -/
theorem avoidingUnitBridge_increment_event_le {m : ℕ} (x y : Fin (m+1) → ℝ)
    (f : UnitPath) (hx : x (Fin.last m) = 0) (hy : y (Fin.last m) = 0)
    {s t : UnitTime} (hst : s < t) {κ M R : ℝ}
    (hκ : 0 < κ) (hs : κ ≤ (s:ℝ)) (ht : (t:ℝ) ≤ 1-κ) (hM : 0 ≤ M) (hR : 0 < R) :
    let j := Fin.last m
    let d := (t:ℝ)-(s:ℝ)
    normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤))
      {p | p j s ≤ M ∧ p j t ≤ M ∧
        Real.sqrt d*R+d*M/κ < |p j t-p j s|} ≤
      ENNReal.ofReal (8*Real.exp (5*((m+1:ℕ):ℝ)-(529/5000)*R^2)) := by
  intro j d
  let μ := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent (n := m+1) (fun t => (f t:EReal)) (fun _ => ⊤))
  have h0 : unitTimeZero < t :=
    lt_of_le_of_lt s.property.1 hst
  have h1 : s < unitTimeOne := lt_of_lt_of_le hst t.property.2
  obtain ⟨v,hv⟩ := exists_bridgeCutTime_eq unitTimeZero t s h0 s.property.1 hst.le
  obtain ⟨w,hw⟩ := exists_bridgeCutTime_eq s unitTimeOne t h1 hst.le t.property.2
  have hV : (v:ℝ) = (s:ℝ)/(t:ℝ) := by
    apply (eq_div_iff (show (t:ℝ) ≠ 0 from (show (0:ℝ) < t from h0).ne')).mpr
    have h := congrArg (fun u : UnitTime => (u:ℝ)) hv
    change 0+((t:ℝ)-0)*(v:ℝ) = _ at h
    nlinarith only [h]
  have hW : (w:ℝ) = d/(1-(s:ℝ)) := by
    apply (eq_div_iff (sub_ne_zero.mpr (show (s:ℝ) < 1 from h1).ne')).mpr
    have h := congrArg (fun u : UnitTime => (u:ℝ)) hw
    change (s:ℝ)+(1-(s:ℝ))*(w:ℝ) = _ at h
    dsimp only [d]
    nlinarith only [h]
  let B₁ : Set (Block m) :=
    {p | p j s-unitChord (p j unitTimeZero) (p j t) v <
      -Real.sqrt ((t:ℝ)-unitTimeZero)*bridgePointDeviation v*R}
  let B₂ : Set (Block m) :=
    {p | p j t-unitChord (p j s) (p j unitTimeOne) w <
      -Real.sqrt ((unitTimeOne:ℝ)-s)*bridgePointDeviation w*R}
  have hB₁ : μ B₁ ≤ ENNReal.ofReal (4*Real.exp (5*((m+1:ℕ):ℝ)-(529/5000)*R^2)) := by
    simpa only [B₁,μ,hv] using avoidingUnitBridge_cut_bottom_tail x y f h0 v hR
  have hB₂ : μ B₂ ≤ ENNReal.ofReal (4*Real.exp (5*((m+1:ℕ):ℝ)-(529/5000)*R^2)) := by
    simpa only [B₂,μ,hw] using avoidingUnitBridge_cut_bottom_tail x y f h1 w hR
  have hE : ∀ᵐ p ∂μ, p j unitTimeZero = 0 ∧ p j unitTimeOne = 0 := by
    apply Measure.ae_smul_measure _ _
    apply ae_restrict_of_ae
    filter_upwards [independentUnitBridges_endpoints_ae x y] with p hp
    exact ⟨(congrFun hp.1 j).trans hx,(congrFun hp.2 j).trans hy⟩
  have hd : 0 < d := sub_pos.mpr hst
  have hσ₁ := (scale_deviation_le_of_cut (u := v) h0).1
  have hσ₂ := (scale_deviation_le_of_cut (u := w) h1).2
  rw [hv] at hσ₁
  rw [hw] at hσ₂
  have htk : κ ≤ (t:ℝ) := hs.trans hst.le
  have hsk : κ ≤ 1-(s:ℝ) := by
    have h : (s:ℝ) ≤ t := hst.le
    linarith only [ht,h]
  have hU₁ : (1-(v:ℝ))*M ≤ d*M/κ := by
    have ht₀ := hκ.trans_le htk
    have hEv : 1-(v:ℝ) = d/(t:ℝ) := by
      rw [hV]
      dsimp only [d]
      field_simp [ht₀.ne']
    rw [hEv, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hd.le hM) hκ htk
  have hU₂ : (w:ℝ)*M ≤ d*M/κ := by
    rw [hW, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hd.le hM) hκ hsk
  have hsub : ∀ᵐ p ∂μ,
      p ∈ {p : Block m | p j s ≤ M ∧ p j t ≤ M ∧
        Real.sqrt d*R+d*M/κ < |p j t-p j s|} → p ∈ B₁ ∪ B₂ := by
    filter_upwards [hE] with p hp hBad
    obtain ⟨hS,hT,hBad⟩ := hBad
    rcases le_total (p j s) (p j t) with hst' | hts'
    · left
      change p j s-unitChord (p j unitTimeZero) (p j t) v <
        -Real.sqrt ((t:ℝ)-unitTimeZero)*bridgePointDeviation v*R
      rw [unitChord_apply,hp.1,sub_zero,zero_add]
      have hDiff := mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr v.property.2)
      have hErr := mul_le_mul_of_nonneg_right hσ₁ hR.le
      rw [abs_of_nonneg (sub_nonneg.mpr hst')] at hBad
      nlinarith only [hU₁,hDiff,hErr,hBad]
    · right
      change p j t-unitChord (p j s) (p j unitTimeOne) w <
        -Real.sqrt ((unitTimeOne:ℝ)-s)*bridgePointDeviation w*R
      rw [unitChord_apply,hp.2,zero_sub]
      have hDiff := mul_le_mul_of_nonneg_left hS w.property.1
      have hErr := mul_le_mul_of_nonneg_right hσ₂ hR.le
      rw [abs_of_nonpos (sub_nonpos.mpr hts')] at hBad
      nlinarith only [hU₂,hDiff,hErr,hBad]
  refine ((measure_mono_ae hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hB₁ hB₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end

end AggarwalHuang
