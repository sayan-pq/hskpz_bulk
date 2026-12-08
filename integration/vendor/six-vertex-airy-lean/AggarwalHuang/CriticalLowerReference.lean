import AggarwalHuang.CriticalLowerGeometry

/-!
# The reference bridge comparison in Proposition 19.2
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The strict reference bridges can be chosen after the cut endpoints.
The wall is lowered by a positive constant, which leaves the curvature
comparison intact and allows positive endpoint clearance. -/
def HasLowerSemicircleReference (m : ℕ) (T C δ t : ℝ) {k : ℕ}
    (hk : k ≤ m) (r : Fin k → ℝ) (q : ℝ≥0∞) : Prop :=
  let d := Real.sqrt (T-(-T))
  let u := criticalUnitTime (-T) T t
  ∀ (x y : Fin (m+1) → ℝ) (a₀ b₀ : ℝ), StrictAnti x → StrictAnti y →
    0 < a₀ → 0 < b₀ →
    ∃ (x' y' : Fin (m+1) → ℝ) (η : ℝ), 0 < η ∧ StrictAnti x' ∧ StrictAnti y' ∧
      (∀ i, endpointGap x' i ≤ endpointGap x i ∧ endpointGap y' i ≤ endpointGap y i) ∧
      let g := normalizedSemicircleWall T C η d
      x' (Fin.last m)-g unitTimeZero ≤ a₀ ∧ y' (Fin.last m)-g unitTimeOne ≤ b₀ ∧
      0 < independentUnitBridges x' y' (cutFloorEvent g) ∧
      q ≤ normalizedRestriction (independentUnitBridges x' y') (cutFloorEvent g)
        (blockGapObservation (Real.sqrt 2*d) u hk ⁻¹'
          Ici (fun j => r j+2*Real.sqrt 2*Real.sqrt δ)) -
        ENNReal.ofReal (2*((k:ℝ)+1)*Real.sqrt δ)

theorem criticalGapTail_ge_of_semicircleReference {m k : ℕ} (hk : k ≤ m)
    {δ t C : ℝ} (hδ : 0 < δ) {L : Ensemble} (hData : HasCriticalBridgeGeometry m δ L)
    (hWin : t ∈ Ioo (-criticalRadius m δ) (criticalRadius m δ))
    (hRight : criticalRadius m δ < criticalRight m)
    (hC : 2+Real.sqrt 2*δ ≤ C) (r : Fin k → ℝ) {q : ℝ≥0∞} (hq : q ≤ 1)
    (hRef : HasLowerSemicircleReference m (criticalRadius m δ) C δ t hk r q) :
    q ≤ criticalGapTail m δ t L r := by
  let T := criticalRadius m δ
  let a := -T
  let b := criticalRight m
  have hT : 0 < T := div_pos (criticalTimeScale_pos m) hδ
  have hTT : -T < T := by linarith
  have hab : a < b := hTT.trans hRight
  let c := unitTimeZero
  let e := criticalUnitTime a b T
  let v := criticalUnitTime (-T) T t
  have hc : physicalTime a b c = a := by
    rw [physicalTime_apply]
    change a+(b-a)*0 = a
    ring
  have he : physicalTime a b e = T :=
    physicalTime_criticalUnitTime hab ⟨hTT.le,hRight.le⟩
  have hce : c < e := by
    change (0:ℝ) < (e:ℝ)
    rw [show (e:ℝ) = (T-a)/(b-a) from criticalUnitTime_coe_of_mem hab ⟨hTT.le,hRight.le⟩]
    exact div_pos (sub_pos.mpr hTT) (sub_pos.mpr hab)
  have hv : physicalTime (-T) T v = t := physicalTime_criticalUnitTime hTT ⟨hWin.1.le,hWin.2.le⟩
  have hTime : bridgeCutTime c e hce.le v = criticalUnitTime a b t := by
    have h1 : physicalTime a b (bridgeCutTime c e hce.le v) =
        physicalTime (physicalTime a b c) (physicalTime a b e) v := by
      simp only [physicalTime_apply,bridgeCutTime_coe]
      ring
    rw [hc,he,hv,← physicalTime_criticalUnitTime hab ⟨hWin.1.le,hWin.2.le.trans hRight.le⟩] at h1
    apply Subtype.ext
    simp only [physicalTime_apply] at h1
    exact (mul_right_inj' (sub_ne_zero.mpr hab.ne.symm)).mp (add_left_cancel h1)
  obtain ⟨h,hCont,hDeriv,hClose⟩ := hData.2.2.2.1
  have hD := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  let d := Real.sqrt (T-(-T))
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hTT)
  let F := normalizedSmoothWall hT h hCont δ d
  let f := d⁻¹ • cutPhysicalFloor (-T) T m L
  have hNear (u : UnitTime) : F u ≤ f u ∧ f u ≤ F u+2*δ/d := by
    let s := physicalTime (-T) T u
    have hbds := abs_lt.mp (hClose s (physicalTime_mem_Icc hTT.le u))
    change (h s-δ)/d ≤ d⁻¹*L (m+1) s ∧
      d⁻¹*L (m+1) s ≤ (h s-δ)/d+2*δ/d
    rw [inv_mul_eq_div,← add_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hd.le,
      div_le_div_of_nonneg_right (by linarith) hd.le⟩
  have hApply := le_avoidanceBlockMeasure_cut_gapTail hk hab L
    (blockBridgeMeasure_acceptance_pos_of_isProbability hData.1) hce v (Real.sqrt 2) r hq ?_
  · rw [hTime] at hApply
    rw [criticalGapTail,dif_pos hk]
    exact hApply
  · intro o ho μ I hP
    let x (i : Fin (m+1)) := physicalCutProfile a b o i/d
    let y (i : Fin (m+1)) := Real.sqrt (b-a)*exteriorRightEndpoint o i/d
    have hx : StrictAnti x := by
      intro i j hij
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ((ho.1 unitTimeOne).1 i j hij) hD) hd
    have hy : StrictAnti y := by
      intro i j hij
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ((ho.2 unitTimeZero).1 i j hij) hD) hd
    have hNorm := normalizedBridgeCut hk hab hce L o v (Real.sqrt 2) r
    dsimp only at hNorm
    rw [hc,he] at hNorm
    have hLaw : μ I = independentUnitBridges x y (cutFloorEvent f) := hNorm.1
    have hP' : 0 < independentUnitBridges x y (cutFloorEvent f) := hLaw ▸ hP
    have hClear₀ : 0 < x (Fin.last m)-F unitTimeZero := by
      have hh := ((ho.1 unitTimeOne).2 (Fin.last m)).1
      have ht : bridgeCutTime unitTimeZero c c.property.1 unitTimeOne = c := bridgeCutTime_one _ _ _
      simp only [bridgeCutWall,Function.comp_apply,ht,normalizedFloor,hc,sub_zero,
        EReal.coe_lt_coe_iff] at hh
      apply sub_pos.mpr
      refine ((hNear unitTimeZero).1).trans_lt ?_
      have hStart : physicalTime (-T) T unitTimeZero = a := by
        rw [physicalTime_apply]; change -T+(T-(-T))*0 = a; simp [a]
      change d⁻¹*L (m+1) (physicalTime (-T) T unitTimeZero) <
        Real.sqrt (b-a)*exteriorLeftEndpoint o (Fin.last m)/d
      rw [hStart,inv_mul_eq_div]
      apply div_lt_div_of_pos_right _ hd
      exact (div_lt_iff₀ hD).mp hh |>.trans_eq (mul_comm _ _)
    have hClear₁ : 0 < y (Fin.last m)-F unitTimeOne := by
      have hh := ((ho.2 unitTimeZero).2 (Fin.last m)).1
      have ht : bridgeCutTime e unitTimeOne e.property.2 unitTimeZero = e := bridgeCutTime_zero _ _ _
      simp only [bridgeCutWall,Function.comp_apply,ht,normalizedFloor,he,sub_zero,
        EReal.coe_lt_coe_iff] at hh
      apply sub_pos.mpr
      refine ((hNear unitTimeOne).1).trans_lt ?_
      have hEnd : physicalTime (-T) T unitTimeOne = T := by
        rw [physicalTime_apply]; change -T+(T-(-T))*1 = T; ring
      change d⁻¹*L (m+1) (physicalTime (-T) T unitTimeOne) <
        Real.sqrt (b-a)*exteriorRightEndpoint o (Fin.last m)/d
      rw [hEnd,inv_mul_eq_div]
      apply div_lt_div_of_pos_right _ hd
      exact (div_lt_iff₀ hD).mp hh |>.trans_eq (mul_comm _ _)
    obtain ⟨x',y',η,_,hx',hy',hGap,hCl₀,hCl₁,hRefP,hProb⟩ :=
      hRef x y _ _ hx hy hClear₀ hClear₁
    let g := normalizedSemicircleWall T C η d
    let tol := Real.sqrt δ/d
    have hTol : 0 < tol := div_pos (Real.sqrt_pos.mpr hδ) hd
    have hGap₁ := referenceGapTail_le_unitWallGapTail hk hx hy hx' hy'
      (fun i => (hGap i).1) (fun i => (hGap i).2) f F g
      (div_nonneg (by positivity) hd.le) hNear hCl₀ hCl₁
      (normalizedSmoothWall_sub_semicircle_midpoint hT hd hδ.le hC hCont hDeriv η)
      hP' hRefP v (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hd) hTol r
    have hR : (fun j : Fin k => r j+2*(Real.sqrt 2*d)*tol) =
        fun j => r j+2*Real.sqrt 2*Real.sqrt δ := by
      funext j
      dsimp only [tol]
      field_simp [hd.ne']
    have hE : ((k:ℝ)+1)*(2*δ/d)/tol = 2*((k:ℝ)+1)*Real.sqrt δ := by
      have hS := Real.sqrt_pos.mpr hδ
      dsimp only [tol]
      field_simp [hd.ne',hS.ne']
      nlinarith only [Real.sq_sqrt hδ.le]
    rw [hR,hE] at hGap₁
    change q ≤ normalizedRestriction μ I
      (blockGapObservation (Real.sqrt 2*Real.sqrt (b-a)) v hk ⁻¹' Ici r)
    rw [show normalizedRestriction μ I
        (blockGapObservation (Real.sqrt 2*Real.sqrt (b-a)) v hk ⁻¹' Ici r) =
        normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
          (blockGapObservation (Real.sqrt 2*d) v hk ⁻¹' Ici r) from hNorm.2]
    exact hProb.trans (tsub_le_iff_right.mpr hGap₁)

end

end AggarwalHuang
