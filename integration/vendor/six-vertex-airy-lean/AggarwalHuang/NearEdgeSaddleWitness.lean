import AggarwalHuang.SmallSupportDysonQuantileSaddles

/-!
# Genuine near-edge saddles with their physical depth bounds
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

def HasNearEdgeDysonSaddleAt {m : ℕ} (x : Fin (m+1) → ℝ) (E y : ℝ) : Prop :=
  ∃ u v : ℝ, 0≤u ∧ 0<v ∧ v<(1/16:ℝ) ∧
    dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
    (E-y)/30≤v^2 ∧ v^2≤3*(E-y)

theorem hasNearEdgeDysonSaddleAt_of_graph_observation {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {a b : ℝ} {v : ℝ → ℝ}
    (ha : a≤-(99/100:ℝ)) (hb : b∈Icc (99/100:ℝ) (101/100:ℝ))
    (hInside : ∀ i, x i∈Ioo a b) (hv : Continuous v) (hZero : v b=0)
    (hMid : ∀ u∈Ioo a b, 0<v u ∧ dysonHeightMass x u (v u)=criticalCount m)
    (hEdgeMass : dysonHeightMass x b 0=criticalCount m)
    {y : ℝ}
    (hy : y∈Ico (dysonGraphEdge (criticalCount m)⁻¹ x (-(3/4:ℝ)) (v (-(3/4:ℝ))))
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0))
    (hNear : dysonGraphEdge (criticalCount m)⁻¹ x b 0-y<(1/768:ℝ)) :
    HasNearEdgeDysonSaddleAt x (dysonGraphEdge (criticalCount m)⁻¹ x b 0) y := by
  obtain ⟨u,hu,hV,hM,hY⟩ := exists_smallSupport_saddle_of_graph_observation hx ha hb hInside hv hZero hMid hy
  obtain ⟨hU,hSmall,hLower⟩ := smallSupport_quantile_saddle_conditions hx hb ⟨hu.1,hu.2.le⟩ hV hM
    hEdgeMass rfl hY hNear
  have hD (i : Fin (m+1)) : 0<dysonDistanceSq (u-x i) (v u) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hV)
  have hUpper := (smallSupport_dysonHeightSq_bounds hx hb ⟨hu.1,hu.2.le⟩ hD hM hEdgeMass).2
  rw [←hY] at hUpper
  exact ⟨u,v u,hU,hV,hSmall,hM,hY.symm,hLower,hUpper⟩

theorem exists_smallSupport_nearEdgeSaddle_region {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : ∀ i, |x i|≤(1/100:ℝ)) :
    ∃ L E : ℝ, L<E ∧ ∀ y∈Ico L E, E-y<(1/768:ℝ) → HasNearEdgeDysonSaddleAt x E y := by
  obtain ⟨a,b,v,ha,hb,hInside,_,hBM,hv,_,hZero,hMid⟩ := exists_smallSupport_dysonHeightGraph x hx
  let t := (criticalCount m)⁻¹
  let ξ (u : ℝ) := dysonGraphEdge t x u (v u)
  let L := ξ (-(3/4:ℝ))
  let E := dysonGraphEdge t x b 0
  have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
  have hMono := strictMonoOn_dysonGraphEdge_along x ht hInside hv (by
    intro u hu
    simpa only [t,inv_inv] using hMid u hu)
  have hLeft : -(3/4:ℝ)∈Icc a b := ⟨by linarith only [ha.2],by linarith only [hb.1]⟩
  have hRight : b∈Icc a b := ⟨by linarith only [ha.2,hb.1],le_rfl⟩
  have hEnd : ξ b=E := by dsimp only [ξ]; rw [hZero]
  have hLE : L<E := by
    rw [←hEnd]
    exact hMono hLeft hRight (by linarith only [hb.1])
  refine ⟨L,E,hLE,fun y hy hNear => ?_⟩
  exact hasNearEdgeDysonSaddleAt_of_graph_observation hx ha.2 hb hInside hv hZero hMid
    ((dysonHeightMass_zero x b).trans hBM) hy hNear

theorem hasNearEdgeDysonSaddleAt_of_graph_edge_depth {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {a b : ℝ} {v : ℝ → ℝ}
    (ha : a≤-(99/100:ℝ)) (hb : b∈Icc (99/100:ℝ) (101/100:ℝ))
    (hInside : ∀ i, x i∈Ioo a b) (hv : Continuous v) (hZero : v b=0)
    (hMid : ∀ u∈Ioo a b, 0<v u ∧ dysonHeightMass x u (v u)=criticalCount m)
    (hEdgeMass : dysonHeightMass x b 0=criticalCount m)
    {y : ℝ} (hy : y∈Ioo (dysonGraphEdge (criticalCount m)⁻¹ x b 0-1/768)
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0)) :
    HasNearEdgeDysonSaddleAt x (dysonGraphEdge (criticalCount m)⁻¹ x b 0) y := by
  have ht : 0≤(criticalCount m)⁻¹ := (inv_pos.mpr (criticalCount_pos m)).le
  have hLeft : dysonGraphEdge (criticalCount m)⁻¹ x (-(3/4:ℝ)) (v (-(3/4:ℝ)))≤-(3/4:ℝ) := by
    have hF : dysonHeightFirst x (-(3/4:ℝ)) (v (-(3/4:ℝ)))≤0 := by
      apply Finset.sum_nonpos
      intro i _
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith only [(abs_le.mp (hx i)).1]
      · unfold dysonDistanceSq
        positivity
    unfold dysonGraphEdge
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hF)
  have hRight : (99/100:ℝ)≤dysonGraphEdge (criticalCount m)⁻¹ x b 0 := by
    have hF : 0≤dysonHeightFirst x b 0 := by
      apply Finset.sum_nonneg
      intro i _
      apply div_nonneg
      · linarith only [hb.1,(abs_le.mp (hx i)).2]
      · unfold dysonDistanceSq
        positivity
    exact hb.1.trans (le_add_of_nonneg_right (mul_nonneg ht hF))
  apply hasNearEdgeDysonSaddleAt_of_graph_observation hx ha hb hInside hv hZero hMid hEdgeMass
    ⟨by linarith only [hLeft,hRight,hy.1],hy.2⟩
  linarith only [hy.1]

theorem exists_smallSupport_nearEdgeSaddle_witnesses {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : ∀ i, |x i|≤(1/100:ℝ)) :
    ∃ E : ℝ, ∀ y∈Ioo (E-1/768) E, HasNearEdgeDysonSaddleAt x E y := by
  obtain ⟨a,b,v,ha,hb,hInside,_,hBM,hv,_,hZero,hMid⟩ := exists_smallSupport_dysonHeightGraph x hx
  exact ⟨dysonGraphEdge (criticalCount m)⁻¹ x b 0,fun y hy =>
    hasNearEdgeDysonSaddleAt_of_graph_edge_depth hx ha.2 hb hInside hv hZero hMid
      ((dysonHeightMass_zero x b).trans hBM) hy⟩

end
end AggarwalHuang
