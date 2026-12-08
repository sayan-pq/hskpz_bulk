import AggarwalHuang.NearEdgeSaddleWitness

/-!
# Reflection and the left small-source Dyson edge

Negating and reversing the source preserves increasing particle labels.
The height equation is invariant and its observation coordinate changes
sign. The actual right-edge estimates therefore give the left-edge
estimates, and together they bound the height throughout the graph.
-/

namespace AggarwalHuang

open Set
open scoped BigOperators

noncomputable section

def reflectDysonSource {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => -x i.rev

@[simp] theorem reflectDysonSource_reflect {n : ℕ} (x : Fin n → ℝ) :
    reflectDysonSource (reflectDysonSource x)=x := by
  funext i
  simp only [reflectDysonSource,Fin.rev_rev,neg_neg]

theorem strictMono_reflectDysonSource {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    StrictMono (reflectDysonSource x) := fun _ _ hij =>
  neg_lt_neg (hx (Fin.rev_lt_rev.mpr hij))

theorem abs_reflectDysonSource_le {n : ℕ} {x : Fin n → ℝ} {R : ℝ}
    (hx : ∀ i,|x i| ≤ R) : ∀ i,|reflectDysonSource x i| ≤ R := by
  intro i
  simpa only [reflectDysonSource,abs_neg] using hx i.rev

@[simp] theorem dysonDistanceSq_reflectDysonSource {n : ℕ} (x : Fin n → ℝ)
    (u v : ℝ) (i : Fin n) :
    dysonDistanceSq (-u-reflectDysonSource x i) v=dysonDistanceSq (u-x i.rev) v := by
  unfold reflectDysonSource dysonDistanceSq
  ring

@[simp] theorem dysonHeightMass_reflectDysonSource {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    dysonHeightMass (reflectDysonSource x) (-u) v=dysonHeightMass x u v := by
  unfold dysonHeightMass
  simp_rw [dysonDistanceSq_reflectDysonSource]
  exact Equiv.sum_comp Fin.revPerm (fun i => (dysonDistanceSq (u-x i) v)⁻¹)

@[simp] theorem dysonHeightFirst_reflectDysonSource {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    dysonHeightFirst (reflectDysonSource x) (-u) v= -dysonHeightFirst x u v := by
  have hTerm (i : Fin n) :
      (-u-reflectDysonSource x i)/dysonDistanceSq (-u-reflectDysonSource x i) v=
        -((u-x i.rev)/dysonDistanceSq (u-x i.rev) v) := by
    rw [dysonDistanceSq_reflectDysonSource]
    dsimp only [reflectDysonSource]
    ring
  unfold dysonHeightFirst
  simp_rw [hTerm]
  rw [Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm (fun i => (u-x i)/dysonDistanceSq (u-x i) v)

@[simp] theorem dysonGraphEdge_reflectDysonSource {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ) :
    dysonGraphEdge t (reflectDysonSource x) (-u) v= -dysonGraphEdge t x u v := by
  unfold dysonGraphEdge
  rw [dysonHeightFirst_reflectDysonSource]
  ring

/-- Squared height is proportional to distance from the left edge on
the reflected half of the actual small-source height graph. -/
theorem smallSupport_dysonHeightSq_bounds_left {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a u h : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ))) (hu : u ∈ Icc a (3/4:ℝ))
    (hU : ∀ i,0 < dysonDistanceSq (u-x i) h)
    (hmU : dysonHeightMass x u h=criticalCount m)
    (hmA : dysonHeightMass x a 0=criticalCount m) :
    (dysonGraphEdge (criticalCount m)⁻¹ x u h-dysonGraphEdge (criticalCount m)⁻¹ x a 0)/30 ≤ h^2 ∧
      h^2 ≤ 3*(dysonGraphEdge (criticalCount m)⁻¹ x u h-dysonGraphEdge (criticalCount m)⁻¹ x a 0) := by
  have ha' : -a ∈ Icc (99/100:ℝ) (101/100:ℝ) :=
    ⟨by linarith only [ha.2],by linarith only [ha.1]⟩
  have hu' : -u ∈ Icc (-(3/4:ℝ)) (-a) :=
    ⟨by linarith only [hu.2],by linarith only [hu.1]⟩
  have hU' (i : Fin (m+1)) : 0 < dysonDistanceSq (-u-reflectDysonSource x i) h := by
    rw [dysonDistanceSq_reflectDysonSource]
    exact hU i.rev
  have h := smallSupport_dysonHeightSq_bounds (abs_reflectDysonSource_le hx) ha' hu' hU'
    (by rw [dysonHeightMass_reflectDysonSource]; exact hmU)
    (by rw [dysonHeightMass_reflectDysonSource]; exact hmA)
  rw [dysonGraphEdge_reflectDysonSource,dysonGraphEdge_reflectDysonSource] at h
  simpa only [neg_sub_neg] using h

/-- The two half-graph bounds give a lower bound by the smaller distance
to the two actual observation edges throughout the height graph. -/
theorem smallSupport_dysonHeightSq_lower_global {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a b u h : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)))
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ)) (hu : u ∈ Icc a b)
    (hU : ∀ i,0 < dysonDistanceSq (u-x i) h)
    (hmU : dysonHeightMass x u h=criticalCount m)
    (hmA : dysonHeightMass x a 0=criticalCount m)
    (hmB : dysonHeightMass x b 0=criticalCount m) :
    min (dysonGraphEdge (criticalCount m)⁻¹ x u h-dysonGraphEdge (criticalCount m)⁻¹ x a 0)
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0-dysonGraphEdge (criticalCount m)⁻¹ x u h)/30 ≤ h^2 := by
  by_cases hLeft : u ≤ (3/4:ℝ)
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 30)).trans
      (smallSupport_dysonHeightSq_bounds_left hx ha ⟨hu.1,hLeft⟩ hU hmU hmA).1
  · have hLower : -(3/4:ℝ) ≤ u := by linarith only [lt_of_not_ge hLeft]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 30)).trans
      (smallSupport_dysonHeightSq_bounds hx hb ⟨hLower,hu.2⟩ hU hmU hmB).1

def HasNearLeftEdgeDysonSaddleAt {m : ℕ} (x : Fin (m+1) → ℝ) (E y : ℝ) : Prop :=
  ∃ u v : ℝ,u ≤ 0 ∧ 0 < v ∧ v < (1/16:ℝ) ∧
    dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
    (y-E)/30 ≤ v^2 ∧ v^2 ≤ 3*(y-E)

theorem hasNearLeftEdgeDysonSaddleAt_of_reflected_right
    {m : ℕ} {x : Fin (m+1) → ℝ} {E y : ℝ}
    (h : HasNearEdgeDysonSaddleAt (reflectDysonSource x) (-E) (-y)) :
    HasNearLeftEdgeDysonSaddleAt x E y := by
  obtain ⟨u,v,hu,hv,hvSmall,hM,hY,hLower,hUpper⟩ := h
  have hM' : dysonHeightMass x (-u) v=criticalCount m := by
    have hReflect := dysonHeightMass_reflectDysonSource x (-u) v
    rw [neg_neg] at hReflect
    exact hReflect.symm.trans hM
  have hY' : dysonGraphEdge (criticalCount m)⁻¹ x (-u) v=y := by
    have hReflect := dysonGraphEdge_reflectDysonSource x (criticalCount m)⁻¹ (-u) v
    rw [neg_neg,hY] at hReflect
    linarith only [hReflect]
  exact ⟨-u,v,neg_nonpos.mpr hu,hv,hvSmall,hM',hY',
    by linarith only [hLower],by linarith only [hUpper]⟩

/-- Actual left-edge positive saddles exist throughout the reflected
near-edge band with the same numerical depth bounds as on the right. -/
theorem exists_smallSupport_left_nearEdgeSaddle_witnesses {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) :
    ∃ E : ℝ,∀ y ∈ Ioo E (E+1/768),HasNearLeftEdgeDysonSaddleAt x E y := by
  obtain ⟨E,hE⟩ := exists_smallSupport_nearEdgeSaddle_witnesses (reflectDysonSource x)
    (abs_reflectDysonSource_le hx)
  refine ⟨-E,?_⟩
  intro y hy
  apply hasNearLeftEdgeDysonSaddleAt_of_reflected_right
  have h := hE (-y) ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  simpa only [neg_neg] using h

/-- The source-weighted observation offset bound also holds at the two
zero-height endpoints. -/
theorem smallSupport_dysonGraphEdge_offset_abs_le_closed {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {u v : ℝ}
    (hMass : dysonHeightMass x u v=criticalCount m) :
    |dysonGraphEdge (criticalCount m)⁻¹ x u v-2*u| ≤ (1/100:ℝ) := by
  let N := criticalCount m
  let D (i : Fin (m+1)) := dysonDistanceSq (u-x i) v
  have hN : 0 < N := criticalCount_pos m
  have hD (i : Fin (m+1)) : 0 ≤ D i := by dsimp only [D,dysonDistanceSq]; positivity
  have hSum : |∑ i,x i*(D i)⁻¹| ≤ N/100 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hEach (i : Fin (m+1)) : |x i*(D i)⁻¹| ≤ (1/100:ℝ)*(D i)⁻¹ := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (hD i))]
      exact mul_le_mul_of_nonneg_right (hx i) (inv_nonneg.mpr (hD i))
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hEach i)
    rw [← Finset.mul_sum,show (∑ i,(D i)⁻¹)=N from hMass] at h
    exact h.trans_eq (by ring)
  rw [dysonGraphEdge_eq_weighted_offset x u v hMass,sub_sub_cancel_left,abs_neg,abs_mul,
    abs_of_pos (inv_pos.mpr hN)]
  have h := mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hN.le)
  rw [← mul_div_assoc,inv_mul_cancel₀ hN.ne'] at h
  exact h

/-- The actual small-source height graph supplies positive saddle
witnesses throughout its full observation support. The support width is
at most six and the squared height dominates the smaller edge depth. -/
theorem exists_smallSupport_globalDepthSaddle_witnesses {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) :
    ∃ Eleft Eright : ℝ,Eleft ∈ Icc (-3:ℝ) 3 ∧ Eright ∈ Icc (-3:ℝ) 3 ∧
      Eleft < Eright ∧ Eright-Eleft ≤ 6 ∧
      (∃ a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)),dysonHeightMass x a 0=criticalCount m ∧
        dysonGraphEdge (criticalCount m)⁻¹ x a 0=Eleft) ∧
      (∃ b ∈ Icc (99/100:ℝ) (101/100:ℝ),dysonHeightMass x b 0=criticalCount m ∧
        dysonGraphEdge (criticalCount m)⁻¹ x b 0=Eright) ∧
      ∀ y ∈ Ioo Eleft Eright,∃ u v : ℝ,0 < v ∧
        dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
        min (y-Eleft) (Eright-y)/30 ≤ v^2 := by
  obtain ⟨a,b,v,ha,hb,hInside,hMA,hMB,hv,hZeroA,hZeroB,hMid⟩ :=
    exists_smallSupport_dysonHeightGraph x hx
  let t := (criticalCount m)⁻¹
  let ξ (u : ℝ) := dysonGraphEdge t x u (v u)
  let Eleft := dysonGraphEdge t x a 0
  let Eright := dysonGraphEdge t x b 0
  have ht : 0 < t := inv_pos.mpr (criticalCount_pos m)
  have hab : a < b := by linarith only [ha.2,hb.1]
  have hMassA : dysonHeightMass x a 0=criticalCount m := (dysonHeightMass_zero x a).trans hMA
  have hMassB : dysonHeightMass x b 0=criticalCount m := (dysonHeightMass_zero x b).trans hMB
  have hLeftBound : Eleft ∈ Icc (-3:ℝ) 3 := by
    have h := abs_le.mp (smallSupport_dysonGraphEdge_offset_abs_le_closed hx hMassA)
    change -(1/100:ℝ) ≤ Eleft-2*a ∧ Eleft-2*a ≤ (1/100:ℝ) at h
    exact ⟨by linarith only [h.1,ha.1],by linarith only [h.2,ha.2]⟩
  have hRightBound : Eright ∈ Icc (-3:ℝ) 3 := by
    have h := abs_le.mp (smallSupport_dysonGraphEdge_offset_abs_le_closed hx hMassB)
    change -(1/100:ℝ) ≤ Eright-2*b ∧ Eright-2*b ≤ (1/100:ℝ) at h
    exact ⟨by linarith only [h.1,hb.1],by linarith only [h.2,hb.2]⟩
  have hD (u : ℝ) (i : Fin (m+1)) : 0 < dysonDistanceSq (u-x i) (v u) := by
    by_cases hEq : u=x i
    · rw [hEq]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hMid _ (hInside i)).1)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hEq)) (sq_nonneg _)
  have hFirst : Continuous (fun u => dysonHeightFirst x u (v u)) := by
    unfold dysonHeightFirst
    apply continuous_finsetSum
    intro i _
    exact (continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add (hv.pow 2)) (fun u => (hD u i).ne')
  have hCont : Continuous ξ := continuous_id.add (continuous_const.mul hFirst)
  have hMono := strictMonoOn_dysonGraphEdge_along x ht hInside hv (by
    intro u hu
    simpa only [t,inv_inv] using hMid u hu)
  have hLeft : ξ a=Eleft := by dsimp only [ξ,Eleft]; rw [hZeroA]
  have hRight : ξ b=Eright := by dsimp only [ξ,Eright]; rw [hZeroB]
  have hEdges : Eleft < Eright := by
    rw [← hLeft,← hRight]
    exact hMono ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  refine ⟨Eleft,Eright,hLeftBound,hRightBound,hEdges,
    by linarith only [hLeftBound.1,hRightBound.2],
    ⟨a,ha,hMassA,rfl⟩,⟨b,hb,hMassB,rfl⟩,?_⟩
  intro y hy
  have hWithin : y ∈ Icc (ξ a) (ξ b) := by
    rw [hLeft,hRight]
    exact ⟨hy.1.le,hy.2.le⟩
  obtain ⟨u,hu,hY⟩ := intermediate_value_Icc hab.le hCont.continuousOn hWithin
  have hUA : a < u := by
    by_contra hNot
    have hEq : u=a := le_antisymm (le_of_not_gt hNot) hu.1
    have hBad := hy.1
    rw [← hY,hEq,hLeft] at hBad
    exact (lt_irrefl _) hBad
  have hUB : u < b := by
    by_contra hNot
    have hEq : u=b := le_antisymm hu.2 (le_of_not_gt hNot)
    have hBad := hy.2
    rw [← hY,hEq,hRight] at hBad
    exact (lt_irrefl _) hBad
  obtain ⟨hPos,hMass⟩ := hMid u ⟨hUA,hUB⟩
  have hDepth := smallSupport_dysonHeightSq_lower_global hx ha hb hu (hD u) hMass hMassA hMassB
  change min (ξ u-Eleft) (Eright-ξ u)/30 ≤ (v u)^2 at hDepth
  rw [hY] at hDepth
  exact ⟨u,v u,hPos,hMass,hY,hDepth⟩

end
end AggarwalHuang
