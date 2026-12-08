import AggarwalHuang.TallRectangleBoundary

/-!
# Exterior measurability of BTR

All the constraints in Definition 12.2 involve the two endpoints, the
first curve below the resampled block, or times outside that block.
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams.LineEnsemble

noncomputable section

private theorem measurableSet_restrictHeightRange
    [MeasurableSpace Ensemble] (i : ℕ) (D : Set ℝ) (u v : ℝ)
    (hM : ∀ t : ℝ, Measurable (fun X : Ensemble => X i t)) :
    MeasurableSet {X : Ensemble | ∀ t ∈ D, X i t ∈ Icc u v} := by
  let f (X : Ensemble) (t : ℝ) := max (u-X i t) (X i t-v)
  have hf (X : Ensemble) : Continuous (f X) :=
    (continuous_const.sub (X i).continuous).max ((X i).continuous.sub continuous_const)
  have hm (t : ℝ) : Measurable (fun X : Ensemble => f X t) :=
    (measurable_const.sub (hM t)).max ((hM t).sub_const v)
  simpa only [f,max_le_iff,sub_nonpos,mem_Icc] using
    measurableSet_forall_continuous_nonpos_on D f hf hm

set_option maxHeartbeats 1000000 in
/-- The BTR event is measurable in the exact exterior block of
Definition 12.2. -/
theorem measurableSet_boundaryTallRectangle_exterior
    (m k : ℕ) {A B L : ℝ} (hA : 0 ≤ A) :
    MeasurableSet[exteriorSigma 0 m (-A*onScaleTime k) (A*onScaleTime k)]
      (boundaryTallRectangleEvent (m+1) k A B L) := by
  classical
  let a := -A*onScaleTime k
  let b := A*onScaleTime k
  let M := exteriorSigma 0 m a b
  letI : MeasurableSpace Ensemble := M
  let S (i : Fin (m+1)) : Set Ensemble :=
    {X | X i.val a ∈ tallRectangleLocation k i.val B ∧
      X i.val b ∈ tallRectangleLocation k i.val B}
  let W : Set Ensemble := {X | ∀ t ∈ onScaleInterval k A,
    X (m+1) t ∈ tallRectangleLocation k (m+1) B}
  let F (i : ℕ) : Set Ensemble :=
    {X | ∀ t ∈ onScaleEndpoints (i+1) (2*A),
      -L^(tallRectangleChi/2)*onScaleRankHeight i ≤ X i t}
  let T (i : ℕ) := if k ≤ i+1 ∧ i ≤ m+1 then F i else univ
  have hEq : boundaryTallRectangleEvent (m+1) k A B L =
        ((⋂ i : Fin (m+1), S i) ∩ W) ∩ ⋂ i : ℕ, T i := by
    ext X
    simp only [boundaryTallRectangleEvent,mem_setOf_eq,mem_inter_iff,mem_iInter,W]
    have hS (i : Fin (m+1)) : X ∈ S i ↔
        ∀ t ∈ onScaleEndpoints k A, X i.val t ∈ tallRectangleLocation k i.val B := by
      change
        (X i.val a ∈ tallRectangleLocation k i.val B ∧
          X i.val b ∈ tallRectangleLocation k i.val B) ↔
        ∀ t ∈ ({a,b} : Set ℝ), X i.val t ∈ tallRectangleLocation k i.val B
      simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and]
      simp
    constructor
    · rintro ⟨hs,hw,hf⟩
      refine ⟨⟨fun i => (hS i).mpr (hs i.val i.isLt),hw⟩,?_⟩
      intro i
      by_cases hi : k ≤ i+1 ∧ i ≤ m+1
      · change X ∈ if k ≤ i+1 ∧ i ≤ m+1 then F i else univ
        rw [if_pos hi]
        exact hf i hi.1 hi.2
      · simpa only [T,if_neg hi] using (mem_univ X)
    · rintro ⟨⟨hs,hw⟩,hf⟩
      refine ⟨fun i hi => (hS ⟨i,hi⟩).mp (hs ⟨i,hi⟩),hw,?_⟩
      intro i hi hiN
      have H := hf i
      change X ∈ (if k ≤ i+1 ∧ i ≤ m+1 then F i else univ) at H
      rw [if_pos ⟨hi, hiN⟩] at H
      exact H
  have hm (i : ℕ) (t : ℝ) (ht : t ≤ a ∨ b ≤ t) : Measurable (fun X : Ensemble => X i t) :=
    measurable_eval_exterior 0 m i a b t
      (fun h => ht.elim (not_le.mpr h.2.1) (not_le.mpr h.2.2))
  have hMwall (t : ℝ) : Measurable (fun X : Ensemble => X (m+1) t) :=
    measurable_eval_exterior 0 m (m+1) a b t (fun h => by have h' := h.1.2; omega)
  have hW : MeasurableSet W := measurableSet_restrictHeightRange _ _ _ _ hMwall
  have hS (i : Fin (m+1)) : MeasurableSet (S i) :=
    (measurableSet_Icc.preimage (hm i.val a (Or.inl le_rfl))).inter
      (measurableSet_Icc.preimage (hm i.val b (Or.inr le_rfl)))
  have hT (i : ℕ) : MeasurableSet (T i) := by
    by_cases hi : k ≤ i+1 ∧ i ≤ m+1
    · dsimp only [T]
      rw [if_pos hi]
      let u := -(2*A)*onScaleTime (i+1)
      let v := (2*A)*onScaleTime (i+1)
      let r := -L^(tallRectangleChi/2)*onScaleRankHeight i
      have hTime : onScaleTime k ≤ onScaleTime (i+1) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi.1) (by norm_num)
      have hTime0 : 0 ≤ onScaleTime (i+1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hP : b ≤ v := by
        dsimp [b,v]
        nlinarith only [mul_le_mul_of_nonneg_left hTime hA,mul_nonneg hA hTime0]
      have hN : u ≤ a := by
        dsimp [u,a]
        dsimp [b,v] at hP
        linarith only [hP]
      have hF : F i = {X : Ensemble | r ≤ X i u} ∩ {X : Ensemble | r ≤ X i v} := by
        ext X
        change (∀ t ∈ ({u,v} : Set ℝ), r ≤ X i t) ↔ r ≤ X i u ∧ r ≤ X i v
        simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and]
        simp
      rw [hF]
      exact (measurableSet_le measurable_const (hm i u (Or.inl hN))).inter
        (measurableSet_le measurable_const (hm i v (Or.inr hP)))
    · simpa only [T,if_neg hi] using (show MeasurableSet (univ : Set Ensemble) from MeasurableSet.univ)
  rw [hEq]
  exact ((MeasurableSet.iInter hS).inter hW).inter (MeasurableSet.iInter hT)

end

end AggarwalHuang
