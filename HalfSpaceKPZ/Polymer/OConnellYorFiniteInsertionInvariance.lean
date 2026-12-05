module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteInsertion
public import HalfSpaceKPZ.Polymer.OConnellYorGeometricPitman
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedNormalization

/-! # Full partition invariance of finite-start geometric insertion -/

noncomputable section
public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Extend a finite set of used lines by constant paths outside its range. -/
@[expose] def oyFiniteLineExtension {n : ℕ} (w : Fin n → C(ℝ,ℝ)) (j : ℕ) : C(ℝ,ℝ) :=
  if h : j < n then w ⟨j,h⟩ else 0

theorem oyFiniteLineExtension_at {n : ℕ} (w : Fin n → C(ℝ,ℝ)) (i : Fin n) :
    oyFiniteLineExtension w i.val = w i := dite_eq_left i.isLt

/-- Only line increments through the traversed window affect the path
partition. In particular arbitrary additive constants on the lines cancel. -/
theorem oyPartition_eq_of_lineIncrements (β : ℝ) (f g : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s < t)
    (h : ∀ j ∈ Icc base (base+k), ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      f j v-f j u = g j v-g j u) :
    oyPartition β f base k s t = oyPartition β g base k s t := by
  unfold oyPartition
  apply setIntegral_congr_fun (isOpen_oyJumpSimplex _ _ _).measurableSet
  intro u hu
  dsimp only
  congr 2
  let v := oyPathTimes s t u
  have hv := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
  have hvt (i : Fin (k+2)) : v i ∈ Icc s t :=
    ⟨hv.2.1 ▸ hv.1 (Fin.zero_le i),hv.2.2 ▸ hv.1 (Fin.le_last i)⟩
  unfold lineEnsemblePathWeight
  apply Finset.sum_congr rfl
  intro j _
  exact h _ ⟨by omega,by omega⟩ _ (hvt j.castSucc) _ (hvt j.succ)

private def leftClamp (u : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  u.comp ⟨fun s ↦ max 0 s,continuous_const.max continuous_id⟩

private theorem leftClamp_of_nonneg (u : C(ℝ,ℝ)) {s : ℝ} (hs : 0 ≤ s) :
    leftClamp u s = u s := by
  change u (max 0 s) = u s
  rw [max_eq_right hs]

private theorem leftClamp_of_nonpos (u : C(ℝ,ℝ)) {s : ℝ} (hs : s ≤ 0) :
    leftClamp u s = u 0 := by
  change u (max 0 s) = u 0
  rw [max_eq_left hs]

private theorem oyPitmanGapIntegral_leftClamp (f : ℕ → C(ℝ,ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    oyPitmanGapIntegral 1 (fun i ↦ leftClamp (f i)) 0 (-exp (f 0 0-f 1 0)) x =
      1+∫ u in 0..x, exp (f 1 u-f 0 u) := by
  let a := -exp (f 0 0-f 1 0)
  have ha : a ≤ 0 := neg_nonpos.mpr (exp_nonneg _)
  let g (u : ℝ) := exp (leftClamp (f 1) u-leftClamp (f 0) u)
  have cg : Continuous g := continuous_exp.comp
    ((leftClamp (f 1)).continuous.sub (leftClamp (f 0)).continuous)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (cg.intervalIntegrable a 0) (cg.intervalIntegrable 0 x)
  have hL : (∫ u in a..0, g u) = 1 := by
    calc
      _ = ∫ _ in a..(0:ℝ), exp (f 1 0-f 0 0) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le ha] at hu
        change exp (leftClamp (f 1) u-leftClamp (f 0) u) = _
        rw [leftClamp_of_nonpos _ hu.2,leftClamp_of_nonpos _ hu.2]
      _ = 1 := by
        rw [intervalIntegral.integral_const,smul_eq_mul,zero_sub]
        unfold a
        rw [neg_neg,←exp_add,sub_add_sub_cancel,sub_self,exp_zero]
  have hR : (∫ u in 0..x, g u) = ∫ u in 0..x, exp (f 1 u-f 0 u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hx] at hu
    change exp (leftClamp (f 1) u-leftClamp (f 0) u) = _
    rw [leftClamp_of_nonneg _ hu.1,leftClamp_of_nonneg _ hu.1]
  change (∫ u in a..x, exp (1*(leftClamp (f 1) u-leftClamp (f 0) u))) = _
  simp only [one_mul]
  change (∫ u in a..x, g u) = _
  rw [←hAdd,hL,hR]

/-- The finite-start adjacent geometric correction preserves a
partition that traverses the transformed pair as its two top lines. -/
theorem oyPartition_finiteInsertionCorrection_head (f : ℕ → C(ℝ,ℝ)) (k : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    let L := finiteInsertionCorrection (f 0) (f 1)
    let g (i : ℕ) := if i = 0 then f 0+L else if i = 1 then f 1-L else f i
    oyPartition 1 g 0 (k+1) s t = oyPartition 1 f 0 (k+1) s t := by
  intro L g
  let F (i : ℕ) := leftClamp (f i)
  have ha : -exp (f 0 0-f 1 0) < (0:ℝ) := neg_neg_of_pos (exp_pos _)
  let G := oyGeometricPitmanPair 1 F 0 ha
  have hL (v : ℝ) (hv : 0 ≤ v) :
      log (oyPitmanGapIntegral 1 F 0 (-exp (f 0 0-f 1 0)) (max 0 v)) = L v := by
    change log (oyPitmanGapIntegral 1 (fun i ↦ leftClamp (f i)) 0
      (-exp (f 0 0-f 1 0)) (max 0 v)) = _
    rw [max_eq_right hv,oyPitmanGapIntegral_leftClamp _ hv,finiteInsertionCorrection_apply,
      max_eq_right hv]
  have hG (i : ℕ) (v : ℝ) (hv : 0 ≤ v) : G i v = g i v := by
    change 1*F i v+(if i = 0 then _ else if i = 0+1 then -_ else 0) = _
    simp only [one_mul,hL v hv,Nat.zero_add]
    have hF : F i v = f i v := leftClamp_of_nonneg _ hv
    rw [hF]
    unfold g
    split_ifs with h₀ h₁
    · subst i
      rfl
    · subst i
      change f 1 v + -L v = f 1 v-L v
      exact (sub_eq_add_neg _ _).symm
    · exact add_zero _
  calc
    _ = oyPartition 1 G 0 (k+1) s t := by
      apply oyPartition_eq_of_lineIncrements 1 g G 0 _ hst
      intro i _ u hu v hv
      rw [hG i u (hs.trans hu.1),hG i v (hs.trans hv.1)]
    _ = oyPartition 1 F 0 (k+1) s t :=
      oyPartition_geometricPitmanPair_of_crossing 1 F 0 0 (k+1) ha hs hst.le le_rfl (by omega)
    _ = _ := by
      apply oyPartition_eq_of_lineIncrements 1 F f 0 _ hst
      intro i _ u hu v hv
      exact congrArg₂ Sub.sub (leftClamp_of_nonneg _ (hs.trans hv.1)) (leftClamp_of_nonneg _ (hs.trans hu.1))

theorem oyFiniteLineExtension_cons_head {n : ℕ} (w : C(ℝ,ℝ)) (y : Fin n → C(ℝ,ℝ)) :
    oyFiniteLineExtension (Fin.cons w y) 0 = w :=
  oyFiniteLineExtension_at (Fin.cons w y) 0

theorem oyFiniteLineExtension_cons_tail {n : ℕ} (w : C(ℝ,ℝ)) (y : Fin n → C(ℝ,ℝ)) (j : ℕ) :
    oyFiniteLineExtension (Fin.cons w y) (j+1) = oyFiniteLineExtension y j := by
  by_cases hj : j < n
  · have hj' : j+1 < n+1 := Nat.succ_lt_succ hj
    simp only [oyFiniteLineExtension,dite_eq_left hj',dite_eq_left hj]
    rfl
  · have hj' : ¬ j+1 < n+1 := fun h ↦ hj (Nat.lt_of_succ_lt_succ h)
    simp only [oyFiniteLineExtension,dite_eq_right hj',dite_eq_right hj]

private theorem oyPartition_finiteLines_succ_last (β : ℝ) {n : ℕ} (w : C(ℝ,ℝ))
    (y : Fin (n+1) → C(ℝ,ℝ)) (s t : ℝ) :
    oyPartition β (oyFiniteLineExtension (Fin.cons w y)) 0 (n+1) s t =
      ∫ v in Ioo s t, oyPartition β (oyFiniteLineExtension y) 0 n s v * exp (β*(w t-w v)) := by
  rw [oyPartition_succ_last]
  simp only [oyFiniteLineExtension_cons_head]
  have h (v : ℝ) : oyPartition β (oyFiniteLineExtension (Fin.cons w y)) 1 n s v =
      oyPartition β (oyFiniteLineExtension y) 0 n s v := by
    rw [←oyPartition_shiftLines β (oyFiniteLineExtension (Fin.cons w y)) 1 0 n s v]
    simp only [Nat.add_comm 1,oyFiniteLineExtension_cons_tail]
  simp_rw [h]

/-- The actual finite-start insertion preserves crossing partitions
through every transformed line for every pair of nonnegative times. -/
theorem oyPartition_finiteInsertion (n : ℕ) (x : Fin (n+1) → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin n → C(ℝ,ℝ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    oyPartition 1 (oyFiniteLineExtension (oyGiventalFiniteInsertion n x y d)) 0 n s t =
      oyPartition 1 (oyFiniteLineExtension (Fin.cons d y)) 0 n s t := by
  induction n generalizing d s t with
  | zero =>
    rw [oyPartition_zero,oyPartition_zero,oyFiniteLineExtension_cons_head]
    rw [show oyFiniteLineExtension (oyGiventalFiniteInsertion 0 x y d) 0 =
      finiteInsertionDriver (x 0) d from by
        ext v
        exact (oyFiniteLineExtension_at _ (0 : Fin 1) ▸ oyGiventalFiniteInsertion_apply_zero x y d 0 v)]
    simp only [finiteInsertionDriver_apply]
    congr 2
    ring
  | succ n ih =>
    let D := finiteInsertionDriver (x 0) d
    let L := finiteInsertionCorrection D (y 0)
    let e := y 0-L
    let u := D+L
    let y' := Fin.cons e (Fin.tail y)
    let A := oyGiventalFiniteInsertion n (Fin.tail x) (Fin.tail y) e
    let W := oyGiventalFiniteInsertion (n+1) x y d
    have hW : W = Fin.cons u A := by
      funext i
      apply ContinuousMap.ext
      intro r
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact oyGiventalFiniteInsertion_apply_head n x y d r
      · exact oyGiventalFiniteInsertion_apply_tail n x y d j r
    have hTail (v : ℝ) (hv : v ∈ Ioo s t) : oyPartition 1 (oyFiniteLineExtension A) 0 n s v =
        oyPartition 1 (oyFiniteLineExtension y') 0 n s v :=
      ih (Fin.tail x) e (Fin.tail y) hs hv.1
    have hTop : oyPartition 1 (oyFiniteLineExtension W) 0 (n+1) s t =
        oyPartition 1 (oyFiniteLineExtension (Fin.cons u y')) 0 (n+1) s t := by
      rw [hW,oyPartition_finiteLines_succ_last,oyPartition_finiteLines_succ_last]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only
      rw [hTail v hv]
    let F := oyFiniteLineExtension (Fin.cons D y)
    let g (j : ℕ) := if j = 0 then D+L else if j = 1 then y 0-L else F j
    have hF₀ : F 0 = D := oyFiniteLineExtension_cons_head D y
    have hF₁ : F 1 = y 0 := oyFiniteLineExtension_at (Fin.cons D y) (0:Fin (n+1)).succ
    have hG : oyPartition 1 g 0 (n+1) s t = oyPartition 1 F 0 (n+1) s t := by
      have h := oyPartition_finiteInsertionCorrection_head F n hs hst
      change oyPartition 1 (fun j ↦ if j = 0 then F 0+finiteInsertionCorrection (F 0) (F 1) else
        if j = 1 then F 1-finiteInsertionCorrection (F 0) (F 1) else F j) 0 (n+1) s t = _ at h
      rw [hF₀,hF₁] at h
      exact h
    have hRead (j : ℕ) : oyFiniteLineExtension (Fin.cons u y') j = g j := by
      cases j with
      | zero => exact oyFiniteLineExtension_cons_head u y'
      | succ j =>
        cases j with
        | zero =>
          rw [oyFiniteLineExtension_cons_tail]
          exact oyFiniteLineExtension_cons_head e (Fin.tail y)
        | succ j =>
          rw [oyFiniteLineExtension_cons_tail]
          change oyFiniteLineExtension (Fin.cons e (Fin.tail y)) (j+1) = F (j+1+1)
          rw [oyFiniteLineExtension_cons_tail]
          by_cases hj : j < n
          · have hj' : j+1 < n+1 := Nat.succ_lt_succ hj
            unfold F
            rw [oyFiniteLineExtension_cons_tail]
            simp only [oyFiniteLineExtension,dite_eq_left hj',dite_eq_left hj]
            rfl
          · have hj' : ¬ j+1 < n+1 := fun h ↦ hj (Nat.lt_of_succ_lt_succ h)
            unfold F
            rw [oyFiniteLineExtension_cons_tail]
            simp only [oyFiniteLineExtension,dite_eq_right hj',dite_eq_right hj]
    change oyPartition 1 (oyFiniteLineExtension W) 0 (n+1) s t = _
    rw [hTop,funext hRead,hG]
    apply oyPartition_eq_of_lineIncrements 1 F _ 0 (n+1) hst
    intro i _ r _ v _
    cases i with
    | zero =>
      rw [hF₀,oyFiniteLineExtension_cons_head]
      simp only [D,finiteInsertionDriver_apply]
      ring
    | succ j =>
      unfold F
      simp only [oyFiniteLineExtension_cons_tail]

end HalfSpaceKPZ.Polymer
