module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassage
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! # Error bounds for last passage across a time grid -/

noncomputable section
public section

open Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem lineEnsemblePathWeight_add (f g : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (q : Fin (k+2) → ℝ) :
    lineEnsemblePathWeight (f+g) base k q =
      lineEnsemblePathWeight f base k q + lineEnsemblePathWeight g base k q := by
  unfold lineEnsemblePathWeight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.add_apply,add_apply]; ring

/-- The two last-passage perturbation inequalities of DOV Lemma 6.9.
First passage in the same direction is minus last passage in the negated environment. -/
theorem lineEnsembleLastPassage_add_bounds (f g : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage f base k s t - lineEnsembleLastPassage (-g) base k s t ≤
        lineEnsembleLastPassage (f+g) base k s t ∧
      lineEnsembleLastPassage (f+g) base k s t ≤
        lineEnsembleLastPassage f base k s t + lineEnsembleLastPassage g base k s t := by
  have hUpper (f g : ℕ → C(ℝ,ℝ)) :
      lineEnsembleLastPassage (f+g) base k s t ≤
        lineEnsembleLastPassage f base k s t + lineEnsembleLastPassage g base k s t := by
    obtain ⟨q,hq,hMax,-⟩ := exists_lineEnsembleLastPassage_maximizer (f+g) base k hst
    rw [hMax,lineEnsemblePathWeight_add]
    exact add_le_add (lineEnsemblePathWeight_le_lastPassage f base k hq)
      (lineEnsemblePathWeight_le_lastPassage g base k hq)
  refine ⟨?_,hUpper f g⟩
  have h := hUpper (f+g) (-g)
  rw [add_neg_cancel_right] at h
  exact sub_le_iff_le_add.mpr h

/-- A common Lipschitz bound on the active lines bounds the absolute last
passage value by the slope bound times the time interval. -/
theorem abs_lineEnsembleLastPassage_le_of_increment_le (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t M : ℝ} (hst : s ≤ t)
    (hLip : ∀ j : Fin (k+1), ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v →
      |f (base+(k-j.val)) v-f (base+(k-j.val)) u| ≤ M*(v-u)) :
    |lineEnsembleLastPassage f base k s t| ≤ M*(t-s) := by
  obtain ⟨q,hq,hMax,-⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst
  have hRange (i : Fin (k+2)) : q i ∈ Icc s t :=
    ⟨hq.2.1 ▸ hq.1 (Fin.zero_le i),hq.2.2 ▸ hq.1 (Fin.le_last i)⟩
  rw [hMax,lineEnsemblePathWeight]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun j _ ↦ hLip j _ (hRange _) _ (hRange _) (hq.1 (Fin.castSucc_le_succ j)))).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  congr 1
  have hSum := (Fin.sum_univ_succ q).symm.trans (Fin.sum_univ_castSucc q)
  rw [hq.2.1,hq.2.2] at hSum
  linarith only [hSum]

private def clampTime (a b u : ℝ) : ℝ := max a (min b u)

private theorem clampTime_mem {a b : ℝ} (hab : a ≤ b) (u : ℝ) : clampTime a b u ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

private theorem clampTime_mono (a b : ℝ) : Monotone (clampTime a b) :=
  fun _ _ huv ↦ max_le_max_left _ (min_le_min_left _ huv)

private theorem clampTime_strict {a b u v : ℝ} (h : clampTime a b u < clampTime a b v) :
    u < b ∧ a < v := by
  constructor
  · by_contra! hu
    unfold clampTime at h
    rw [min_eq_left hu] at h
    exact (not_lt_of_ge (max_le_max_left _ (min_le_left _ _))) h
  · by_contra! hv
    unfold clampTime at h
    rw [max_eq_left ((min_le_right _ _).trans hv)] at h
    exact (not_lt_of_ge (le_max_left _ _)) h

private theorem apply_clampTime (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    f (clampTime a b z) = f (min b z) + f a - f (min a z) := by
  unfold clampTime
  rcases le_total z a with h | h
  · rw [min_eq_right (h.trans hab),min_eq_right h,max_eq_left h]
    ring
  · rw [min_eq_left h,max_eq_right (le_min hab h),add_sub_cancel_right]

private theorem sum_timeSlab_sub {m : ℕ} (grid : Fin (m+1) → ℝ) (hGrid : Monotone grid)
    (f : ℝ → ℝ) {u v : ℝ} (hu : grid 0 ≤ u) (hv : v ≤ grid (Fin.last m)) (huv : u ≤ v) :
    (∑ r : Fin m, (f (clampTime (grid r.castSucc) (grid r.succ) v) -
      f (clampTime (grid r.castSucc) (grid r.succ) u))) = f v-f u := by
  let F (r : Fin (m+1)) := f (min (grid r) v)-f (min (grid r) u)
  have h (r : Fin m) : f (clampTime (grid r.castSucc) (grid r.succ) v) -
      f (clampTime (grid r.castSucc) (grid r.succ) u) = F r.succ-F r.castSucc := by
    rw [apply_clampTime f (hGrid (Fin.castSucc_le_succ r)),apply_clampTime f (hGrid (Fin.castSucc_le_succ r))]
    dsimp only [F]
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  have hSum := (Fin.sum_univ_succ F).symm.trans (Fin.sum_univ_castSucc F)
  have h₀ : F 0 = 0 := by simp only [F,min_eq_left hu,min_eq_left (hu.trans huv),sub_self]
  have hLast : F (Fin.last m) = f v-f u := by simp only [F,min_eq_right hv,min_eq_right (huv.trans hv)]
  linarith only [hSum,h₀,hLast]

/-- A common bound on the slopes of all pieces of an interpolant gives
the same increment bound across the entire mesh. -/
theorem abs_increment_le_of_grid_slopes {m : ℕ} (grid : Fin (m+1) → ℝ) (hGrid : Monotone grid)
    (f : ℝ → ℝ) (slope : Fin m → ℝ) {M : ℝ} (hM : ∀ r, |slope r| ≤ M)
    (hAffine : ∀ r : Fin m, ∀ u ∈ Icc (grid r.castSucc) (grid r.succ),
      ∀ v ∈ Icc (grid r.castSucc) (grid r.succ), f v-f u = slope r*(v-u))
    {u v : ℝ} (hu : grid 0 ≤ u) (hv : v ≤ grid (Fin.last m)) (huv : u ≤ v) :
    |f v-f u| ≤ M*(v-u) := by
  let a (r : Fin m) := clampTime (grid r.castSucc) (grid r.succ) u
  let b (r : Fin m) := clampTime (grid r.castSucc) (grid r.succ) v
  have hF : (∑ r : Fin m, (f (b r)-f (a r))) = f v-f u := sum_timeSlab_sub grid hGrid f hu hv huv
  have hT : (∑ r : Fin m, (b r-a r)) = v-u := sum_timeSlab_sub grid hGrid id hu hv huv
  calc
    |f v-f u| = |∑ r : Fin m, (f (b r)-f (a r))| := by rw [hF]
    _ ≤ ∑ r : Fin m, |f (b r)-f (a r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin m, M*(b r-a r) := by
      apply Finset.sum_le_sum
      intro r _
      have h := hGrid (Fin.castSucc_le_succ r)
      have hab : 0 ≤ b r-a r := sub_nonneg.mpr (clampTime_mono _ _ huv)
      rw [hAffine r (a r) (clampTime_mem h _) (b r) (clampTime_mem h _),abs_mul,abs_of_nonneg hab]
      exact mul_le_mul_of_nonneg_right (hM r) hab
    _ = _ := by rw [← Finset.mul_sum,hT]

/-- A by-box bound on path weights (DOV equations (43)–(46)).
The rank blocks are numbered in the order a path visits them. Each
block and time slab contains at most `N` active lines, and each active
increment has absolute value at most `D`. -/
theorem abs_lineEnsemblePathWeight_le_of_sparse_grid {k n m : ℕ} (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    (grid : Fin (m+1) → ℝ) (hGrid : Monotone grid)
    (block : Fin (k+1) → Fin n) (hBlock : Monotone block)
    (active : Fin (k+1) → Fin m → Prop) [DecidableRel active]
    (N : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hCount : ∀ a r, (Finset.univ.filter (fun j ↦ block j = a ∧ active j r)).card ≤ N)
    (hOsc : ∀ (j : Fin (k+1)) (r : Fin m), ∀ u ∈ Icc (grid r.castSucc) (grid r.succ),
        ∀ v ∈ Icc (grid r.castSucc) (grid r.succ),
          |f (base+(k-j.val)) v-f (base+(k-j.val)) u| ≤ D)
    (hConst : ∀ j r, ¬ active j r → ∀ u ∈ Icc (grid r.castSucc) (grid r.succ),
        ∀ v ∈ Icc (grid r.castSucc) (grid r.succ),
          f (base+(k-j.val)) v = f (base+(k-j.val)) u)
    {s t : ℝ} (hs : grid 0 ≤ s) (ht : t ≤ grid (Fin.last m))
    {q : Fin (k+2) → ℝ} (hq : q ∈ lineEnsembleJumpTimes k s t) :
    |lineEnsemblePathWeight f base k q| ≤ ((n+m-1 : ℕ) : ℝ)*N*D := by
  classical
  let start (j : Fin (k+1)) (r : Fin m) := clampTime (grid r.castSucc) (grid r.succ) (q j.castSucc)
  let stop (j : Fin (k+1)) (r : Fin m) := clampTime (grid r.castSucc) (grid r.succ) (q j.succ)
  let W (j : Fin (k+1)) (r : Fin m) :=
    f (base+(k-j.val)) (stop j r) - f (base+(k-j.val)) (start j r)
  let visits (a : Fin n) (r : Fin m) := ∃ j, block j = a ∧ start j r < stop j r
  let boxes := (Finset.univ : Finset (Fin n × Fin m)).filter (fun p ↦ visits p.1 p.2)
  have hMono (j : Fin (k+1)) (r : Fin m) : start j r ≤ stop j r :=
    clampTime_mono _ _ (hq.1 (Fin.castSucc_le_succ j))
  have hTime (j l : Fin (k+1)) (r u : Fin m) (hj : start j r < stop j r)
      (hl : start l u < stop l u) (hjl : j < l) : r ≤ u := by
    by_contra! hur
    have hqjl : q j.succ ≤ q l.castSucc := hq.1 (show j.val+1 ≤ l.val from hjl)
    have hGrid' : grid u.succ ≤ grid r.castSucc := hGrid (show u.val+1 ≤ r.val from hur)
    exact (clampTime_strict hj).2.not_ge
      (hqjl.trans ((clampTime_strict hl).1.le.trans hGrid'))
  have hBoxes : boxes.card ≤ n+m-1 := by
    let e (p : Fin n × Fin m) : Fin (n+m-1) := ⟨p.1.val+p.2.val,by
      have h₁ := p.1.isLt
      have h₂ := p.2.isLt
      omega⟩
    have hCard : (Finset.univ : Finset (Fin (n+m-1))).card = n+m-1 := by simp
    rw [← hCard]
    refine Finset.card_le_card_of_injOn e (fun _ _ ↦ Finset.mem_univ _) ?_
    intro p hp p' hp' he
    obtain ⟨j,hj,hjr⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨l,hl,hlr⟩ := (Finset.mem_filter.mp hp').2
    have he' : p.1.val+p.2.val = p'.1.val+p'.2.val := congrArg Fin.val he
    have hEq : p.1.val = p'.1.val ∧ p.2.val = p'.2.val := by
      rcases lt_trichotomy j l with h | h | h
      · have hb : p.1.val ≤ p'.1.val := hj ▸ hl ▸ hBlock h.le
        have hr : p.2.val ≤ p'.2.val := hTime j l _ _ hjr hlr h
        omega
      · have hb : p.1.val = p'.1.val := by rw [← hj,← hl,h]
        omega
      · have hb : p'.1.val ≤ p.1.val := hj ▸ hl ▸ hBlock h.le
        have hr : p'.2.val ≤ p.2.val := hTime l j _ _ hlr hjr h
        omega
    exact Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2)
  have hExpand : lineEnsemblePathWeight f base k q = ∑ r : Fin m, ∑ j : Fin (k+1), W j r := by
    unfold lineEnsemblePathWeight
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hLow : grid 0 ≤ q j.castSucc := hs.trans (hq.2.1 ▸ hq.1 (Fin.zero_le _))
    have hHigh : q j.succ ≤ grid (Fin.last m) := (hq.2.2 ▸ hq.1 (Fin.le_last j.succ)).trans ht
    exact (sum_timeSlab_sub grid hGrid _ hLow hHigh (hq.1 (Fin.castSucc_le_succ j))).symm
  let boxWeight (a : Fin n) (r : Fin m) := ∑ j ∈ Finset.univ.filter (fun j ↦ block j = a), |W j r|
  have hLocal (a : Fin n) (r : Fin m) : boxWeight a r ≤ (N:ℝ)*D := by
    let A := Finset.univ.filter (fun j ↦ block j = a ∧ active j r)
    have hSub : A ⊆ Finset.univ.filter (fun j ↦ block j = a) :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩
    have hS : ∑ j ∈ A, |W j r| = boxWeight a r := by
      apply Finset.sum_subset hSub
      intro j hj hja
      have hna : ¬ active j r := fun h ↦ hja (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2,h⟩)
      have h := hConst j r hna (start j r) (clampTime_mem (hGrid (Fin.castSucc_le_succ r)) _) (stop j r)
        (clampTime_mem (hGrid (Fin.castSucc_le_succ r)) _)
      simp only [W,h,sub_self,abs_zero]
    rw [← hS]
    calc
      _ ≤ ∑ _j ∈ A, D := Finset.sum_le_sum fun j _ ↦
        hOsc j r _ (clampTime_mem (hGrid (Fin.castSucc_le_succ r)) _) _
          (clampTime_mem (hGrid (Fin.castSucc_le_succ r)) _)
      _ = (A.card:ℝ)*D := by simp
      _ ≤ (N:ℝ)*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hCount a r) hD
  have hZero (p : Fin n × Fin m) (hp : p ∉ boxes) : boxWeight p.1 p.2 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hEq : stop j p.2 = start j p.2 :=
      (le_of_not_gt fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,(Finset.mem_filter.mp hj).2,h⟩)).antisymm
        (hMono j p.2)
    simp only [W,hEq,sub_self,abs_zero]
  rw [hExpand]
  have hFiber (r : Fin m) : (∑ j : Fin (k+1), |W j r|) = ∑ a : Fin n, boxWeight a r := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  calc
    _ ≤ ∑ r : Fin m, ∑ j : Fin (k+1), |W j r| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ p : Fin n × Fin m, boxWeight p.1 p.2 := by
      simp_rw [hFiber]
      rw [Finset.sum_comm,Fintype.sum_prod_type]
    _ = ∑ p ∈ boxes, boxWeight p.1 p.2 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun p _ ↦ hZero p)).symm
    _ ≤ ∑ _p ∈ boxes, (N:ℝ)*D := Finset.sum_le_sum fun p _ ↦ hLocal p.1 p.2
    _ = (boxes.card:ℝ)*((N:ℝ)*D) := by simp
    _ ≤ ((n+m-1 : ℕ):ℝ)*N*D := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBoxes) (mul_nonneg (Nat.cast_nonneg _) hD)

/-- A sparse grid bound for an error ensemble on a prescribed interval.
The active set lists the lines on which the error can vary in each slab. -/
structure LineEnsembleSparseGridBound (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t B : ℝ) where
  rankBlocks : ℕ
  timeSlabs : ℕ
  grid : Fin (timeSlabs+1) → ℝ
  grid_mono : Monotone grid
  start_le : grid 0 ≤ s
  end_le : t ≤ grid (Fin.last timeSlabs)
  block : Fin (k+1) → Fin rankBlocks
  block_mono : Monotone block
  active : Fin timeSlabs → Finset (Fin (k+1))
  maxActive : ℕ
  maxIncrement : ℝ
  maxIncrement_nonneg : 0 ≤ maxIncrement
  card_active_le : ∀ a r, (Finset.univ.filter fun j ↦ block j = a ∧ j ∈ active r).card ≤ maxActive
  abs_increment_le : ∀ (j : Fin (k+1)) (r : Fin timeSlabs),
    ∀ u ∈ Icc (grid r.castSucc) (grid r.succ), ∀ v ∈ Icc (grid r.castSucc) (grid r.succ),
      |f (base+(k-j.val)) v-f (base+(k-j.val)) u| ≤ maxIncrement
  eq_of_not_active : ∀ (j : Fin (k+1)) (r : Fin timeSlabs), j ∉ active r →
    ∀ u ∈ Icc (grid r.castSucc) (grid r.succ), ∀ v ∈ Icc (grid r.castSucc) (grid r.succ),
      f (base+(k-j.val)) v = f (base+(k-j.val)) u
  budget : ((rankBlocks+timeSlabs-1 : ℕ):ℝ)*maxActive*maxIncrement ≤ B

theorem LineEnsembleSparseGridBound.abs_pathWeight_le {f : ℕ → C(ℝ,ℝ)} {base k : ℕ} {s t B : ℝ}
    (h : LineEnsembleSparseGridBound f base k s t B) {q : Fin (k+2) → ℝ}
    (hq : q ∈ lineEnsembleJumpTimes k s t) :
    |lineEnsemblePathWeight f base k q| ≤ B :=
  (abs_lineEnsemblePathWeight_le_of_sparse_grid f base h.grid h.grid_mono h.block h.block_mono
    (fun j r ↦ j ∈ h.active r) h.maxActive h.maxIncrement_nonneg h.card_active_le h.abs_increment_le
    h.eq_of_not_active h.start_le h.end_le hq).trans h.budget

/-- Errors with uniformly bounded absolute path weights perturb last
passage by at most that bound. -/
theorem abs_lineEnsembleLastPassage_add_sub_le {f g : ℕ → C(ℝ,ℝ)} {base k : ℕ} {s t B : ℝ} (hst : s ≤ t)
    (h : ∀ q ∈ lineEnsembleJumpTimes k s t, |lineEnsemblePathWeight g base k q| ≤ B) :
    |lineEnsembleLastPassage (f+g) base k s t-lineEnsembleLastPassage f base k s t| ≤ B := by
  obtain ⟨q,hq,hqMax,-⟩ := exists_lineEnsembleLastPassage_maximizer (f+g) base k hst
  obtain ⟨p,hp,hpMax,-⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst
  refine abs_le.mpr ⟨?_,?_⟩
  · have hl := lineEnsemblePathWeight_le_lastPassage (f+g) base k hp
    rw [lineEnsemblePathWeight_add,← hpMax] at hl
    linarith only [hl,(abs_le.mp (h p hp)).1]
  · have hl := lineEnsemblePathWeight_le_lastPassage f base k hq
    rw [hqMax,lineEnsemblePathWeight_add]
    linarith only [hl,(abs_le.mp (h q hq)).2]

/-- The comparison in DOV (40), using one slope bound and one sparse-grid bound. -/
theorem abs_lineEnsembleLastPassage_bridge_error {H R X : ℕ → C(ℝ,ℝ)} {k : ℕ} {x M B : ℝ}
    (hx : 0 ≤ x) (hR : ∀ j : Fin (k+1), ∀ u ∈ Icc 0 x, ∀ v ∈ Icc 0 x, u ≤ v →
      |R (k-j.val) v-R (k-j.val) u| ≤ M*(v-u))
    (hX : LineEnsembleSparseGridBound X 0 k 0 x B) :
    |lineEnsembleLastPassage (H+R+X) 0 k 0 x-lineEnsembleLastPassage H 0 k 0 x| ≤ M*x+B := by
  have hMain := lineEnsembleLastPassage_add_bounds H R 0 k hx
  have hL := abs_lineEnsembleLastPassage_le_of_increment_le R 0 k hx (by simpa using hR)
  have hF := abs_lineEnsembleLastPassage_le_of_increment_le (-R) 0 k hx (by
    intro j u hu v hv huv
    simpa only [Pi.neg_apply,neg_apply,zero_add,neg_sub_neg,abs_sub_comm] using hR j u hu v hv huv)
  rw [sub_zero] at hL hF
  have h₁ : |lineEnsembleLastPassage (H+R) 0 k 0 x-lineEnsembleLastPassage H 0 k 0 x| ≤ M*x :=
    abs_le.mpr ⟨by linarith only [hMain.1,(abs_le.mp hF).2],by linarith only [hMain.2,(abs_le.mp hL).2]⟩
  have h₂ := abs_lineEnsembleLastPassage_add_sub_le (f := H+R) hx
    (fun _ hq ↦ hX.abs_pathWeight_le hq)
  calc
    _ ≤ |lineEnsembleLastPassage (H+R+X) 0 k 0 x-lineEnsembleLastPassage (H+R) 0 k 0 x| +
        |lineEnsembleLastPassage (H+R) 0 k 0 x-lineEnsembleLastPassage H 0 k 0 x| := by
      let a := lineEnsembleLastPassage (H+R+X) 0 k 0 x
      let b := lineEnsembleLastPassage (H+R) 0 k 0 x
      let c := lineEnsembleLastPassage H 0 k 0 x
      change |a-c| ≤ |a-b|+|b-c|
      rw [show a-c = (a-b)+(b-c) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by linarith only [h₁,h₂]

end HalfSpaceKPZ.Polymer
