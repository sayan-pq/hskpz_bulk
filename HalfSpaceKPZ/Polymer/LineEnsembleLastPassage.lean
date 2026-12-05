module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Finite last passage through a continuous line ensemble -/

public section

open Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The jump times of a path descending through `k+1` lines, including
its start and end times. Lines are numbered from zero at the top. -/
@[expose] def lineEnsembleJumpTimes (k : ℕ) (s t : ℝ) : Set (Fin (k+2) → ℝ) :=
  {u | Monotone u ∧ u 0 = s ∧ u (Fin.last (k+1)) = t}

theorem isCompact_lineEnsembleJumpTimes (k : ℕ) (s t : ℝ) :
    IsCompact (lineEnsembleJumpTimes k s t) := by
  apply (isCompact_univ_pi fun _ : Fin (k+2) ↦ isCompact_Icc (a := s) (b := t)).of_isClosed_subset
  · exact isClosed_monotone.inter ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply (Fin.last (k+1))) continuous_const))
  · intro u hu i _
    exact ⟨hu.2.1 ▸ hu.1 (Fin.zero_le i),hu.2.2 ▸ hu.1 (Fin.le_last i)⟩

theorem lineEnsembleJumpTimes_nonempty (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    (lineEnsembleJumpTimes k s t).Nonempty := by
  let u (i : Fin (k+2)) := if i = 0 then s else t
  refine ⟨u,?_,by simp [u],by simp [u,(Fin.last_pos' (n := k+1)).ne']⟩
  intro i j hij
  by_cases hj : j = 0
  · have hi : i = 0 := le_antisymm (hj ▸ hij) (Fin.zero_le _)
    simp [u,hi,hj]
  · cases eq_or_ne i 0 with
    | inl hi => simpa only [u,hi,hj,ite_true,ite_false] using hst
    | inr hi => simp [u,hi,hj]

/-- Weight of the path from line `base+k` to line `base`. -/
@[expose] noncomputable def lineEnsemblePathWeight (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (u : Fin (k+2) → ℝ) : ℝ :=
  ∑ j : Fin (k+1), ((f (base+(k-j.val))) (u j.succ)-(f (base+(k-j.val))) (u j.castSucc))

theorem continuous_lineEnsemblePathWeight (base k : ℕ) :
    Continuous (fun z : (ℕ → C(ℝ,ℝ)) × (Fin (k+2) → ℝ) ↦ lineEnsemblePathWeight z.1 base k z.2) := by
  unfold lineEnsemblePathWeight
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_apply _ |>.comp continuous_fst).eval ((continuous_apply _).comp continuous_snd)).sub
    ((continuous_apply _ |>.comp continuous_fst).eval ((continuous_apply _).comp continuous_snd))

/-- The last-passage value, using the fixed compact simplex of normalized
jump times. On ordered endpoints this equals the maximum physical path weight. -/
@[expose] noncomputable def lineEnsembleLastPassage (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) : ℝ :=
  sSup ((fun u ↦ lineEnsemblePathWeight f base k (fun i ↦ s+(t-s)*u i)) ''
    lineEnsembleJumpTimes k 0 1)

theorem continuous_lineEnsembleLastPassage (base k : ℕ) :
    Continuous (fun z : (ℕ → C(ℝ,ℝ)) × (ℝ × ℝ) ↦ lineEnsembleLastPassage z.1 base k z.2.1 z.2.2) := by
  apply (isCompact_lineEnsembleJumpTimes k 0 1).continuous_sSup
  let S := (ℕ → C(ℝ,ℝ)) × (ℝ × ℝ)
  change Continuous (fun z : S × (Fin (k+2) → ℝ) ↦
    lineEnsemblePathWeight z.1.1 base k (fun i ↦ z.1.2.1+(z.1.2.2-z.1.2.1)*z.2 i))
  have hTime : Continuous (fun (z : S × (Fin (k+2) → ℝ)) (i : Fin (k+2)) ↦ z.1.2.1+(z.1.2.2-z.1.2.1)*z.2 i) :=
    continuous_pi fun i ↦ by dsimp only [S]; fun_prop
  exact (continuous_lineEnsemblePathWeight base k).comp
    ((continuous_fst.comp continuous_fst).prodMk hTime)

theorem image_affine_lineEnsembleJumpTimes (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    (fun (u : Fin (k+2) → ℝ) i ↦ s+(t-s)*u i) '' lineEnsembleJumpTimes k 0 1 =
      lineEnsembleJumpTimes k s t := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨fun i j hij ↦ add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hu.1 hij) (sub_nonneg.mpr hst)),
      ?_,?_⟩
    · simp only [hu.2.1,mul_zero,add_zero]
    · simp only [hu.2.2,mul_one,add_sub_cancel]
  · intro hv
    rcases eq_or_lt_of_le hst with (rfl | h)
    · obtain ⟨u,hu⟩ := lineEnsembleJumpTimes_nonempty k (show (0:ℝ) ≤ 1 from zero_le_one)
      refine ⟨u,hu,funext fun i ↦ ?_⟩
      have h₀ := hv.1 (Fin.zero_le i)
      have h₁ := hv.1 (Fin.le_last i)
      rw [hv.2.1] at h₀
      rw [hv.2.2] at h₁
      simpa only [sub_self,zero_mul,add_zero] using le_antisymm h₀ h₁
    · let u (i : Fin (k+2)) := (v i-s)/(t-s)
      have hp : 0 < t-s := sub_pos.mpr h
      refine ⟨u,⟨fun i j hij ↦ div_le_div_of_nonneg_right (sub_le_sub_right (hv.1 hij) _) hp.le,?_,?_⟩,?_⟩
      · simp [u,hv.2.1]
      · simp [u,hv.2.2,hp.ne']
      · funext i
        dsimp only [u]
        rw [mul_div_cancel₀ _ hp.ne']
        ring

theorem lineEnsembleLastPassage_eq_sSup (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage f base k s t =
      sSup (lineEnsemblePathWeight f base k '' lineEnsembleJumpTimes k s t) := by
  unfold lineEnsembleLastPassage
  rw [← image_affine_lineEnsembleJumpTimes k hst, image_image]

theorem exists_lineEnsembleLastPassage_maximizer (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    ∃ u ∈ lineEnsembleJumpTimes k s t,
      lineEnsembleLastPassage f base k s t = lineEnsemblePathWeight f base k u ∧
        ∀ v ∈ lineEnsembleJumpTimes k s t, lineEnsemblePathWeight f base k v ≤ lineEnsemblePathWeight f base k u := by
  rw [lineEnsembleLastPassage_eq_sSup f base k hst]
  exact (isCompact_lineEnsembleJumpTimes k s t).exists_sSup_image_eq_and_ge
    (lineEnsembleJumpTimes_nonempty k hst)
    ((continuous_lineEnsemblePathWeight base k).comp (continuous_const.prodMk continuous_id)).continuousOn

theorem lineEnsemblePathWeight_le_lastPassage (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} {u : Fin (k+2) → ℝ} (hu : u ∈ lineEnsembleJumpTimes k s t) :
    lineEnsemblePathWeight f base k u ≤ lineEnsembleLastPassage f base k s t := by
  have hst : s ≤ t := by
    rw [←hu.2.1,←hu.2.2]
    exact hu.1 (Fin.zero_le _)
  obtain ⟨v,_,hv,hmax⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst
  exact (hmax u hu).trans_eq hv.symm

theorem lineEnsemblePathWeight_succ (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (u : Fin (k+3) → ℝ) :
    lineEnsemblePathWeight f base (k+1) u =
      (f (base+(k+1)) (u (Fin.succ 0))-f (base+(k+1)) (u 0)) +
        lineEnsemblePathWeight f base k (Fin.tail u) := by
  unfold lineEnsemblePathWeight
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.sub_zero,Fin.castSucc_zero,Fin.val_succ,Nat.add_sub_add_right,Fin.tail,
    Fin.castSucc_succ]

private theorem lineEnsembleJumpTimes_tail {k : ℕ} {s t : ℝ} {u : Fin (k+3) → ℝ}
    (hu : u ∈ lineEnsembleJumpTimes (k+1) s t) :
    Fin.tail u ∈ lineEnsembleJumpTimes k (u (Fin.succ 0)) t :=
  ⟨hu.1.comp (fun _ _ hij ↦ Fin.succ_le_succ_iff.mpr hij),rfl,by simpa only [Fin.tail,Fin.succ_last] using hu.2.2⟩

private theorem lineEnsembleJumpTimes_cons {k : ℕ} {s v t : ℝ} (hsv : s ≤ v)
    {u : Fin (k+2) → ℝ} (hu : u ∈ lineEnsembleJumpTimes k v t) :
    Fin.cons (α := fun _ ↦ ℝ) s u ∈ lineEnsembleJumpTimes (k+1) s t := by
  let q := Fin.cons (α := fun _ ↦ ℝ) s u
  refine ⟨?_,rfl,?_⟩
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · refine Fin.cases (fun _ ↦ le_rfl) (fun j _ ↦ ?_) j
      change s ≤ u j
      exact hsv.trans (hu.2.1 ▸ hu.1 (Fin.zero_le j))
    · refine Fin.cases (fun hij ↦ ?_) (fun j hij ↦ ?_) j
      · exact False.elim (Nat.not_succ_le_zero _ hij)
      · exact hu.1 (Fin.succ_le_succ_iff.mp hij)
  · change q (Fin.last (k+2)) = t
    rw [←Fin.succ_last]
    change Fin.cons (α := fun _ ↦ ℝ) s u (Fin.last (k+1)).succ = t
    rw [Fin.cons_succ]
    exact hu.2.2

/-- At the first jump one maximizes over its time and the last-passage
problem through the remaining lines. -/
theorem lineEnsembleLastPassage_succ_eq_sSup (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage f base (k+1) s t =
      sSup ((fun v ↦ (f (base+(k+1)) v-f (base+(k+1)) s)+lineEnsembleLastPassage f base k v t) '' Icc s t) := by
  let g (v : ℝ) := (f (base+(k+1)) v-f (base+(k+1)) s)+lineEnsembleLastPassage f base k v t
  have hcont : Continuous g := ((f (base+(k+1))).continuous.sub continuous_const).add
    ((continuous_lineEnsembleLastPassage base k).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  have hBound : BddAbove (g '' Icc s t) := isCompact_Icc.bddAbove_image hcont.continuousOn
  have hNE : (Icc s t).Nonempty := ⟨s,le_rfl,hst⟩
  apply le_antisymm
  · obtain ⟨u,hu,hMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f base (k+1) hst
    let v := u (Fin.succ 0)
    have hv : v ∈ Icc s t :=
      ⟨hu.2.1 ▸ hu.1 (Fin.zero_le _),hu.2.2 ▸ hu.1 (Fin.le_last _)⟩
    rw [hMax,lineEnsemblePathWeight_succ,hu.2.1]
    have hTail := lineEnsemblePathWeight_le_lastPassage f base k (lineEnsembleJumpTimes_tail hu)
    exact (add_le_add (le_refl _) hTail).trans (le_csSup hBound ⟨v,hv,rfl⟩)
  · apply csSup_le (hNE.image g)
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,hu,hMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hv.2
    let q := Fin.cons (α := fun _ ↦ ℝ) s u
    have hq : q ∈ lineEnsembleJumpTimes (k+1) s t := lineEnsembleJumpTimes_cons hv.1 hu
    have hWeight := lineEnsemblePathWeight_succ f base k q
    simp only [q,Fin.cons_succ,Fin.cons_zero,Fin.tail_cons,hu.2.1] at hWeight
    rw [show g v = _ from congrArg (fun x ↦ (f (base+(k+1)) v-f (base+(k+1)) s)+x) hMax,←hWeight]
    exact lineEnsemblePathWeight_le_lastPassage f base (k+1) hq

end HalfSpaceKPZ.Polymer
