module

public import HalfSpaceKPZ.Polymer.WalkBoundaryMoments
public import HalfSpaceKPZ.Polymer.WalkReflection
public import HalfSpaceKPZ.Polymer.RobinRenewal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

/-! # Reindexing Robin overlap marks by time gaps and positions -/

public section

namespace HalfSpaceKPZ.Polymer

abbrev NonnegativePosition := {z : ℤ // 0 ≤ z}

/-- A finite set containing every departure of every word of the prescribed length. -/
def robinDepartureUniverse (p q : Site) : Finset Site :=
  Finset.univ.biUnion (fun word : Fin (stepCount p q) → Bool ↦ (vertices p (List.ofFn word)).dropLast.toFinset)

theorem robinDepartureUniverse_eq_of_end_time_eq (p : Site) {q q' : Site}
    (h : time q = time q') : robinDepartureUniverse p q = robinDepartureUniverse p q' := by
  have hcount : stepCount p q = stepCount p q' := by unfold stepCount; rw [h]
  exact congrArg (fun k : ℕ ↦ Finset.univ.biUnion
    (fun word : Fin k → Bool ↦ (vertices p (List.ofFn word)).dropLast.toFinset)) hcount

/-- Extending the allowed duration preserves every possible departure site. -/
theorem robinDepartureUniverse_mono_of_end_time_le (p : Site) {q q' : Site}
    (h : time q ≤ time q') : robinDepartureUniverse p q ⊆ robinDepartureUniverse p q' := by
  have hcount : stepCount p q ≤ stepCount p q' := Int.toNat_le_toNat (sub_le_sub_right h _)
  unfold robinDepartureUniverse
  intro v hv
  obtain ⟨word,_,hw⟩ := Finset.mem_biUnion.mp hv
  let a := stepCount p q'-stepCount p q
  have he : stepCount p q+a = stepCount p q' := Nat.add_sub_of_le hcount
  let extWord : Fin (stepCount p q') → Bool := Fin.append word (fun _ : Fin a ↦ false) ∘ Fin.cast he.symm
  refine Finset.mem_biUnion.mpr ⟨extWord,Finset.mem_univ _,?_⟩
  have hw' : List.ofFn extWord = List.ofFn word ++ List.ofFn (fun _ : Fin a ↦ false) := by
    rw [← List.ofFn_fin_append]
    exact (List.ofFn_congr he (Fin.append word (fun _ : Fin a ↦ false))).symm
  rw [hw',departures_append,List.toFinset_append,Finset.mem_union]
  exact Or.inl hw

/-- Cutting down the terminal time keeps precisely the earlier departures. -/
theorem robinDepartureUniverse_eq_filter_of_end_time_le (p : Site) {q q' : Site}
    (hpq : time p ≤ time q) (ht : time q ≤ time q') :
    robinDepartureUniverse p q = (robinDepartureUniverse p q').filter (fun v ↦ time v < time q) := by
  classical
  ext v
  constructor
  · intro hv
    refine Finset.mem_filter.mpr ⟨robinDepartureUniverse_mono_of_end_time_le p ht hv,?_⟩
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp hv
    have h := time_lt_of_mem_departures (List.mem_toFinset.mp hw)
    rwa [time_endpoint,List.length_ofFn,time_add_stepCount hpq] at h
  · intro hv
    obtain ⟨hv,htv⟩ := Finset.mem_filter.mp hv
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp hv
    let a := stepCount p q'-stepCount p q
    have hcount : stepCount p q ≤ stepCount p q' := Int.toNat_le_toNat (sub_le_sub_right ht _)
    have he : stepCount p q+a = stepCount p q' := Nat.add_sub_of_le hcount
    let f : Fin (stepCount p q+a) → Bool := w ∘ Fin.cast he
    let w₁ (i : Fin (stepCount p q)) := f (i.castLE (Nat.le_add_right _ _))
    let w₂ (i : Fin a) := f (i.natAdd (stepCount p q))
    have hEq : List.ofFn w = List.ofFn w₁ ++ List.ofFn w₂ :=
      (List.ofFn_congr he.symm w).trans (List.ofFn_add (f := f))
    rw [hEq,departures_append,List.toFinset_append,Finset.mem_union] at hw
    rcases hw with hw|hw
    · exact Finset.mem_biUnion.mpr ⟨w₁,Finset.mem_univ _,hw⟩
    · have h := time_le_of_mem_vertices ((List.dropLast_sublist _).subset (List.mem_toFinset.mp hw))
      rw [time_endpoint,List.length_ofFn,time_add_stepCount hpq] at h
      exact (not_lt_of_ge h htv).elim

theorem departures_subset_robinDepartureUniverse (p q : Site) (word : Fin (stepCount p q) → Bool) :
    (vertices p (List.ofFn word)).dropLast.toFinset ⊆ robinDepartureUniverse p q := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨word, Finset.mem_univ _, hv⟩

/-- The nonnegative spatial projection of a finite universe of potential departure sites. -/
def robinMarkBand (U : Finset Site) : Finset NonnegativePosition :=
  (U.image position).subtype (fun z ↦ 0 ≤ z)

theorem mem_robinMarkBand_of_nonzero_prefix (m : ℝ) {p q : Site} (U : Finset Site)
    (hU : ∀ word : Fin (stepCount p q) → Bool, (vertices p (List.ofFn word)).dropLast.toFinset ⊆ U)
    (word : Fin (stepCount p q) → Bool)
    (hcoeff : walkPrefixCoefficient .reflected (fun v ↦ if position v = 0 then m else 1) p q word ≠ 0)
    (v : Site) (hv : v ∈ (vertices p (List.ofFn word)).dropLast) :
    ∃ z : ↥(robinMarkBand U), (z.val.val : ℤ) = position v := by
  have hpos : 0 ≤ position v := by
    by_contra hbad
    have hm := wordMass_eq_zero_of_visits_inadmissible (kind := .reflected)
      ((List.dropLast_sublist _).subset hv) (show ¬ admissiblePosition .reflected (position v) from hbad)
    apply hcoeff
    rw [walkPrefixCoefficient.eq_def, hm, zero_mul, ite_self]
  let z : NonnegativePosition := ⟨position v, hpos⟩
  have hz : z ∈ robinMarkBand U :=
    Finset.mem_subtype.mpr (Finset.mem_image_of_mem position (hU word (List.mem_toFinset.mpr hv)))
  exact ⟨⟨z, hz⟩, rfl⟩

/-- The marks of a contributing reflected word are ordered uniquely by departure time. -/
structure RobinMarksAdmissible (p q : Site) (S : Finset NonnegativePosition) (M : Finset Site) : Prop where
  distinctTimes : Set.InjOn time M
  inWindow : ∀ v ∈ M, time p ≤ time v ∧ time v < time q
  inBand : ∀ v ∈ M, ∃ z : ↥S, (z.val.val : ℤ) = position v

/-- The deterministic reflected prefix constrained to visit the marked sites. -/
@[expose] noncomputable def robinConstrainedPrefix (m : ℝ) (p q : Site) (M : Finset Site) : ℝ :=
  ∑ word : Fin (stepCount p q) → Bool,
    if M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset then
      walkPrefixCoefficient .reflected (fun v ↦ if position v = 0 then m else 1) p q word
    else 0

theorem robinConstrainedPrefix_eq_zero_of_not_admissible (m : ℝ) {p q : Site}
    (hpq : time p ≤ time q) (S : Finset NonnegativePosition) (M : Finset Site)
    (hS : ∀ word : Fin (stepCount p q) → Bool,
      walkPrefixCoefficient .reflected (fun v ↦ if position v = 0 then m else 1) p q word ≠ 0 →
      ∀ v ∈ (vertices p (List.ofFn word)).dropLast, ∃ z : ↥S, (z.val.val : ℤ) = position v)
    (hM : ¬ RobinMarksAdmissible p q S M) : robinConstrainedPrefix m p q M = 0 := by
  unfold robinConstrainedPrefix
  apply Finset.sum_eq_zero
  intro word _
  by_cases hsub : M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset
  · rw [ite_eq_left hsub]
    by_contra hcoeff
    have hdep (v : Site) (hv : v ∈ M) : v ∈ (vertices p (List.ofFn word)).dropLast :=
      List.mem_toFinset.mp (hsub hv)
    refine hM ⟨?_, ?_, fun v hv ↦ hS word hcoeff v (hdep v hv)⟩
    · intro u hu v hv huv
      obtain ⟨d, hd, hdu⟩ := mem_departures_iff_take.mp (hdep u hu)
      obtain ⟨e, he, hev⟩ := mem_departures_iff_take.mp (hdep v hv)
      have htU := time_endpoint p ((List.ofFn word).take d)
      have htV := time_endpoint p ((List.ofFn word).take e)
      rw [hdu, List.length_take, min_eq_left hd.le] at htU
      rw [hev, List.length_take, min_eq_left he.le] at htV
      have : d = e := by omega
      rw [this] at hdu
      exact hdu.symm.trans hev
    · intro v hv
      refine ⟨time_le_of_mem_vertices ((List.dropLast_sublist _).subset (hdep v hv)), ?_⟩
      have ht := time_lt_of_mem_departures (hdep v hv)
      rwa [time_endpoint, List.length_ofFn, time_add_stepCount hpq] at ht
  · simp [hsub]

private noncomputable def markTimeOrder (M : Finset Site) {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) : Fin k ≃o M.image time :=
  (M.image time).orderIsoOfFin ((Finset.card_image_of_injOn hinj).trans hcard)

private noncomputable def orderedMark (M : Finset Site) {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) (e : Fin k) : Site :=
  Classical.choose (Finset.mem_image.mp (markTimeOrder M hcard hinj e).property)

private theorem orderedMark_mem (M : Finset Site) {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) (e : Fin k) : orderedMark M hcard hinj e ∈ M :=
  (Classical.choose_spec (Finset.mem_image.mp (markTimeOrder M hcard hinj e).property)).1

private theorem time_orderedMark (M : Finset Site) {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) (e : Fin k) :
    time (orderedMark M hcard hinj e) = ((markTimeOrder M hcard hinj e).val : ℤ) :=
  (Classical.choose_spec (Finset.mem_image.mp (markTimeOrder M hcard hinj e).property)).2

private theorem orderedMark_strictMono (M : Finset Site) {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) : StrictMono (fun e ↦ time (orderedMark M hcard hinj e)) := by
  intro e f hef
  change time (orderedMark M hcard hinj e) < time (orderedMark M hcard hinj f)
  rw [time_orderedMark, time_orderedMark]
  exact (markTimeOrder M hcard hinj).strictMono hef

private noncomputable def orderedMarkEquiv (M : Finset Site) {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) : Fin k ≃ ↥M := by
  refine Equiv.ofBijective (fun e ↦ ⟨orderedMark M hcard hinj e, orderedMark_mem M hcard hinj e⟩) ⟨?_, ?_⟩
  · intro e f hef
    exact (orderedMark_strictMono M hcard hinj).injective (congrArg (fun v : ↥M ↦ time v.val) hef)
  · intro v
    let t : ↥(M.image time) := ⟨time v.val, Finset.mem_image_of_mem time v.property⟩
    let e := (markTimeOrder M hcard hinj).symm t
    refine ⟨e, Subtype.ext (hinj (orderedMark_mem M hcard hinj e) v.property ?_)⟩
    rw [time_orderedMark]
    change ((markTimeOrder M hcard hinj ((markTimeOrder M hcard hinj).symm t)).val : ℤ) = _
    rw [OrderIso.apply_symm_apply]

@[expose] def markTimes {k : ℕ} (start finish : ℤ) (v : Fin k → Site) : Fin (k + 2) → ℤ :=
  Fin.cons start (Fin.snoc (α := fun _ ↦ ℤ) (fun e ↦ time (v e)) finish)

@[expose] def markGap {k : ℕ} (start finish : ℤ) (v : Fin k → Site) (e : Fin (k + 1)) : ℕ :=
  (markTimes start finish v e.succ - markTimes start finish v e.castSucc).toNat

private theorem snoc_strictMono_of_lt {k : ℕ} {v : Fin k → ℤ} {finish : ℤ}
    (hv : StrictMono v) (hfinish : ∀ e, v e < finish) :
    StrictMono (Fin.snoc (α := fun _ ↦ ℤ) v finish) := by
  intro e' f' hef
  induction e' using Fin.lastCases with
  | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hef)
  | cast e =>
    induction f' using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hfinish e
    | cast f => simpa only [Fin.snoc_castSucc] using hv (Fin.castSucc_lt_castSucc_iff.mp hef)

theorem markTimes_mono_adjacent {k : ℕ} {start finish : ℤ} {v : Fin k → Site}
    (hsf : start ≤ finish) (horder : StrictMono (fun e ↦ time (v e)))
    (hwin : ∀ e, start ≤ time (v e) ∧ time (v e) < finish) (e : Fin (k + 1)) :
    markTimes start finish v e.castSucc ≤ markTimes start finish v e.succ := by
  refine Fin.cases ?_ (fun j ↦ ?_) e
  · simp only [markTimes, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    have bound (j : Fin (k + 1)) : start ≤ Fin.snoc (α := fun _ ↦ ℤ) (fun i ↦ time (v i)) finish j := by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [Fin.snoc_last] using hsf
      · simpa only [Fin.snoc_castSucc] using (hwin i).1
    exact bound 0
  · simpa only [markTimes, Fin.castSucc_succ, Fin.cons_succ] using
      ((snoc_strictMono_of_lt horder (fun e ↦ (hwin e).2)) (Fin.castSucc_lt_succ (i := j))).le

theorem sum_markGap {k : ℕ} {start finish : ℤ} {v : Fin k → Site}
    (hsf : start ≤ finish) (horder : StrictMono (fun e ↦ time (v e)))
    (hwin : ∀ e, start ≤ time (v e) ∧ time (v e) < finish) :
    (∑ e, markGap start finish v e) = (finish - start).toNat := by
  let t := markTimes start finish v
  have hcast (e : Fin (k + 1)) : (markGap start finish v e : ℤ) = t e.succ - t e.castSucc :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (markTimes_mono_adjacent hsf horder hwin e))
  have ht0 : t 0 = start := by simp [t, markTimes]
  have ht1 : t (Fin.last (k + 1)) = finish := by simp [t, markTimes, ← Fin.succ_last]
  have hsucc := Fin.sum_univ_succ t
  have hcastSucc := Fin.sum_univ_castSucc t
  have htel : (∑ e : Fin (k + 1), (t e.succ - t e.castSucc)) = finish - start := by
    rw [Finset.sum_sub_distrib]
    omega
  have hint : ((∑ e, markGap start finish v e : ℕ) : ℤ) = ↑(finish - start).toNat := by
    push_cast
    simp_rw [hcast]
    rw [htel, Int.toNat_of_nonneg (sub_nonneg.mpr hsf)]
  exact_mod_cast hint

theorem relativeMarks_ofFn {k : ℕ} (start finish : ℤ) (v : Fin k → Site) :
    relativeMarks start (List.ofFn v) =
      List.ofFn (fun e ↦ (markGap start finish v e.castSucc, position (v e))) := by
  induction k generalizing start with
  | zero => simp [relativeMarks]
  | succ k ih =>
    rw [List.ofFn_succ, relativeMarks, ih (time (v 0)), List.ofFn_succ]
    have hvec : Fin.snoc (α := fun _ ↦ ℤ) (fun e ↦ time (v e)) finish =
        Fin.cons (time (v 0)) (Fin.snoc (α := fun _ ↦ ℤ) (fun e ↦ time (v e.succ)) finish) := by
      rw [Fin.cons_snoc_eq_snoc_cons]
      congr 1
      exact (Fin.cons_self_tail (fun e ↦ time (v e))).symm
    simp only [markGap, markTimes, hvec, Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero,
      Fin.cons_succ]

private theorem foldl_time_ofFn {k : ℕ} (start : ℤ) (v : Fin k → Site) :
    (List.ofFn v).foldl (fun _ x ↦ time x) start =
      (Fin.cons (α := fun _ ↦ ℤ) start (fun e ↦ time (v e))) (Fin.last k) := by
  induction k generalizing start with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih (time (v 0)), ← Fin.succ_last]
    simp only [Fin.cons_succ]
    have hvec : Fin.cons (time (v 0)) (fun e ↦ time (v e.succ)) = fun e ↦ time (v e) :=
      Fin.cons_self_tail (fun e ↦ time (v e))
    rw [hvec]

theorem last_markGap {k : ℕ} (start finish : ℤ) (v : Fin k → Site) :
    markGap start finish v (Fin.last k) =
      (finish - (List.ofFn v).foldl (fun _ x ↦ time x) start).toNat := by
  rw [foldl_time_ofFn]
  unfold markGap markTimes
  have ht : (Fin.cons (α := fun _ ↦ ℤ) start (Fin.snoc (α := fun _ ↦ ℤ) (fun e ↦ time (v e)) finish))
      (Fin.last k).castSucc = (Fin.cons (α := fun _ ↦ ℤ) start (fun e ↦ time (v e))) (Fin.last k) := by
    refine Fin.cases ?_ (fun j ↦ ?_) (Fin.last k)
    · simp
    · simp [Fin.castSucc_succ]
  rw [ht, Fin.cons_succ, Fin.snoc_last]

/-- A squared constrained transition factors at the mark times, with no terminal weight. -/
theorem walkLegProduct_sq_eq_prod {k : ℕ} (K : ℕ → ℤ → ℤ → ℝ) (d : Fin (k + 1) → ℕ)
    (i j : ℤ) (z : Fin k → ℤ) :
    walkLegProduct K (d (Fin.last k)) j i
        (List.ofFn (fun e ↦ (d e.castSucc, z e))) ^ 2 =
      (let vertices : Fin (k + 2) → ℤ := Fin.cons i (Fin.snoc (α := fun _ ↦ ℤ) z j)
        ∏ e : Fin (k + 1), K (d e)
          (vertices e.castSucc) (vertices e.succ) ^ 2) := by
  induction k generalizing i with
  | zero =>
    have hlast : (0 : Fin 1) = Fin.last 0 := Fin.last_zero.symm
    have hsnoc : Fin.snoc (α := fun _ ↦ ℤ) z j (0 : Fin 1) = j := by
      rw [hlast, Fin.snoc_last]
    simp [walkLegProduct, Fin.last, Fin.cons_succ, hsnoc]
  | succ k ih =>
    rw [List.ofFn_succ, walkLegProduct, mul_pow]
    dsimp only
    rw [Fin.prod_univ_succ]
    have hvec : Fin.snoc (α := fun _ ↦ ℤ) z j =
        Fin.cons (z 0) (Fin.snoc (α := fun _ ↦ ℤ) (fun e ↦ z e.succ) j) := by
      rw [Fin.cons_snoc_eq_snoc_cons]
      congr 1
      exact (Fin.cons_self_tail z).symm
    rw [hvec]
    simpa only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_last] using
      congrArg (fun r ↦ K (d 0) i (z 0) ^ 2 * r)
        (ih (fun e ↦ d e.succ) (z 0) (fun e ↦ z e.succ))

/-- A squared constrained transition factors at the mark times, with no terminal weight. -/
theorem reflectedMarkedTransition_sq_eq_prod {k : ℕ} (m : ℝ) (d : Fin (k + 1) → ℕ)
    (i j : ℤ) (z : Fin k → ℤ) :
    reflectedMarkedTransition m (d (Fin.last k)) i j
        (List.ofFn (fun e ↦ (d e.castSucc, z e))) ^ 2 =
      (let vertices : Fin (k + 2) → ℤ := Fin.cons i (Fin.snoc (α := fun _ ↦ ℤ) z j)
        ∏ e : Fin (k + 1), reflectedTiltedTransition m (d e)
          (vertices e.castSucc) (vertices e.succ) ^ 2) := by
  rw [reflectedMarkedTransition_eq_walkLegProduct, walkLegProduct_sq_eq_prod]

/-- Finite tuples of gaps adding to the prescribed duration. The sum can be enlarged to allow
zeros in any coordinate, although a sorted mark set only encodes a possible first zero gap. -/
@[expose] def robinFixedLengthGaps (k ell : ℕ) : Finset (Fin (k + 1) → Fin (ell + 1)) :=
  Finset.univ.filter (fun d ↦ (∑ e, (d e : ℕ)) = ell)

theorem sum_eq_of_mem_robinFixedLengthGaps {k ell : ℕ} {d : Fin (k + 1) → Fin (ell + 1)}
    (hd : d ∈ robinFixedLengthGaps k ell) : (∑ e, (d e : ℕ)) = ell :=
  (Finset.mem_filter.mp hd).2

private theorem sum_orderedMarkGap {p q : Site} {S : Finset NonnegativePosition} {M : Finset Site}
    {k : ℕ} (hpq : time p ≤ time q) (hcard : M.card = k) (hM : RobinMarksAdmissible p q S M) :
    (∑ e, markGap (time p) (time q) (orderedMark M hcard hM.distinctTimes) e) = stepCount p q :=
  sum_markGap hpq (orderedMark_strictMono M hcard hM.distinctTimes)
    (fun e ↦ hM.inWindow _ (orderedMark_mem M hcard hM.distinctTimes e))

private noncomputable def orderedMarkGaps {p q : Site} {S : Finset NonnegativePosition}
    {M : Finset Site} {k : ℕ} (hpq : time p ≤ time q) (hcard : M.card = k)
    (hM : RobinMarksAdmissible p q S M) (e : Fin (k + 1)) : Fin (stepCount p q + 1) :=
  ⟨markGap (time p) (time q) (orderedMark M hcard hM.distinctTimes) e, by
    apply Nat.lt_succ_of_le
    rw [← sum_orderedMarkGap hpq hcard hM]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)⟩

private theorem orderedMarkGaps_mem {p q : Site} {S : Finset NonnegativePosition}
    {M : Finset Site} {k : ℕ} (hpq : time p ≤ time q) (hcard : M.card = k)
    (hM : RobinMarksAdmissible p q S M) :
    orderedMarkGaps hpq hcard hM ∈ robinFixedLengthGaps k (stepCount p q) := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sum_orderedMarkGap hpq hcard hM⟩

private noncomputable def orderedMarkLocations {p q : Site} {S : Finset NonnegativePosition}
    {M : Finset Site} {k : ℕ} (hcard : M.card = k) (hM : RobinMarksAdmissible p q S M)
    (e : Fin k) : ↥S :=
  Classical.choose (hM.inBand _ (orderedMark_mem M hcard hM.distinctTimes e))

private theorem orderedMarkLocations_val {p q : Site} {S : Finset NonnegativePosition}
    {M : Finset Site} {k : ℕ} (hcard : M.card = k) (hM : RobinMarksAdmissible p q S M)
    (e : Fin k) : ((orderedMarkLocations hcard hM e).val.val : ℤ) =
      position (orderedMark M hcard hM.distinctTimes e) :=
  Classical.choose_spec (hM.inBand _ (orderedMark_mem M hcard hM.distinctTimes e))

private theorem mem_ofFn_orderedMark {M : Finset Site} {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) (v : Site) : v ∈ List.ofFn (orderedMark M hcard hinj) ↔ v ∈ M := by
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨e, rfl⟩
    exact orderedMark_mem M hcard hinj e
  · intro hv
    obtain ⟨e, he⟩ := (orderedMarkEquiv M hcard hinj).surjective ⟨v, hv⟩
    exact ⟨e, congrArg Subtype.val he⟩

private theorem robinConstrainedPrefix_sq_eq_chain {p q : Site} {S : Finset NonnegativePosition}
    {M : Finset Site} {k : ℕ} (m : ℝ) (hpq : time p ≤ time q)
    (hcard : M.card = k) (hM : RobinMarksAdmissible p q S M) :
    robinConstrainedPrefix m p q M ^ 2 =
      (let v : Fin (k + 2) → ℤ := Fin.cons (position p)
        (Fin.snoc (α := fun _ ↦ ℤ) (fun e ↦ (orderedMarkLocations hcard hM e).val.val) (position q))
      ∏ e : Fin (k + 1), reflectedTiltedTransition m (orderedMarkGaps hpq hcard hM e)
        (v e.castSucc) (v e.succ) ^ 2) := by
  let z := orderedMark M hcard hM.distinctTimes
  have horder : (List.ofFn z).Pairwise (fun u v ↦ time u < time v) :=
    List.pairwise_ofFn.mpr (orderedMark_strictMono M hcard hM.distinctTimes)
  have hwin : ∀ v ∈ List.ofFn z, time p ≤ time v ∧ time v < time q := fun v hv ↦
    hM.inWindow v ((mem_ofFn_orderedMark hcard hM.distinctTimes v).mp hv)
  have hprefix := reflectedMarkedTransition_eq_sum_departureMarks m hpq horder hwin
  have hsum :
      (∑ word : Fin (stepCount p q) → Bool,
        if position (endpoint p (List.ofFn word)) = position q ∧
            (∀ v ∈ List.ofFn z, v ∈ (vertices p (List.ofFn word)).dropLast) then
          wordMass .reflected (position p) (List.ofFn word) *
            prefixWeight (fun v ↦ if position v = 0 then m else 1) p (List.ofFn word)
        else 0) = robinConstrainedPrefix m p q M := by
    unfold robinConstrainedPrefix
    apply Finset.sum_congr rfl
    intro word _
    simp only [z, mem_ofFn_orderedMark, walkPrefixCoefficient]
    have hcond : (∀ v ∈ M, v ∈ (vertices p (List.ofFn word)).dropLast) ↔
        M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset := by
      simp only [Finset.subset_iff, List.mem_toFinset]
    simp only [hcond]
    by_cases hmark : M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset <;> simp [hmark]
  rw [hsum, relativeMarks_ofFn (time p) (time q), ← last_markGap] at hprefix
  rw [← hprefix, reflectedMarkedTransition_sq_eq_prod]
  simp only [z, orderedMarkGaps, orderedMarkLocations_val]

theorem markTimes_eq_of_markGap_eq {k : ℕ} {start finish : ℤ} {v w : Fin k → Site}
    (hv : ∀ e : Fin (k + 1), markTimes start finish v e.castSucc ≤ markTimes start finish v e.succ)
    (hw : ∀ e : Fin (k + 1), markTimes start finish w e.castSucc ≤ markTimes start finish w e.succ)
    (hd : ∀ e, markGap start finish v e = markGap start finish w e) :
    markTimes start finish v = markTimes start finish w := by
  funext e
  refine Fin.induction ?_ (fun f hf ↦ ?_) e
  · simp [markTimes]
  · have hv' : (markGap start finish v f : ℤ) =
        markTimes start finish v f.succ - markTimes start finish v f.castSucc :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hv f))
    have hw' : (markGap start finish w f : ℤ) =
        markTimes start finish w f.succ - markTimes start finish w f.castSucc :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hw f))
    rw [hd f, hw'] at hv'
    omega

private theorem markSets_eq_of_encoding_eq {p q : Site} {S : Finset NonnegativePosition}
    {M M' : Finset Site} {k : ℕ} (hpq : time p ≤ time q)
    (hcard : M.card = k) (hcard' : M'.card = k)
    (hM : RobinMarksAdmissible p q S M) (hM' : RobinMarksAdmissible p q S M')
    (hd : orderedMarkGaps hpq hcard hM = orderedMarkGaps hpq hcard' hM')
    (hz : orderedMarkLocations hcard hM = orderedMarkLocations hcard' hM') : M = M' := by
  let v := orderedMark M hcard hM.distinctTimes
  let w := orderedMark M' hcard' hM'.distinctTimes
  have hT : markTimes (time p) (time q) v = markTimes (time p) (time q) w :=
    markTimes_eq_of_markGap_eq
      (markTimes_mono_adjacent hpq (orderedMark_strictMono M hcard hM.distinctTimes)
        (fun e ↦ hM.inWindow _ (orderedMark_mem M hcard hM.distinctTimes e)))
      (markTimes_mono_adjacent hpq (orderedMark_strictMono M' hcard' hM'.distinctTimes)
        (fun e ↦ hM'.inWindow _ (orderedMark_mem M' hcard' hM'.distinctTimes e)))
      (fun e ↦ congrArg Fin.val (congrFun hd e))
  have hVW : v = w := by
    funext e
    have ht : time (v e) = time (w e) := by
      simpa only [markTimes, Fin.cons_succ, Fin.snoc_castSucc] using congrFun hT e.castSucc.succ
    have hx : position (v e) = position (w e) := by
      exact (orderedMarkLocations_val hcard hM e).symm.trans
        ((congrArg (fun x : ↥S ↦ x.val.val) (congrFun hz e)).trans (orderedMarkLocations_val hcard' hM' e))
    calc
      v e = ((time (v e) + position (v e)) / 2, (time (v e) - position (v e)) / 2) :=
        (time_position_coordinates _).symm
      _ = ((time (w e) + position (w e)) / 2, (time (w e) - position (w e)) / 2) := by rw [ht, hx]
      _ = w e := time_position_coordinates _
  ext x
  rw [← mem_ofFn_orderedMark hcard hM.distinctTimes x, ← mem_ofFn_orderedMark hcard' hM'.distinctTimes x]
  exact Iff.of_eq (congrArg (fun u : Fin k → Site ↦ x ∈ List.ofFn u) hVW)

private theorem prod_orderedMark_eq {M : Finset Site} {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) (f : Site → ℝ) :
    (∏ e, f (orderedMark M hcard hinj e)) = ∏ v ∈ M, f v := by
  rw [← Finset.prod_coe_sort M f]
  exact Fintype.prod_equiv (orderedMarkEquiv M hcard hinj) _ _ (fun _ ↦ rfl)

private theorem val_markVertices {k : ℕ} (x y : NonnegativePosition) (z : Fin k → NonnegativePosition)
    (e : Fin (k + 2)) :
    (Fin.cons (α := fun _ ↦ NonnegativePosition) x
      (Fin.snoc (α := fun _ ↦ NonnegativePosition) z y) e).val =
      Fin.cons (α := fun _ ↦ ℤ) x.val (Fin.snoc (α := fun _ ↦ ℤ) (fun f ↦ (z f).val) y.val) e := by
  have h : (Subtype.val : NonnegativePosition → ℤ) ∘ Fin.cons x (Fin.snoc (α := fun _ ↦ NonnegativePosition) z y) =
      Fin.cons (α := fun _ ↦ ℤ) x.val (Fin.snoc (α := fun _ ↦ ℤ) (fun f ↦ (z f).val) y.val) := by
    rw [Fin.comp_cons, Fin.comp_snoc]
    rfl
  exact congrFun h e

/-- Reindex the order-`k` contribution of the original mark sets into gap, site, and wall-label
tuples. Requiring a wall mark gives the boundary-replacement contribution, while allowing all
marks gives the square of the full prefix. A tuple need not encode lattice parity or a strictly
positive later gap, so the resulting tuple sum is an upper bound. -/
theorem sum_robinConstrainedPrefix_sq_le_overlapChainSum
    (m bulkVar wallVar : ℝ) (hb : 0 ≤ bulkVar) (hh : 0 ≤ wallVar)
    (requireWall : Bool) {p q : Site} (hpq : time p ≤ time q)
    (hpi : 0 ≤ position p) (hqj : 0 ≤ position q)
    (S : Finset NonnegativePosition) (U : Finset Site) (k : ℕ) (vweight : Site → ℝ)
    (hweight₀ : ∀ v, 0 ≤ vweight v)
    (hweight : ∀ v, vweight v ≤ if position v = 0 then wallVar else bulkVar)
    (hS : ∀ word : Fin (stepCount p q) → Bool,
      walkPrefixCoefficient .reflected (fun v ↦ if position v = 0 then m else 1) p q word ≠ 0 →
      ∀ v ∈ (vertices p (List.ofFn word)).dropLast, ∃ z : ↥S, (z.val.val : ℤ) = position v) :
    (∑ M ∈ (U.powersetCard k).filter (fun M ↦ requireWall = true → ∃ v ∈ M, position v = 0),
      (∏ v ∈ M, vweight v) * robinConstrainedPrefix m p q M ^ 2) ≤
      ∑ wall : Fin k → Bool,
        if requireWall = true → ∃ e, wall e = true then
          robinOverlapChainSum m bulkVar wallVar S ⟨position p, hpi⟩ ⟨position q, hqj⟩
            (robinFixedLengthGaps k (stepCount p q)) wall
        else 0 := by
  classical
  let B := (U.powersetCard k).filter (fun M ↦ requireWall = true → ∃ v ∈ M, position v = 0)
  let G := B.filter (RobinMarksAdmissible p q S)
  let f (M : Finset Site) := (∏ v ∈ M, vweight v) * robinConstrainedPrefix m p q M ^ 2
  let D := robinFixedLengthGaps k (stepCount p q)
  let colorOK (wall : Fin k → Bool) := requireWall = true → ∃ e, wall e = true
  let W := Finset.univ.filter colorOK
  let T := W.product (D.product (Finset.univ : Finset (Fin k → ↥S)))
  let g (t : (Fin k → Bool) × (Fin (k + 1) → Fin (stepCount p q + 1)) × (Fin k → ↥S)) :=
    markedKernelChain (fun e (u v : NonnegativePosition) ↦ reflectedTiltedTransition m (t.2.1 e) u.val v.val ^ 2)
      (fun e u ↦ robinOverlapMarkWeight bulkVar wallVar (t.1 e) u.val)
      ⟨position p, hpi⟩ ⟨position q, hqj⟩ (fun e ↦ (t.2.2 e).val)
  have hG (M : ↥G) : RobinMarksAdmissible p q S M.val := (Finset.mem_filter.mp M.property).2
  have hB (M : ↥G) : M.val ∈ B := (Finset.mem_filter.mp M.property).1
  have hcard (M : ↥G) : M.val.card = k :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hB M)).1).2
  let wall (M : ↥G) (e : Fin k) : Bool :=
    decide (position (orderedMark M.val (hcard M) (hG M).distinctTimes e) = 0)
  let encode (M : ↥G) := (wall M, orderedMarkGaps hpq (hcard M) (hG M),
    orderedMarkLocations (hcard M) (hG M))
  have hdrop : (∑ M ∈ G, f M) = ∑ M ∈ B, f M := by
    rw [show G = B.filter (RobinMarksAdmissible p q S) from rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hM : RobinMarksAdmissible p q S M
    · simp [hM]
    · simp [hM, f, robinConstrainedPrefix_eq_zero_of_not_admissible m hpq S M hS hM]
  have hinj : Function.Injective encode := by
    intro M M' h
    apply Subtype.ext
    exact markSets_eq_of_encoding_eq hpq (hcard M) (hcard M') (hG M) (hG M')
      (congrArg (fun t ↦ t.2.1) h) (congrArg (fun t ↦ t.2.2) h)
  have hmem (M : ↥G) : encode M ∈ T := by
    have hwall : colorOK (wall M) := by
      intro hreq
      obtain ⟨v, hv, hpos⟩ := ((Finset.mem_filter.mp (hB M)).2) hreq
      obtain ⟨e, he⟩ := (orderedMarkEquiv M.val (hcard M) (hG M).distinctTimes).surjective ⟨v, hv⟩
      have he' : orderedMark M.val (hcard M) (hG M).distinctTimes e = v := congrArg Subtype.val he
      exact ⟨e, by simp [wall, he', hpos]⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwall⟩,
      Finset.mem_product.mpr ⟨orderedMarkGaps_mem hpq (hcard M) (hG M), Finset.mem_univ _⟩⟩
  have hterm (M : ↥G) : f M.val ≤ g (encode M) := by
    have hprod : (∏ v ∈ M.val, vweight v) ≤ ∏ e : Fin k,
        robinOverlapMarkWeight bulkVar wallVar (wall M e) ((orderedMarkLocations (hcard M) (hG M) e).val.val) := by
      rw [← prod_orderedMark_eq (hcard M) (hG M).distinctTimes]
      refine Finset.prod_le_prod₀ (fun e _ ↦ hweight₀ _) fun e _ ↦ ?_
      rw [orderedMarkLocations_val]
      simpa only [wall, robinOverlapMarkWeight, ite_true, decide_eq_true_eq] using
        hweight (orderedMark M.val (hcard M) (hG M).distinctTimes e)
    change (∏ v ∈ M.val, vweight v) * robinConstrainedPrefix m p q M.val ^ 2 ≤ _
    refine (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)).trans_eq ?_
    rw [mul_comm, robinConstrainedPrefix_sq_eq_chain m hpq (hcard M) (hG M)]
    simp only [g, encode, markedKernelChain, val_markVertices]
  have hg (t) : 0 ≤ g t := by
    unfold g markedKernelChain
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ robinOverlapMarkWeight_nonneg hb hh ..)
  calc
    _ = ∑ M ∈ G, f M := hdrop.symm
    _ = ∑ M : ↥G, f M.val := (Finset.sum_coe_sort G f).symm
    _ ≤ ∑ t ∈ T, g t := by
      apply Finset.sum_le_sum_of_injOn encode hinj.injOn _ (fun M _ ↦ hterm M) (fun t _ _ ↦ hg t)
      intro t ht
      obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp ht
      exact hmem M
    _ = _ := by
      change (∑ t ∈ W ×ˢ (D ×ˢ Finset.univ), g t) = _
      rw [Finset.sum_product W (D ×ˢ Finset.univ) g]
      simp_rw [Finset.sum_product D Finset.univ]
      unfold W
      rw [Finset.sum_filter]
      rfl

end HalfSpaceKPZ.Polymer
