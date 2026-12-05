module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageLineCut
public import HalfSpaceKPZ.Polymer.AirySheetLastPassage
import Mathlib.Topology.Sequences

/-! # Subsequence limits of finite maximizing paths under entrance localization -/

public section

open Filter Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Retain the clocks of the top `k+1` lines of a path through `k+l+1` lines. -/
@[expose] def lineEnsembleSuffixJumpTimes (k l : ℕ) (q : Fin (k+l+2) → ℝ) : Fin (k+2) → ℝ :=
  fun i ↦ q ⟨l+i.val,by omega⟩

theorem lineEnsembleJumpTimes_tail_mem {k : ℕ} {s t : ℝ} {q : Fin (k+3) → ℝ}
    (hq : q ∈ lineEnsembleJumpTimes (k+1) s t) :
    Fin.tail q ∈ lineEnsembleJumpTimes k (q (Fin.succ 0)) t :=
  ⟨hq.1.comp (fun _ _ hij ↦ Fin.succ_le_succ_iff.mpr hij),rfl,
    by simpa only [Fin.tail,Fin.succ_last] using hq.2.2⟩

theorem lineEnsembleLastPassage_tail_maximizes (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} {q : Fin (k+3) → ℝ} (hq : q ∈ lineEnsembleJumpTimes (k+1) s t)
    (hMax : lineEnsembleLastPassage f base (k+1) s t = lineEnsemblePathWeight f base (k+1) q) :
    lineEnsembleLastPassage f base k (q (Fin.succ 0)) t =
      lineEnsemblePathWeight f base k (Fin.tail q) := by
  let v := q (Fin.succ 0)
  have hsv : s ≤ v := hq.2.1 ▸ hq.1 (Fin.zero_le _)
  have hvt : v ≤ t := hq.2.2 ▸ hq.1 (Fin.le_last _)
  have h := (lineEnsembleLastPassage_lineCut f base k 0 (hsv.trans hvt)).2 v ⟨hsv,hvt⟩
  rw [lineEnsembleLastPassage_zero f _ hsv,Nat.add_zero,hMax,lineEnsemblePathWeight_succ,hq.2.1] at h
  exact le_antisymm (by unfold v at h; linarith only [h])
    (lineEnsemblePathWeight_le_lastPassage f base k (lineEnsembleJumpTimes_tail_mem hq))

/-- An actual maximizing path restricts to a maximizing suffix on each
finite collection of its top lines, starting at the actual entrance clock. -/
theorem lineEnsembleLastPassage_suffix_maximizes (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s t : ℝ} {q : Fin (k+l+2) → ℝ} (hq : q ∈ lineEnsembleJumpTimes (k+l) s t)
    (hMax : lineEnsembleLastPassage f base (k+l) s t = lineEnsemblePathWeight f base (k+l) q) :
    let r := lineEnsembleSuffixJumpTimes k l q
    r ∈ lineEnsembleJumpTimes k (r 0) t ∧
      lineEnsembleLastPassage f base k (r 0) t = lineEnsemblePathWeight f base k r := by
  induction l generalizing s t with
  | zero =>
    change q ∈ lineEnsembleJumpTimes k s t at hq
    change lineEnsembleLastPassage f base k s t = lineEnsemblePathWeight f base k q at hMax
    have he : lineEnsembleSuffixJumpTimes k 0 q = q := by
      funext i
      unfold lineEnsembleSuffixJumpTimes
      congr 1
      exact Fin.ext (Nat.zero_add _)
    simpa only [he,hq.2.1] using And.intro hq hMax
  | succ l ih =>
    have hTail := ih (lineEnsembleJumpTimes_tail_mem hq)
      (lineEnsembleLastPassage_tail_maximizes f base (k+l) hq hMax)
    have he : lineEnsembleSuffixJumpTimes k l (Fin.tail q) = lineEnsembleSuffixJumpTimes k (l+1) q := by
      funext i
      unfold lineEnsembleSuffixJumpTimes Fin.tail
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    simpa only [he] using hTail

/-- Read the clocks from the terminal endpoint backwards. Clock zero is
the endpoint, clock `r+1` is entrance to line `r`, and the clocks are
constant at the start beyond the path's depth. -/
@[expose] def lineEnsembleReverseJumpTimes (n : ℕ) (q : Fin (n+2) → ℝ) (r : ℕ) : ℝ :=
  q ⟨n+1-r,by omega⟩

theorem antitone_lineEnsembleReverseJumpTimes {n : ℕ} {q : Fin (n+2) → ℝ} (hq : Monotone q) :
    Antitone (lineEnsembleReverseJumpTimes n q) := by
  intro i j hij
  apply hq
  exact Nat.sub_le_sub_left hij _

theorem lineEnsembleReverseJumpTimes_zero {n : ℕ} {s t : ℝ} {q : Fin (n+2) → ℝ}
    (hq : q ∈ lineEnsembleJumpTimes n s t) : lineEnsembleReverseJumpTimes n q 0 = t :=
  hq.2.2

/-- Recover the chronologically ordered suffix on the top `k+1` lines
from any infinite reverse clock vector. -/
@[expose] def lineEnsembleSuffixFromReverse (k : ℕ) (c : ℕ → ℝ) (i : Fin (k+2)) : ℝ :=
  c (k+1-i.val)

private theorem lineEnsembleSuffixFromReverse_eq_suffix {n k : ℕ} (hkn : k ≤ n)
    (q : Fin (n+2) → ℝ) : lineEnsembleSuffixFromReverse k (lineEnsembleReverseJumpTimes n q) =
      lineEnsembleSuffixJumpTimes k (n-k) (q ∘ Fin.cast (by omega)) := by
  funext i
  unfold lineEnsembleSuffixFromReverse lineEnsembleReverseJumpTimes lineEnsembleSuffixJumpTimes
  apply congrArg q
  apply Fin.ext
  simp only [Fin.val_cast]
  omega

private theorem lineEnsembleGeodesic_cast_depth (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {d n : ℕ} (h : d = n) {s t : ℝ} {q : Fin (n+2) → ℝ}
    (hq : q ∈ lineEnsembleJumpTimes n s t)
    (hMax : lineEnsembleLastPassage f base n s t = lineEnsemblePathWeight f base n q) :
    let r := q ∘ Fin.cast (congrArg (·+2) h)
    r ∈ lineEnsembleJumpTimes d s t ∧
      lineEnsembleLastPassage f base d s t = lineEnsemblePathWeight f base d r := by
  subst n
  simpa only [Function.comp_def,Fin.cast_eq_self] using And.intro hq hMax

private theorem continuous_lineEnsembleSuffixFromReverse (k : ℕ) :
    Continuous (lineEnsembleSuffixFromReverse k) :=
  continuous_pi fun i ↦ continuous_apply (k+1-i.val)

private theorem bddBelow_range_of_eventually_bddBelow (c : ℕ → ℝ)
    (h : ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ c n) : BddBelow (range c) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  have hB : BddBelow (c '' Iio N) := (Set.finite_Iio N).image c |>.bddBelow
  have hC : BddBelow (Ici a : Set ℝ) := ⟨a,fun _ h ↦ h⟩
  apply (hB.union hC).mono
  rintro _ ⟨n,rfl⟩
  by_cases hn : n < N
  · exact Or.inl ⟨n,hn,rfl⟩
  · exact Or.inr (hN n (le_of_not_gt hn))

/-- A reverse clock vector ends at `y` and each finite suffix is an
optimal path for its own entrance point. -/
@[expose] def IsInfiniteLineEnsembleGeodesic (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (y : ℝ) (c : ℕ → ℝ) : Prop :=
  c 0 = y ∧ Antitone c ∧ ∀ k : ℕ,
    let p := lineEnsembleSuffixFromReverse k c
    p ∈ lineEnsembleJumpTimes k (c (k+1)) y ∧
      lineEnsembleLastPassage f base k (c (k+1)) y = lineEnsemblePathWeight f base k p

private theorem exists_compact_eventually_reverseJumpTimes
    (y : ℝ) (s : ℕ → ℝ) (q : (n : ℕ) → Fin (n+2) → ℝ)
    (hPath : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (s n) y)
    (hLoc : ∀ r : ℕ, ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ lineEnsembleReverseJumpTimes n (q n) (r+1)) :
    ∃ K : Set (ℕ → ℝ), IsCompact K ∧ ∀ᶠ n in atTop, lineEnsembleReverseJumpTimes n (q n) ∈ K := by
  let C (n : ℕ) := lineEnsembleReverseJumpTimes n (q n)
  have hLo (r : ℕ) : ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ C n r := by
    cases r with
    | zero => exact ⟨y,hPath.mono fun n hn ↦ (lineEnsembleReverseJumpTimes_zero hn).ge⟩
    | succ r => exact hLoc r
  choose L hL using fun r ↦ bddBelow_range_of_eventually_bddBelow (fun n ↦ C n r) (hLo r)
  let K := Set.univ.pi (fun r : ℕ ↦ Icc (L r) y)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hMem : ∀ᶠ n in atTop, C n ∈ K := by
    filter_upwards [hPath] with n hn
    intro r _
    have hi : C n r ≤ C n 0 := antitone_lineEnsembleReverseJumpTimes hn.1 (Nat.zero_le r)
    exact ⟨hL r ⟨n,rfl⟩,hi.trans_eq (lineEnsembleReverseJumpTimes_zero hn)⟩
  exact ⟨K,hK,hMem⟩

/-- Any limit of finite maximizing reverse jump vectors along diverging
source depths is an infinite optimizing jump vector. -/
theorem isInfiniteLineEnsembleGeodesic_of_tendsto_reverseJumpTimes
    (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (y : ℝ) (s : ℕ → ℝ)
    (q : (n : ℕ) → Fin (n+2) → ℝ) {d : ℕ → ℕ} (hDepth : Tendsto d atTop atTop)
    (hPath : ∀ᶠ n in atTop, q (d n) ∈ lineEnsembleJumpTimes (d n) (s (d n)) y ∧
      lineEnsembleLastPassage f base (d n) (s (d n)) y = lineEnsemblePathWeight f base (d n) (q (d n)))
    {c : ℕ → ℝ}
    (hC : Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (d n) (q (d n))) atTop (𝓝 c)) :
    IsInfiniteLineEnsembleGeodesic f base y c := by
  have hA : Antitone c := isClosed_antitone.mem_of_tendsto hC
    (hPath.mono fun _ h ↦ antitone_lineEnsembleReverseJumpTimes h.1.1)
  have hY : c 0 = y := tendsto_nhds_unique_of_eventuallyEq
    ((continuous_apply 0).continuousAt.tendsto.comp hC) tendsto_const_nhds
    (hPath.mono fun _ hn ↦ lineEnsembleReverseJumpTimes_zero hn.1)
  refine ⟨hY,hA,fun k ↦ ?_⟩
  let U (n : ℕ) := lineEnsembleSuffixFromReverse k (lineEnsembleReverseJumpTimes (d n) (q (d n)))
  let u := lineEnsembleSuffixFromReverse k c
  have hU : Tendsto U atTop (𝓝 u) := (continuous_lineEnsembleSuffixFromReverse k).continuousAt.tendsto.comp hC
  have hEq : ∀ᶠ n in atTop,
      lineEnsembleLastPassage f base k (U n 0) y = lineEnsemblePathWeight f base k (U n) := by
    filter_upwards [hPath,hDepth.eventually_ge_atTop k] with n hp hkn
    let l := d n-k
    have hN : k+l = d n := by unfold l; omega
    let q' : Fin (k+l+2) → ℝ := q (d n) ∘ Fin.cast (by omega)
    have ⟨hQ',hM'⟩ := lineEnsembleGeodesic_cast_depth f base hN hp.1 hp.2
    have he := (lineEnsembleLastPassage_suffix_maximizes f base k l hQ' hM').2
    change lineEnsembleLastPassage f base k (lineEnsembleSuffixJumpTimes k l q' 0) y =
      lineEnsemblePathWeight f base k (lineEnsembleSuffixJumpTimes k l q') at he
    have hU' : U n = lineEnsembleSuffixJumpTimes k l q' := lineEnsembleSuffixFromReverse_eq_suffix hkn _
    rw [hU']
    exact he
  have hu₀ : u 0 = c (k+1) := rfl
  have hu₁ : u (Fin.last (k+1)) = y := by simpa only [u,lineEnsembleSuffixFromReverse,Fin.val_last,Nat.sub_self] using hY
  have huM : Monotone u := fun i j hij ↦ hA (Nat.sub_le_sub_left hij _)
  refine ⟨⟨huM,hu₀,hu₁⟩,?_⟩
  have h₁ : Tendsto (fun n ↦ lineEnsembleLastPassage f base k (U n 0) y) atTop
      (𝓝 (lineEnsembleLastPassage f base k (u 0) y)) :=
    (continuous_lineEnsembleLastPassage base k).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (((continuous_apply 0).continuousAt.tendsto.comp hU).prodMk_nhds tendsto_const_nhds))
  have h₂ : Tendsto (fun n ↦ lineEnsemblePathWeight f base k (U n)) atTop
      (𝓝 (lineEnsemblePathWeight f base k u)) :=
    (continuous_lineEnsemblePathWeight base k).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hU)
  simpa only [u,hu₀] using tendsto_nhds_unique_of_eventuallyEq h₁ h₂ hEq

/-- Fixed-rank entrance localization suffices to extract a subsequential
infinite geodesic. The convergence is simultaneous at all finite ranks. -/
theorem exists_infiniteLineEnsembleGeodesic_of_bddBelow_entrances
    (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (y : ℝ) (s : ℕ → ℝ)
    (q : (n : ℕ) → Fin (n+2) → ℝ)
    (hPath : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (s n) y ∧
      lineEnsembleLastPassage f base n (s n) y = lineEnsemblePathWeight f base n (q n))
    (hLoc : ∀ r : ℕ, ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ lineEnsembleReverseJumpTimes n (q n) (r+1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ,
      Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (φ n) (q (φ n))) atTop (𝓝 c) ∧
      IsInfiniteLineEnsembleGeodesic f base y c := by
  obtain ⟨K,hK,hMem⟩ := exists_compact_eventually_reverseJumpTimes y s q
    (hPath.mono fun _ h ↦ h.1) hLoc
  obtain ⟨c,_,φ,hφ,hC⟩ := hK.isSeqCompact.subseq_of_frequently_in hMem.frequently
  exact ⟨φ,hφ,c,hC,isInfiniteLineEnsembleGeodesic_of_tendsto_reverseJumpTimes f base y s q
    hφ.tendsto_atTop (hφ.tendsto_atTop.eventually hPath) hC⟩

/-- When all convergent subsequences have a prescribed direction, uniqueness
of an infinite optimizer in that direction gives convergence of the full
sequence of finite reverse jump vectors. -/
theorem tendsto_reverseJumpTimes_of_unique_infiniteGeodesic
    (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (y : ℝ) (s : ℕ → ℝ)
    (q : (n : ℕ) → Fin (n+2) → ℝ)
    (hPath : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (s n) y ∧
      lineEnsembleLastPassage f base n (s n) y = lineEnsemblePathWeight f base n (q n))
    (hLoc : ∀ r : ℕ, ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ lineEnsembleReverseJumpTimes n (q n) (r+1))
    (D : (ℕ → ℝ) → Prop) {c : ℕ → ℝ}
    (hDir : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ v : ℕ → ℝ,
      Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (φ n) (q (φ n))) atTop (𝓝 v) → D v)
    (hUnique : ∀ v : ℕ → ℝ, IsInfiniteLineEnsembleGeodesic f base y v → D v → v = c) :
    Tendsto (fun n ↦ lineEnsembleReverseJumpTimes n (q n)) atTop (𝓝 c) := by
  obtain ⟨K,hK,hMem⟩ := exists_compact_eventually_reverseJumpTimes y s q
    (hPath.mono fun _ h ↦ h.1) hLoc
  refine hK.tendsto_nhds_of_unique_mapClusterPt hMem fun v _ hv ↦ ?_
  obtain ⟨φ,hφ,hV⟩ := hv.tendsto_subseq
  exact hUnique v (isInfiniteLineEnsembleGeodesic_of_tendsto_reverseJumpTimes f base y s q
    hφ.tendsto_atTop (hφ.tendsto_atTop.eventually hPath) hV) (hDir φ hφ v hV)

end HalfSpaceKPZ.Polymer
