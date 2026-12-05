module

public import HalfSpaceKPZ.Polymer.LatticeTotalPositivity
import HalfSpaceKPZ.Polymer.PolymerFold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! # Boundary avoidance under planar lattice path swaps -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- Kill the path at every nonpositive site. -/
@[expose] noncomputable def positiveSiteWeights (w : Site → ℝ) (p : Site) : ℝ :=
  if 0 < position p then w p else 0

/-- A path lies strictly inside the half-space, including both endpoints. -/
@[expose] def pathStaysPositive (p : Site) (word : List Bool) : Prop :=
  ∀ v ∈ vertices p word, 0 < position v

instance (p : Site) (word : List Bool) : Decidable (pathStaysPositive p word) := by
  unfold pathStaysPositive
  infer_instance

private theorem pathStaysPositive_cons (p : Site) (b : Bool) (u : List Bool) :
    pathStaysPositive p (b :: u) ↔ 0 < position p ∧ pathStaysPositive (step p b) u := by
  simp [pathStaysPositive, vertices]

private theorem pathStaysPositive_start {p : Site} {u : List Bool} (h : pathStaysPositive p u) :
    0 < position p :=
  h p (start_mem_vertices _ _)

private theorem pathWeight_positiveSite (w : Site → ℝ) (p : Site) (u : List Bool) :
    pathWeight (positiveSiteWeights w) p u =
      if pathStaysPositive p u then pathWeight w p u else 0 := by
  classical
  induction u generalizing p with
  | nil => simp [pathStaysPositive, vertices, positiveSiteWeights]
  | cons b u ih =>
    simp only [pathWeight_cons, ih, pathStaysPositive_cons]
    unfold positiveSiteWeights
    by_cases hp : 0 < position p <;> by_cases hu : pathStaysPositive (step p b) u <;>
      simp [hp, hu]

private theorem swap_positive_and_nonpositive {p q : Site} {u v : List Bool}
    (ht : time p = time q) (hpq : position p ≤ position q) (hlen : u.length = v.length)
    (hend : endpoint p u = endpoint q v) (hu : pathStaysPositive p u)
    (hv : ¬pathStaysPositive q v) :
    let r := swapAtFirstMeeting p q u v
    (¬pathStaysPositive p r.1) ∧ pathStaysPositive q r.2 := by
  induction u generalizing p q v with
  | nil =>
    have hvnil : v = [] := List.length_eq_zero_iff.mp hlen.symm
    subst v
    have he : p = q := hend
    subst q
    exact False.elim (hv hu)
  | cons a u ih =>
    by_cases he : p = q
    · subst q
      rw [show swapAtFirstMeeting p p (a :: u) v = (v,a :: u) by
        cases v <;> simp [swapAtFirstMeeting]]
      exact ⟨hv,hu⟩
    · cases v with
      | nil => simp at hlen
      | cons b v =>
        have hs : position p < position q := by
          refine lt_of_le_of_ne hpq fun hpos ↦ he ?_
          have h₁ := time_position_coordinates p
          have h₂ := time_position_coordinates q
          rw [ht,hpos] at h₁
          exact h₁.symm.trans h₂
        have hposp : 0 < position p := pathStaysPositive_start hu
        have hposq : 0 < position q := hposp.trans hs
        have ht' : time (step p a) = time (step q b) := by rw [time_step,time_step,ht]
        have hu' := (pathStaysPositive_cons p a u).mp hu |>.2
        have hv' : ¬pathStaysPositive (step q b) v := fun h ↦ hv ((pathStaysPositive_cons q b v).mpr ⟨hposq,h⟩)
        have hh := ih ht' (position_step_le_of_time_eq_of_lt ht hs a b) (by simpa using hlen)
          hend hu' hv'
        simp only [swapAtFirstMeeting, he, ite_false, pathStaysPositive_cons]
        exact ⟨fun h ↦ hh.1 h.2, ⟨hposq, hh.2⟩⟩

private noncomputable def restrictedPartition (w : Site → ℝ) (p q : Site) (P : List Bool → Prop) : ℝ := by
  classical
  exact ∑ f : LatticeWord (stepCount p q), if endpoint p (List.ofFn f) = q ∧ P (List.ofFn f) then
      pathWeight w p (List.ofFn f) else 0

private theorem partition_positiveSite_eq_restricted (w : Site → ℝ) (p q : Site) :
    partition (positiveSiteWeights w) p q = restrictedPartition w p q (pathStaysPositive p) := by
  classical
  unfold partition restrictedPartition
  apply Finset.sum_congr rfl
  intro f _
  rw [pathWeight_positiveSite]
  by_cases he : endpoint p (List.ofFn f) = q <;> by_cases hp : pathStaysPositive p (List.ofFn f) <;>
    simp [he, hp]

private theorem restrictedPartition_add_compl (w : Site → ℝ) (p q : Site) (P : List Bool → Prop) :
    restrictedPartition w p q P + restrictedPartition w p q (fun u ↦ ¬P u) = partition w p q := by
  classical
  unfold partition restrictedPartition
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases he : endpoint p (List.ofFn f) = q <;> by_cases hp : P (List.ofFn f) <;> simp [he,hp]

private noncomputable def restrictedPairs {m : ℕ} (p₁ p₂ q₁ q₂ : Site)
    (P₁ P₂ : List Bool → Prop) : Finset (LatticeWord m × LatticeWord m) := by
  classical
  exact Finset.univ.filter fun r ↦
    (endpoint p₁ (List.ofFn r.1) = q₁ ∧ P₁ (List.ofFn r.1)) ∧
    (endpoint p₂ (List.ofFn r.2) = q₂ ∧ P₂ (List.ofFn r.2))

private theorem mem_restrictedPairs {m : ℕ} {p₁ p₂ q₁ q₂ : Site}
    {P₁ P₂ : List Bool → Prop} {r : LatticeWord m × LatticeWord m} :
    r ∈ restrictedPairs p₁ p₂ q₁ q₂ P₁ P₂ ↔
      (endpoint p₁ (List.ofFn r.1) = q₁ ∧ P₁ (List.ofFn r.1)) ∧
      (endpoint p₂ (List.ofFn r.2) = q₂ ∧ P₂ (List.ofFn r.2)) := by
  classical
  simp [restrictedPairs]

private def pairedWeight {m : ℕ} (w : Site → ℝ) (p₁ p₂ : Site) (r : LatticeWord m × LatticeWord m) : ℝ :=
  pathWeight w p₁ (List.ofFn r.1) * pathWeight w p₂ (List.ofFn r.2)

private theorem restrictedPartition_mul_eq_sum_pairs (w : Site → ℝ)
    (p₁ p₂ q₁ q₂ : Site) {m : ℕ} (hm₁ : stepCount p₁ q₁ = m) (hm₂ : stepCount p₂ q₂ = m)
    (P₁ P₂ : List Bool → Prop) :
    restrictedPartition w p₁ q₁ P₁ * restrictedPartition w p₂ q₂ P₂ =
      ∑ r ∈ restrictedPairs (m := m) p₁ p₂ q₁ q₂ P₁ P₂, pairedWeight w p₁ p₂ r := by
  classical
  unfold restrictedPartition
  rw [hm₁, hm₂, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ, restrictedPairs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h₁ : endpoint p₁ (List.ofFn r.1) = q₁ ∧ P₁ (List.ofFn r.1) <;>
    by_cases h₂ : endpoint p₂ (List.ofFn r.2) = q₂ ∧ P₂ (List.ofFn r.2) <;> simp [h₁,h₂,pairedWeight]

/-- Moving the start farther from the wall can only increase the fraction of
paths avoiding it, in cross-multiplied form with fixed end and start time. -/
theorem partition_positiveSite_cross_start {w : Site → ℝ} (hw : ∀ v, 0 ≤ w v)
    {p₁ p₂ q : Site} (ht : time p₁ = time p₂) (hp : position p₁ ≤ position p₂) :
    partition (positiveSiteWeights w) p₁ q * partition w p₂ q ≤
      partition w p₁ q * partition (positiveSiteWeights w) p₂ q := by
  classical
  let P₁ := pathStaysPositive p₁
  let P₂ := pathStaysPositive p₂
  let m := stepCount p₁ q
  have hm₂ : stepCount p₂ q = m := by
    change (time q - time p₂).toNat = (time q - time p₁).toNat
    rw [ht]
  have hswap :
      restrictedPartition w p₁ q P₁ * restrictedPartition w p₂ q (fun u ↦ ¬P₂ u) ≤
        restrictedPartition w p₁ q (fun u ↦ ¬P₁ u) * restrictedPartition w p₂ q P₂ := by
    rw [restrictedPartition_mul_eq_sum_pairs w p₁ p₂ q q rfl hm₂,
      restrictedPartition_mul_eq_sum_pairs w p₁ p₂ q q rfl hm₂]
    apply Finset.sum_le_sum_of_injOn (swapWordPair p₁ p₂)
    · exact (swapWordPair_injective p₁ p₂).injOn
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
      have h : (endpoint p₁ (List.ofFn u.1) = q ∧ P₁ (List.ofFn u.1)) ∧
          (endpoint p₂ (List.ofFn u.2) = q ∧ ¬P₂ (List.ofFn u.2)) :=
        mem_restrictedPairs.mp hu
      have he := swapWordPair_endpoints ht hp (r := u) (by rw [h.1.1, h.2.1])
      have hs := swap_positive_and_nonpositive ht hp (by simp) (h.1.1.trans h.2.1.symm) h.1.2 h.2.2
      have hs' : ¬P₁ (List.ofFn (swapWordPair p₁ p₂ u).1) ∧
          P₂ (List.ofFn (swapWordPair p₁ p₂ u).2) := by
        simpa only [P₁, P₂, swapWordPair, ofFn_wordFromList] using hs
      exact mem_restrictedPairs.mpr ⟨⟨he.1.trans h.2.1, hs'.1⟩, ⟨he.2.trans h.1.1, hs'.2⟩⟩
    · intro u _
      exact (swapWordPair_weight w p₁ p₂ u).symm.le
    · intro u _ _
      unfold pairedWeight pathWeight
      apply mul_nonneg <;> apply List.prod_nonneg <;> intro a ha <;>
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha <;> exact hw v
  rw [partition_positiveSite_eq_restricted, partition_positiveSite_eq_restricted,
    ← restrictedPartition_add_compl w p₁ q P₁, ← restrictedPartition_add_compl w p₂ q P₂]
  nlinarith only [hswap]


private def reversePathSite (p : Site) : Site := (-p.2,-p.1)

@[simp] private theorem reversePathSite_involutive (p : Site) :
    reversePathSite (reversePathSite p) = p := by
  simp [reversePathSite]

@[simp] private theorem position_reversePathSite (p : Site) :
    position (reversePathSite p) = position p := by
  simp [reversePathSite,position]
  ring

@[simp] private theorem time_reversePathSite (p : Site) :
    time (reversePathSite p) = -time p := by
  simp [reversePathSite,time]

private theorem step_reversePathSite_step (p : Site) (b : Bool) :
    step (reversePathSite (step p b)) (!b) = reversePathSite p := by
  cases b <;> simp [step, reversePathSite]

private def reversePathWord (u : List Bool) : List Bool := u.reverse.map (! ·)

@[simp] private theorem reversePathWord_involutive (u : List Bool) :
    reversePathWord (reversePathWord u) = u := by
  simp [reversePathWord, ← List.map_reverse, List.map_map, Function.comp_def]

private theorem endpoint_append_single (p : Site) (u : List Bool) (b : Bool) :
    endpoint p (u ++ [b]) = step (endpoint p u) b := by
  simp [endpoint, List.foldl_append]

private theorem vertices_append_single (p : Site) (u : List Bool) (b : Bool) :
    vertices p (u ++ [b]) = vertices p u ++ [step (endpoint p u) b] := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    change p :: vertices (step p a) (u ++ [b]) =
      p :: (vertices (step p a) u ++ [step (endpoint (step p a) u) b])
    rw [ih]

private theorem reversePath_endpoints_and_vertices (p : Site) (u : List Bool) :
    endpoint (reversePathSite (endpoint p u)) (reversePathWord u) = reversePathSite p ∧
    vertices (reversePathSite (endpoint p u)) (reversePathWord u) =
      (vertices p u).reverse.map reversePathSite := by
  induction u generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons b u ih =>
    let q := endpoint (step p b) u
    have he : reversePathWord (b :: u) = reversePathWord u ++ [!b] := by
      simp [reversePathWord]
    have ⟨hend,hvert⟩ := ih (step p b)
    rw [he]
    change endpoint (reversePathSite q) (reversePathWord u ++ [!b]) = reversePathSite p ∧
      vertices (reversePathSite q) (reversePathWord u ++ [!b]) =
        (p :: vertices (step p b) u).reverse.map reversePathSite
    rw [endpoint_append_single, vertices_append_single, hend, hvert, step_reversePathSite_step]
    simp

private theorem endpoint_reversePath_iff (p q : Site) (u : List Bool) :
    endpoint (reversePathSite q) (reversePathWord u) = reversePathSite p ↔ endpoint p u = q := by
  constructor
  · intro hr
    have h := (reversePath_endpoints_and_vertices (reversePathSite q) (reversePathWord u)).1
    rw [hr, reversePathSite_involutive, reversePathWord_involutive, reversePathSite_involutive] at h
    exact h
  · rintro rfl
    exact (reversePath_endpoints_and_vertices p u).1

private def reversePathWordEquiv (m : ℕ) : LatticeWord m ≃ LatticeWord m := by
  let f (u : LatticeWord m) : LatticeWord m :=
    wordFromList (reversePathWord (List.ofFn u)) (by simp [reversePathWord])
  refine ⟨f,f,fun u ↦ ?_,fun u ↦ ?_⟩ <;>
    apply List.ofFn_injective <;> simp [f]

private theorem partition_reversePathSite (w : Site → ℝ) (p q : Site) :
    partition (w ∘ reversePathSite) (reversePathSite q) (reversePathSite p) = partition w p q := by
  have hm : stepCount (reversePathSite q) (reversePathSite p) = stepCount p q := by
    unfold stepCount
    simp only [time_reversePathSite]
    congr 1
    ring
  unfold partition
  rw [hm]
  symm
  apply Fintype.sum_equiv (reversePathWordEquiv (stepCount p q))
  intro u
  simp only [reversePathWordEquiv, Equiv.coe_fn_mk, ofFn_wordFromList, endpoint_reversePath_iff]
  by_cases he : endpoint p (List.ofFn u) = q
  · simp only [he, ite_true]
    have hv := (reversePath_endpoints_and_vertices p (List.ofFn u)).2
    rw [he] at hv
    rw [pathWeight, pathWeight, hv, List.map_map]
    have hcomp : (w ∘ reversePathSite) ∘ reversePathSite = w := by
      funext q
      simp [Function.comp_def]
    rw [hcomp, List.map_reverse, List.prod_reverse]
  · simp [he]

/-- Reversing both the time coordinates and the lattice word preserves the
partition with the correspondingly reindexed weights. -/
theorem partition_reverse_time (w : Site → ℝ) (p q : Site) :
    partition (fun r : Site ↦ w (-r.2,-r.1)) (-q.2,-q.1) (-p.2,-p.1) = partition w p q :=
  partition_reversePathSite w p q

/-- Moving the end farther from the wall increases the fraction of avoiding
paths, with a fixed start and a common end time. -/
theorem partition_positiveSite_cross_end {w : Site → ℝ} (hw : ∀ v, 0 ≤ w v)
    {p q₁ q₂ : Site} (ht : time q₁ = time q₂) (hq : position q₁ ≤ position q₂) :
    partition (positiveSiteWeights w) p q₁ * partition w p q₂ ≤
      partition w p q₁ * partition (positiveSiteWeights w) p q₂ := by
  have hs := partition_positiveSite_cross_start (w := w ∘ reversePathSite)
    (fun v ↦ hw (reversePathSite v)) (p₁ := reversePathSite q₁) (p₂ := reversePathSite q₂)
    (q := reversePathSite p) (by simpa using congrArg Neg.neg ht) (by simpa using hq)
  have hc : positiveSiteWeights (w ∘ reversePathSite) = positiveSiteWeights w ∘ reversePathSite := by
    funext q
    simp [positiveSiteWeights]
  simpa only [hc, partition_reversePathSite] using hs

private theorem partition_nonneg_of_nonneg {w : Site → ℝ} (hw : ∀ p, 0 ≤ w p) (p q : Site) :
    0 ≤ partition w p q := by
  unfold partition
  apply Finset.sum_nonneg
  intro f _
  split
  · unfold pathWeight
    apply List.prod_nonneg
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact hw u
  · exact le_rfl

/-- The ordered-start and ordered-end comparisons combine as long as the
intermediate mixed-endpoint bridge has positive partition function. -/
theorem partition_positiveSite_cross {w : Site → ℝ} (hw : ∀ v, 0 ≤ w v)
    {p₁ p₂ q₁ q₂ : Site} (hp : time p₁ = time p₂) (hq : time q₁ = time q₂)
    (hpo : position p₁ ≤ position p₂) (hqo : position q₁ ≤ position q₂)
    (hpos : 0 < partition w p₂ q₁) :
    partition (positiveSiteWeights w) p₁ q₁ * partition w p₂ q₂ ≤
      partition w p₁ q₁ * partition (positiveSiteWeights w) p₂ q₂ := by
  let D := partition (positiveSiteWeights w)
  let Z := partition w
  change D p₁ q₁ * Z p₂ q₂ ≤ Z p₁ q₁ * D p₂ q₂
  apply le_of_mul_le_mul_right _ hpos
  have hs := partition_positiveSite_cross_start hw hp hpo (q := q₁)
  have he := partition_positiveSite_cross_end hw hq hqo (p := p₂)
  have hn₁ := partition_nonneg_of_nonneg hw p₁ q₁
  have hn₂ := partition_nonneg_of_nonneg hw p₂ q₂
  calc
    _ = (D p₁ q₁ * Z p₂ q₁) * Z p₂ q₂ := by ring
    _ ≤ (Z p₁ q₁ * D p₂ q₁) * Z p₂ q₂ := mul_le_mul_of_nonneg_right hs hn₂
    _ = Z p₁ q₁ * (D p₂ q₁ * Z p₂ q₂) := by ring
    _ ≤ Z p₁ q₁ * (Z p₂ q₁ * D p₂ q₂) := mul_le_mul_of_nonneg_left he hn₁
    _ = _ := by ring


/-- A bridge between ordered positive sites has a positive partition
function when the strictly positive half-space weights are positive. -/
theorem partition_pos_of_positiveSites {w : Site → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hwpos : ∀ v, 0 < position v → 0 < w v) {p q : Site}
    (h₁ : p.1 ≤ q.1) (h₂ : p.2 ≤ q.2)
    (hp : 0 < position p) (hq : 0 < position q) :
    0 < partition w p q := by
  generalize hk : stepCount p q = k
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    by_cases he : p = q
    · subst p
      rw [partition_same_site]
      exact hwpos _ hq
    have ht : time p < time q := by
      unfold time
      by_contra! h
      exact he (Prod.ext (by omega) (by omega))
    have hstep : 0 < stepCount p q := by unfold stepCount; omega
    rw [partition_eq_first_step w hstep]
    apply mul_pos (hwpos _ hp)
    by_cases hfirst : p.1 < q.1
    · apply add_pos_of_pos_of_nonneg _ (partition_nonneg_of_nonneg hw _ _)
      have hk₁ := stepCount_step_of_pos hstep true
      exact ih _ (by omega) (by simp [step]; omega) (by simpa [step] using h₂)
        (by rw [position_step]; simp; omega) rfl
    · apply add_pos_of_nonneg_of_pos (partition_nonneg_of_nonneg hw _ _) _
      have hk₁ := stepCount_step_of_pos hstep false
      exact ih _ (by omega) (by simpa [step] using h₁) (by simp [step, time] at ht ⊢; omega)
        (by simp [position,step] at hq ⊢; simp [time] at ht; omega) rfl

private theorem coordinates_bounds_of_mem_vertices {p v : Site} {u : List Bool}
    (hv : v ∈ vertices p u) :
    (p.1 ≤ v.1 ∧ p.2 ≤ v.2) ∧
      (v.1 ≤ (endpoint p u).1 ∧ v.2 ≤ (endpoint p u).2) := by
  induction u generalizing p with
  | nil =>
    have he : v = p := by simpa [vertices] using hv
    subst v
    exact ⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  | cons b u ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨⟨le_rfl,le_rfl⟩,coordinates_le_endpoint _ (b :: u)⟩
    · obtain ⟨⟨h₁,h₂⟩,he⟩ := ih hv
      refine ⟨⟨le_trans ?_ h₁,le_trans ?_ h₂⟩,he⟩ <;> cases b <;> simp [step]

private theorem exists_vertex_at_time (p : Site) (u : List Bool) {t : ℤ}
    (hp : time p ≤ t) (hq : t ≤ time (endpoint p u)) :
    ∃ v ∈ vertices p u, time v = t := by
  induction u generalizing p with
  | nil => exact ⟨p, by simp [vertices], le_antisymm hp hq⟩
  | cons b u ih =>
    by_cases he : time p = t
    · exact ⟨p, start_mem_vertices _ _, he⟩
    · have hs : time (step p b) ≤ t := by rw [time_step]; omega
      obtain ⟨v,hv,he⟩ := ih (step p b) hs hq
      exact ⟨v,List.mem_cons_of_mem _ hv,he⟩

/-- The ordered horizontal rows of (4.2) give the same left-right ordering
at both ends of the common time window. Every nonpositive vertex of the
farther path lies in that window. -/
theorem horizontalCrossing_alignment {i₁ i₂ j m₁ m₂ n : ℤ} {u v : List Bool}
    (hi : i₁ ≤ i₂) (hm : m₁ ≤ m₂) (hn : n ≤ m₁)
    (hu : endpoint (i₁,j) u = (m₁,n)) (hv : endpoint (i₂,j) v = (m₂,n))
    (htouch : ∃ z ∈ vertices (i₂,j) v, position z ≤ 0) :
    (∃ a ∈ vertices (i₁,j) u, time a = time (i₂,j) ∧ position a ≤ position (i₂,j)) ∧
    (∃ b ∈ vertices (i₂,j) v, time b = time (m₁,n) ∧ position (m₁,n) ≤ position b) ∧
    (∀ z ∈ vertices (i₂,j) v, position z ≤ 0 → time (i₂,j) ≤ time z ∧ time z ≤ time (m₁,n)) := by
  have hwindow (z : Site) (hz : z ∈ vertices (i₂,j) v) (hpos : position z ≤ 0) :
      time (i₂,j) ≤ time z ∧ time z ≤ time (m₁,n) := by
    have hrow := (coordinates_bounds_of_mem_vertices hz).2.2
    rw [hv] at hrow
    refine ⟨time_le_of_mem_vertices hz, ?_⟩
    unfold position at hpos
    unfold time
    dsimp at hrow ⊢
    omega
  obtain ⟨z, hz, hpos⟩ := htouch
  have hz' := hwindow z hz hpos
  have ha₀ : time (i₁,j) ≤ time (i₂,j) := by simp [time]; omega
  have hb₁ : time (m₁,n) ≤ time (endpoint (i₂,j) v) := by rw [hv]; simp [time]; omega
  obtain ⟨a, ha, hat⟩ := exists_vertex_at_time (i₁,j) u ha₀
    (by rw [hu]; exact hz'.1.trans hz'.2)
  obtain ⟨b, hb, hbt⟩ := exists_vertex_at_time (i₂,j) v (hz'.1.trans hz'.2) hb₁
  refine ⟨⟨a,ha,hat,?_⟩,⟨b,hb,hbt,?_⟩,hwindow⟩
  · have hrow := (coordinates_bounds_of_mem_vertices ha).1.2
    unfold time at hat
    unfold position
    dsimp at hrow hat ⊢
    omega
  · have hrow := (coordinates_bounds_of_mem_vertices hb).2.2
    rw [hv] at hrow
    unfold time at hbt
    unfold position
    dsimp at hrow hbt ⊢
    omega


private theorem vertex_eq_start_of_time_eq {p x : Site} {u : List Bool}
    (hx : x ∈ vertices p u) (ht : time x = time p) : x = p := by
  cases u with
  | nil => simpa [vertices] using hx
  | cons b u =>
    rcases List.mem_cons.mp hx with he | hx
    · exact he
    have hs := time_le_of_mem_vertices hx
    rw [time_step] at hs
    omega

private theorem vertices_eq_of_time_eq {p x y : Site} {u : List Bool}
    (hx : x ∈ vertices p u) (hy : y ∈ vertices p u) (ht : time x = time y) : x = y := by
  induction u generalizing p with
  | nil =>
    have h₁ : x = p := by simpa [vertices] using hx
    have h₂ : y = p := by simpa [vertices] using hy
    exact h₁.trans h₂.symm
  | cons b u ih =>
    rcases List.mem_cons.mp hx with h₁ | h₁
    · subst x
      exact (vertex_eq_start_of_time_eq hy ht.symm).symm
    · rcases List.mem_cons.mp hy with h₂ | h₂
      · subst y
        exact vertex_eq_start_of_time_eq hx ht
      · exact ih h₁ h₂

private theorem exists_suffix_of_mem_vertices {p x : Site} {u : List Bool} (hx : x ∈ vertices p u) :
    ∃ suf, endpoint x suf = endpoint p u ∧ ∀ z ∈ vertices x suf, z ∈ vertices p u := by
  induction u generalizing p with
  | nil =>
    have he : x = p := by simpa [vertices] using hx
    subst x
    exact ⟨[],rfl,fun _ h ↦ h⟩
  | cons b u ih =>
    rcases List.mem_cons.mp hx with he | hx
    · subst x
      exact ⟨b :: u,rfl,fun _ h ↦ h⟩
    · obtain ⟨suf,he,hs⟩ := ih hx
      exact ⟨suf,he,fun z hz ↦ List.mem_cons_of_mem _ (hs z hz)⟩

private theorem common_vertex_before_order_reversal {p q a b : Site} {u v : List Bool}
    (ht : time p = time q) (hp : position p ≤ position q)
    (ha : a ∈ vertices p u) (hb : b ∈ vertices q v) (hab : time a = time b)
    (hrev : position b ≤ position a) :
    ∃ m ∈ vertices p u, m ∈ vertices q v ∧ time m ≤ time a := by
  induction u generalizing p q v with
  | nil =>
    have ha' : a = p := by simpa [vertices] using ha
    subst a
    have hb' := vertex_eq_start_of_time_eq hb (hab.symm.trans ht)
    subst b
    have he : p = q := by
      have hh := time_position_coordinates p
      rw [ht, le_antisymm hp hrev] at hh
      exact hh.symm.trans (time_position_coordinates q)
    exact ⟨p, start_mem_vertices _ _, he ▸ start_mem_vertices _ _, le_rfl⟩
  | cons c u ih =>
    by_cases he : p = q
    · exact ⟨p, start_mem_vertices _ _, he ▸ start_mem_vertices _ _, time_le_of_mem_vertices ha⟩
    · have hstrict : position p < position q := by
        refine lt_of_le_of_ne hp fun hpos ↦ he ?_
        have hh := time_position_coordinates p
        rw [ht,hpos] at hh
        exact hh.symm.trans (time_position_coordinates q)
      have hane : a ≠ p := by
        intro h
        subst a
        have hb' := vertex_eq_start_of_time_eq hb (hab.symm.trans ht)
        exact hstrict.not_ge (hb' ▸ hrev)
      have hbne : b ≠ q := by
        intro h
        subst b
        have ha' := vertex_eq_start_of_time_eq ha (hab.trans ht.symm)
        exact hstrict.not_ge (ha' ▸ hrev)
      cases v with
      | nil =>
        have h : b = q := by simpa [vertices] using hb
        exact False.elim (hbne h)
      | cons d v =>
        have ha' : a ∈ vertices (step p c) u := (List.mem_cons.mp ha).resolve_left hane
        have hb' : b ∈ vertices (step q d) v := (List.mem_cons.mp hb).resolve_left hbne
        have ht' : time (step p c) = time (step q d) := by rw [time_step,time_step,ht]
        obtain ⟨m,hm₁,hm₂,hmt⟩ := ih ht' (position_step_le_of_time_eq_of_lt ht hstrict c d)
          ha' hb'
        exact ⟨m,List.mem_cons_of_mem _ hm₁,List.mem_cons_of_mem _ hm₂,hmt⟩

/-- For the common horizontal rows in (4.2), each nonpositive visit of the
farther path is strictly between two meetings with the avoiding path. This
also applies when the farther path crosses the diagonal in the full model. -/
theorem horizontalCrossing_meetings_around_visit {i₁ i₂ j m₁ m₂ n : ℤ}
    {u v : List Bool} {z : Site}
    (hi : i₁ ≤ i₂) (hm : m₁ ≤ m₂) (hn : n ≤ m₁)
    (hu : endpoint (i₁,j) u = (m₁,n)) (hv : endpoint (i₂,j) v = (m₂,n))
    (havoid : pathStaysPositive (i₁,j) u) (hz : z ∈ vertices (i₂,j) v) (hpos : position z ≤ 0) :
    (∃ a ∈ vertices (i₁,j) u, a ∈ vertices (i₂,j) v ∧ time a < time z) ∧
    (∃ b ∈ vertices (i₁,j) u, b ∈ vertices (i₂,j) v ∧ time z < time b) := by
  obtain ⟨⟨a,ha,hat,hap⟩,_,hwindow⟩ := horizontalCrossing_alignment hi hm hn hu hv ⟨z,hz,hpos⟩
  obtain ⟨us,hue,hus⟩ := exists_suffix_of_mem_vertices ha
  have hwin := hwindow z hz hpos
  obtain ⟨z',hz',hzt⟩ := exists_vertex_at_time a us (t := time z) (hat.le.trans hwin.1)
    (by rw [hue,hu]; exact hwin.2)
  have hzp : position z ≤ position z' := hpos.trans (havoid z' (hus _ hz')).le
  constructor
  · obtain ⟨m,hm₁,hm₂,hmt⟩ := common_vertex_before_order_reversal hat hap hz' hz hzt hzp
    have hm₁' := hus _ hm₁
    have hneq : time m ≠ time z := by
      intro h
      have he := vertices_eq_of_time_eq hm₂ hz h
      exact (havoid m hm₁').not_ge (he.symm ▸ hpos)
    exact ⟨m,hm₁',hm₂,lt_of_le_of_ne (hmt.trans_eq hzt) hneq⟩
  · obtain ⟨ur,hure,hur⟩ := exists_suffix_of_mem_vertices (hus _ hz')
    obtain ⟨vr,hvre,hvr⟩ := exists_suffix_of_mem_vertices hz
    have htime : time (m₁,n) ≤ time (endpoint z vr) := by
      rw [hvre,hv]
      simp [time]
      omega
    obtain ⟨b,hb,hbt⟩ := exists_vertex_at_time z vr (t := time (m₁,n)) hwin.2 htime
    have hz'end : (m₁,n) ∈ vertices z' ur := by rw [← hu,← hure]; exact endpoint_mem_vertices _ _
    have hbp : position (m₁,n) ≤ position b := by
      have hrow := (coordinates_bounds_of_mem_vertices (hvr _ hb)).2.2
      rw [hv] at hrow
      unfold time at hbt
      unfold position
      dsimp at hrow hbt ⊢
      omega
    obtain ⟨m,hm₂,hm₁,_⟩ := common_vertex_before_order_reversal hzt.symm hzp hb hz'end hbt hbp
    have hm₁' := hur _ hm₁
    have hm₂' := hvr _ hm₂
    have hmt := time_le_of_mem_vertices hm₂
    have hneq : time z ≠ time m := by
      intro h
      have he := vertices_eq_of_time_eq hz hm₂' h
      exact (havoid m hm₁').not_ge (he ▸ hpos)
    exact ⟨m,hm₁',hm₂',lt_of_le_of_ne hmt hneq⟩

end HalfSpaceKPZ.Polymer
