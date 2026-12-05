module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-! # Discrete up-right polymers on the integer lattice -/

public section

namespace HalfSpaceKPZ.Polymer

abbrev Site := ℤ × ℤ

/-- Discrete time on the square lattice. -/
@[expose] def time (p : Site) : ℤ := p.1 + p.2

/-- The half-line coordinate is positive below the diagonal. -/
@[expose] def position (p : Site) : ℤ := p.1 - p.2

/-- The manuscript uses endpoints with even spatial coordinate. -/
abbrev EvenSite := {p : Site // Even (position p)}

theorem even_time_iff_even_position (p : Site) : Even (time p) ↔ Even (position p) := by
  unfold time position
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - p.2, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + p.2, by omega⟩

/-- `true` increments the first coordinate and `false` increments the second. -/
@[expose] def step (p : Site) (first : Bool) : Site :=
  if first then (p.1 + 1, p.2) else (p.1, p.2 + 1)

theorem time_step (p : Site) (first : Bool) : time (step p first) = time p + 1 := by
  cases first <;> simp [step, time] <;> omega

theorem position_step (p : Site) (first : Bool) :
    position (step p first) = position p + if first then 1 else -1 := by
  cases first <;> simp [step, position] <;> omega

/-- The inverse coordinate map on the parity sublattice in (2.11). -/
theorem time_position_coordinates (p : Site) :
    ((time p + position p) / 2, (time p - position p) / 2) = p := by
  ext <;> simp only [time, position] <;> omega

/-- Time determines the length of any path between the given endpoints. -/
@[expose] def stepCount (p q : Site) : ℕ := (time q - time p).toNat

theorem time_add_stepCount {p q : Site} (h : time p ≤ time q) :
    time p + stepCount p q = time q := by
  unfold stepCount
  omega

theorem even_stepCount (p q : EvenSite) (h : time p ≤ time q) :
    Even (stepCount p q) := by
  obtain ⟨i, hi⟩ := (even_time_iff_even_position p).2 p.property
  obtain ⟨j, hj⟩ := (even_time_iff_even_position q).2 q.property
  refine ⟨(j - i).toNat, ?_⟩
  unfold stepCount
  omega

/-- The path visits the initial vertex even when it has zero steps. -/
@[expose] def vertices (p : Site) : List Bool → List Site
  | [] => [p]
  | b :: bs => p :: vertices (step p b) bs

/-- The endpoint after executing a word of up-right steps. -/
@[expose] def endpoint (p : Site) (steps : List Bool) : Site := steps.foldl step p

theorem time_endpoint (p : Site) (steps : List Bool) :
    time (endpoint p steps) = time p + steps.length := by
  induction steps generalizing p with
  | nil => simp [endpoint]
  | cons b bs ih =>
    change time (endpoint (step p b) bs) = time p + (bs.length + 1 : ℕ)
    rw [ih, time_step]
    omega

theorem length_eq_stepCount {p q : Site} {steps : List Bool}
    (h : endpoint p steps = q) : steps.length = stepCount p q := by
  have ht := time_endpoint p steps
  rw [h] at ht
  unfold stepCount
  omega

/-- Every up-right word reaching `q` occurs exactly once in the indexing type of (2.1). -/
theorem existsUnique_word_of_endpoint {p q : Site} {steps : List Bool}
    (h : endpoint p steps = q) :
    ∃! word : Fin (stepCount p q) → Bool, List.ofFn word = steps := by
  have hlength := length_eq_stepCount h
  let word : Fin (stepCount p q) → Bool := fun i ↦ steps[i.val]'(by rw [hlength]; exact i.isLt)
  have hword : List.ofFn word = steps := by
    apply List.ext_getElem
    · simp [hlength]
    · intro i hi hj
      simp [word, List.getElem_ofFn]
  exact ⟨word, hword, fun _ hother ↦ List.ofFn_injective (hother.trans hword.symm)⟩

theorem start_mem_vertices (p : Site) (steps : List Bool) : p ∈ vertices p steps := by
  cases steps <;> simp [vertices]

theorem endpoint_mem_vertices (p : Site) (steps : List Bool) :
    endpoint p steps ∈ vertices p steps := by
  induction steps generalizing p with
  | nil => simp [endpoint, vertices]
  | cons b bs ih =>
    exact List.mem_cons_of_mem _ (ih (step p b))

theorem time_le_of_mem_vertices {p v : Site} {steps : List Bool}
    (h : v ∈ vertices p steps) : time p ≤ time v := by
  induction steps generalizing p with
  | nil =>
    have hv : v = p := by simpa [vertices] using h
    subst v
    exact le_rfl
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | htail
    · exact le_rfl
    · have ht := ih htail
      rw [time_step] at ht
      omega

theorem vertices_pairwise_time (p : Site) (word : List Bool) :
    (vertices p word).Pairwise (fun u v ↦ time u < time v) := by
  induction word generalizing p with
  | nil => simp [vertices]
  | cons b bs ih =>
    rw [vertices, List.pairwise_cons]
    refine ⟨fun v hv ↦ ?_, ih _⟩
    have ht := time_le_of_mem_vertices hv
    rw [time_step] at ht
    omega

theorem vertices_nodup (p : Site) (steps : List Bool) : (vertices p steps).Nodup := by
  induction steps generalizing p with
  | nil => simp [vertices]
  | cons b bs ih =>
    rw [vertices, List.nodup_cons]
    refine ⟨fun hp ↦ ?_, ih (step p b)⟩
    have ht := time_le_of_mem_vertices hp
    rw [time_step] at ht
    omega

theorem coordinates_le_endpoint (p : Site) (steps : List Bool) :
    p.1 ≤ (endpoint p steps).1 ∧ p.2 ≤ (endpoint p steps).2 := by
  induction steps generalizing p with
  | nil => simp [endpoint]
  | cons b bs ih =>
    change p.1 ≤ (endpoint (step p b) bs).1 ∧ p.2 ≤ (endpoint (step p b) bs).2
    obtain ⟨h₁, h₂⟩ := ih (step p b)
    cases b <;> simp [step] at h₁ h₂ ⊢ <;> constructor <;> omega

/-- The product in (2.1) includes every visited vertex, including both endpoints. -/
@[expose] def pathWeight {R : Type*} [Monoid R] (w : Site → R) (p : Site) (steps : List Bool) : R :=
  ((vertices p steps).map w).prod

@[simp] theorem pathWeight_nil {R : Type*} [Monoid R] (w : Site → R) (p : Site) :
    pathWeight w p [] = w p := by
  simp [pathWeight, vertices]

theorem pathWeight_cons {R : Type*} [Monoid R] (w : Site → R) (p : Site) (b : Bool)
    (bs : List Bool) : pathWeight w p (b :: bs) = w p * pathWeight w (step p b) bs := by
  simp only [pathWeight, vertices, List.map_cons, List.prod_cons]

theorem pathWeight_eq_zero_of_mem {R : Type*} [MonoidWithZero R] {w : Site → R}
    {p site : Site} {steps : List Bool} (hmem : site ∈ vertices p steps) (hzero : w site = 0) :
    pathWeight w p steps = 0 := by
  apply List.prod_eq_zero
  exact hzero ▸ List.mem_map_of_mem hmem

/-- Equation (2.1), summing over words of the uniquely determined length.
The indicator discards words with the wrong endpoint. -/
@[expose] def partition {R : Type*} [CommSemiring R] (w : Site → R) (p q : Site) : R :=
  ∑ word : Fin (stepCount p q) → Bool,
    if endpoint p (List.ofFn word) = q then pathWeight w p (List.ofFn word) else 0

theorem partition_eq_zero_of_no_path {R : Type*} [CommSemiring R] (w : Site → R) {p q : Site}
    (h : ∀ steps, endpoint p steps ≠ q) : partition w p q = 0 := by
  simp [partition, h]

theorem partition_eq_zero_of_not_le {R : Type*} [CommSemiring R] (w : Site → R) {p q : Site}
    (h : ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) : partition w p q = 0 := by
  apply partition_eq_zero_of_no_path
  intro steps hq
  have hle := coordinates_le_endpoint p steps
  rw [hq] at hle
  exact h hle

@[simp] theorem partition_same_site {R : Type*} [CommSemiring R] (w : Site → R) (p : Site) :
    partition w p p = w p := by
  have hcount : stepCount p p = 0 := by simp [stepCount]
  let _ : Unique (Fin 0 → Bool) := ⟨⟨fun i ↦ Fin.elim0 i⟩, fun f ↦ funext fun i ↦ Fin.elim0 i⟩
  rw [partition, hcount, Fintype.sum_unique]
  simp [endpoint]

theorem partition_eq_zero_of_start_weight {R : Type*} [CommSemiring R] {w : Site → R}
    {p q : Site} (h : w p = 0) : partition w p q = 0 := by
  simp [partition, fun word : Fin (stepCount p q) → Bool ↦
    pathWeight_eq_zero_of_mem (start_mem_vertices p (List.ofFn word)) h]

theorem partition_eq_zero_of_end_weight {R : Type*} [CommSemiring R] {w : Site → R}
    {p q : Site} (h : w q = 0) : partition w p q = 0 := by
  unfold partition
  apply Finset.sum_eq_zero
  intro word _
  split
  · rename_i hend
    have hmem := endpoint_mem_vertices p (List.ofFn word)
    rw [hend] at hmem
    exact pathWeight_eq_zero_of_mem hmem h
  · rfl

/-- The Robin environment in (2.2), using the original bulk weights below the diagonal. -/
@[expose] def halfWeights {R : Type*} [Zero R] (bulk : Site → R) (boundary : ℤ → R) (p : Site) : R :=
  if p.2 < p.1 then bulk p else if p.1 = p.2 then boundary p.1 else 0

/-- The Dirichlet specialization has zero weights at and across the diagonal. -/
@[expose] def dirichletWeights {R : Type*} [Zero R] (bulk : Site → R) : Site → R :=
  halfWeights bulk (fun _ ↦ 0)

/-- The symmetric environment in (2.2) uses half the Robin weight on the diagonal. -/
@[expose] def symmetricWeights {R : Type*} [Semifield R] (bulk : Site → R) (boundary : ℤ → R)
    (p : Site) : R :=
  if p.2 < p.1 then bulk p else if p.1 = p.2 then boundary p.1 / 2 else bulk p.swap

@[simp] theorem halfWeights_diagonal {R : Type*} [Zero R] (bulk : Site → R)
    (boundary : ℤ → R) (i : ℤ) : halfWeights bulk boundary (i, i) = boundary i := by
  simp [halfWeights]

@[simp] theorem symmetricWeights_diagonal {R : Type*} [Semifield R] (bulk : Site → R)
    (boundary : ℤ → R) (i : ℤ) : symmetricWeights bulk boundary (i, i) = boundary i / 2 := by
  simp [symmetricWeights]

theorem symmetricWeights_swap {R : Type*} [Semifield R] (bulk : Site → R)
    (boundary : ℤ → R) (p : Site) :
    symmetricWeights bulk boundary p.swap = symmetricWeights bulk boundary p := by
  obtain ⟨i, j⟩ := p
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symmetricWeights, h, not_lt_of_ge h.le, ne_of_lt h]
  · simp
  · simp [symmetricWeights, h, not_lt_of_ge h.le, ne_of_lt h]

theorem dirichletWeights_eq_zero {R : Type*} [Zero R] (bulk : Site → R) {p : Site}
    (h : p.1 ≤ p.2) : dirichletWeights bulk p = 0 := by
  simp [dirichletWeights, halfWeights, not_lt_of_ge h]

theorem partition_dirichlet_eq_zero_of_end_outside {R : Type*} [CommSemiring R]
    (bulk : Site → R) {p q : Site} (h : q.1 ≤ q.2) : partition (dirichletWeights bulk) p q = 0 :=
  partition_eq_zero_of_end_weight (dirichletWeights_eq_zero bulk h)

theorem dirichlet_pathWeight_eq_zero_of_hits_wall {R : Type*} [MonoidWithZero R]
    (bulk : Site → R) {p site : Site} {steps : List Bool}
    (hsite : site ∈ vertices p steps) (hwall : site.1 ≤ site.2) :
    pathWeight (dirichletWeights bulk) p steps = 0 :=
  pathWeight_eq_zero_of_mem hsite (dirichletWeights_eq_zero bulk hwall)

end HalfSpaceKPZ.Polymer
