import Mathlib.Data.Set.Prod
import Mathlib.Order.Interval.Set.Basic

/-! The geometric hypotheses in the proof of Lou, Theorem 3.13. -/

namespace HalfSpaceTower

structure Box where
  xmin : ℤ
  xmax : ℤ
  ymin : ℤ
  ymax : ℤ
  x_order : xmin ≤ xmax
  y_order : ymin ≤ ymax

def Box.xInterval (b : Box) : Set ℤ := Set.Icc b.xmin b.xmax

def Box.yInterval (b : Box) : Set ℤ := Set.Icc b.ymin b.ymax

def Box.points (b : Box) : Set (ℤ × ℤ) := b.xInterval ×ˢ b.yInterval

def Crosses (a b : Box) : Prop :=
  b.xInterval ⊆ a.xInterval ∧ a.yInterval ⊆ b.yInterval

theorem Crosses.trans {a b c : Box} (hab : Crosses a b) (hbc : Crosses b c) :
    Crosses a c :=
  ⟨fun _ hx => hab.1 (hbc.1 hx), fun _ hy => hbc.2 (hab.2 hy)⟩

def footprint (U : Set Box) : Set (ℤ × ℤ) :=
  {p | ∃ u ∈ U, p ∈ u.points}

theorem anchor_crosses_layers {v : Box} {U : ℕ → Set Box}
    (hfirst : ∀ u ∈ U 0, Crosses v u) :
    ∀ n : ℕ,
      (∀ i < n, (U i).Nonempty) →
      (∀ i < n, ∀ a ∈ U i, ∀ b ∈ U (i + 1), Crosses a b) →
      ∀ u ∈ U n, Crosses v u := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact hfirst
  | succ n ih =>
    intro hne hcross u hu
    obtain ⟨a, ha⟩ := hne n (Nat.lt_succ_self n)
    have hva := ih
      (fun i hi => hne i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      (fun i hi => hcross i (Nat.lt_trans hi (Nat.lt_succ_self n))) a ha
    exact hva.trans (hcross n (Nat.lt_succ_self n) a ha u hu)

theorem reflected_overlap_subset_anchor {v : Box} {U : Set Box}
    (hsquare : v.xInterval = v.yInterval)
    (hcross : ∀ u ∈ U, Crosses v u) :
    footprint U ∩ Prod.swap ⁻¹' footprint U ⊆ v.points := by
  intro p hp
  obtain ⟨u, hu, hpu⟩ := hp.1
  obtain ⟨w, hw, hpw⟩ := hp.2
  have hx : p.1 ∈ v.xInterval := (hcross u hu).1 hpu.1
  have hy : p.2 ∈ v.xInterval := (hcross w hw).1 hpw.1
  exact ⟨hx, hsquare ▸ hy⟩

theorem tower_reflected_overlap_subset_anchor {v : Box} {U : ℕ → Set Box} {k : ℕ}
    (hsquare : v.xInterval = v.yInterval)
    (hfirst : ∀ u ∈ U 0, Crosses v u)
    (hne : ∀ i < k, (U i).Nonempty)
    (hcross : ∀ i, i + 1 < k → ∀ a ∈ U i, ∀ b ∈ U (i + 1), Crosses a b) :
    let allLayers := {u | ∃ i < k, u ∈ U i}
    footprint allLayers ∩ Prod.swap ⁻¹' footprint allLayers ⊆ v.points := by
  apply reflected_overlap_subset_anchor hsquare
  intro u hu
  obtain ⟨n, hn, hun⟩ := hu
  exact anchor_crosses_layers hfirst n
    (fun i hi => hne i (Nat.lt_trans hi hn))
    (fun i hi => hcross i (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) hn))
    u hun

/-- Narrowing a box in the horizontal coordinate preserves vertical crossing
of the anchor, and preserves disjointness from the anchor. -/
theorem trim_preserves_crossing_or_disjoint {v u w : Box}
    (hx : w.xInterval ⊆ u.xInterval) (hy : w.yInterval = u.yInterval)
    (h : Crosses v u ∨ Disjoint v.points u.points) :
    Crosses v w ∨ Disjoint v.points w.points := by
  rcases h with hcross | hdisj
  · exact Or.inl ⟨fun _ hp => hcross.1 (hx hp), hy ▸ hcross.2⟩
  · apply Or.inr (hdisj.mono_right _)
    intro p hp
    exact ⟨hx hp.1, hy ▸ hp.2⟩

/-- Outside the anchor, the footprint cannot contain both orientations of a
site. In particular it contains no diagonal site. -/
theorem exterior_excludes_reflection {v : Box} {U : Set Box}
    (h : footprint U ∩ Prod.swap ⁻¹' footprint U ⊆ v.points)
    {p : ℤ × ℤ} (hp : p ∈ footprint U \ v.points) :
    p.swap ∉ footprint U := by
  intro hswap
  exact hp.2 (h ⟨hp.1, hswap⟩)

/-- Sorting the coordinates gives a canonical representative for reflection. -/
def reflectionRepresentative (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 ≤ p.2 then p else p.swap

theorem exterior_representative_injective {v : Box} {U : Set Box}
    (h : footprint U ∩ Prod.swap ⁻¹' footprint U ⊆ v.points) :
    Function.Injective
      (fun p : {p // p ∈ footprint U \ v.points} => reflectionRepresentative p.val) := by
  intro p q heq
  apply Subtype.ext
  have hcases : p.val = q.val ∨ p.val.swap = q.val := by
    change reflectionRepresentative p.val = reflectionRepresentative q.val at heq
    unfold reflectionRepresentative at heq
    split at heq <;> split at heq
    · exact Or.inl heq
    · exact Or.inr (by simpa using congrArg Prod.swap heq)
    · exact Or.inr heq
    · exact Or.inl (by simpa using congrArg Prod.swap heq)
  rcases hcases with heq | hswap
  · exact heq
  · exact (exterior_excludes_reflection h p.property (hswap.symm ▸ q.property.1)).elim

/-- A vertical coordinate that increases by zero or one at each path step
cannot skip an intermediate height. -/
theorem path_attains_height (y : ℕ → ℤ) (n : ℕ)
    (hstep : ∀ i < n, y (i + 1) = y i ∨ y (i + 1) = y i + 1)
    {height : ℤ} (hstart : y 0 ≤ height) (hfinish : height ≤ y n) :
    ∃ i ≤ n, y i = height := by
  induction n with
  | zero =>
    exact ⟨0, Nat.le_refl _, le_antisymm hstart hfinish⟩
  | succ n ih =>
    by_cases hn : height ≤ y n
    · obtain ⟨i, hi, heq⟩ := ih
        (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self n))) hn
      exact ⟨i, Nat.le_trans hi (Nat.le_succ _), heq⟩
    · refine ⟨n + 1, Nat.le_refl _, ?_⟩
      have hs := hstep n (Nat.lt_succ_self n)
      omega

/-- For a monotone path, a box that covers the path horizontally cuts out
a contiguous segment of the path. -/
theorem path_in_box_between {u v : Box} {x y : ℕ → ℤ}
    (hcross : Crosses v u) (hx : ∀ i, x i ∈ u.xInterval) (hy : Monotone y)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : (x i, y i) ∈ v.points) (hk : (x k, y k) ∈ v.points) :
    (x j, y j) ∈ v.points :=
  ⟨hcross.1 (hx j), ⟨hi.2.1.trans (hy hij), (hy hjk).trans hk.2.2⟩⟩

#print axioms path_attains_height
#print axioms path_in_box_between
#print axioms exterior_representative_injective
#print axioms anchor_crosses_layers
#print axioms reflected_overlap_subset_anchor
#print axioms tower_reflected_overlap_subset_anchor

end HalfSpaceTower
