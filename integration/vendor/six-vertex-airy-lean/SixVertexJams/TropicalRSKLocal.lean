import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Local tropical RSK growth rule

The parts of a partition are indexed from zero. A growth square is reversible
when both adjacent partitions interlace the northwest partition. Its first
part is the max-plus update of last-passage percolation.
-/

namespace SixVertexJams.GeometricLPP

abbrev Shape := ℕ → ℕ

/-- One horizontal strip, encoded by its interlacing inequalities. -/
def ShapeInterlaces (outer inner : Shape) : Prop :=
  ∀ i, outer (i + 1) ≤ inner i ∧ inner i ≤ outer i

/-- The forward max-plus integer growth-square rule. -/
def rskGrow (prev μ ν : Shape) (w : ℕ) : Shape
  | 0 => max (μ 0) (ν 0) + w
  | i + 1 => max (μ (i + 1)) (ν (i + 1)) + (min (μ i) (ν i) - prev i)

/-- The previous partition recovered from the other three corners. -/
def rskShrink (μ ν ρ : Shape) (i : ℕ) : ℕ :=
  min (μ i) (ν i) - (ρ (i + 1) - max (μ (i + 1)) (ν (i + 1)))

/-- The cell weight recovered from the top rank. -/
def rskRecoverWeight (μ ν ρ : Shape) : ℕ :=
  ρ 0 - max (μ 0) (ν 0)

theorem ShapeInterlaces.outer_antitone {μ prev : Shape} (h : ShapeInterlaces μ prev) : Antitone μ :=
  antitone_nat_of_succ_le fun i => (h i).1.trans (h i).2

theorem ShapeInterlaces.inner_antitone {μ prev : Shape} (h : ShapeInterlaces μ prev) : Antitone prev :=
  antitone_nat_of_succ_le fun i => (h (i + 1)).2.trans (h i).1

theorem rskGrow_interlaces {prev μ ν : Shape} (hμ : ShapeInterlaces μ prev)
    (hν : ShapeInterlaces ν prev) (w : ℕ) :
    ShapeInterlaces (rskGrow prev μ ν w) μ ∧ ShapeInterlaces (rskGrow prev μ ν w) ν := by
  have hUpper (i : ℕ) : max (μ (i + 1)) (ν (i + 1)) ≤ prev i :=
    max_le (hμ i).1 (hν i).1
  have hLower (i : ℕ) : prev i ≤ min (μ i) (ν i) :=
    le_min (hμ i).2 (hν i).2
  have hNext (i : ℕ) : rskGrow prev μ ν w (i + 1) ≤ min (μ i) (ν i) := by
    change max (μ (i + 1)) (ν (i + 1)) + (min (μ i) (ν i) - prev i) ≤ min (μ i) (ν i)
    have := hUpper i
    have := hLower i
    omega
  have hCurrent (i : ℕ) : max (μ i) (ν i) ≤ rskGrow prev μ ν w i := by
    cases i <;> simp only [rskGrow] <;> omega
  exact ⟨fun i => ⟨(hNext i).trans (min_le_left _ _), (le_max_left _ _).trans (hCurrent i)⟩,
    fun i => ⟨(hNext i).trans (min_le_right _ _), (le_max_right _ _).trans (hCurrent i)⟩⟩

theorem rskShrink_interlaces {μ ν ρ : Shape} (hμ : ShapeInterlaces ρ μ)
    (hν : ShapeInterlaces ρ ν) :
    ShapeInterlaces μ (rskShrink μ ν ρ) ∧ ShapeInterlaces ν (rskShrink μ ν ρ) := by
  have hUpper (i : ℕ) : max (μ (i + 1)) (ν (i + 1)) ≤ ρ (i + 1) :=
    max_le (hμ (i + 1)).2 (hν (i + 1)).2
  have hLower (i : ℕ) : ρ (i + 1) ≤ min (μ i) (ν i) :=
    le_min (hμ i).1 (hν i).1
  have hBounds (i : ℕ) : max (μ (i + 1)) (ν (i + 1)) ≤ rskShrink μ ν ρ i ∧
      rskShrink μ ν ρ i ≤ min (μ i) (ν i) := by
    have := hUpper i
    have := hLower i
    unfold rskShrink
    constructor <;> omega
  exact ⟨fun i => ⟨(le_max_left _ _).trans (hBounds i).1, (hBounds i).2.trans (min_le_left _ _)⟩,
    fun i => ⟨(le_max_right _ _).trans (hBounds i).1, (hBounds i).2.trans (min_le_right _ _)⟩⟩

theorem rskShrink_rskGrow {prev μ ν : Shape} (hμ : ShapeInterlaces μ prev)
    (hν : ShapeInterlaces ν prev) (w : ℕ) : rskShrink μ ν (rskGrow prev μ ν w) = prev := by
  funext i
  have h := le_min (hμ i).2 (hν i).2
  simp only [rskShrink, rskGrow]
  omega

@[simp] theorem rskRecoverWeight_rskGrow (prev μ ν : Shape) (w : ℕ) :
    rskRecoverWeight μ ν (rskGrow prev μ ν w) = w := by
  simp [rskRecoverWeight, rskGrow]

theorem rskGrow_rskShrink {μ ν ρ : Shape} (hμ : ShapeInterlaces ρ μ)
    (hν : ShapeInterlaces ρ ν) :
    rskGrow (rskShrink μ ν ρ) μ ν (rskRecoverWeight μ ν ρ) = ρ := by
  funext i
  cases i with
  | zero =>
    have h := max_le (hμ 0).2 (hν 0).2
    simp only [rskGrow, rskRecoverWeight]
    omega
  | succ i =>
    have hu := max_le (hμ (i + 1)).2 (hν (i + 1)).2
    have hl := le_min (hμ i).1 (hν i).1
    simp only [rskGrow, rskShrink]
    omega

/-- Number of boxes in the initial block of parts. -/
def shapePrefixSize (prev : Shape) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, prev i

theorem rskGrow_prefix_balance {prev μ ν : Shape} (hμ : ShapeInterlaces μ prev)
    (hν : ShapeInterlaces ν prev) (w n : ℕ) :
    shapePrefixSize (rskGrow prev μ ν w) (n + 1) + shapePrefixSize prev n =
      shapePrefixSize μ n + shapePrefixSize ν n + max (μ n) (ν n) + w := by
  induction n with
  | zero => simp [shapePrefixSize, rskGrow]
  | succ n ih =>
    have hLower := le_min (hμ n).2 (hν n).2
    simp only [shapePrefixSize, Finset.sum_range_succ] at ih ⊢
    have hNext : rskGrow prev μ ν w (n + 1) =
        max (μ (n + 1)) (ν (n + 1)) + (min (μ n) (ν n) - prev n) := rfl
    rw [hNext]
    omega

/-- Total size satisfies the tropical RSK conservation rule once all nonzero
parts in the incoming shapes are counted. -/
theorem rskGrow_prefixSize_balance {prev μ ν : Shape} (hμ : ShapeInterlaces μ prev)
    (hν : ShapeInterlaces ν prev) (w n : ℕ) :
    shapePrefixSize (rskGrow prev μ ν w) (n + 1) + shapePrefixSize prev n +
      min (μ n) (ν n) = shapePrefixSize μ (n + 1) + shapePrefixSize ν (n + 1) + w := by
  have h := rskGrow_prefix_balance hμ hν w n
  simp only [shapePrefixSize, Finset.sum_range_succ] at h ⊢
  omega

end SixVertexJams.GeometricLPP
