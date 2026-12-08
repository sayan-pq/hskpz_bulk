import SixVertexJams.TropicalRSKBoundary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Geometric weights under boundary growth

The two interlacing strips through a growth square acquire twice the cell
weight in their total size. Thus a geometric weight of ratio `a ^ 2`
becomes a factor of ratio `a` per box in a boundary strip.
-/

namespace SixVertexJams.GeometricLPP

/-- All parts at index at least `n` vanish. -/
def ShapeTruncated (n : ℕ) (s : Shape) : Prop :=
  ∀ i, n ≤ i → s i = 0

theorem ShapeTruncated.mono {n m : ℕ} {s : Shape} (h : ShapeTruncated n s) (hm : n ≤ m) :
    ShapeTruncated m s := fun i hi => h i (hm.trans hi)

theorem ShapeInterlaces.truncated_inner {outer inner : Shape} (h : ShapeInterlaces outer inner)
    {n : ℕ} (hout : ShapeTruncated n outer) : ShapeTruncated n inner := by
  intro i hi
  exact Nat.eq_zero_of_le_zero ((h i).2.trans_eq (hout i hi))

theorem ShapeInterlaces.truncated_outer {outer inner : Shape} (h : ShapeInterlaces outer inner)
    {n : ℕ} (hin : ShapeTruncated n inner) : ShapeTruncated (n + 1) outer := by
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    exact Nat.eq_zero_of_le_zero ((h i).1.trans_eq (hin i (by omega)))

theorem ShapeInterlaces.prefixSize_le {outer inner : Shape} (h : ShapeInterlaces outer inner) (n : ℕ) :
    shapePrefixSize inner n ≤ shapePrefixSize outer n :=
  Finset.sum_le_sum fun i _ => (h i).2

theorem shapePrefixSize_succ_eq_of_truncated {s : Shape} {n : ℕ} (h : ShapeTruncated n s) :
    shapePrefixSize s (n+1) = shapePrefixSize s n := by
  rw [shapePrefixSize, Finset.sum_range_succ, h n le_rfl, add_zero]
  rfl

/-- Size of a single horizontal or vertical strip. -/
def stripSize (n : ℕ) (b : Bool) (left right : Shape) : ℕ :=
  if b then shapePrefixSize right n - shapePrefixSize left n
  else shapePrefixSize left n - shapePrefixSize right n

theorem rskGrow_prefixSize_conservation {prev μ ν : Shape} (hμ : ShapeInterlaces μ prev)
    (hν : ShapeInterlaces ν prev) {n : ℕ} (hμn : ShapeTruncated n μ) (hνn : ShapeTruncated n ν) (w : ℕ) :
    shapePrefixSize (rskGrow prev μ ν w) (n + 1) + shapePrefixSize prev (n + 1) =
      shapePrefixSize μ (n + 1) + shapePrefixSize ν (n + 1) + w := by
  have h := rskGrow_prefixSize_balance hμ hν w n
  rw [hμn n le_rfl, hνn n le_rfl, min_self, add_zero] at h
  rw [shapePrefixSize_succ_eq_of_truncated (hμ.truncated_inner hμn)]
  exact h

theorem rskGrow_stripSize_balance {prev μ ν : Shape} (hμ : ShapeInterlaces μ prev)
    (hν : ShapeInterlaces ν prev) {n : ℕ} (hμn : ShapeTruncated n μ) (hνn : ShapeTruncated n ν) (w : ℕ) :
    stripSize (n + 1) true μ (rskGrow prev μ ν w) +
      stripSize (n + 1) false (rskGrow prev μ ν w) ν =
      stripSize (n + 1) false μ prev + stripSize (n + 1) true prev ν + 2 * w := by
  have h := rskGrow_prefixSize_conservation hμ hν hμn hνn w
  have h₁ := hμ.prefixSize_le (n + 1)
  have h₂ := hν.prefixSize_le (n + 1)
  obtain ⟨h₃, h₄⟩ := rskGrow_interlaces hμ hν w
  have h₅ := h₃.prefixSize_le (n + 1)
  have h₆ := h₄.prefixSize_le (n + 1)
  simp only [stripSize, Bool.false_eq_true, if_true, if_false]
  omega

/-- Total number of boxes in the successive strips of a boundary. -/
def boundaryStripSize (n : ℕ) : {word : List Bool} → {left right : Shape} →
    ShapeBoundary word left right → ℕ
  | [], _, _, _ => 0
  | b :: _, left, _, s =>
      stripSize n b left s.1.val + boundaryStripSize n s.2

theorem BoundaryEdge.truncated_right {b : Bool} {left right : Shape}
    (he : BoundaryEdge b left right) {n : ℕ} (hl : ShapeTruncated n left) :
    ShapeTruncated (n + 1) right := by
  cases b
  · exact (ShapeInterlaces.truncated_inner he hl).mono (Nat.le_succ _)
  · exact ShapeInterlaces.truncated_outer he hl

/-- The weights after one corner update, with an untouched prefix and suffix.
The cutoff is one more than the maximum possible number of parts in either
shape adjacent to the corner. -/
theorem growBoundary_stripSize {prior suffix : List Bool} {left right : Shape}
    {n B : ℕ} (hl : ShapeTruncated n left) (hB : n + prior.length + 2 ≤ B)
    (s : ShapeBoundary (prior ++ false :: true :: suffix) left right) (w : ℕ) :
    boundaryStripSize B (growBoundary prior suffix left right (s, w)) =
      boundaryStripSize B s + 2 * w := by
  induction prior generalizing n left B with
  | nil =>
    obtain ⟨⟨prev, hPrev⟩, ⟨⟨next, hNext⟩, rest⟩⟩ := s
    have hPrevSmall : ShapeTruncated n prev :=
      ShapeInterlaces.truncated_inner hPrev hl
    have hNextSmall := BoundaryEdge.truncated_right hNext hPrevSmall
    obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by simp at hB; omega⟩
    have hk : n + 1 ≤ k := by
      simp only [List.length_nil] at hB
      omega
    have h' := rskGrow_stripSize_balance hPrev hNext (hl.mono (by omega : n ≤ k))
      (hNextSmall.mono hk) w
    change stripSize (k + 1) true left (rskGrow prev left next w) +
        (stripSize (k + 1) false (rskGrow prev left next w) next + boundaryStripSize (k + 1) rest) =
      stripSize (k + 1) false left prev +
        (stripSize (k + 1) true prev next + boundaryStripSize (k + 1) rest) + 2 * w
    omega
  | cons b prior ih =>
    obtain ⟨⟨next, hNext⟩, rest⟩ := s
    have h' := ih (B := B) (BoundaryEdge.truncated_right hNext hl)
      (by simp only [List.length_cons] at hB; omega) rest
    change stripSize B b left next +
        boundaryStripSize B (growBoundary prior suffix next right (rest, w)) =
      stripSize B b left next + boundaryStripSize B rest + 2 * w
    omega

theorem BoundaryGrowth.length_eq {start finish : List Bool} {k : ℕ}
    (plan : BoundaryGrowth start finish k) : finish.length = start.length := by
  induction plan with
  | empty => rfl
  | addCell _ ih => simpa only [List.length_append, List.length_cons] using ih

theorem boundaryGrowthEquiv_stripSize {start finish : List Bool} {k : ℕ}
    (plan : BoundaryGrowth start finish k) {left right : Shape} {n B : ℕ}
    (hl : ShapeTruncated n left) (hB : n + start.length ≤ B)
    (s : ShapeBoundary start left right) (w : Fin k → ℕ) :
    boundaryStripSize B (boundaryGrowthEquiv plan left right (s, w)) =
      boundaryStripSize B s + 2 * ∑ i, w i := by
  induction plan with
  | empty => simp [boundaryGrowthEquiv, Equiv.prodUnique]
  | @addCell k prior suffix earlier ih =>
    have hlen := earlier.length_eq
    simp only [List.length_append, List.length_cons] at hlen
    have hc : n + prior.length + 2 ≤ B := by omega
    change boundaryStripSize B (growBoundary prior suffix left right
        (boundaryGrowthEquiv earlier left right (s, Fin.init w), w (Fin.last k))) =
      boundaryStripSize B s + 2 * ∑ i, w i
    rw [growBoundary_stripSize hl hc, ih (Fin.init w), Fin.sum_univ_castSucc]
    change _ = boundaryStripSize B s + 2 * ((∑ i, Fin.init w i) + w (Fin.last k))
    omega

end SixVertexJams.GeometricLPP
