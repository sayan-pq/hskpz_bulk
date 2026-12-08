import SixVertexJams.GeometricLatticeInterval
import SixVertexJams.SchurGeometricLaw

/-! # Coordinates and interval counts of a geometric Schur front -/

namespace SixVertexJams.SchurProcess

open GeometricLPP

lemma geometricIntervalCount_shift (dir : ℕ → Bool) (b : Bool) (j s d : ℕ) :
    geometricIntervalCount (fun i => dir (j+i)) b s d = geometricIntervalCount dir b (j+s) d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [geometricIntervalCount, geometricIntervalCount, ih, Nat.add_assoc]

/-- Counts on a word prefix are the counts in the corresponding transfer interval. -/
theorem geometricIntervalCount_word_prefix (word : List Bool) (b : Bool) (d : ℕ) (hd : d ≤ word.length) :
    geometricIntervalCount (fun i => (word[i]?).getD false) b 0 d = (word.take d).count b := by
  induction word generalizing d with
  | nil =>
    have : d = 0 := by simpa using hd
    simp [this, geometricIntervalCount]
  | cons c word ih =>
    cases d with
    | zero => simp [geometricIntervalCount]
    | succ d =>
      have h : (fun i => ((c :: word)[1+i]?).getD false) = fun i => (word[i]?).getD false := by
        funext i
        rw [Nat.add_comm 1 i]
        rfl
      rw [geometricIntervalCount, Nat.zero_add, List.take_succ_cons, List.count_cons]
      rw [← show 1+0 = 1 by rfl, ← geometricIntervalCount_shift, h, ih d (by simpa using hd)]
      cases b <;> cases c <;> simp [Nat.add_comm]

lemma boundaryPosition_eq_counts (word : List Bool) (p : ℕ × ℕ) :
    boundaryPosition word p = (p.1 + word.count true, p.2 - word.count false) := by
  induction word generalizing p with
  | nil => simp [boundaryPosition]
  | cons b word ih =>
    rw [boundaryPosition, ih]
    cases b <;> simp [boundaryStep] <;> omega

/-- At a front cut the x coordinate counts right steps, and the y coordinate
subtracts the number of down steps from the starting height. -/
theorem boundaryPosition_take_eq_intervalCount (word : List Bool) (N d : ℕ) (hd : d ≤ word.length) :
    let dir := fun i => (word[i]?).getD false
    boundaryPosition (word.take d) (0,N) =
      (geometricIntervalCount dir true 0 d, N-geometricIntervalCount dir false 0 d) := by
  dsimp only
  rw [boundaryPosition_eq_counts, zero_add, geometricIntervalCount_word_prefix word true d hd,
    geometricIntervalCount_word_prefix word false d hd]

/-- The two counts along a segment are the coordinate differences of its endpoints. -/
theorem geometricIntervalCount_word_segment (word : List Bool) (N s t : ℕ)
    (hN : word.count false ≤ N) (hst : s ≤ t) (ht : t ≤ word.length) :
    let dir := fun i => (word[i]?).getD false
    let left := boundaryPosition (word.take s) (0,N)
    let right := boundaryPosition (word.take t) (0,N)
    geometricIntervalCount dir true s (t-s) = right.1-left.1 ∧
      geometricIntervalCount dir false s (t-s) = left.2-right.2 := by
  let dir (i : ℕ) := (word[i]?).getD false
  have hs := boundaryPosition_take_eq_intervalCount word N s (hst.trans ht)
  have htt := boundaryPosition_take_eq_intervalCount word N t ht
  have hAdd (b : Bool) := geometricIntervalCount_add dir b 0 s (t-s)
  simp only [Nat.add_sub_of_le hst, zero_add] at hAdd
  have hLe : geometricIntervalCount dir false 0 t ≤ N := by
    have hFull := hAdd false
    have hRemain := geometricIntervalCount_add dir false 0 t (word.length-t)
    simp only [Nat.add_sub_of_le ht, zero_add] at hRemain
    rw [geometricIntervalCount_word_prefix word false word.length le_rfl, List.take_length] at hRemain
    omega
  dsimp only [dir] at hAdd hLe
  constructor
  · simp only [hs,htt]
    have he := hAdd true
    omega
  · simp only [hs,htt]
    have he := hAdd false
    omega

/-- L-shaped front from the upper-left axis along the top and right edges. -/
def geometricLShapeWord (N : ℕ) : List Bool := List.replicate N true ++ List.replicate N false

@[simp] theorem geometricLShapeWord_length (N : ℕ) : (geometricLShapeWord N).length = 2*N := by
  simp [geometricLShapeWord]
  omega

@[simp] theorem geometricLShapeWord_count (N : ℕ) (b : Bool) :
    (geometricLShapeWord N).count b = N := by
  cases b <;> simp [geometricLShapeWord,List.count_replicate]

theorem geometricLShapeWord_take_left (N s : ℕ) (hs : s ≤ N) :
    (geometricLShapeWord N).take s = List.replicate s true := by
  rw [geometricLShapeWord,List.take_append_of_le_length (by simpa using hs)]
  simp [hs]

theorem geometricLShapeWord_take_right (N s : ℕ) (hs : s ≤ N) :
    (geometricLShapeWord N).take (N+s) = List.replicate N true ++ List.replicate s false := by
  rw [geometricLShapeWord, List.take_append]
  simp [hs]

theorem geometricLShapeWord_position_left (N s : ℕ) (hs : s ≤ N) :
    boundaryPosition ((geometricLShapeWord N).take s) (0,N) = (s,N) := by
  rw [boundaryPosition_eq_counts, geometricLShapeWord_take_left N s hs]
  simp [List.count_replicate]

theorem geometricLShapeWord_position_right (N s : ℕ) (hs : s ≤ N) :
    boundaryPosition ((geometricLShapeWord N).take (N+s)) (0,N) = (N,N-s) := by
  rw [boundaryPosition_eq_counts, geometricLShapeWord_take_right N s hs]
  simp [List.count_replicate]

end SixVertexJams.SchurProcess
