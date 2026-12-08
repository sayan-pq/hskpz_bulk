import SixVertexJams.TropicalRSKWeights
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Determinant of one geometric transition

In decreasing particle coordinates a horizontal strip is encoded by a
determinant of geometric steps. This is the single-transition determinant
in the geometric last-passage Schur process.
-/

namespace SixVertexJams.GeometricLPP

open Matrix
open scoped Classical

/-- Particles in a strip alternate, with the new particle allowed to remain
at its old position. -/
def ParticleStrip {n : ℕ} (x y : Fin n → ℤ) : Prop :=
  ∀ i, x i ≤ y i ∧ ∀ j, i < j → y j < x i

private theorem particleStrip_cons {n : ℕ} {x y : Fin (n + 1) → ℤ} :
    ParticleStrip x y ↔
      (x 0 ≤ y 0 ∧ (∀ j : Fin n, y j.succ < x 0)) ∧
      ParticleStrip (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) := by
  constructor
  · intro h
    exact ⟨⟨(h 0).1, fun j => (h 0).2 j.succ (Fin.succ_pos _)⟩,
      fun i => ⟨(h i.succ).1, fun j hij => (h i.succ).2 j.succ (by simpa using hij)⟩⟩
  · rintro ⟨h0, h⟩ i
    cases i using Fin.cases with
    | zero =>
      refine ⟨h0.1, ?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hj).elim
      | succ j => exact h0.2 j
    | succ i =>
      refine ⟨(h i).1, ?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hj).elim
      | succ j => exact (h i).2 j (by simpa using hj)

/-- Incidence matrix for an upward particle step. -/
def stripIncidence {R : Type*} [Zero R] [One R] {n : ℕ}
    (x y : Fin n → ℤ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if x i ≤ y j then 1 else 0

theorem det_stripIncidence {R : Type*} [CommRing R] {n : ℕ}
    (x y : Fin n → ℤ) (hx : Antitone x) (hy : Antitone y) :
    (stripIncidence (R := R) x y).det = if ParticleStrip x y then 1 else 0 := by
  classical
  induction n with
  | zero =>
    have h : ParticleStrip x y := fun i => Fin.elim0 i
    simp [h]
  | succ n ih =>
    by_cases h0 : x 0 ≤ y 0
    · by_cases h1 : ∀ j : Fin n, y j.succ < x 0
      · have hAll :
            ParticleStrip x y ↔ ParticleStrip (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) := by
          simp [particleStrip_cons, h0, h1]
        have hTail := ih (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)
          (fun _ _ h => hx (Fin.succ_le_succ_iff.mpr h))
          (fun _ _ h => hy (Fin.succ_le_succ_iff.mpr h))
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, if_congr hAll (by trivial) (by trivial)]
        have z (j : Fin n) : stripIncidence (R := R) x y 0 j.succ = 0 := by
          simp [stripIncidence, not_le_of_gt (h1 j)]
        have h00 : stripIncidence (R := R) x y 0 0 = 1 := by simp [stripIncidence, h0]
        simp only [Fin.val_zero, pow_zero, one_mul, h00, z, Fin.succAbove_zero]
        simpa [stripIncidence, Matrix.submatrix_apply] using hTail
      · push_neg at h1
        obtain ⟨j, hj⟩ := h1
        have hFalse : ¬ ParticleStrip x y := fun h => ((h 0).2 j.succ (Fin.succ_pos _)).not_ge hj
        rw [if_neg hFalse]
        apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm
        intro i
        have hi := hx (Fin.zero_le i)
        simp [stripIncidence, hi.trans h0, hi.trans hj]
    · have hFalse : ¬ ParticleStrip x y := fun h => h0 (h 0).1
      rw [if_neg hFalse]
      apply Matrix.det_eq_zero_of_row_eq_zero 0
      intro j
      have hj : ¬ x 0 ≤ y j := fun hj => h0 (hj.trans (hy (Fin.zero_le j)))
      simp [stripIncidence, hj]

noncomputable section

/-- Unnormalized geometric upward kernel. Its nonzero entries have the
integer exponent given by the displacement. -/
def geometricStripKernel (a : ℝ) (x y : ℤ) : ℝ :=
  if x ≤ y then a ^ (y - x) else 0

theorem det_geometricStripKernel {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (x y : Fin n → ℤ) (hx : Antitone x) (hy : Antitone y) :
    (Matrix.of (fun i j => geometricStripKernel a (x i) (y j))).det =
      if ParticleStrip x y then a ^ ((∑ i, y i) - ∑ i, x i) else 0 := by
  classical
  have hFactor :
      (Matrix.of (fun i j => geometricStripKernel a (x i) (y j))) =
        Matrix.diagonal (fun i => a ^ (-x i)) * stripIncidence x y *
          Matrix.diagonal (fun i => a ^ (y i)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases h : x i ≤ y j
    · simp only [geometricStripKernel, stripIncidence, if_pos h, mul_one]
      rw [← zpow_add₀ ha]
      congr 1
      omega
    · simp [geometricStripKernel, stripIncidence, if_neg h]
  have hProduct (v : Fin n → ℤ) (s : Finset (Fin n)) :
      (∏ i ∈ s, a ^ (v i)) = a ^ (∑ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]
  rw [hFactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    det_stripIncidence (R := ℝ) x y hx hy]
  split_ifs
  · rw [mul_one, hProduct, hProduct, ← zpow_add₀ ha, Finset.sum_neg_distrib]
    congr 1
    omega
  · simp

/-- Particle coordinates of the first `n` ranks of a partition. -/
def shapeParticles (s : Shape) (n : ℕ) (i : Fin n) : ℤ :=
  (s i.val : ℤ) - (i.val : ℤ)

theorem strictAnti_shapeParticles {s : Shape} (hs : Antitone s) (n : ℕ) :
    StrictAnti (shapeParticles s n) := by
  intro i j hij
  have h₁ : s j.val ≤ s i.val := hs hij.le
  have h₂ : i.val < j.val := hij
  unfold shapeParticles
  omega

theorem particleStrip_iff_shapeInterlaces {inner outer : Shape} (ho : Antitone outer)
    {n : ℕ} (hin : ShapeTruncated n inner) (hout : ShapeTruncated n outer) :
    ParticleStrip (shapeParticles inner n) (shapeParticles outer n) ↔ ShapeInterlaces outer inner := by
  constructor
  · intro h i
    by_cases hi : i < n
    · let j : Fin n := ⟨i, hi⟩
      have hDiag := (h j).1
      change (inner i : ℤ) - (i : ℤ) ≤ (outer i : ℤ) - (i : ℤ) at hDiag
      refine ⟨?_, by omega⟩
      by_cases hi' : i + 1 < n
      · let k : Fin n := ⟨i + 1, hi'⟩
        have hUpper := (h j).2 k (show i < i + 1 by omega)
        change (outer (i + 1) : ℤ) - ((i + 1 : ℕ) : ℤ) <
          (inner i : ℤ) - (i : ℤ) at hUpper
        omega
      · rw [hout (i + 1) (by omega)]
        exact Nat.zero_le _
    · rw [hin i (by omega), hout i (by omega), hout (i+1) (by omega)]
      exact ⟨le_rfl, le_rfl⟩
  · intro h i
    have hDiag := (h i.val).2
    refine ⟨?_, ?_⟩
    · unfold shapeParticles
      omega
    · intro j hij
      have hij' : i.val + 1 ≤ j.val := hij
      have hUpper := (ho hij').trans (h i.val).1
      unfold shapeParticles
      omega

private theorem sum_shapeParticles_sub {n : ℕ} (inner outer : Shape)
    (h : shapePrefixSize inner n ≤ shapePrefixSize outer n) :
    (∑ i, shapeParticles outer n i) - (∑ i, shapeParticles inner n i) =
      ((shapePrefixSize outer n - shapePrefixSize inner n : ℕ) : ℤ) := by
  simp only [shapeParticles, Finset.sum_sub_distrib]
  rw [Int.ofNat_sub h, shapePrefixSize, shapePrefixSize]
  simp only [Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => (outer i : ℤ)),
    Fin.sum_univ_eq_sum_range (fun i => (inner i : ℤ))]
  omega

theorem det_geometricStripKernel_shape {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (inner outer : Shape) (hi : Antitone inner) (ho : Antitone outer)
    (hin : ShapeTruncated n inner) (hout : ShapeTruncated n outer) :
    (Matrix.of (fun i j => geometricStripKernel a (shapeParticles inner n i)
      (shapeParticles outer n j))).det =
      if ShapeInterlaces outer inner then a ^ stripSize n true inner outer else 0 := by
  rw [det_geometricStripKernel ha _ _ (strictAnti_shapeParticles hi n).antitone
    (strictAnti_shapeParticles ho n).antitone, particleStrip_iff_shapeInterlaces ho hin hout]
  split_ifs with h
  · rw [sum_shapeParticles_sub _ _ (h.prefixSize_le n), zpow_natCast]
    rfl
  · rfl

end

end SixVertexJams.GeometricLPP
