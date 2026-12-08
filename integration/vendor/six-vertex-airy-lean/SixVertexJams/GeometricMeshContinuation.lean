import SixVertexJams.GeometricBulkCellSplit
import SixVertexJams.GeometricExitSymmetry
import SixVertexJams.LPPIndependentExtensionBound

/-! # Coupling a mesh of future exits to all original exits -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

def freshRectEmbedding {N M width height : ℕ} (a b : ℕ)
    (hx : a+width ≤ M) (hy : b+height ≤ M) (hFresh : N ≤ a ∨ N ≤ b) :
    Fin height × Fin width ↪ FreshCell N M where
  toFun z := ⟨(⟨b + z.1.val, by have := z.1.isLt; omega⟩,
    ⟨a + z.2.val, by have := z.2.isLt; omega⟩), by
      intro h
      obtain ⟨h1, h2⟩ := h
      change b + z.1.val < N at h1
      change a + z.2.val < N at h2
      rcases hFresh with h | h <;> omega⟩
  inj' := by
    intro z t h
    have h1 := congrArg (fun y : FreshCell N M => y.val.1.val) h
    have h2 := congrArg (fun y : FreshCell N M => y.val.2.val) h
    apply Prod.ext
    · apply Fin.ext
      dsimp only at h1
      omega
    · apply Fin.ext
      dsimp only at h2
      omega

def readFreshRect {N M width height : ℕ} (a b : ℕ)
    (hx : a+width ≤ M) (hy : b+height ≤ M) (hFresh : N ≤ a ∨ N ≤ b)
    (post : FreshCell N M → ℕ) : Fin height → Fin width → ℕ :=
  fun j i => post (freshRectEmbedding a b hx hy hFresh (j,i))

theorem measurePreserving_readFreshRect {N M width height : ℕ} (a b : ℕ)
    (hx : a+width ≤ M) (hy : b+height ≤ M) (hFresh : N ≤ a ∨ N ≤ b)
    {d : ℝ≥0∞} (hd : d < 1) :
    MeasurePreserving (readFreshRect a b hx hy hFresh) (freshCellLaw N M d)
      (geometricBulkLaw width height d) :=
  measurePreserving_readFreshRectangle (freshRectEmbedding a b hx hy hFresh) hd

theorem interiorHeight_gridWeight_join_original {n m : ℕ} (hnm : n ≤ m)
    (pre : Fin (n+1) → Fin (n+1) → ℕ) (post : FreshCell (n+1) (m+1) → ℕ)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    interiorHeight (gridWeight (joinSquareBulk pre post)) i j =
      interiorHeight (gridWeight pre) i j := by
  apply interiorHeight_congr_on
  intro u hu v hv
  let a : Fin (n+1) := ⟨u, Nat.lt_succ_of_le (hu.trans hi)⟩
  let b : Fin (n+1) := ⟨v, Nat.lt_succ_of_le (hv.trans hj)⟩
  have hm : n+1 ≤ m+1 := Nat.succ_le_succ hnm
  change gridWeight (joinSquareBulk pre post) (Fin.castLE hm a) (Fin.castLE hm b) =
    gridWeight pre a b
  rw [gridWeight_apply, gridWeight_apply, joinSquareBulk]
  have h : originalCell (n+1) (Fin.castLE hm b, Fin.castLE hm a) :=
    ⟨b.isLt,a.isLt⟩
  rw [dif_pos h]
  rfl

theorem interiorHeight_gridWeight_join_fresh {N M width height : ℕ} (a b : ℕ)
    (hx : a+width ≤ M) (hy : b+height ≤ M) (hFresh : N ≤ a ∨ N ≤ b)
    (pre : Fin N → Fin N → ℕ) (post : FreshCell N M → ℕ)
    {i j : ℕ} (hi : i < width) (hj : j < height) :
    interiorHeight (fun u v => gridWeight (joinSquareBulk pre post) (a+u) (b+v)) i j =
      interiorHeight (gridWeight (readFreshRect a b hx hy hFresh post)) i j := by
  apply interiorHeight_congr_on
  intro u hu v hv
  let ai : Fin width := ⟨u, hu.trans_lt hi⟩
  let bi : Fin height := ⟨v, hv.trans_lt hj⟩
  let AJ : Fin M := ⟨a+u, by omega⟩
  let BJ : Fin M := ⟨b+v, by omega⟩
  change gridWeight (joinSquareBulk pre post) AJ BJ =
    gridWeight (readFreshRect a b hx hy hFresh post) ai bi
  rw [gridWeight_apply, gridWeight_apply, joinSquareBulk]
  have hn : ¬originalCell N (BJ, AJ) := by
    intro h
    obtain ⟨h1, h2⟩ := h
    dsimp only [AJ, BJ] at h1 h2
    rcases hFresh with h | h <;> omega
  rw [dif_neg hn]
  rfl

private theorem interiorHeight_add_right_extension_le (w : ℕ → ℕ → ℕ) (a b i j : ℕ) :
    interiorHeight w a b + interiorHeight (fun u v => w (a + 1 + u) (b + v)) i j ≤
      interiorHeight w (a + 1 + i) (b + j) := by
  have h := interiorHeight_add_extension_le (fun x y => w y x) b a j i
  rw [interiorHeight_transpose (fun x y => w y x) b a,
    interiorHeight_transpose (fun u v => w (a + 1 + v) (b + u)) j i,
    interiorHeight_transpose (fun x y => w y x) (b+j) (a+1+i)] at h
  exact h

/-- Continue a horizontal exit in the fresh rows above the original square. -/
theorem mesh_horizontal_append {n m : ℕ} (hnm : n < m)
    (pre : Fin (n+1) → Fin (n+1) → ℕ) (post : FreshCell (n+1) (m+1) → ℕ)
    {i j : ℕ} (hi : i ≤ n) (hij : i ≤ j) (hj : j ≤ m) :
    let e := readFreshRect (N := n+1) (M := m+1) (width := j-i+1) (height := m-n)
      i (n+1) (by omega) (by omega) (Or.inr le_rfl)
    interiorHeight (gridWeight pre) i n +
      interiorHeight (gridWeight (e post)) (j-i) (m-n-1) ≤
      interiorHeight (gridWeight (joinSquareBulk pre post)) j m := by
  let e := readFreshRect (N := n+1) (M := m+1) (width := j-i+1) (height := m-n)
    i (n+1) (by omega) (by omega) (Or.inr le_rfl)
  let w := gridWeight (joinSquareBulk pre post)
  have h := interiorHeight_add_extension_le w i n (j-i) (m-n-1)
  rw [Nat.add_sub_of_le hij, show n + 1 + (m - n - 1) = m by omega] at h
  have h0 := interiorHeight_gridWeight_join_original hnm.le pre post hi (le_refl n)
  have h1 := interiorHeight_gridWeight_join_fresh (width := j-i+1) (height := m-n)
    i (n+1) (by omega) (by omega) (Or.inr le_rfl) pre post
    (i := j-i) (j := m-n-1) (by omega) (by omega)
  change _ + interiorHeight (gridWeight (e post)) _ _ ≤ _
  simpa only [w, h0, h1] using h

/-- Continue a vertical exit into the disjoint columns to the right of the
original square. -/
theorem mesh_vertical_append {n m : ℕ} (hnm : n < m)
    (pre : Fin (n+1) → Fin (n+1) → ℕ) (post : FreshCell (n+1) (m+1) → ℕ)
    {i j : ℕ} (hi : i ≤ n) (hij : i ≤ j) (hj : j ≤ m) :
    let e := readFreshRect (N := n+1) (M := m+1) (width := m-n) (height := j-i+1)
      (n+1) i (by omega) (by omega) (Or.inl le_rfl)
    interiorHeight (gridWeight pre) n i +
      interiorHeight (gridWeight (e post)) (m-n-1) (j-i) ≤
      interiorHeight (gridWeight (joinSquareBulk pre post)) m j := by
  let e := readFreshRect (N := n+1) (M := m+1) (width := m-n) (height := j-i+1)
    (n+1) i (by omega) (by omega) (Or.inl le_rfl)
  let w := gridWeight (joinSquareBulk pre post)
  have h := interiorHeight_add_right_extension_le w n i (m-n-1) (j-i)
  rw [Nat.add_sub_of_le hij, show n + 1 + (m - n - 1) = m by omega] at h
  have h0 := interiorHeight_gridWeight_join_original hnm.le pre post (le_refl n) hi
  have h1 := interiorHeight_gridWeight_join_fresh (width := m-n) (height := j-i+1)
    (n+1) i (by omega) (by omega) (Or.inl le_rfl) pre post
    (i := m-n-1) (j := j-i) (by omega) (by omega)
  change _ + interiorHeight (gridWeight (e post)) _ _ ≤ _
  simpa only [w, h0, h1] using h

end

end SixVertexJams.GeometricLPP
