import SixVertexJams.TropicalRSKWeights
import Mathlib.Data.Fin.Rev

/-!
# Signed signatures and the separation of the two vacuum ends
-/

namespace SixVertexJams.GeometricLPP

abbrev Signature (r : ℕ) := Fin r → ℤ

/-- Interlacing of two length-`r` signatures, including negative parts. -/
def SignatureInterlaces {r : ℕ} (outer inner : Signature r) : Prop :=
  (∀ i, inner i ≤ outer i) ∧
    (∀ i j, j.val = i.val + 1 → outer j ≤ inner i)

def signaturePositive {r : ℕ} (s : Signature r) (i : ℕ) : ℕ :=
  if h : i < r then (s ⟨i, h⟩).toNat else 0

def signatureNegative {r : ℕ} (s : Signature r) (i : ℕ) : ℕ :=
  if h : i < r then (-s ((⟨i, h⟩ : Fin r).rev)).toNat else 0

/-- Positive ranks are read from the top and negative ranks from the bottom. -/
def joinSignature (r : ℕ) (a b : Shape) (i : Fin r) : ℤ :=
  (a i.val : ℤ) - (b i.rev.val : ℤ)

theorem signaturePositive_interlaces {r : ℕ} {outer inner : Signature r}
    (h : SignatureInterlaces outer inner) :
    ShapeInterlaces (signaturePositive outer) (signaturePositive inner) := by
  intro i
  by_cases hi : i < r
  · simp only [signaturePositive, dif_pos hi]
    constructor
    · by_cases hnext : i + 1 < r
      · simp only [dif_pos hnext]
        exact Int.toNat_le_toNat (h.2 ⟨i,hi⟩ ⟨i+1,hnext⟩ rfl)
      · simp [hnext]
    · exact Int.toNat_le_toNat (h.1 ⟨i,hi⟩)
  · have hnext : ¬ i+1 < r := by omega
    simp [signaturePositive, hi, hnext]

theorem signatureNegative_interlaces {r : ℕ} {outer inner : Signature r}
    (h : SignatureInterlaces outer inner) :
    ShapeInterlaces (signatureNegative inner) (signatureNegative outer) := by
  intro i
  by_cases hi : i < r
  · simp only [signatureNegative, dif_pos hi]
    constructor
    · by_cases hnext : i + 1 < r
      · simp only [dif_pos hnext]
        have hrev : (⟨i,hi⟩ : Fin r).rev.val = (⟨i+1,hnext⟩ : Fin r).rev.val + 1 := by
          simp only [Fin.val_rev]
          omega
        apply Int.toNat_le_toNat
        have hh := h.2 _ _ hrev
        omega
      · simp [hnext]
    · apply Int.toNat_le_toNat
      have hh := h.1 (⟨i,hi⟩ : Fin r).rev
      omega
  · have hnext : ¬ i+1 < r := by omega
    simp [signatureNegative, hi, hnext]

theorem joinSignature_interlaces {r : ℕ} {a a' b b' : Shape}
    (ha : ShapeInterlaces a' a) (hb : ShapeInterlaces b b') :
    SignatureInterlaces (joinSignature r a' b') (joinSignature r a b) := by
  constructor
  · intro i
    have h₁ := (ha i.val).2
    have h₂ := (hb i.rev.val).2
    unfold joinSignature
    omega
  · intro i j hij
    have hRev : i.rev.val = j.rev.val + 1 := by
      simp only [Fin.val_rev]
      have hi := i.isLt
      have hj := j.isLt
      omega
    have h₁ := (ha i.val).1
    have h₂ := (hb j.rev.val).1
    rw [← hij] at h₁
    rw [← hRev] at h₂
    unfold joinSignature
    omega

theorem joinSignature_parts {r : ℕ} (s : Signature r) :
    joinSignature r (signaturePositive s) (signatureNegative s) = s := by
  funext i
  simp only [joinSignature, signaturePositive, signatureNegative, dif_pos i.isLt,
    dif_pos i.rev.isLt, Fin.eta, Fin.rev_rev]
  omega

theorem signaturePositive_join {r L : ℕ} {a b : Shape} (hR : 2 * L ≤ r)
    (ha : ShapeTruncated L a) (hb : ShapeTruncated L b) :
    signaturePositive (joinSignature r a b) = a := by
  funext i
  by_cases hi : i < r
  · simp only [signaturePositive, dif_pos hi, joinSignature]
    by_cases h : L ≤ i
    · rw [ha i h]
      omega
    · have hr : L ≤ (⟨i, hi⟩ : Fin r).rev.val := by
        simp only [Fin.val_rev]
        omega
      rw [hb _ hr]
      omega
  · simp [signaturePositive, hi, ha i (by omega : L ≤ i)]

theorem signatureNegative_join {r L : ℕ} {a b : Shape} (hR : 2 * L ≤ r)
    (ha : ShapeTruncated L a) (hb : ShapeTruncated L b) :
    signatureNegative (joinSignature r a b) = b := by
  funext i
  by_cases hi : i < r
  · simp only [signatureNegative, dif_pos hi, joinSignature, Fin.rev_rev]
    by_cases h : L ≤ i
    · have h₀ : b (⟨i,hi⟩ : Fin r).val = 0 := hb i h
      rw [h₀]
      omega
    · have hr : L ≤ (⟨i, hi⟩ : Fin r).rev.val := by
        simp only [Fin.val_rev]
        omega
      rw [ha _ hr]
      omega
  · simp [signatureNegative, hi, hb i (by omega : L ≤ i)]

end SixVertexJams.GeometricLPP
