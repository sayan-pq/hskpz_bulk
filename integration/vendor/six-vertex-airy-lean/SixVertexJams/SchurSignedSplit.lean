import SixVertexJams.SchurSignedBoundary

/-!
# Exact two-ended splitting of a padded signature process

The geometric Schur determinant with unrestricted integer particles has
two vacuum ends. With enough padded ranks its positive boundary is the
last-passage boundary and its negative boundary follows the reversed
directions. The two boundaries determine the entire signature process.
-/

namespace SixVertexJams.GeometricLPP

private def rebaseShapeBoundary {word : List Bool} {s t s' t' : Shape}
    (hs : s = s') (ht : t = t') (z : ShapeBoundary word s t) :
    ShapeBoundary word s' t' := hs ▸ ht ▸ z

private theorem shapeBoundaryVertices_rebase {word : List Bool} {s t s' t' : Shape}
    (hs : s = s') (ht : t = t') (z : ShapeBoundary word s t) :
    shapeBoundaryVertices (rebaseShapeBoundary hs ht z) = shapeBoundaryVertices z := by
  subst s' t'
  rfl

def positiveZeroBoundary {r : ℕ} {word : List Bool}
    (s : SignatureBoundary r word (emptySignature r) (emptySignature r)) :
    ShapeBoundary word zeroShape zeroShape :=
  rebaseShapeBoundary (signaturePositive_empty r) (signaturePositive_empty r) s.positive

def negativeZeroBoundary {r : ℕ} {word : List Bool}
    (s : SignatureBoundary r word (emptySignature r) (emptySignature r)) :
    ShapeBoundary (word.map not) zeroShape zeroShape :=
  rebaseShapeBoundary (signatureNegative_empty r) (signatureNegative_empty r) s.negative

theorem shapeBoundaryVertices_positiveZeroBoundary {r : ℕ} {word : List Bool}
    (s : SignatureBoundary r word (emptySignature r) (emptySignature r)) :
    shapeBoundaryVertices (positiveZeroBoundary s) = (signatureBoundaryVertices s).map signaturePositive := by
  rw [positiveZeroBoundary, shapeBoundaryVertices_rebase, signatureBoundaryVertices_positive]

theorem shapeBoundaryVertices_negativeZeroBoundary {r : ℕ} {word : List Bool}
    (s : SignatureBoundary r word (emptySignature r) (emptySignature r)) :
    shapeBoundaryVertices (negativeZeroBoundary s) = (signatureBoundaryVertices s).map signatureNegative := by
  rw [negativeZeroBoundary, shapeBoundaryVertices_rebase, signatureBoundaryVertices_negative]

private theorem shapeBoundaryVertices_length {word : List Bool} {x y : Shape} (s : ShapeBoundary word x y) :
    (shapeBoundaryVertices s).length = word.length + 1 := by
  induction word generalizing x with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨m,s⟩ := s
    change (shapeBoundaryVertices s).length + 1 = rest.length + 1 + 1
    rw [ih]

private theorem zipWith_join_parts {r : ℕ} (s : List (Signature r)) :
    List.zipWith (joinSignature r) (s.map signaturePositive) (s.map signatureNegative) = s := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, joinSignature_parts, ih]

private theorem map_zipWith_positive {r L : ℕ} (hr : 2 * L ≤ r) (s t : List Shape)
    (h : s.length = t.length) (hs : ∀ a ∈ s, ShapeTruncated L a)
    (ht : ∀ b ∈ t, ShapeTruncated L b) :
    (List.zipWith (joinSignature r) s t).map signaturePositive = s := by
  induction s generalizing t with
  | nil => rfl
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      rw [signaturePositive_join hr (hs a (List.mem_cons_self ..)) (ht b (List.mem_cons_self ..)),
        ih t (by simpa using h) (fun a ha => hs a (List.mem_cons_of_mem _ ha))
          (fun b hb => ht b (List.mem_cons_of_mem _ hb))]

private theorem map_zipWith_negative {r L : ℕ} (hr : 2 * L ≤ r) (s t : List Shape)
    (h : s.length = t.length) (hs : ∀ a ∈ s, ShapeTruncated L a)
    (ht : ∀ b ∈ t, ShapeTruncated L b) :
    (List.zipWith (joinSignature r) s t).map signatureNegative = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t => simp at h
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      rw [signatureNegative_join hr (hs a (List.mem_cons_self ..)) (ht b (List.mem_cons_self ..)),
        ih t (by simpa using h) (fun a ha => hs a (List.mem_cons_of_mem _ ha))
          (fun b hb => ht b (List.mem_cons_of_mem _ hb))]

/-- Every sufficiently padded zero-to-zero signature chain is the pair
of its upper positive boundary and its lower negative boundary. -/
def signedBoundarySplitEquiv {r : ℕ} {word : List Bool} (hr : 2 * word.length ≤ r) :
    SignatureBoundary r word (emptySignature r) (emptySignature r) ≃
      ShapeBoundary word zeroShape zeroShape × ShapeBoundary (word.map not) zeroShape zeroShape where
  toFun s := (positiveZeroBoundary s, negativeZeroBoundary s)
  invFun p := shapeBoundaryJoin r p.1 p.2
  left_inv s := by
    apply signatureBoundaryVertices_injective
    rw [signatureBoundaryVertices_join, shapeBoundaryVertices_positiveZeroBoundary,
      shapeBoundaryVertices_negativeZeroBoundary, zipWith_join_parts]
  right_inv p := by
    have hlen : (shapeBoundaryVertices p.1).length = (shapeBoundaryVertices p.2).length := by
      rw [shapeBoundaryVertices_length, shapeBoundaryVertices_length, List.length_map]
    have h₁ : ∀ a ∈ shapeBoundaryVertices p.1, ShapeTruncated word.length a :=
      fun _ => shapeBoundaryVertices_truncated p.1 (zeroShape_truncated 0) (by simp)
    have h₂ : ∀ b ∈ shapeBoundaryVertices p.2, ShapeTruncated word.length b :=
      fun _ => shapeBoundaryVertices_truncated p.2 (zeroShape_truncated 0) (by simp)
    apply Prod.ext
    · apply shapeBoundaryVertices_injective
      rw [shapeBoundaryVertices_positiveZeroBoundary, signatureBoundaryVertices_join,
        map_zipWith_positive hr _ _ hlen h₁ h₂]
    · apply shapeBoundaryVertices_injective
      rw [shapeBoundaryVertices_negativeZeroBoundary, signatureBoundaryVertices_join,
        map_zipWith_negative hr _ _ hlen h₁ h₂]

end SixVertexJams.GeometricLPP
