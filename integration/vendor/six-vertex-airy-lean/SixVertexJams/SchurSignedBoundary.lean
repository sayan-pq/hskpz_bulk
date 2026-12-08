import SixVertexJams.SchurSignatures
import SixVertexJams.TropicalRSKLaw

/-!
# Positive and negative shape chains of a signed particle boundary
-/

namespace SixVertexJams.GeometricLPP

def SignatureEdge {r : ℕ} (b : Bool) (s t : Signature r) : Prop :=
  if b then SignatureInterlaces t s else SignatureInterlaces s t

def SignatureBoundary (r : ℕ) : List Bool → Signature r → Signature r → Type
  | [], s, t => PLift (s = t)
  | b :: rest, s, t => Σ mid : {mid : Signature r // SignatureEdge b s mid},
      SignatureBoundary r rest mid.val t

def emptySignature (r : ℕ) : Signature r := fun _ => 0

theorem signaturePositive_empty (r : ℕ) : signaturePositive (emptySignature r) = zeroShape := by
  funext i
  by_cases hi : i < r <;> simp [signaturePositive, emptySignature, zeroShape, hi]

theorem signatureNegative_empty (r : ℕ) : signatureNegative (emptySignature r) = zeroShape := by
  funext i
  by_cases hi : i < r <;> simp [signatureNegative, emptySignature, zeroShape, hi]

@[simp] theorem joinSignature_empty (r : ℕ) :
    joinSignature r zeroShape zeroShape = emptySignature r := rfl

theorem SignatureEdge.positive {r : ℕ} {b : Bool} {s t : Signature r} (h : SignatureEdge b s t) :
    BoundaryEdge b (signaturePositive s) (signaturePositive t) := by
  cases b
  · exact signaturePositive_interlaces h
  · exact signaturePositive_interlaces h

theorem SignatureEdge.negative {r : ℕ} {b : Bool} {s t : Signature r} (h : SignatureEdge b s t) :
    BoundaryEdge (!b) (signatureNegative s) (signatureNegative t) := by
  cases b
  · exact signatureNegative_interlaces h
  · exact signatureNegative_interlaces h

theorem BoundaryEdge.join {r : ℕ} {b : Bool} {a a' c c' : Shape}
    (h₁ : BoundaryEdge b a a') (h₂ : BoundaryEdge (!b) c c') :
    SignatureEdge b (joinSignature r a c) (joinSignature r a' c') := by
  cases b
  · exact joinSignature_interlaces h₁ h₂
  · exact joinSignature_interlaces h₁ h₂

def SignatureBoundary.positive {r : ℕ} :
    {word : List Bool} → {left right : Signature r} → SignatureBoundary r word left right →
      ShapeBoundary word (signaturePositive left) (signaturePositive right)
  | [], _, _, s => ⟨congrArg signaturePositive s.down⟩
  | _ :: _, _, _, s => ⟨⟨signaturePositive s.1.val, s.1.property.positive⟩, s.2.positive⟩

def SignatureBoundary.negative {r : ℕ} :
    {word : List Bool} → {left right : Signature r} → SignatureBoundary r word left right →
      ShapeBoundary (word.map not) (signatureNegative left) (signatureNegative right)
  | [], _, _, s => ⟨congrArg signatureNegative s.down⟩
  | _ :: _, _, _, s => ⟨⟨signatureNegative s.1.val, s.1.property.negative⟩, s.2.negative⟩

def shapeBoundaryJoin (r : ℕ) : {word : List Bool} → {a a' c c' : Shape} →
    (s : ShapeBoundary word a a') → (t : ShapeBoundary (word.map not) c c') →
      SignatureBoundary r word (joinSignature r a c) (joinSignature r a' c')
  | [], _, _, _, _, s, t => ⟨congrArg₂ (joinSignature r) s.down t.down⟩
  | _ :: _, _, _, _, _, s, t =>
      ⟨⟨joinSignature r s.1.val t.1.val, s.1.property.join t.1.property⟩,
        shapeBoundaryJoin r s.2 t.2⟩

/-- All shapes visited by a typed boundary, including its two endpoints. -/
def shapeBoundaryVertices :
    {word : List Bool} → {left right : Shape} → ShapeBoundary word left right → List Shape
  | [], left, _, _ => [left]
  | _ :: _, left, _, s => left :: shapeBoundaryVertices s.2

def signatureBoundaryVertices {r : ℕ} :
    {word : List Bool} → {left right : Signature r} →
      SignatureBoundary r word left right → List (Signature r)
  | [], left, _, _ => [left]
  | _ :: _, left, _, s => left :: signatureBoundaryVertices s.2

theorem shapeBoundaryVertices_injective {word : List Bool} {left right : Shape} :
    Function.Injective (shapeBoundaryVertices (word := word) (left := left) (right := right)) := by
  induction word generalizing left with
  | nil =>
    rintro ⟨h₁⟩ ⟨h₂⟩ _
    rfl
  | cons b rest ih =>
    rintro ⟨⟨a,ha⟩,s⟩ ⟨⟨c,hc⟩,t⟩ h
    have ht : shapeBoundaryVertices s = shapeBoundaryVertices t := (List.cons.inj h).2
    have he : a = c := by
      cases rest <;> exact (List.cons.inj ht).1
    subst c
    congr
    exact ih ht

theorem signatureBoundaryVertices_injective {r : ℕ} {word : List Bool} {left right : Signature r} :
    Function.Injective (signatureBoundaryVertices (word := word) (left := left) (right := right)) := by
  induction word generalizing left with
  | nil =>
    rintro ⟨h₁⟩ ⟨h₂⟩ _
    rfl
  | cons b rest ih =>
    rintro ⟨⟨a,ha⟩,s⟩ ⟨⟨c,hc⟩,t⟩ h
    have ht : signatureBoundaryVertices s = signatureBoundaryVertices t := (List.cons.inj h).2
    have he : a = c := by
      cases rest <;> exact (List.cons.inj ht).1
    subst c
    congr
    exact ih ht

theorem signatureBoundaryVertices_positive {r : ℕ} {word : List Bool}
    {left right : Signature r} (s : SignatureBoundary r word left right) :
    shapeBoundaryVertices s.positive = (signatureBoundaryVertices s).map signaturePositive := by
  induction word generalizing left with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨a,s⟩ := s
    change _ :: shapeBoundaryVertices s.positive = _ :: _
    rw [ih]

theorem signatureBoundaryVertices_negative {r : ℕ} {word : List Bool}
    {left right : Signature r} (s : SignatureBoundary r word left right) :
    shapeBoundaryVertices s.negative = (signatureBoundaryVertices s).map signatureNegative := by
  induction word generalizing left with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨a,s⟩ := s
    change _ :: shapeBoundaryVertices s.negative = _ :: _
    rw [ih]

theorem signatureBoundaryVertices_join {r : ℕ} {word : List Bool} {a a' c c' : Shape}
    (s : ShapeBoundary word a a') (t : ShapeBoundary (word.map not) c c') :
    signatureBoundaryVertices (shapeBoundaryJoin r s t) =
      List.zipWith (joinSignature r) (shapeBoundaryVertices s) (shapeBoundaryVertices t) := by
  induction word generalizing a c with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨a,s⟩ := s
    obtain ⟨c,t⟩ := t
    change _ :: signatureBoundaryVertices (shapeBoundaryJoin r s t) = _ :: _
    rw [ih]

theorem shapeBoundaryVertices_truncated {word : List Bool} {left right : Shape} {L B : ℕ}
    (s : ShapeBoundary word left right) (hl : ShapeTruncated L left)
    (hB : L + word.length ≤ B) {x : Shape} (hx : x ∈ shapeBoundaryVertices s) : ShapeTruncated B x := by
  induction word generalizing left L with
  | nil =>
    have he : x = left := List.mem_singleton.mp hx
    subst x
    exact hl.mono (by simpa using hB)
  | cons b rest ih =>
    obtain ⟨⟨mid,hm⟩,s⟩ := s
    change x ∈ left :: shapeBoundaryVertices s at hx
    have h₁ : L ≤ B := by omega
    have h₂ : L + 1 + rest.length ≤ B := by simp only [List.length_cons] at hB; omega
    rcases List.mem_cons.mp hx with e | hx
    · subst x
      exact hl.mono h₁
    · exact ih s (hm.truncated_right hl) h₂ hx

end SixVertexJams.GeometricLPP
