import SixVertexJams.SchurSignedSplit
import SixVertexJams.GeometricStripDeterminant

/-!
# Determinant weights and observed particles of a padded signed boundary
-/

namespace SixVertexJams.GeometricLPP

open Matrix
open scoped Classical

noncomputable section

def signatureParticles {r : ℕ} (s : Signature r) (i : Fin r) : ℤ := s i - i.val

theorem SignatureInterlaces.outer_antitone {r : ℕ} {s t : Signature r}
    (h : SignatureInterlaces s t) : Antitone s := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r => exact Fin.antitone_iff_succ_le.mpr fun i =>
    (h.2 i.castSucc i.succ rfl).trans (h.1 i.castSucc)

theorem SignatureInterlaces.inner_antitone {r : ℕ} {s t : Signature r}
    (h : SignatureInterlaces s t) : Antitone t := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r => exact Fin.antitone_iff_succ_le.mpr fun i =>
    (h.1 i.succ).trans (h.2 i.castSucc i.succ rfl)

theorem strictAnti_signatureParticles {r : ℕ} {s : Signature r} (h : Antitone s) :
    StrictAnti (signatureParticles s) := by
  intro i j hij
  have he := h hij.le
  have ht : i.val < j.val := hij
  unfold signatureParticles
  omega

theorem signatureStrip_iff_particles {r : ℕ} {s t : Signature r} (ht : Antitone t) :
    ParticleStrip (signatureParticles s) (signatureParticles t) ↔ SignatureInterlaces t s := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h₁ := (h i).1
      unfold signatureParticles at h₁
      omega
    · have h₁ := (h i).2 j (show i.val < j.val by omega)
      unfold signatureParticles at h₁
      omega
  · intro h i
    have h₁ := h.1 i
    refine ⟨?_, ?_⟩
    · unfold signatureParticles
      omega
    · intro j hij
      have h₂ : i.val + 1 ≤ j.val := hij
      let k : Fin r := ⟨i.val + 1, (Nat.lt_of_le_of_lt h₂ j.isLt)⟩
      have h₃ : k ≤ j := h₂
      have h₄ := (ht h₃).trans (h.2 i k rfl)
      unfold signatureParticles
      omega

theorem det_geometricStripKernel_signed {r : ℕ} {a : ℝ} (ha : a ≠ 0)
    {s t : Signature r} (hs : Antitone s) (ht : Antitone t) :
    (Matrix.of fun i j => geometricStripKernel a (signatureParticles s i) (signatureParticles t j)).det =
    if SignatureInterlaces t s then a ^ ((∑ i, t i) - ∑ i, s i) else 0 := by
  rw [det_geometricStripKernel ha _ _ (strictAnti_signatureParticles hs).antitone
    (strictAnti_signatureParticles ht).antitone, signatureStrip_iff_particles ht]
  split_ifs
  · congr 1
    simp only [signatureParticles, Finset.sum_sub_distrib]
    omega
  · rfl

private theorem sum_joinSignature (r : ℕ) (s t : Shape) :
    (∑ i, joinSignature r s t i) = (shapePrefixSize s r : ℤ) - (shapePrefixSize t r : ℤ) := by
  simp only [joinSignature, Finset.sum_sub_distrib, shapePrefixSize, Nat.cast_sum]
  rw [show (∑ i : Fin r, (t i.rev.val : ℤ)) = ∑ i : Fin r, (t i.val : ℤ)
      from Equiv.sum_comp Fin.revPerm (fun i : Fin r => (t i.val : ℤ)),
    Fin.sum_univ_eq_sum_range (fun i => (s i : ℤ)),
    Fin.sum_univ_eq_sum_range (fun i => (t i : ℤ))]

private theorem det_geometricStripKernel_join {r : ℕ} {a : ℝ} (ha : a ≠ 0)
    {s t u v : Shape} (h₁ : ShapeInterlaces t s) (h₂ : ShapeInterlaces u v) :
    (Matrix.of fun i j => geometricStripKernel a (signatureParticles (joinSignature r s u) i)
      (signatureParticles (joinSignature r t v) j)).det =
        a ^ (stripSize r true s t + stripSize r true v u) := by
  have h := joinSignature_interlaces (r := r) h₁ h₂
  rw [det_geometricStripKernel_signed ha h.inner_antitone h.outer_antitone, if_pos h,
    sum_joinSignature, sum_joinSignature]
  have hT := h₁.prefixSize_le r
  have hU := h₂.prefixSize_le r
  have e : ((shapePrefixSize t r : ℤ) - (shapePrefixSize v r : ℤ)) -
        ((shapePrefixSize s r : ℤ) - (shapePrefixSize u r : ℤ)) =
      ((stripSize r true s t + stripSize r true v u : ℕ) : ℤ) := by
    simp only [stripSize, if_true, Nat.cast_add, Int.ofNat_sub hT, Int.ofNat_sub hU]
    omega
  rw [e, zpow_natCast]

def signatureKernelProduct (a : ℝ) {r : ℕ} :
    {word : List Bool} → {left right : Signature r} → SignatureBoundary r word left right → ℝ
  | [], _, _, _ => 1
  | true :: _, left, _, s =>
      (Matrix.of fun i j => geometricStripKernel a (signatureParticles left i)
        (signatureParticles s.1.val j)).det * signatureKernelProduct a s.2
  | false :: _, left, _, s =>
      (Matrix.of fun i j => geometricStripKernel a (signatureParticles s.1.val i)
        (signatureParticles left j)).det * signatureKernelProduct a s.2

theorem signatureKernelProduct_join {r : ℕ} {a : ℝ} (ha : a ≠ 0)
    {word : List Bool} {s s' t t' : Shape}
    (x : ShapeBoundary word s s') (y : ShapeBoundary (word.map not) t t') :
    signatureKernelProduct a (shapeBoundaryJoin r x y) =
      a ^ (boundaryStripSize r x + boundaryStripSize r y) := by
  induction word generalizing s t with
  | nil => simp [signatureKernelProduct, boundaryStripSize]
  | cons b word ih =>
    obtain ⟨⟨x₁, hx₁⟩, x⟩ := x
    obtain ⟨⟨y₁, hy₁⟩, y⟩ := y
    cases b
    · change (Matrix.of fun i j => geometricStripKernel a (signatureParticles (joinSignature r x₁ y₁) i)
          (signatureParticles (joinSignature r s t) j)).det *
          signatureKernelProduct a (shapeBoundaryJoin r x y) =
        a ^ ((stripSize r false s x₁ + boundaryStripSize r x) +
          (stripSize r true t y₁ + boundaryStripSize r y))
      have h := det_geometricStripKernel_join (r := r) ha
        (s := x₁) (t := s) (u := y₁) (v := t) hx₁ hy₁
      rw [h, ih x y, ← pow_add]
      congr 1
      simp only [stripSize, if_true, Bool.false_eq_true, if_false]
      omega
    · change (Matrix.of fun i j => geometricStripKernel a (signatureParticles (joinSignature r s t) i)
          (signatureParticles (joinSignature r x₁ y₁) j)).det *
          signatureKernelProduct a (shapeBoundaryJoin r x y) =
        a ^ ((stripSize r true s x₁ + boundaryStripSize r x) +
          (stripSize r false t y₁ + boundaryStripSize r y))
      have h := det_geometricStripKernel_join (r := r) ha
        (s := s) (t := x₁) (u := t) (v := y₁) hx₁ hy₁
      rw [h, ih x y, ← pow_add]
      congr 1
      simp only [stripSize, if_true, Bool.false_eq_true, if_false]
      omega

/-- Actual occupancy at positive lattice sites depends only on the
positive part of the signed signature. -/
theorem signatureParticles_mem_iff_positive {r : ℕ} (s : Signature r) {x : ℤ} (hx : 0 < x) :
    (∃ i : Fin r, signatureParticles s i = x) ↔
      ∃ i : Fin r, shapeParticles (signaturePositive s) r i = x := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    unfold signatureParticles at hi
    simp only [shapeParticles, signaturePositive, dif_pos i.isLt, Fin.eta]
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simp only [shapeParticles, signaturePositive, dif_pos i.isLt, Fin.eta] at hi
    by_cases hs : 0 ≤ s i
    · unfold signatureParticles
      omega
    · have hNat : (s i).toNat = 0 := by omega
      rw [hNat, Nat.cast_zero] at hi
      omega

end

end SixVertexJams.GeometricLPP
