import SixVertexJams.SchurGeometricPartition

/-!
# Mark factors depend only on the positive shape boundary
-/

namespace SixVertexJams.SchurProcess

open Matrix GeometricLPP
open scoped ENNReal

noncomputable section

def signatureBoundaryVisits {r : ℕ} (S : Finset (ℕ × ℤ)) (t : ℝ) :
    {word : List Bool} → {s e : Signature r} → ℕ → SignatureBoundary r word s e → ℝ≥0∞
  | [], _, _, _, _ => 1
  | _ :: _, _, _, d, path =>
      ENNReal.ofReal (signatureVisitFactor S t (d+1) path.1.val) *
        signatureBoundaryVisits S t (d+1) path.2

def shapeBoundaryVisits (r : ℕ) (S : Finset (ℕ × ℤ)) (t : ℝ) :
    {word : List Bool} → {s e : Shape} → ℕ → ShapeBoundary word s e → ℝ≥0∞
  | [], _, _, _, _ => 1
  | _ :: _, _, _, d, path =>
      ENNReal.ofReal (∏ i : Fin r, if (d+1, shapeParticles path.1.val r i) ∈ S then 1+t else 1) *
        shapeBoundaryVisits r S t (d+1) path.2

private theorem signatureStepMatrix_det_nonneg {r : ℕ} {a : ℝ} (ha : 0 < a)
    {b : Bool} {s t : Signature r} (h : SignatureEdge b s t) :
    0 ≤ (signatureStepMatrix a b s t).det := by
  cases b
  · have h' : SignatureInterlaces s t := h
    let M := Matrix.of fun (i j : Fin r) => geometricStripKernel a
      (signatureParticles t i) (signatureParticles s j)
    change 0 ≤ Mᵀ.det
    rw [Matrix.det_transpose, det_geometricStripKernel_signed ha.ne' h'.inner_antitone h'.outer_antitone,
      if_pos h']
    exact (zpow_pos ha _).le
  · have h' : SignatureInterlaces t s := h
    change 0 ≤ (Matrix.of fun i j => geometricStripKernel a (signatureParticles s i)
      (signatureParticles t j)).det
    rw [det_geometricStripKernel_signed ha.ne' h'.inner_antitone h'.outer_antitone, if_pos h']
    exact (zpow_pos ha _).le

private theorem signatureKernelProduct_nonneg {r : ℕ} {a : ℝ} (ha : 0 < a)
    {word : List Bool} {s e : Signature r} (p : SignatureBoundary r word s e) :
    0 ≤ signatureKernelProduct a p := by
  induction word generalizing s with
  | nil => exact zero_le_one
  | cons b word ih =>
    obtain ⟨⟨mid, hm⟩, p⟩ := p
    have h := signatureStepMatrix_det_nonneg ha hm
    cases b
    · let M := Matrix.of fun (i j : Fin r) => geometricStripKernel a
        (signatureParticles mid i) (signatureParticles s j)
      change 0 ≤ Mᵀ.det at h
      rw [Matrix.det_transpose] at h
      exact mul_nonneg h (ih p)
    · exact mul_nonneg h (ih p)

theorem signedMarkedWeight_eq_mul_visits {r : ℕ} {a : ℝ} (ha : 0 < a)
    (S : Finset (ℕ × ℤ)) (t : ℝ) {word : List Bool} {s e : Signature r}
    (d : ℕ) (p : SignatureBoundary r word s e) :
    signedMarkedWeight a S t d p =
      ENNReal.ofReal (signatureKernelProduct a p) * signatureBoundaryVisits S t d p := by
  induction word generalizing s d with
  | nil => simp [signedMarkedWeight, signatureKernelProduct, signatureBoundaryVisits]
  | cons b word ih =>
    obtain ⟨⟨mid, hm⟩, p⟩ := p
    let A := (signatureStepMatrix a b s mid).det
    let C := signatureVisitFactor S t (d+1) mid
    let D := signatureKernelProduct a p
    change ENNReal.ofReal (A*C) * signedMarkedWeight a S t (d+1) p =
      ENNReal.ofReal (signatureKernelProduct a (word := b :: word) ⟨⟨mid,hm⟩,p⟩) *
        (ENNReal.ofReal C * signatureBoundaryVisits S t (d+1) p)
    have hP : signatureKernelProduct a (word := b :: word) ⟨⟨mid,hm⟩,p⟩ = A * D := by
      cases b
      · let M := Matrix.of fun (i j : Fin r) => geometricStripKernel a
          (signatureParticles mid i) (signatureParticles s j)
        change M.det * D = Mᵀ.det * D
        rw [Matrix.det_transpose]
      · rfl
    have haN : 0 ≤ A := signatureStepMatrix_det_nonneg ha hm
    rw [ih, hP, ENNReal.ofReal_mul haN, ENNReal.ofReal_mul haN]
    ac_rfl

private theorem signatureVisitFactor_join_eq {r L : ℕ} (hr : 2*L ≤ r)
    (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, 0 < p.2) (t : ℝ) (d : ℕ)
    (s u : Shape) (hs : ShapeTruncated L s) (hu : ShapeTruncated L u) :
    signatureVisitFactor S t d (joinSignature r s u) =
      ∏ i : Fin r, if (d, shapeParticles s r i) ∈ S then 1+t else 1 := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : L ≤ i.val
  · have hA : (d, signatureParticles (joinSignature r s u) i) ∉ S := by
      intro h
      have h' := hS _ h
      change 0 < (s i.val : ℤ) - (u i.rev.val : ℤ) - (i.val : ℤ) at h'
      rw [hs _ hi, Nat.cast_zero] at h'
      omega
    have hB : (d, shapeParticles s r i) ∉ S := by
      intro h
      have h' := hS _ h
      change 0 < (s i.val : ℤ) - (i.val : ℤ) at h'
      rw [hs _ hi, Nat.cast_zero] at h'
      omega
    rw [if_neg hA, if_neg hB]
  · have hU : L ≤ i.rev.val := by
      simp only [Fin.val_rev]
      have hi' := i.isLt
      omega
    have he : signatureParticles (joinSignature r s u) i = shapeParticles s r i := by
      unfold signatureParticles joinSignature shapeParticles
      rw [hu _ hU]
      simp
    rw [he]

theorem signatureBoundaryVisits_join_eq {r L : ℕ} (hr : 2*L ≤ r)
    (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, 0 < p.2) (t : ℝ)
    {word : List Bool} {s s' u u' : Shape} (d : ℕ)
    (x : ShapeBoundary word s s') (y : ShapeBoundary (word.map not) u u')
    (hx : ∀ p ∈ shapeBoundaryVertices x, ShapeTruncated L p)
    (hy : ∀ p ∈ shapeBoundaryVertices y, ShapeTruncated L p) :
    signatureBoundaryVisits S t d (shapeBoundaryJoin r x y) = shapeBoundaryVisits r S t d x := by
  induction word generalizing s u d with
  | nil => rfl
  | cons b word ih =>
    obtain ⟨⟨a,ha⟩, x⟩ := x
    obtain ⟨⟨c,hc⟩, y⟩ := y
    change ∀ p ∈ s :: shapeBoundaryVertices x, ShapeTruncated L p at hx
    change ∀ p ∈ u :: shapeBoundaryVertices y, ShapeTruncated L p at hy
    have hhead {word : List Bool} {left right : Shape} (p : ShapeBoundary word left right) :
        left ∈ shapeBoundaryVertices p := by
      cases word <;> simp [shapeBoundaryVertices]
    change ENNReal.ofReal (signatureVisitFactor S t (d+1) (joinSignature r a c)) *
      signatureBoundaryVisits S t (d+1) (shapeBoundaryJoin r x y) =
        ENNReal.ofReal (∏ i : Fin r, if (d+1, shapeParticles a r i) ∈ S then 1+t else 1) *
          shapeBoundaryVisits r S t (d+1) x
    rw [signatureVisitFactor_join_eq hr S hS t (d+1) a c
      (hx _ (List.mem_cons_of_mem _ (hhead x))) (hy _ (List.mem_cons_of_mem _ (hhead y))),
      ih _ x y (fun p hp => hx _ (List.mem_cons_of_mem _ hp))
        (fun p hp => hy _ (List.mem_cons_of_mem _ hp))]

theorem signedMarkedWeight_join {r : ℕ} {a : ℝ} (ha : 0 < a) {word : List Bool}
    (hr : 2*word.length ≤ r) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, 0 < p.2)
    (t : ℝ) (x : ShapeBoundary word zeroShape zeroShape)
    (y : ShapeBoundary (word.map not) zeroShape zeroShape) :
    signedMarkedWeight a S t 0 (shapeBoundaryJoin r x y) =
      ENNReal.ofReal (a ^ boundaryStripSize r x) * ENNReal.ofReal (a ^ boundaryStripSize r y) *
        shapeBoundaryVisits r S t 0 x := by
  have hx : ∀ p ∈ shapeBoundaryVertices x, ShapeTruncated word.length p :=
    fun _ => shapeBoundaryVertices_truncated x (zeroShape_truncated 0) (by simp)
  have hy : ∀ p ∈ shapeBoundaryVertices y, ShapeTruncated word.length p :=
    fun _ => shapeBoundaryVertices_truncated y (zeroShape_truncated 0) (by simp)
  rw [signedMarkedWeight_eq_mul_visits ha, signatureKernelProduct_join ha.ne',
    signatureBoundaryVisits_join_eq hr S hS t 0 x y hx hy, pow_add,
    ENNReal.ofReal_mul (pow_nonneg ha.le _)]

end

end SixVertexJams.SchurProcess
