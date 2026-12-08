import SixVertexJams.SchurGeometricTransition
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Marked geometric partition determinants as sums over signed boundaries
-/

namespace SixVertexJams.SchurProcess

open Matrix GeometricLPP
open scoped Classical ENNReal

noncomputable section

def signatureStepMatrix {r : ℕ} (a : ℝ) (b : Bool) (s t : Signature r) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => if b then geometricStripKernel a (signatureParticles s i) (signatureParticles t j)
    else geometricStripKernel a (signatureParticles t j) (signatureParticles s i)

/-- The factor contributed by the marks in one signature. -/
def signatureVisitFactor {r : ℕ} (S : Finset (ℕ × ℤ)) (t : ℝ) (d : ℕ) (s : Signature r) : ℝ :=
  ∏ i, if (d, signatureParticles s i) ∈ S then 1+t else 1

/-- Product of geometric transition determinants and marked visit factors. -/
def signedMarkedWeight {r : ℕ} (a : ℝ) (S : Finset (ℕ × ℤ)) (t : ℝ) :
    {word : List Bool} → {s e : Signature r} → ℕ → SignatureBoundary r word s e → ℝ≥0∞
  | [], _, _, _, _ => 1
  | b :: _, s, _, d, path =>
      ENNReal.ofReal ((signatureStepMatrix a b s path.1.val).det * signatureVisitFactor S t (d+1) path.1.val) *
        signedMarkedWeight a S t (d+1) path.2

private theorem signatureEdge_right_antitone {r : ℕ} {b : Bool} {s e : Signature r}
    (h : SignatureEdge b s e) : Antitone e := by
  cases b
  · exact SignatureInterlaces.inner_antitone h
  · exact SignatureInterlaces.outer_antitone h

private theorem det_latticeIdentity_ordered {r : ℕ} (x y : OrderedLatticeTuple r) :
    (Matrix.of fun i j => latticeIdentity (x.val i) (y.val j)).det = if x = y then 1 else 0 := by
  by_cases he : x = y
  · subst y
    rw [if_pos rfl]
    have hmat : (Matrix.of fun i j => latticeIdentity (x.val i) (x.val j)) =
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j
      change (if x.val j = x.val i then 1 else 0) = _
      rw [Matrix.one_apply, if_congr (x.property.injective.eq_iff.trans eq_comm) rfl rfl]
    rw [hmat, Matrix.det_one]
  · rw [if_neg he]
    have hrow : ∃ i, ∀ j, y.val j ≠ x.val i := by
      by_contra! h
      choose m hm using h
      have hinj : Function.Injective m := fun i j h => x.property.injective (by
        rw [← hm i, ← hm j, h])
      have hsurj := Finite.surjective_of_injective hinj
      have hRange : Set.range x.val = Set.range y.val := by
        ext z
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨m i, hm i⟩
        · rintro ⟨j,rfl⟩
          obtain ⟨i,hi⟩ := hsurj j
          exact ⟨i, by rw [← hi, hm]⟩
      exact he (Subtype.ext ((x.property.range_inj y.property).mp hRange))
    obtain ⟨i,hi⟩ := hrow
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => if_neg (hi j)

private theorem step_matrix_of_signed {r : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (b : Bool) (x y : OrderedLatticeTuple r) :
    (Matrix.of fun i j => geometricStepTransfer a ha ha' b (x.val i) (y.val j)).det =
      (signatureStepMatrix a b (orderedTupleSignature x) (orderedTupleSignature y)).det := by
  let K := Matrix.of fun (i j : Fin r) => geometricStepTransfer a ha ha' b (x.val i) (y.val j)
  change K.det = _
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm K]
  congr 1
  ext i j
  have hX : x.val i.rev = signatureParticles (orderedTupleSignature x) i := by
    simp [signatureParticles, orderedTupleSignature]
  have hY : y.val j.rev = signatureParticles (orderedTupleSignature y) j := by
    simp [signatureParticles, orderedTupleSignature]
  change geometricStepTransfer a ha ha' b (x.val i.rev) (y.val j.rev) = _
  rw [hX, hY]
  cases b <;> rfl

theorem det_geometricMarkedStep {r : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ)) (t : ℝ) (ht : -1 ≤ t)
    (s : ℕ) (b : Bool) (hP : P s = geometricStepTransfer a ha ha' b)
    (x y : OrderedLatticeTuple r) :
    (Matrix.of fun i j => latticeMarkedSteps P S t ht s (x.val i) (y.val j)).det =
      (signatureStepMatrix a b (orderedTupleSignature x) (orderedTupleSignature y)).det *
        signatureVisitFactor S t (s+1) (orderedTupleSignature y) := by
  let η (j : Fin r) : ℝ := if (s+1,y.val j) ∈ S then 1+t else 1
  change (Matrix.of fun i j => P s (x.val i) (y.val j) * η j).det = _
  have hmul : (Matrix.of fun i j => P s (x.val i) (y.val j) * η j) =
      Matrix.of fun i j => η j * P s (x.val i) (y.val j) := by
    ext i j
    exact mul_comm _ _
  have he := Matrix.det_mul_row η (Matrix.of fun i j => P s (x.val i) (y.val j))
  change (Matrix.of fun i j => η j * P s (x.val i) (y.val j)).det = _ at he
  rw [hmul, he, hP,
    step_matrix_of_signed ha ha' b x y, mul_comm (∏ i, η i)]
  congr 1
  have h := Equiv.prod_comp (Fin.revPerm (n := r)) η
  change (∏ i, η i) = _
  rw [← h]
  apply Finset.prod_congr rfl
  intro i _
  simp [η, signatureParticles, signatureVisitFactor, orderedTupleSignature]

private theorem det_geometricMarkedStep_nonneg {r : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ)) (t : ℝ) (ht : -1 ≤ t)
    (s : ℕ) (b : Bool) (hP : P s = geometricStepTransfer a ha ha' b)
    (x y : OrderedLatticeTuple r) :
    0 ≤ (Matrix.of fun i j => latticeMarkedSteps P S t ht s (x.val i) (y.val j)).det := by
  rw [det_geometricMarkedStep ha ha' P S t ht s b hP, ← step_matrix_of_signed ha ha' b x y]
  apply mul_nonneg (det_geometricStepTransfer_nonneg ha ha' b x y)
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

/-- The marked transmission determinant is nonnegative and equals the
sum over signed boundaries with these endpoints. -/
theorem ofReal_det_latticeInterval_eq_tsum_signed {r : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ)) (t : ℝ) (ht : -1 ≤ t)
    (d : ℕ) (word : List Bool)
    (hP : ∀ i : Fin word.length, P (d+i.val) = geometricStepTransfer a ha ha' word[i.val])
    (x y : OrderedLatticeTuple r) :
    let A := Matrix.of fun i j =>
      latticeTransferInterval (latticeMarkedSteps P S t ht) d word.length (x.val i) (y.val j)
    0 ≤ A.det ∧ ENNReal.ofReal A.det =
      ∑' p : SignatureBoundary r word (orderedTupleSignature x) (orderedTupleSignature y),
        signedMarkedWeight a S t d p := by
  induction word generalizing d x with
  | nil =>
    simp only [List.length_nil, latticeTransferInterval, det_latticeIdentity_ordered]
    by_cases h : x = y
    · subst y
      rw [tsum_eq_single ⟨rfl⟩]
      · simp [signedMarkedWeight]
      · intro z hz
        exact (hz (by cases z; rfl)).elim
    · simp only [if_neg h, le_rfl, true_and, ENNReal.ofReal_zero]
      haveI : IsEmpty (SignatureBoundary r [] (orderedTupleSignature x) (orderedTupleSignature y)) :=
        ⟨fun p => by
          have he := p.down
          have hx := signatureOrdered_orderedTupleSignature x
          have hy := signatureOrdered_orderedTupleSignature y
          exact h (by rw [← hx, ← hy]; congr)⟩
      rw [tsum_empty]
  | cons b word ih =>
    let A := latticeMarkedSteps P S t ht d
    let B := latticeTransferInterval (latticeMarkedSteps P S t ht) (d+1) word.length
    let F (z : OrderedLatticeTuple r) :=
      (Matrix.of fun i j => A (x.val i) (z.val j)).det
    let G (z : OrderedLatticeTuple r) :=
      (Matrix.of fun i j => B (z.val i) (y.val j)).det
    have hhead : P d = geometricStepTransfer a ha ha' b := by
      simpa using hP ⟨0, by simp⟩
    have htail (i : Fin word.length) :
        P (d+1+i.val) = geometricStepTransfer a ha ha' word[i.val] := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hP i.succ
    have hF (z) : 0 ≤ F z := det_geometricMarkedStep_nonneg ha ha' P S t ht d b hhead x z
    have hG (z) := ih (d+1) htail z
    let C := Matrix.of fun i j => A.compose B (x.val i) (y.val j)
    change 0 ≤ C.det ∧ ENNReal.ofReal C.det = _
    unfold C
    rw [LatticeTransfer.det_compose_eq_tsum]
    change (0 ≤ ∑' z, F z * G z) ∧ ENNReal.ofReal (∑' z, F z * G z) = _
    have hn (z : OrderedLatticeTuple r) : 0 ≤ F z * G z := mul_nonneg (hF z) (hG z).1
    refine ⟨tsum_nonneg hn, ?_⟩
    have hsum : Summable (fun z => F z * G z) :=
      (LatticeTransfer.summable_det_compose_terms A B x.val y.val).of_norm
    rw [ENNReal.ofReal_tsum_of_nonneg hn hsum]
    let V : Set (OrderedLatticeTuple r) := {z | SignatureEdge b (orderedTupleSignature x) (orderedTupleSignature z)}
    have hZero (z : OrderedLatticeTuple r) (hz : z ∉ V) : F z = 0 := by
      unfold F A
      rw [det_geometricMarkedStep ha ha' P S t ht d b hhead x z, ← step_matrix_of_signed ha ha' b x z,
        det_geometricStepTransfer_eq]
      change (if SignatureEdge b (orderedTupleSignature x) (orderedTupleSignature z) then _ else 0) * _ = 0
      exact (if_neg hz).symm ▸ zero_mul _
    rw [← tsum_subtype_eq_of_support_subset (s := V) (fun z hz => by
      by_contra h'
      exact hz (by
        change ENNReal.ofReal (F z * G z) = 0
        rw [hZero z h', zero_mul, ENNReal.ofReal_zero]))]
    let E : V ≃ {u : Signature r // SignatureEdge b (orderedTupleSignature x) u} :=
      { toFun := fun z => ⟨orderedTupleSignature z.val, z.property⟩
        invFun := fun u => ⟨signatureOrdered u.val (signatureEdge_right_antitone u.property), by
          change SignatureEdge b (orderedTupleSignature x) (orderedTupleSignature (signatureOrdered _ _))
          rw [orderedTupleSignature_signatureOrdered]
          exact u.property⟩
        left_inv := fun z => Subtype.ext (signatureOrdered_orderedTupleSignature z.val)
        right_inv := fun u => Subtype.ext (orderedTupleSignature_signatureOrdered u.val
          (signatureEdge_right_antitone u.property)) }
    change _ = ∑' p : (Σ u : {u : Signature r // SignatureEdge b (orderedTupleSignature x) u},
      SignatureBoundary r word u.val (orderedTupleSignature y)),
        ENNReal.ofReal ((signatureStepMatrix a b (orderedTupleSignature x) p.1.val).det *
          signatureVisitFactor S t (d+1) p.1.val) * signedMarkedWeight a S t (d+1) p.2
    rw [ENNReal.tsum_sigma', ← E.tsum_eq]
    apply tsum_congr
    intro z
    have hFirst : F z.val = (signatureStepMatrix a b (orderedTupleSignature x)
      (orderedTupleSignature z.val)).det *
        signatureVisitFactor S t (d+1) (orderedTupleSignature z.val) :=
      det_geometricMarkedStep ha ha' P S t ht d b hhead x z.val
    change ENNReal.ofReal (F z.val * G z.val) =
      ∑' p : SignatureBoundary r word (orderedTupleSignature z.val) (orderedTupleSignature y),
        ENNReal.ofReal ((signatureStepMatrix a b (orderedTupleSignature x) (orderedTupleSignature z.val)).det *
          signatureVisitFactor S t (d+1) (orderedTupleSignature z.val)) *
        signedMarkedWeight a S t (d+1) p
    rw [← hFirst, ENNReal.ofReal_mul (hF z.val), ENNReal.tsum_mul_left, (hG z.val).2]

end

end SixVertexJams.SchurProcess
