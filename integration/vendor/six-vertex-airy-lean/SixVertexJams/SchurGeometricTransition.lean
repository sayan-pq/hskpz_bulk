import SixVertexJams.SchurLatticeKernel

/-!
# Geometric one-step transfers and signed shape transitions
-/

namespace SixVertexJams.SchurProcess

open Matrix GeometricLPP
open scoped Classical

noncomputable section

private theorem geometricStripKernel_nonneg {a : ℝ} (ha : 0 < a) (x y : ℤ) :
    0 ≤ geometricStripKernel a x y := by
  unfold geometricStripKernel
  split_ifs
  · exact (zpow_pos ha _).le
  · exact le_rfl

private theorem summable_geometricStripKernel_zero {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Summable (geometricStripKernel a 0) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · apply (summable_geometric_of_lt_one ha.le ha').congr
    intro n
    simp [geometricStripKernel]
  · apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [geometricStripKernel]
    · have hneg : ¬ 0 ≤ -(n : ℤ) := by omega
      simp [geometricStripKernel, hneg, hn]

def geometricStepTransfer (a : ℝ) (ha : 0 < a) (ha' : a < 1) (dir : Bool) : LatticeTransfer where
  value x y := if dir then geometricStripKernel a x y else geometricStripKernel a y x
  nonneg x y := by
    cases dir <;> exact geometricStripKernel_nonneg ha _ _
  rowSummable x := by
    let e : ℤ ≃ ℤ := if dir then Equiv.subRight x else (Equiv.neg ℤ).trans (Equiv.addRight x)
    have h := e.summable_iff.mpr (summable_geometricStripKernel_zero ha ha')
    apply h.congr
    intro y
    cases dir <;> simp [e, geometricStripKernel, sub_eq_add_neg, add_comm]
  bound := ∑' y, geometricStripKernel a 0 y
  bound_nonneg := tsum_nonneg (geometricStripKernel_nonneg ha 0)
  rowBound x := by
    let e : ℤ ≃ ℤ := if dir then Equiv.subRight x else (Equiv.neg ℤ).trans (Equiv.addRight x)
    have h := e.tsum_eq (geometricStripKernel a 0)
    convert h.le using 1
    apply tsum_congr
    intro y
    cases dir <;> simp [e, geometricStripKernel, sub_eq_add_neg, add_comm]

/-- Recover the signed partition coordinates from increasing particles. -/
def orderedTupleSignature {r : ℕ} (x : OrderedLatticeTuple r) : Signature r :=
  fun i => x.val i.rev + i.val

theorem orderedTupleSignature_antitone {r : ℕ} (x : OrderedLatticeTuple r) :
    Antitone (orderedTupleSignature x) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have hrev : i.succ.rev < (i.castSucc).rev := (Fin.rev_lt_rev).mpr
      (show i.val < i.val + 1 by omega)
    have hx := x.property hrev
    change x.val i.succ.rev + ((i.val + 1 : ℕ) : ℤ) ≤ x.val i.castSucc.rev + (i.val : ℤ)
    omega

/-- Increasing particles of a signed partition. -/
def signatureOrdered {r : ℕ} (s : Signature r) (hs : Antitone s) : OrderedLatticeTuple r :=
  ⟨fun i => signatureParticles s i.rev, (strictAnti_signatureParticles hs).comp Fin.rev_strictAnti⟩

theorem orderedTupleSignature_signatureOrdered {r : ℕ} (s : Signature r) (hs : Antitone s) :
    orderedTupleSignature (signatureOrdered s hs) = s := by
  funext i
  change signatureParticles s i.rev.rev + (i.val : ℤ) = s i
  rw [Fin.rev_rev]
  simp [signatureParticles]

theorem signatureOrdered_orderedTupleSignature {r : ℕ} (x : OrderedLatticeTuple r) :
    signatureOrdered (orderedTupleSignature x) (orderedTupleSignature_antitone x) = x := by
  apply Subtype.ext
  funext i
  simp [signatureOrdered, orderedTupleSignature, signatureParticles]

theorem det_geometricStepTransfer_eq {r : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (dir : Bool) (x y : OrderedLatticeTuple r) :
    let s := orderedTupleSignature x
    let t := orderedTupleSignature y
    (Matrix.of fun i j => geometricStepTransfer a ha ha' dir (x.val i) (y.val j)).det =
      if SignatureEdge dir s t then
        if dir then a ^ ((∑ i, t i) - ∑ i, s i) else a ^ ((∑ i, s i) - ∑ i, t i)
      else 0 := by
  let s := orderedTupleSignature x
  let t := orderedTupleSignature y
  have hX (i : Fin r) : x.val i.rev = signatureParticles s i := by
    simp [signatureParticles, s, orderedTupleSignature]
  have hY (i : Fin r) : y.val i.rev = signatureParticles t i := by
    simp [signatureParticles, t, orderedTupleSignature]
  let K := Matrix.of fun (i j : Fin r) => geometricStepTransfer a ha ha' dir (x.val i) (y.val j)
  change K.det = _
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm K]
  change (Matrix.of fun (i j : Fin r) => geometricStepTransfer a ha ha' dir (x.val i.rev) (y.val j.rev)).det = _
  simp only [hX, hY]
  cases dir
  · change (Matrix.of fun i j => geometricStripKernel a (signatureParticles t j)
        (signatureParticles s i)).det =
      if SignatureInterlaces s t then a ^ ((∑ i, s i) - ∑ i, t i) else 0
    let M := Matrix.of fun (i j : Fin r) =>
      geometricStripKernel a (signatureParticles t i) (signatureParticles s j)
    change Mᵀ.det = _
    rw [Matrix.det_transpose]
    exact det_geometricStripKernel_signed ha.ne' (orderedTupleSignature_antitone y)
      (orderedTupleSignature_antitone x)
  · exact det_geometricStripKernel_signed ha.ne' (orderedTupleSignature_antitone x)
      (orderedTupleSignature_antitone y)

theorem det_geometricStepTransfer_nonneg {r : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (dir : Bool) (x y : OrderedLatticeTuple r) :
    0 ≤ (Matrix.of fun i j => geometricStepTransfer a ha ha' dir (x.val i) (y.val j)).det := by
  rw [det_geometricStepTransfer_eq]
  split_ifs <;> first | exact (zpow_pos ha _).le | exact le_rfl

end

end SixVertexJams.SchurProcess
