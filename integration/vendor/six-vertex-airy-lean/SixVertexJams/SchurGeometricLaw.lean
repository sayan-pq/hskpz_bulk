import SixVertexJams.SchurGeometricVisits
import SixVertexJams.TropicalRSKBulkLaw
import SixVertexJams.TropicalRSKPlans

/-!
# Exact finite-site generating functions for geometric last passage
-/

namespace SixVertexJams.SchurProcess

open Matrix MeasureTheory GeometricLPP
open scoped ENNReal Classical

noncomputable section

def geometricCellNormalizer (a : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1-a^2) ^ k

theorem geometricCellNormalizer_ne_zero {a : ℝ} (ha : 0 < a) (ha' : a < 1) (k : ℕ) :
    geometricCellNormalizer a k ≠ 0 := by
  unfold geometricCellNormalizer
  apply pow_ne_zero
  apply (ENNReal.ofReal_pos.mpr _).ne'
  nlinarith [mul_pos (sub_pos.mpr ha') (add_pos zero_lt_one ha)]

theorem geometricCellNormalizer_ne_top (a : ℝ) (k : ℕ) :
    geometricCellNormalizer a k ≠ ∞ := by
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private theorem geometricBulkRatio_lt_one {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ENNReal.ofReal (a^2) < 1 := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by
    nlinarith [mul_pos (sub_pos.mpr ha') (add_pos zero_lt_one ha)])

private theorem geometricBoundaryEquiv_mass_general {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {r : ℕ} (hr : word.length ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (w : Fin k → ℕ) :
    (∏ i, geometricWeight (ENNReal.ofReal (a^2)) (w i)) =
      geometricCellNormalizer a k * ENNReal.ofReal (a ^ boundaryStripSize r (geometricBoundaryEquiv plan w)) := by
  have hR : List.length (List.replicate n false ++ List.replicate m true) ≤ r :=
    plan.length_eq ▸ hr
  have hPow : boundaryStripSize r (geometricBoundaryEquiv plan w) = 2 * ∑ i, w i := by
    change boundaryStripSize r (boundaryGrowthEquiv plan zeroShape zeroShape
      (zeroShapeBoundary (List.replicate n false ++ List.replicate m true), w)) = _
    rw [boundaryGrowthEquiv_stripSize plan (zeroShape_truncated 0) (by simpa using hR),
      boundaryStripSize_zeroShapeBoundary, zero_add]
  rw [geometricCellNormalizer, hPow, pow_mul, ENNReal.ofReal_pow (sq_nonneg a),
    ENNReal.ofReal_sub _ (sq_nonneg a), ENNReal.ofReal_one]
  simp only [geometricWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

private theorem lintegral_geometricBoundaryEquiv {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {r : ℕ} (hr : word.length ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (f : ShapeBoundary word zeroShape zeroShape → ℝ≥0∞) :
    (∫⁻ w, f (geometricBoundaryEquiv plan w) ∂geometricVectorLaw k (ENNReal.ofReal (a^2))) =
      geometricCellNormalizer a k *
        ∑' p : ShapeBoundary word zeroShape zeroShape, ENNReal.ofReal (a^boundaryStripSize r p) * f p := by
  rw [lintegral_countable', ← ENNReal.tsum_mul_left, ← (geometricBoundaryEquiv plan).tsum_eq]
  apply tsum_congr
  intro w
  rw [geometricVectorLaw_apply_singleton (geometricBulkRatio_lt_one ha ha'),
    geometricBoundaryEquiv_mass_general plan hr ha ha']
  ac_rfl

def vacuumDescending (r : ℕ) (i : Fin r) : ℤ := -(i.val : ℤ)

def vacuumOrdered (r : ℕ) : OrderedLatticeTuple r :=
  signatureOrdered (emptySignature r) (fun _ _ _ => le_rfl)

theorem vacuumOrdered_apply (r : ℕ) (i : Fin r) :
    (vacuumOrdered r).val i = vacuumDescending r i.rev := by
  simp [vacuumOrdered, signatureOrdered, signatureParticles, emptySignature, vacuumDescending]

/-- Lattice transition word of the geometric boundary. -/
def geometricBoundarySteps (a : ℝ) (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (i : ℕ) : LatticeTransfer :=
  geometricStepTransfer a ha ha' ((word[i]?).getD false)

private theorem markedEndpoint_eq_signed_sum {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (r : ℕ) (S : Finset (ℕ × ℤ)) (t : ℝ) (ht : -1 ≤ t) :
    let P := geometricBoundarySteps a ha ha' word
    let A := latticeEndpointMatrix (latticeMarkedSteps P S t ht) word.length
      (vacuumDescending r) (vacuumDescending r)
    0 ≤ A.det ∧ ENNReal.ofReal A.det =
      ∑' p : SignatureBoundary r word (emptySignature r) (emptySignature r), signedMarkedWeight a S t 0 p := by
  let P := geometricBoundarySteps a ha ha' word
  have hP (i : Fin word.length) : P (0+i.val) = geometricStepTransfer a ha ha' word[i.val] := by
    simp [P, geometricBoundarySteps, List.getElem?_eq_getElem i.isLt]
  let v := vacuumOrdered r
  have h := ofReal_det_latticeInterval_eq_tsum_signed ha ha' P S t ht 0 word hP v v
  have hv : orderedTupleSignature v = emptySignature r := orderedTupleSignature_signatureOrdered _ _
  rw [hv] at h
  let A := latticeEndpointMatrix (latticeMarkedSteps P S t ht) word.length
    (vacuumDescending r) (vacuumDescending r)
  let B := latticeEndpointMatrix (latticeMarkedSteps P S t ht) word.length v.val v.val
  have hB : B = A.submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [B, A, latticeEndpointMatrix, Matrix.of_apply, Matrix.submatrix_apply, v, vacuumOrdered_apply]
    rfl
  change 0 ≤ B.det ∧ ENNReal.ofReal B.det = _ at h
  rw [hB, Matrix.det_submatrix_equiv_self] at h
  exact h

theorem geometricMarkedEndpoint_det_nonneg {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (r : ℕ) (S : Finset (ℕ × ℤ)) (t : ℝ) (ht : -1 ≤ t) :
    let P := geometricBoundarySteps a ha ha' word
    0 ≤ (latticeEndpointMatrix (latticeMarkedSteps P S t ht) word.length
      (vacuumDescending r) (vacuumDescending r)).det :=
  (markedEndpoint_eq_signed_sum ha ha' word r S t ht).1

private theorem shapeBoundaryVisits_eq_one_empty {word : List Bool} {s e : Shape}
    (r : ℕ) (t : ℝ) (d : ℕ) (p : ShapeBoundary word s e) :
    shapeBoundaryVisits r ∅ t d p = 1 := by
  induction word generalizing s d with
  | nil => rfl
  | cons b word ih =>
    obtain ⟨mid,p⟩ := p
    simp [shapeBoundaryVisits, ih]

private theorem geometricNormalizedDet_eq_visit {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {r : ℕ} (hr : 2*word.length ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, 0 < p.2) (t : ℝ) (ht : -1 ≤ t) :
    let P := geometricBoundarySteps a ha ha' word
    let A := latticeEndpointMatrix (latticeMarkedSteps P S t ht) word.length
      (vacuumDescending r) (vacuumDescending r)
    let negSize := (boundaryAxesPlan (word.map not)).1
    (∫⁻ w, shapeBoundaryVisits r S t 0 (geometricBoundaryEquiv plan w)
      ∂geometricVectorLaw k (ENNReal.ofReal (a^2))) =
      geometricCellNormalizer a (k + negSize) * ENNReal.ofReal A.det := by
  let negPlan := (boundaryAxesPlan (word.map not)).2
  let nk := (boundaryAxesPlan (word.map not)).1
  let P := geometricBoundarySteps a ha ha' word
  let A := latticeEndpointMatrix (latticeMarkedSteps P S t ht) word.length
    (vacuumDescending r) (vacuumDescending r)
  let Ppos (p : ShapeBoundary word zeroShape zeroShape) := ENNReal.ofReal (a ^ boundaryStripSize r p) *
    shapeBoundaryVisits r S t 0 p
  let Pneg (p : ShapeBoundary (word.map not) zeroShape zeroShape) := ENNReal.ofReal (a ^ boundaryStripSize r p)
  let Cpos := geometricCellNormalizer a k
  let Cneg := geometricCellNormalizer a nk
  have hF : (∫⁻ w, shapeBoundaryVisits r S t 0 (geometricBoundaryEquiv plan w)
      ∂geometricVectorLaw k (ENNReal.ofReal (a^2))) = Cpos * ∑' p, Ppos p :=
    lintegral_geometricBoundaryEquiv plan (by omega) ha ha' _
  have hM : Cneg * (∑' p, Pneg p) = 1 := by
    have hv := lintegral_geometricBoundaryEquiv negPlan
      (r := r) (by simp; omega) ha ha' (fun _ => 1)
    haveI := isProbabilityMeasure_geometricVectorLaw nk (geometricBulkRatio_lt_one ha ha')
    simpa only [lintegral_one, measure_univ, mul_one] using hv.symm
  have hSigned : ENNReal.ofReal A.det = (∑' p, Ppos p) * ∑' p, Pneg p := by
    change ENNReal.ofReal A.det = _
    rw [(markedEndpoint_eq_signed_sum ha ha' word r S t ht).2, ← (signedBoundarySplitEquiv hr).symm.tsum_eq]
    have hTerm (p : ShapeBoundary word zeroShape zeroShape × ShapeBoundary (word.map not) zeroShape zeroShape) :
        signedMarkedWeight a S t 0 ((signedBoundarySplitEquiv hr).symm p) =
          Ppos p.1 * Pneg p.2 := by
      change signedMarkedWeight a S t 0 (shapeBoundaryJoin r p.1 p.2) = _
      rw [signedMarkedWeight_join ha hr S hS t p.1 p.2]
      unfold Ppos Pneg
      ac_rfl
    simp_rw [hTerm]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change _ = geometricCellNormalizer a (k+nk) * ENNReal.ofReal A.det
  rw [hF, hSigned, geometricCellNormalizer, pow_add]
  change Cpos * (∑' p, Ppos p) = (Cpos * Cneg) * ((∑' p, Ppos p) * ∑' p, Pneg p)
  rw [show (Cpos * Cneg) * ((∑' p, Ppos p) * ∑' p, Pneg p) =
      (Cpos * ∑' p, Ppos p) * (Cneg * ∑' p, Pneg p) by ac_rfl, hM, mul_one]

private theorem latticeTransferInterval_marked_empty_apply (P : ℕ → LatticeTransfer)
    (s d : ℕ) (x y : ℤ) :
    latticeTransferInterval (latticeMarkedSteps P ∅ 0 (by norm_num)) s d x y =
      latticeTransferInterval P s d x y := by
  induction d generalizing s x with
  | zero => rfl
  | succ d ih =>
    rw [latticeTransferInterval, latticeTransferInterval,
      LatticeTransfer.compose_apply, LatticeTransfer.compose_apply]
    apply tsum_congr
    intro z
    rw [ih]
    change P s x z * (if (s+1,z) ∈ (∅ : Finset (ℕ × ℤ)) then 1+0 else 1) *
      latticeTransferInterval P (s+1) d z y = _
    simp

/-- Finite-site generating determinant for the geometric shape boundary,
independent of the auxiliary signed vacuum padding. -/
theorem geometricBoundary_lintegral_visits_eq_det {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {r : ℕ} (hr : 2*word.length ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, 0 < p.2) (t : ℝ) (ht : -1 ≤ t)
    (hTimes : ∀ q ∈ S, 0 < q.1 ∧ q.1 ≤ word.length) :
    let P := geometricBoundarySteps a ha ha' word
    let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
    (∫⁻ w, shapeBoundaryVisits r S t 0 (geometricBoundaryEquiv plan w)
      ∂geometricVectorLaw k (ENNReal.ofReal (a^2))) =
      ENNReal.ofReal ((1 + K * Matrix.diagonal (fun _ : S => t)).det) := by
  let P := geometricBoundarySteps a ha ha' word
  let A := latticeEndpointMatrix P word.length (vacuumDescending r) (vacuumDescending r)
  let A' := latticeEndpointMatrix (latticeMarkedSteps P S t ht) word.length
    (vacuumDescending r) (vacuumDescending r)
  let C := geometricCellNormalizer a (k + (boundaryAxesPlan (word.map not)).1)
  have h0 := geometricNormalizedDet_eq_visit plan hr ha ha' ∅ (by simp) 0 (by norm_num)
  have hA0 : latticeEndpointMatrix (latticeMarkedSteps P ∅ 0 (by norm_num)) word.length
      (vacuumDescending r) (vacuumDescending r) = A := by
    ext i j
    exact latticeTransferInterval_marked_empty_apply P 0 word.length _ _
  have hBase : C * ENNReal.ofReal A.det = 1 := by
    haveI := isProbabilityMeasure_geometricVectorLaw k (geometricBulkRatio_lt_one ha ha')
    have h : (∫⁻ w, shapeBoundaryVisits r ∅ 0 0 (geometricBoundaryEquiv plan w)
        ∂geometricVectorLaw k (ENNReal.ofReal (a^2))) =
      C * ENNReal.ofReal (latticeEndpointMatrix (latticeMarkedSteps P ∅ 0 (by norm_num))
        word.length (vacuumDescending r) (vacuumDescending r)).det := h0
    simp only [shapeBoundaryVisits_eq_one_empty, lintegral_one, measure_univ, hA0] at h
    exact h.symm
  have hApos : 0 < A.det := by
    apply ENNReal.ofReal_pos.mp
    by_contra! h
    rw [le_antisymm h bot_le, mul_zero] at hBase
    exact zero_ne_one hBase
  let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
  let D : Matrix S S ℝ := Matrix.diagonal (fun _ => t)
  have hd : A'.det = A.det * (1 + K*D).det :=
    det_latticeMarkedEndpoint P S word.length t ht _ _ hTimes (isUnit_iff_ne_zero.mpr hApos.ne')
  have hF := geometricNormalizedDet_eq_visit plan hr ha ha' S hS t ht
  change _ = ENNReal.ofReal ((1 + K*D).det)
  change _ = C * ENNReal.ofReal A'.det at hF
  rw [hF, hd, ENNReal.ofReal_mul hApos.le, ← mul_assoc, hBase, one_mul]

/-- Exact marked generating function for the original independent
rectangular geometric bulk. -/
theorem geometricBulk_lintegral_visits_eq_det {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {r : ℕ} (hr : 2*word.length ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, 0 < p.2) (t : ℝ) (ht : -1 ≤ t)
    (hTimes : ∀ q ∈ S, 0 < q.1 ∧ q.1 ≤ word.length) :
    let cells := boundaryGrowthCells plan (0,n)
    let P := geometricBoundarySteps a ha ha' word
    let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
    (∫⁻ w, shapeBoundaryVisits r S t 0 (geometricBoundaryEquiv plan
      (fun i => gridWeight w (cells i).1 (cells i).2))
      ∂geometricBulkLaw m n (ENNReal.ofReal (a^2))) =
      ENNReal.ofReal ((1 + K * Matrix.diagonal (fun _ : S => t)).det) := by
  let cells := boundaryGrowthCells plan (0,n)
  let E (w : Fin n → Fin m → ℕ) (i : Fin k) := gridWeight w (cells i).1 (cells i).2
  let F (w : Fin k → ℕ) := shapeBoundaryVisits r S t 0 (geometricBoundaryEquiv plan w)
  change (∫⁻ w, F (E w) ∂geometricBulkLaw m n (ENNReal.ofReal (a^2))) = _
  rw [← lintegral_map (measurable_of_countable F) (measurable_of_countable E),
    geometricBulkLaw_map_boundaryCells plan (geometricBulkRatio_lt_one ha ha')]
  exact geometricBoundary_lintegral_visits_eq_det plan hr ha ha' S hS t ht hTimes

end

end SixVertexJams.SchurProcess
