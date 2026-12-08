import SixVertexJams.GeometricSchurGapLimits
import SixVertexJams.GeometricLPPBulkBandSupport

/-! # Compare the actual geometric bulk lower orthant with its Fredholm band -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory Matrix
open scoped Classical

noncomputable section

/-- Exact integer lower level of a curved bulk score. -/
def curvedBulkLevel {n : ℕ} (q ε : ℝ) (T : Finset ℝ) (a : T → AxisEntrance n n) (β : T → ℝ)
    (t : T) : ℤ :=
  ⌊β t/ε + pngCurvedCenter q ε t.val (exitBulkWidth (a t)) (exitBulkRows (a t))⌋

lemma curvedBulkLevel_add_band {n : ℕ} (q ε : ℝ) (T : Finset ℝ) (a : T → AxisEntrance n n)
    (β : T → ℝ) (t : T) (k : ℕ) :
    curvedBulkLevel q ε T a β t + 1 + (k : ℤ) =
      pngBandHeight (β t) ε (pngCurvedCenter q ε t.val (exitBulkWidth (a t)) (exitBulkRows (a t))) k :=
  (pngBandHeight_eq_floor ..).symm

lemma curvedBulkCDFEvent_eq {n : ℕ} {q ε : ℝ} (hε : 0 < ε)
    (T : Finset ℝ) (a : T → AxisEntrance n n) (β : T → ℝ) :
    {w : Fin (n+1) → Fin (n+1) → ℕ | ∀ t : T,
      ((exitBulkHeight w (a t) : ℝ) - pngCurvedCenter q ε t.val
        (exitBulkWidth (a t)) (exitBulkRows (a t))) * ε ≤ β t} =
      latticeTopCDFEvent (fun t w => (exitBulkHeight w (a t) : ℤ)) (curvedBulkLevel q ε T a β) := by
  ext w
  apply forall_congr'
  intro t
  simpa only [Int.cast_natCast] using curvedScore_le_iff_floor hε (exitBulkHeight w (a t) : ℤ)

/-- Once the fixed-size contour entries and gap determinant are identified,
the remaining error is bounded by the exterior contour diagonal. -/
theorem curvedBulkBand_error_of_exact_marks {n : ℕ} {q : ℝ} (h₁ : q < 1) {ε c d : ℝ}
    (hε : 0 < ε) (T : Finset ℝ) (a : T → AxisEntrance n n) (β : T → ℝ) (cap : ℕ)
    (gap : ℝ)
    (hGap : (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
      (latticeGapBandEvent (fun t x => exitBulkLatticeMarkEvent (n+1) (a t) x)
        (curvedBulkLevel q ε T a β) cap) = gap)
    (hOne : ∀ (t : T) (k : ℕ),
      let p := exitBulkWidth (a t)
      let l := exitBulkRows (a t)
      let x := pngBandHeight (β t) ε (pngCurvedCenter q ε t.val p l) (cap+1+k)
      (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
        (exitBulkLatticeMarkEvent (n+1) (a t) x) = pngIntegerKernel q p l x p l x (ε*c) (ε*d)) :
    |(geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
      {w | ∀ t : T, ((exitBulkHeight w (a t) : ℝ) -
        pngCurvedCenter q ε t.val (exitBulkWidth (a t)) (exitBulkRows (a t))) * ε ≤ β t} - gap| ≤
      ∑ t : T, ∑' k : ℕ,
        let p := exitBulkWidth (a t)
        let l := exitBulkRows (a t)
        let x := pngBandHeight (β t) ε (pngCurvedCenter q ε t.val p l) (cap+1+k)
        |pngIntegerKernel q p l x p l x (ε*c) (ε*d)| := by
  let μ := geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)
  let P (t : T) := exitBulkLatticeMarkEvent (n+1) (a t)
  let H (t : T) (w : Fin (n+1) → Fin (n+1) → ℕ) := (exitBulkHeight w (a t) : ℤ)
  let L := curvedBulkLevel q ε T a β
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_geometricBulkLaw _ _ (diagonalBulkParameter_lt_one h₁)
  have hSum (t : T) : Summable (fun k : ℕ => μ.real (P t (L t+1+((cap+1+k : ℕ):ℤ)))) := by
    refine summable_latticeMarkProbability μ (fun j : Fin (n+1) => fun w =>
      exitBulkLatticeParticle (n+1) (a t) w j) (fun _ => measurable_of_countable _) _ ?_
    intro k j hj
    push_cast at hj
    omega
  have h := latticeGapBandEvent_error_le μ (P := P) (H := H)
    (fun t w => exitBulkLatticeMarkEvent_top (Nat.succ_pos _) (a t) w)
    (fun t x w hw => exitBulkLatticeMarkEvent_le_top (a t) x w hw) L cap
    ((Set.to_countable _).measurableSet) hSum
  change |μ.real (latticeGapBandEvent P L cap) - μ.real (latticeTopCDFEvent H L)| ≤
    ∑ t : T, ∑' k : ℕ, μ.real (P t (L t+1+((cap+1+k : ℕ):ℤ))) at h
  change μ.real (latticeGapBandEvent P L cap) = gap at hGap
  rw [hGap] at h
  rw [curvedBulkCDFEvent_eq hε, abs_sub_comm]
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro t _
  apply tsum_congr
  intro k
  have he : L t+1+((cap+1+k : ℕ):ℤ) =
      pngBandHeight (β t) ε (pngCurvedCenter q ε t.val (exitBulkWidth (a t)) (exitBulkRows (a t))) (cap+1+k) :=
    curvedBulkLevel_add_band q ε T a β t (cap+1+k)
  dsimp only
  rw [← he]
  have hK := hOne t k
  dsimp only at hK
  rw [← he] at hK
  change μ.real (P t (L t+1+((cap+1+k : ℕ):ℤ))) = _ at hK
  rw [← hK, abs_of_nonneg measureReal_nonneg]

end

end SixVertexJams.GeometricLPP
