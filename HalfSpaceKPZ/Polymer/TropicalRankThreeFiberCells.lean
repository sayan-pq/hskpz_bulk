module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeFiberCount
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Floor

/-! # Equal-volume cells for a rank-three Gelfand–Tsetlin lattice fiber -/

noncomputable section
public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The three coordinates hidden below the visible rank-three row. -/
abbrev RankThreeHidden := ℝ × ℝ × ℝ

/-- One affine lattice coordinate at mesh size `h` and origin `s`. -/
@[expose] def rankThreeAffineCoordinate (h s : ℝ) (j : ℤ) : ℝ := s+h*(j:ℝ)

/-- The hidden coordinates of an affine-scaled integral array. -/
@[expose] def rankThreeAffineHidden (h s : ℝ) (q : RankThreeIntegralArray) : RankThreeHidden :=
  (rankThreeAffineCoordinate h s q.u,rankThreeAffineCoordinate h s q.v,
    rankThreeAffineCoordinate h s q.w)

/-- Round the hidden coordinates down to the affine lattice and retain
the prescribed upper row. -/
@[expose] def rankThreeFloorArray (h s : ℝ) (a b c : ℤ) (z : RankThreeHidden) : RankThreeIntegralArray :=
  ⟨a,b,c,⌊(z.1-s)/h⌋,⌊(z.2.1-s)/h⌋,⌊(z.2.2-s)/h⌋⟩

/-- The half-open box associated with an integer array. -/
@[expose] def rankThreeFiberCell (h s : ℝ) (q : RankThreeIntegralArray) : Set RankThreeHidden :=
  let z := rankThreeAffineHidden h s q
  Ico z.1 (z.1+h) ×ˢ (Ico z.2.1 (z.2.1+h) ×ˢ Ico z.2.2 (z.2.2+h))

theorem measurableSet_rankThreeFiberCell (h s : ℝ) (q : RankThreeIntegralArray) :
    MeasurableSet (rankThreeFiberCell h s q) :=
  measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)

private theorem rankThreeAffineCoordinate_floor_bounds {h : ℝ} (hh : 0 < h) (s x : ℝ) :
    rankThreeAffineCoordinate h s ⌊(x-s)/h⌋ ≤ x ∧
      x < rankThreeAffineCoordinate h s ⌊(x-s)/h⌋+h := by
  have h₁ := (le_div_iff₀ hh).mp (Int.floor_le ((x-s)/h))
  have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((x-s)/h))
  unfold rankThreeAffineCoordinate
  constructor <;> linarith

theorem rankThreeAffineHidden_floorArray_bounds {h : ℝ} (hh : 0 < h) (s : ℝ)
    (a b c : ℤ) (z : RankThreeHidden) :
    let v := rankThreeAffineHidden h s (rankThreeFloorArray h s a b c z)
    (v.1 ≤ z.1 ∧ z.1 < v.1+h) ∧
    (v.2.1 ≤ z.2.1 ∧ z.2.1 < v.2.1+h) ∧ (v.2.2 ≤ z.2.2 ∧ z.2.2 < v.2.2+h) :=
  ⟨rankThreeAffineCoordinate_floor_bounds hh s z.1,rankThreeAffineCoordinate_floor_bounds hh s z.2.1,
    rankThreeAffineCoordinate_floor_bounds hh s z.2.2⟩

private theorem floor_eq_iff_rankThreeAffineCoordinate {h : ℝ} (hh : 0 < h) (s x : ℝ) (j : ℤ) :
    ⌊(x-s)/h⌋ = j ↔ x ∈ Ico (rankThreeAffineCoordinate h s j) (rankThreeAffineCoordinate h s j+h) := by
  rw [Int.floor_eq_iff,Set.mem_Ico,le_div_iff₀ hh,div_lt_iff₀ hh,rankThreeAffineCoordinate]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem mem_rankThreeFiberCell_iff_floorArray_eq {h : ℝ} (hh : 0 < h) (s : ℝ)
    {a b c : ℤ} {q : RankThreeIntegralArray} (hq : q ∈ RankThreeIntegralArray.fiber a b c)
    (z : RankThreeHidden) :
    z ∈ rankThreeFiberCell h s q ↔ rankThreeFloorArray h s a b c z = q := by
  obtain ⟨_,h₀,h₁,h₂⟩ := RankThreeIntegralArray.mem_fiber_iff.mp hq
  change (z.1 ∈ Ico _ _ ∧ z.2.1 ∈ Ico _ _ ∧ z.2.2 ∈ Ico _ _) ↔ _
  simp only [rankThreeAffineHidden]
  rw [← floor_eq_iff_rankThreeAffineCoordinate hh s z.1 q.u,
    ← floor_eq_iff_rankThreeAffineCoordinate hh s z.2.1 q.v,
    ← floor_eq_iff_rankThreeAffineCoordinate hh s z.2.2 q.w]
  constructor
  · rintro ⟨hu,hv,hw⟩
    cases q
    simp_all only [rankThreeFloorArray]
  · intro h
    exact ⟨congrArg RankThreeIntegralArray.u h,congrArg RankThreeIntegralArray.v h,
      congrArg RankThreeIntegralArray.w h⟩

theorem volume_rankThreeFiberCell {h : ℝ} (hh : 0 < h) (s : ℝ) (q : RankThreeIntegralArray) :
    volume (rankThreeFiberCell h s q) = ENNReal.ofReal (h^3) := by
  unfold rankThreeFiberCell
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod]
  simp only [Real.volume_Ico,add_sub_cancel_left]
  rw [ENNReal.ofReal_pow hh.le]
  ring

/-- The piecewise constant integrand which samples a test on each legal
lattice cell and vanishes on cells outside the prescribed fiber. -/
@[expose] def rankThreeFiberCellTest (h s : ℝ) (a b c : ℤ) (f : RankThreeHidden → ℝ)
    (z : RankThreeHidden) : ℝ :=
  let q := rankThreeFloorArray h s a b c z
  if q ∈ RankThreeIntegralArray.fiber a b c then f (rankThreeAffineHidden h s q) else 0

private theorem rankThreeFiberCellTest_eq_sum {h : ℝ} (hh : 0 < h) (s : ℝ)
    (a b c : ℤ) (f : RankThreeHidden → ℝ) :
    rankThreeFiberCellTest h s a b c f = fun z ↦ ∑ q ∈ RankThreeIntegralArray.fiber a b c,
      (rankThreeFiberCell h s q).indicator (fun _ ↦ f (rankThreeAffineHidden h s q)) z := by
  classical
  funext z
  let p := rankThreeFloorArray h s a b c z
  let A := RankThreeIntegralArray.fiber a b c
  unfold rankThreeFiberCellTest
  change (if p ∈ A then f (rankThreeAffineHidden h s p) else 0) = _
  have hSum := Finset.sum_congr (s₁ := A) rfl (fun q (hq : q ∈ A) ↦
    show (rankThreeFiberCell h s q).indicator (fun _ ↦ f (rankThreeAffineHidden h s q)) z =
      if p=q then f (rankThreeAffineHidden h s q) else 0 by
      rw [indicator_apply,mem_rankThreeFiberCell_iff_floorArray_eq hh s hq]
      by_cases he : p=q
      · have he' : rankThreeFloorArray h s a b c z=q := he
        rw [ite_eq_left he,ite_eq_left he']
      · have he' : rankThreeFloorArray h s a b c z≠q := he
        rw [ite_eq_right he,ite_eq_right he'])
  rw [hSum]
  by_cases hp : p ∈ A
  · rw [ite_eq_left hp,Finset.sum_eq_single_of_mem p hp]
    · rw [ite_eq_left rfl]
    · intro q _ hq
      rw [ite_eq_right hq.symm]
  · rw [ite_eq_right hp,Finset.sum_eq_zero]
    intro q hq
    rw [ite_eq_right (show p ≠ q from fun h ↦ hp (h.symm ▸ hq))]

theorem measurable_rankThreeFiberCellTest {h : ℝ} (hh : 0 < h) (s : ℝ)
    (a b c : ℤ) (f : RankThreeHidden → ℝ) :
    Measurable (rankThreeFiberCellTest h s a b c f) := by
  rw [rankThreeFiberCellTest_eq_sum hh]
  exact Finset.measurable_sum _ fun q _ ↦ measurable_const.indicator (measurableSet_rankThreeFiberCell h s q)

/-- Each legal array receives its exact cell volume in the integral
of the piecewise constant sampler. -/
theorem integral_rankThreeFiberCellTest {h : ℝ} (hh : 0 < h) (s : ℝ)
    (a b c : ℤ) (f : RankThreeHidden → ℝ) :
    (∫ z, rankThreeFiberCellTest h s a b c f z) = h^3 *
      ∑ q ∈ RankThreeIntegralArray.fiber a b c, f (rankThreeAffineHidden h s q) := by
  rw [rankThreeFiberCellTest_eq_sum hh,integral_finsetSum,
    Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro q _
    rw [integral_indicator_const _ (measurableSet_rankThreeFiberCell h s q)]
    simp only [MeasureTheory.measureReal_def,volume_rankThreeFiberCell hh,ENNReal.toReal_ofReal (pow_nonneg hh.le _),
      smul_eq_mul]
  · intro q _
    apply (integrable_indicator_iff (measurableSet_rankThreeFiberCell h s q)).mpr
    exact integrableOn_const (by rw [volume_rankThreeFiberCell hh]; exact ENNReal.ofReal_ne_top)

end HalfSpaceKPZ.Polymer
