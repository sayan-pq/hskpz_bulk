module

public import HalfSpaceKPZ.Polymer.OConnellYorPartition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The two-line geometric Pitman transform for O'Connell–Yor paths -/

public section

open MeasureTheory Real Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

theorem oyPartition_one_factor (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    oyPartition β f base 1 s t =
      exp (β*(f base t-f (base+1) s)) *
        ∫ v in s..t, exp (β*(f (base+1) v-f base v)) := by
  rw [oyPartition_succ,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only [zero_add]
  rw [oyPartition_zero,← exp_add,← exp_add]
  congr 1
  ring

/-- Primitive of the exponential gap for the pair of adjacent lines. -/
@[expose] noncomputable def oyPitmanGapIntegral (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    (a x : ℝ) : ℝ :=
  ∫ v in a..x, exp (β*(f (base+1) v-f base v))

private theorem continuous_oyPitmanGapIntegrand (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base : ℕ) :
    Continuous (fun v ↦ exp (β*(f (base+1) v-f base v))) :=
  continuous_exp.comp (continuous_const.mul ((f (base+1)).continuous.sub (f base).continuous))

theorem hasDerivAt_oyPitmanGapIntegral (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    (a x : ℝ) : HasDerivAt (oyPitmanGapIntegral β f base a)
      (exp (β*(f (base+1) x-f base x))) x := by
  have h := continuous_oyPitmanGapIntegrand β f base
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem oyPitmanGapIntegral_pos (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {a x : ℝ} (h : a < x) : 0 < oyPitmanGapIntegral β f base a x := by
  exact intervalIntegral.integral_pos h (continuous_oyPitmanGapIntegrand β f base).continuousOn
    (fun v _ ↦ (exp_pos _).le) ⟨a, left_mem_Icc.mpr h.le, exp_pos _⟩

/-- The transformed exponent coordinates, agreeing with the geometric
Pitman transform on `[c, ∞)`, where `a < c`. Clamping the primitive at
`c` gives continuous line inputs on all of `ℝ`. -/
@[expose] noncomputable def oyGeometricPitmanPair (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {a c : ℝ} (hac : a < c) (n : ℕ) : C(ℝ,ℝ) :=
  let A := oyPitmanGapIntegral β f base a
  let L (x : ℝ) := log (A (max c x))
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_oyPitmanGapIntegral β f base a x).continuousAt
  have hL : Continuous L := (hA.comp (continuous_const.max continuous_id)).log fun x ↦
    (oyPitmanGapIntegral_pos β f base (hac.trans_le (le_max_left c x))).ne'
  ⟨fun x ↦ β * f n x + (if n = base then L x else if n = base+1 then -L x else 0),
    (continuous_const.mul (f n).continuous).add (by
      split_ifs <;> first | exact hL | exact hL.neg | exact continuous_const)⟩

/-- The geometric Pitman transform preserves the partition of a path
descending through its two lines, with both endpoints beyond the cutoff. -/
theorem oyPartition_one_geometricPitmanPair (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {a c s t : ℝ} (hac : a < c) (hcs : c ≤ s) (hst : s ≤ t) :
    oyPartition 1 (oyGeometricPitmanPair β f base hac) base 1 s t =
      oyPartition β f base 1 s t := by
  let A := oyPitmanGapIntegral β f base a
  let q (v : ℝ) := exp (β*(f (base+1) v-f base v))
  let g := oyGeometricPitmanPair β f base hac
  have hA (x : ℝ) (hx : s ≤ x) : 0 < A x :=
    oyPitmanGapIntegral_pos β f base (hac.trans_le (hcs.trans hx))
  have hg₀ (x : ℝ) (hx : s ≤ x) : g base x = β*f base x+log (A x) := by
    simp [g,oyGeometricPitmanPair,A,max_eq_right (hcs.trans hx)]
  have hg₁ (x : ℝ) (hx : s ≤ x) : g (base+1) x = β*f (base+1) x-log (A x) := by
    simp [g,oyGeometricPitmanPair,A,max_eq_right (hcs.trans hx),sub_eq_add_neg]
  have hD (x : ℝ) (hx : s ≤ x) :
      HasDerivAt (fun v ↦ -(A v)⁻¹) (q x/(A x)^2) x := by
    convert ((hasDerivAt_oyPitmanGapIntegral β f base a x).inv (hA x hx).ne').neg using 1
    simp [q,A,neg_div]
  have hInv : (∫ v in s..t, q v/(A v)^2) = (A s)⁻¹-(A t)⁻¹ := by
    have hD' (x : ℝ) (hx : x ∈ uIcc s t) : HasDerivAt (fun v ↦ -(A v)⁻¹) (q x/(A x)^2) x :=
      hD x (by rw [uIcc_of_le hst] at hx; exact hx.1)
    have hCont : ContinuousOn (fun v ↦ q v/(A v)^2) (uIcc s t) := by
      apply (continuous_oyPitmanGapIntegrand β f base).continuousOn.div _ _
      · exact ((continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_oyPitmanGapIntegral β f base a x).continuousAt).pow 2).continuousOn
      · intro x hx
        rw [uIcc_of_le hst] at hx
        exact pow_ne_zero _ (hA x hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD' hCont.intervalIntegrable]
    ring
  have hInt : (∫ v in s..t, q v) = A t-A s := by
    have hq := continuous_oyPitmanGapIntegrand β f base
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable (μ := volume) a s) (hq.intervalIntegrable s t)
    change A s + (∫ v in s..t, q v) = A t at h
    linarith
  have hFactor : exp (1*(g base t-g (base+1) s)) =
      exp (β*(f base t-f (base+1) s))*A t*A s := by
    rw [hg₀ t hst,hg₁ s le_rfl,one_mul,show β*f base t+log (A t)-
      (β*f (base+1) s-log (A s)) = β*(f base t-f (base+1) s)+log (A t)+log (A s) by ring,
      exp_add,exp_add,exp_log (hA t hst),exp_log (hA s le_rfl)]
  have hGap : (∫ v in s..t, exp (1*(g (base+1) v-g base v))) =
      ∫ v in s..t, q v/(A v)^2 := by
    apply intervalIntegral.integral_congr
    intro v hv
    change exp (1*(g (base+1) v-g base v)) = q v/(A v)^2
    rw [uIcc_of_le hst] at hv
    rw [hg₁ v hv.1,hg₀ v hv.1,one_mul,show β*f (base+1) v-log (A v)-
      (β*f base v+log (A v)) = β*(f (base+1) v-f base v)-(log (A v)+log (A v)) by ring,
      exp_sub,exp_add,exp_log (hA v hv.1),sq]
  change oyPartition 1 g base 1 s t = oyPartition β f base 1 s t
  rw [oyPartition_one_factor 1 g base hst,oyPartition_one_factor β f base hst,hFactor,hGap,hInv]
  change exp (β*(f base t-f (base+1) s))*A t*A s*((A s)⁻¹-(A t)⁻¹) =
    exp (β*(f base t-f (base+1) s))*(∫ v in s..t, q v)
  rw [hInt]
  field_simp [(hA s le_rfl).ne',(hA t hst).ne']

end HalfSpaceKPZ.Polymer
