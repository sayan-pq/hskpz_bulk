import SixVertexJams.GeometricLastPassage
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The finite geometric Rains transform

A change of the incoming horizontal parameter to a stationary product
measure moves the exponential weight to the outgoing vertical boundary.
After the Burke bijection, a second geometric tilt gives the exact
size-biased height law and its normalizing product.
-/

namespace SixVertexJams.GeometricLPP

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The normalizing factor for a one-site geometric tilt. -/
def geometricTiltFactor (p θ : ℝ≥0∞) : ℝ≥0∞ := (1 - p) / (1 - θ * p)

private theorem geometricWeight_tilt (p θ : ℝ≥0∞) (h : θ * p < 1) (k : ℕ) :
    θ ^ k * geometricWeight p k = geometricTiltFactor p θ * geometricWeight (θ * p) k := by
  have h₀ : (1 - θ * p) ≠ 0 := (tsub_pos_of_lt h).ne'
  have htop : 1 - θ * p ≠ ∞ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  unfold geometricWeight geometricTiltFactor
  rw [← mul_assoc ((1 - p) / (1 - θ * p)), ENNReal.div_mul_cancel h₀ htop, mul_pow]
  ring

private theorem geomProduct_tilt (m : ℕ) (p θ : ℝ≥0∞) (h : θ * p < 1)
    (x : Fin m → ℕ) :
    θ ^ (∑ i, x i) * (∏ i, geometricWeight p (x i)) =
      geometricTiltFactor p θ ^ m * (∏ i, geometricWeight (θ * p) (x i)) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp_rw [geometricWeight_tilt p θ h, Finset.prod_mul_distrib, Fin.prod_const]

private theorem rectangleWeight_tilt_horizontal (m n : ℕ) (p q d θ : ℝ≥0∞)
    (h : θ * p < 1) (x : Rectangle m n) :
    θ ^ (∑ i, x.1 i) * rectangleWeight m n p q d x =
      geometricTiltFactor p θ ^ m * rectangleWeight m n (θ * p) q d x := by
  unfold rectangleWeight
  rw [← mul_assoc, geomProduct_tilt m p θ h, mul_assoc]

private theorem rectangleWeight_tilt_vertical (m n : ℕ) (p q d θ : ℝ≥0∞)
    (h : θ * q < 1) (x : Rectangle m n) :
    θ ^ (∑ j, x.2.1 j) * rectangleWeight m n p q d x =
      geometricTiltFactor q θ ^ n * rectangleWeight m n p (θ * q) d x := by
  unfold rectangleWeight
  calc
    _ = (θ ^ (∑ j, x.2.1 j) * (∏ j, geometricWeight q (x.2.1 j))) *
        ((∏ i, geometricWeight p (x.1 i)) * ∏ j, ∏ i, geometricWeight d (x.2.2 j i)) := by ring
    _ = _ := by rw [geomProduct_tilt n q θ h]; ring

private theorem tsum_geometricWeight (p : ℝ≥0∞) (h : p < 1) :
    (∑' k : ℕ, geometricWeight p k) = 1 := by
  unfold geometricWeight
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.mul_inv_cancel (tsub_pos_of_lt h).ne' (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne]

private theorem tsum_fin_product {α : Type*} (f : α → ℝ≥0∞) (n : ℕ) :
    (∑' x : Fin n → α, ∏ i, f (x i)) = (∑' a, f a) ^ n := by
  induction n with
  | zero =>
      rw [tsum_eq_single (fun j : Fin 0 => Fin.elim0 j)]
      · simp
      · intro b hb
        exact (hb (Subsingleton.elim _ _)).elim
  | succ n ih =>
      let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
        { toFun := fun p => Fin.cons (α := fun _ => α) p.1 p.2
          invFun := fun g => (g 0, fun i => g i.succ)
          left_inv := fun p => by simp only [Fin.cons_zero, Fin.cons_succ, Prod.mk.eta]
          right_inv := fun g => Fin.cons_self_tail g }
      rw [← e.tsum_eq]
      change (∑' p : α × (Fin n → α), ∏ i, f (Fin.cons (α := fun _ => α) p.1 p.2 i)) = _
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [ENNReal.tsum_prod', show (∑' a, ∑' x : Fin n → α, f a * ∏ i, f (x i)) =
        (∑' a, f a * ∑' x : Fin n → α, ∏ i, f (x i)) from tsum_congr (fun _ => ENNReal.tsum_mul_left)]
      rw [ENNReal.tsum_mul_right, ih, pow_succ']

private theorem total_rectangleWeight (m n : ℕ) (p q d : ℝ≥0∞)
    (hp : p < 1) (hq : q < 1) (hd : d < 1) :
    (∑' x, rectangleWeight m n p q d x) = 1 := by
  let H (x : Fin m → ℕ) := ∏ i, geometricWeight p (x i)
  let V (y : Fin n → ℕ) := ∏ j, geometricWeight q (y j)
  let R (x : Fin m → ℕ) := ∏ i, geometricWeight d (x i)
  have hH : (∑' x, H x) = 1 := by
    dsimp only [H]
    rw [tsum_fin_product, tsum_geometricWeight p hp, one_pow]
  have hV : (∑' y, V y) = 1 := by
    dsimp only [V]
    rw [tsum_fin_product, tsum_geometricWeight q hq, one_pow]
  have hR : (∑' x, R x) = 1 := by
    dsimp only [R]
    rw [tsum_fin_product, tsum_geometricWeight d hd, one_pow]
  have hM : (∑' z : Fin n → Fin m → ℕ, ∏ j, R (z j)) = 1 := by
    rw [tsum_fin_product, hR, one_pow]
  have hTail : (∑' y : (Fin n → ℕ) × (Fin n → Fin m → ℕ), V y.1 * ∏ j, R (y.2 j)) = 1 := by
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, hM, mul_one]
    exact hV
  change (∑' x : Rectangle m n, H x.1 * (V x.2.1 * ∏ j, R (x.2.2 j))) = 1
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, hTail, mul_one]
  exact hH

/-- The product law for independent geometric boundary and bulk weights. -/
def rectangleLaw (m n : ℕ) (p q d : ℝ≥0∞) : Measure (Rectangle m n) :=
  Measure.sum fun x => rectangleWeight m n p q d x • Measure.dirac x

theorem isProbabilityMeasure_rectangleLaw (m n : ℕ) (p q d : ℝ≥0∞)
    (hp : p < 1) (hq : q < 1) (hd : d < 1) :
    IsProbabilityMeasure (rectangleLaw m n p q d) := by
  constructor
  unfold rectangleLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simpa using total_rectangleWeight m n p q d hp hq hd

theorem lintegral_rectangleLaw (m n : ℕ) (p q d : ℝ≥0∞) (f : Rectangle m n → ℝ≥0∞) :
    (∫⁻ x, f x ∂rectangleLaw m n p q d) = ∑' x, rectangleWeight m n p q d x * f x := by
  unfold rectangleLaw
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro x
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable f)]
  rfl

/-- The height obtained by using the opposite corner as the origin and
the inverse sweep through the rectangle. -/
def reverseLastPassage (m n : ℕ) (y : Rectangle m n) : ℕ :=
  (∑ i, y.1 i) + ∑ j, ((rectangleBurkeEquiv m n).symm y).2.1 j

theorem reverseLastPassage_sweepRectangle (m n : ℕ) (x : Rectangle m n) :
    reverseLastPassage m n (sweepRectangle m n x) = lastPassage m n x := by
  rw [lastPassage_eq_left_add_top]
  unfold reverseLastPassage
  rw [show sweepRectangle m n x = rectangleBurkeEquiv m n x from rfl, Equiv.symm_apply_apply, add_comm]

/-- Exact unnormalized size-biased height law for a geometric rectangle
whose two input boundary parameters multiply to the bulk parameter
divided by the tilt. -/
theorem lastPassage_tilt_test (m n : ℕ) (p q θ : ℝ≥0∞) (hpθ : θ * p < 1)
    (hqθ : θ * q < 1) (f : ℕ → ℝ≥0∞) :
    (∫⁻ x, θ ^ lastPassage m n x * f (lastPassage m n x)
      ∂rectangleLaw m n p q ((θ * p) * q)) =
      (geometricTiltFactor p θ ^ m * geometricTiltFactor q θ ^ n) *
        ∫⁻ y, f (reverseLastPassage m n y) ∂rectangleLaw m n (θ * p) (θ * q) ((θ * p) * q) := by
  let C := geometricTiltFactor p θ ^ m
  let D := geometricTiltFactor q θ ^ n
  let d := (θ * p) * q
  rw [lintegral_rectangleLaw, lintegral_rectangleLaw]
  calc
    _ = C * ∑' x : Rectangle m n,
        θ ^ (∑ j, (sweepRectangle m n x).2.1 j) *
          rectangleWeight m n (θ * p) q d (sweepRectangle m n x) * f (lastPassage m n x) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro x
      nth_rw 1 [lastPassage_eq_bottom_add_right m n x]
      rw [pow_add, sweepRectangle_preserves_weight]
      have h := rectangleWeight_tilt_horizontal m n p q d θ hpθ x
      calc
        _ = (θ ^ (∑ i : Fin m, x.1 i) * rectangleWeight m n p q d x) *
          (θ ^ (∑ j : Fin n, (sweepRectangle m n x).2.1 j) * f (lastPassage m n x)) := by ring
        _ = _ := by rw [h]; dsimp only [C]; ring
    _ = C * ∑' y : Rectangle m n,
        θ ^ (∑ j, y.2.1 j) * rectangleWeight m n (θ * p) q d y * f (reverseLastPassage m n y) := by
      simp_rw [← reverseLastPassage_sweepRectangle m n]
      exact congrArg (fun x : ℝ≥0∞ => C * x) ((rectangleBurkeEquiv m n).tsum_eq
        (fun y : Rectangle m n =>
          θ ^ (∑ j, y.2.1 j) * rectangleWeight m n (θ * p) q d y * f (reverseLastPassage m n y)))
    _ = (C * D) * ∑' y : Rectangle m n,
        rectangleWeight m n (θ * p) (θ * q) d y * f (reverseLastPassage m n y) := by
      have hsum : (∑' y : Rectangle m n,
          θ ^ (∑ j, y.2.1 j) * rectangleWeight m n (θ * p) q d y * f (reverseLastPassage m n y)) =
          D * ∑' y : Rectangle m n,
            rectangleWeight m n (θ * p) (θ * q) d y * f (reverseLastPassage m n y) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro y
        rw [rectangleWeight_tilt_vertical m n (θ * p) q d θ hqθ y]
        dsimp only [D]
        ring
      rw [hsum, mul_assoc]

theorem lastPassage_mgf (m n : ℕ) (p q θ : ℝ≥0∞) (hq : q < 1)
    (hpθ : θ * p < 1) (hqθ : θ * q < 1) :
    (∫⁻ x, θ ^ lastPassage m n x ∂rectangleLaw m n p q ((θ * p) * q)) =
      geometricTiltFactor p θ ^ m * geometricTiltFactor q θ ^ n := by
  have hd : (θ * p) * q < 1 := (mul_le_of_le_one_right' hq.le).trans_lt hpθ
  haveI := isProbabilityMeasure_rectangleLaw m n (θ * p) (θ * q) ((θ * p) * q) hpθ hqθ hd
  simpa using lastPassage_tilt_test m n p q θ hpθ hqθ (fun _ => 1)

/-- The tilted measure pushes the last-passage height forward to the
opposite-corner law, multiplied by the explicit normalizing factor. -/
theorem lastPassage_tilt_map (m n : ℕ) (p q θ : ℝ≥0∞) (hpθ : θ * p < 1)
    (hqθ : θ * q < 1) :
    ((rectangleLaw m n p q ((θ * p) * q)).withDensity (fun x => θ ^ lastPassage m n x)).map
      (lastPassage m n) =
      (geometricTiltFactor p θ ^ m * geometricTiltFactor q θ ^ n) •
        (rectangleLaw m n (θ * p) (θ * q) ((θ * p) * q)).map (reverseLastPassage m n) := by
  ext1 A hA
  let B := (lastPassage m n) ⁻¹' A
  let R := (reverseLastPassage m n) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_of_countable _)
  have hR : MeasurableSet R := hA.preimage (measurable_of_countable _)
  rw [Measure.map_apply (measurable_of_countable _ ) hA, Measure.smul_apply,
    Measure.map_apply (measurable_of_countable _) hA, withDensity_apply _ hB, ← lintegral_indicator hB]
  have h := lastPassage_tilt_test m n p q θ hpθ hqθ (A.indicator (fun _ => 1))
  have he : (fun x => θ ^ lastPassage m n x * A.indicator (fun _ => 1) (lastPassage m n x)) =
      B.indicator (fun x => θ ^ lastPassage m n x) := by
    funext x
    by_cases hx : lastPassage m n x ∈ A <;> simp [B, hx]
  have hr : (fun y => A.indicator (fun _ => 1) (reverseLastPassage m n y)) =
      R.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext y
    by_cases hy : reverseLastPassage m n y ∈ A <;> simp [R, hy]
  rw [he, hr, lintegral_indicator hR, setLIntegral_one] at h
  exact h

end

end SixVertexJams.GeometricLPP
