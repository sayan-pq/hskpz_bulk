import SixVertexJams.GeometricLPPExtension
import SixVertexJams.GeometricRainsAsymptotic

/-! # Rectangular Rains upper comparison for homogeneous last passage -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

def geometricMean (q a : ℝ) : ℝ :=
  q * Real.exp a / (1 - q * Real.exp a)

def rectangularExponent (q a t : ℝ) (m n : ℕ) : ℝ :=
  (m : ℝ) * (geometricLogNormalizer q (a + t / 2) - geometricLogNormalizer q (a - t / 2)) +
  (n : ℝ) * (geometricLogNormalizer q (-a + t / 2) - geometricLogNormalizer q (-a - t / 2)) -
  t * ((m : ℝ) + n) * geometricMean q 0

private theorem thetaGeometricFactor (q a t : ℝ) (hq : 0 ≤ q)
    (hl : q * Real.exp (a - t / 2) < 1) (hr : q * Real.exp (a + t / 2) < 1) :
    geometricTiltFactor (ENNReal.ofReal (q * Real.exp (a - t / 2)))
      (ENNReal.ofReal (Real.exp t)) =
        ENNReal.ofReal (Real.exp (geometricLogNormalizer q (a + t / 2) -
          geometricLogNormalizer q (a - t / 2))) := by
  have htilt : Real.exp t * (q * Real.exp (a - t / 2)) = q * Real.exp (a + t / 2) := by
    rw [show Real.exp t * (q * Real.exp (a - t / 2)) =
      q * (Real.exp t * Real.exp (a - t / 2)) by ring, ← Real.exp_add]
    ring_nf
  unfold geometricTiltFactor geometricLogNormalizer
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), htilt,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (mul_nonneg hq (Real.exp_nonneg _)),
    ← ENNReal.ofReal_sub 1 (mul_nonneg hq (Real.exp_nonneg _)),
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hr), neg_sub_neg]
  congr 1
  symm
  calc
    _ = Real.exp (Real.log (1 - q * Real.exp (a - t / 2))) /
        Real.exp (Real.log (1 - q * Real.exp (a + t / 2))) := Real.exp_sub _ _
    _ = _ := by rw [Real.exp_log (sub_pos.mpr hl), Real.exp_log (sub_pos.mpr hr)]

theorem homogeneousRectangle_centered_mgf_le (m n : ℕ) {q a t : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (ht : 0 ≤ t)
    (ha : q * Real.exp (a + t / 2) < 1) (hb : q * Real.exp (-a + t / 2) < 1) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * ((lastPassage m n x : ℝ) -
      ((m : ℝ) + n) * geometricMean q 0)))
      ∂rectangleLaw m n 0 0 (ENNReal.ofReal q * ENNReal.ofReal q)) ≤
      ENNReal.ofReal (Real.exp (rectangularExponent q a t m n)) := by
  let p := q * Real.exp (a - t / 2)
  let v := q * Real.exp (-a - t / 2)
  let θ := ENNReal.ofReal (Real.exp t)
  let d := ENNReal.ofReal q * ENNReal.ofReal q
  let P := ENNReal.ofReal p
  let V := ENNReal.ofReal v
  have hpPos : 0 ≤ p := mul_nonneg hq.le (Real.exp_nonneg _)
  have hvPos : 0 ≤ v := mul_nonneg hq.le (Real.exp_nonneg _)
  have hp : p < 1 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hq.le).trans_lt ha
  have hv : v < 1 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hq.le).trans_lt hb
  have hθP : θ * P = ENNReal.ofReal (q * Real.exp (a + t / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    unfold p
    rw [show Real.exp t * (q * Real.exp (a - t / 2)) =
      q * (Real.exp t * Real.exp (a - t / 2)) by ring, ← Real.exp_add]
    ring_nf
  have hθV : θ * V = ENNReal.ofReal (q * Real.exp (-a + t / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    unfold v
    rw [show Real.exp t * (q * Real.exp (-a - t / 2)) =
      q * (Real.exp t * Real.exp (-a - t / 2)) by ring, ← Real.exp_add]
    ring_nf
  have hd : (θ * P) * V = d := by
    rw [hθP]
    dsimp only [V, v, d]
    rw [← ENNReal.ofReal_mul (mul_nonneg hq.le (Real.exp_nonneg _)), ← ENNReal.ofReal_mul hq.le]
    congr 1
    rw [show q * Real.exp (a + t / 2) * (q * Real.exp (-a - t / 2)) =
      (q * q) * (Real.exp (a + t / 2) * Real.exp (-a - t / 2)) by ring,
      ← Real.exp_add, show a + t / 2 + (-a - t / 2) = 0 by ring, Real.exp_zero, mul_one]
  have hdlt : d < 1 := by
    dsimp only [d]
    rw [← ENNReal.ofReal_mul hq.le, ENNReal.ofReal_lt_one]
    nlinarith only [hq₁, mul_pos hq (sub_pos.mpr hq₁)]
  let c := ((m : ℝ) + n) * geometricMean q 0
  let C := ENNReal.ofReal (Real.exp (-(t * c)))
  let f := fun x : Rectangle m n => ENNReal.ofReal
    (Real.exp (t * ((lastPassage m n x : ℝ) - c)))
  have hf (x : Rectangle m n) : f x = C * θ ^ lastPassage m n x := by
    have h : t * ((lastPassage m n x : ℝ) - c) = -(t * c) + (lastPassage m n x : ℝ) * t := by ring
    simp only [f, h, Real.exp_add, Real.exp_nat_mul, ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_pow (Real.exp_nonneg _), C, θ]
  have hRains := lastPassage_mgf m n P V θ (ENNReal.ofReal_lt_one.mpr hv)
    (hθP ▸ ENNReal.ofReal_lt_one.mpr ha) (hθV ▸ ENNReal.ofReal_lt_one.mpr hb)
  rw [hd] at hRains
  change (∫⁻ x, f x ∂rectangleLaw m n 0 0 d) ≤ _
  rw [← rectangleLaw_map_clearBoundary m n (ENNReal.ofReal_lt_one.mpr hp)
    (ENNReal.ofReal_lt_one.mpr hv) hdlt, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  calc
    _ ≤ ∫⁻ x, f x ∂rectangleLaw m n P V d := by
      exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right
          (by exact_mod_cast lastPassage_clearBoundary_le m n x) c) ht))
    _ = C * (geometricTiltFactor P θ ^ m * geometricTiltFactor V θ ^ n) := by
      simp_rw [hf]
      rw [lintegral_const_mul _ (measurable_of_countable _), hRains]
    _ = _ := by
      have hP := thetaGeometricFactor q a t hq.le hp ha
      have hV := thetaGeometricFactor q (-a) t hq.le hv hb
      change geometricTiltFactor P θ = _ at hP
      change geometricTiltFactor V θ = _ at hV
      rw [hP, hV, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_pow (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_nonneg _) _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2
      unfold c rectangularExponent
      ring

theorem homogeneousRectangle_upper_of_exponent (m n : ℕ) {q a t z : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (ht : 0 ≤ t)
    (ha : q * Real.exp (a + t / 2) < 1) (hb : q * Real.exp (-a + t / 2) < 1) :
    (rectangleLaw m n 0 0 (ENNReal.ofReal q * ENNReal.ofReal q))
      {x | z ≤ (lastPassage m n x : ℝ) - ((m : ℝ) + n) * geometricMean q 0} ≤
      ENNReal.ofReal (Real.exp (rectangularExponent q a t m n - t * z)) := by
  let μ := rectangleLaw m n 0 0 (ENNReal.ofReal q * ENNReal.ofReal q)
  let f := fun x : Rectangle m n => ENNReal.ofReal (Real.exp
    (t * ((lastPassage m n x : ℝ) - ((m : ℝ) + n) * geometricMean q 0)))
  let S := {x | z ≤ (lastPassage m n x : ℝ) - ((m : ℝ) + n) * geometricMean q 0}
  let A := ENNReal.ofReal (Real.exp (t * z))
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hA₀ : A ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hA₁ : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hCompare : A * μ S ≤ ENNReal.ofReal (Real.exp (rectangularExponent q a t m n)) := calc
    _ = ∫⁻ _ in S, A ∂μ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in S, f x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht))
    _ ≤ ∫⁻ x, f x ∂μ := by
      simpa only [Measure.restrict_univ] using (lintegral_mono_set (μ := μ) (f := f) (subset_univ S))
    _ ≤ _ := homogeneousRectangle_centered_mgf_le m n hq hq₁ ht ha hb
  apply (ENNReal.mul_le_mul_left hA₀ hA₁).mp
  change A * μ S ≤ A * ENNReal.ofReal (Real.exp (rectangularExponent q a t m n - t * z))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    show t * z + (rectangularExponent q a t m n - t * z) = rectangularExponent q a t m n by ring]
  exact hCompare

end

end SixVertexJams.GeometricLPP
