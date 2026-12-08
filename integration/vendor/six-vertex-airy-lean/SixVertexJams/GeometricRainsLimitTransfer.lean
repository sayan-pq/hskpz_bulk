import SixVertexJams.GeometricRainsReflection
import SixVertexJams.GeometricRainsAsymptotic
import SixVertexJams.TiltedMomentTransfer

/-! # Passage from the finite Rains identity to limiting moments -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- The reciprocal diagonal fluctuation scale, `(χ n^(1/3))⁻¹`. -/
def diagonalReciprocalScale (q : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 / 3 : ℝ)) / geometricCubicScale q

def centeredDiagonalHeight (q : ℝ) (n h : ℕ) : ℝ :=
  diagonalReciprocalScale q n * ((h : ℝ) - (n : ℝ) * geometricDiagonalSpeed q)

def diagonalHeightMeasure (q : ℝ) (n : ℕ) (p v : ℝ) : Measure ℝ :=
  (rectangleLaw n n (ENNReal.ofReal p) (ENNReal.ofReal v)
    (ENNReal.ofReal q * ENNReal.ofReal q)).map (centeredDiagonalHeight q n ∘ lastPassage n n)

def rainsCriticalTilt (q r : ℝ) (n : ℕ) : ℝ :=
  r / geometricCubicScale q * (n : ℝ) ^ (-(1 / 3 : ℝ))

theorem rainsCriticalTilt_tendsto_zero (q r : ℝ) :
    Tendsto (rainsCriticalTilt q r) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  unfold rainsCriticalTilt
  simpa only [mul_zero] using hN.const_mul (r / geometricCubicScale q)

theorem eventually_rainsCriticalTilt_valid {q : ℝ} (hq : q < 1) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, q * Real.exp (rainsCriticalTilt q r n) < 1 ∧
      q * Real.exp (-rainsCriticalTilt q r n) < 1 := by
  have hp : Tendsto (fun n => q * Real.exp (rainsCriticalTilt q r n)) atTop (𝓝 q) := by
    simpa only [Real.exp_zero, mul_one] using
      (Real.continuous_exp.continuousAt.tendsto.comp (rainsCriticalTilt_tendsto_zero q r)).const_mul q
  have hk : Tendsto (fun n => -rainsCriticalTilt q r n) atTop (𝓝 0) := by
    simpa only [neg_zero] using (rainsCriticalTilt_tendsto_zero q r).neg
  have hm : Tendsto (fun n => q * Real.exp (-rainsCriticalTilt q r n)) atTop (𝓝 q) := by
    simpa only [Real.exp_zero, mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp hk).const_mul q
  exact (hp.eventually (Iio_mem_nhds hq)).and (hm.eventually (Iio_mem_nhds hq))

/-- The exponential tilt of the diagonal height is the centered law with
the updated boundary parameters and the same interior. -/
theorem diagonalHeightMeasure_tilt (n : ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (r : ℝ)
    (hplus : q * Real.exp (rainsCriticalTilt q r n) < 1)
    (hminus : q * Real.exp (-rainsCriticalTilt q r n) < 1) :
    let k := rainsCriticalTilt q r n
    (diagonalHeightMeasure q n (q * Real.exp (-k)) q).withDensity
      (fun z => ENNReal.ofReal (Real.exp (r * z))) =
    ENNReal.ofReal (Real.exp (rainsCenteredExponent q n k)) •
      diagonalHeightMeasure q n q (q * Real.exp k) := by
  let k := rainsCriticalTilt q r n
  let Q := ENNReal.ofReal q
  let Qplus := ENNReal.ofReal (q * Real.exp k)
  let Qminus := ENNReal.ofReal (q * Real.exp (-k))
  let θ := ENNReal.ofReal (Real.exp k)
  let c := (n : ℝ) * geometricDiagonalSpeed q
  let C := ENNReal.ofReal (Real.exp (-(k * c)))
  let L := lastPassage n n
  let H := centeredDiagonalHeight q n
  let μ := rectangleLaw n n Qminus Q (Q * Q)
  let ν := rectangleLaw n n Q Qplus (Q * Q)
  let D := fun z : ℝ => ENNReal.ofReal (Real.exp (r * z))
  let w := fun x : Rectangle n n => θ ^ L x
  have hP : θ * Qminus = Q := by
    dsimp only [θ, Qminus, Q]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [show Real.exp k * (q * Real.exp (-k)) = q * (Real.exp k * Real.exp (-k)) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hQ : θ * Q = Qplus := by
    rw [mul_comm θ Q]
    exact (ENNReal.ofReal_mul hq.le).symm
  have hQlt : Q < 1 := ENNReal.ofReal_lt_one.2 hq₁
  have hQplusLt : Qplus < 1 := ENNReal.ofReal_lt_one.2 hplus
  have hPull (x : Rectangle n n) : D (H (L x)) = C * w x := by
    have h : r * H (L x) = -(k * c) + (L x : ℝ) * k := by
      simp only [H, centeredDiagonalHeight, diagonalReciprocalScale, k, rainsCriticalTilt, c, div_eq_mul_inv]
      ring
    simp only [D, h, Real.exp_add, Real.exp_nat_mul, ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_pow (Real.exp_nonneg _), C, w, θ]
  let A := geometricTiltFactor Qminus θ ^ n * geometricTiltFactor Q θ ^ n
  have hMap := lastPassage_tilt_map_forward n n Qminus Q θ
    (hP ▸ hQlt) (hQ ▸ hQplusLt)
  rw [hP, hQ] at hMap
  have hLH : Measurable (H ∘ L) := measurable_of_countable _
  have hL : Measurable L := measurable_of_countable _
  have hH : Measurable H := measurable_of_countable _
  have hw : Measurable w := measurable_of_countable _
  have hTiltLaw : (μ.map (H ∘ L)).withDensity D = (C * A) • ν.map (H ∘ L) := by
    apply Measure.ext_of_lintegral
    intro f hf
    have hD : Measurable D := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    have hfHL : Measurable (fun x => f (H (L x))) := hf.comp hLH
    have hfH : Measurable (fun h => f (H h)) := hf.comp hH
    calc
      _ = ∫⁻ x, D (H (L x)) * f (H (L x)) ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hD hf]
        exact lintegral_map (hD.mul hf) hLH
      _ = C * ∫⁻ x, f (H (L x)) ∂μ.withDensity w := by
        simp_rw [hPull, mul_assoc]
        rw [lintegral_withDensity_eq_lintegral_mul _ hw hfHL]
        exact lintegral_const_mul C (hw.mul hfHL)
      _ = C * ∫⁻ h, f (H h) ∂(A • ν.map L) := by
        have h := lintegral_map (μ := μ.withDensity w) hfH hL
        rw [show (μ.withDensity w).map L = A • ν.map L from hMap] at h
        exact congrArg (fun z => C * z) h.symm
      _ = _ := by
        rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_map hfH hL,
          lintegral_map hf hLH, smul_eq_mul, smul_eq_mul, mul_assoc]
        simp only [A, Function.comp_apply, mul_assoc]
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleLaw n n Q Qplus (Q * Q)
    hQlt hQplusLt ((mul_le_mul_right' hQlt.le Q).trans_lt (by simpa using hQlt))
  haveI : IsProbabilityMeasure (ν.map (H ∘ L)) := Measure.isProbabilityMeasure_map hLH.aemeasurable
  have hMass := congrArg (fun m : Measure ℝ => m univ) hTiltLaw
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one] at hMass
  have hD : Measurable D := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  rw [lintegral_map hD hLH] at hMass
  have hMass' : ENNReal.ofReal (Real.exp (rainsCenteredExponent q n k)) = C * A := by
    rw [← hMass, ← lastPassage_centered_mgf_eq_exp hq hq₁ n k hplus hminus]
    refine lintegral_congr fun x => congrArg (ENNReal.ofReal ∘ Real.exp) ?_
    dsimp only [Function.comp_apply, D, H, centeredDiagonalHeight, diagonalReciprocalScale, L, k,
      rainsCriticalTilt, div_eq_mul_inv]
    ring
  simpa only [diagonalHeightMeasure, ← hMass'] using hTiltLaw

/-- The geometric Rains moment survives a weak limit when the forward
tilted heights have tight upper tails. Both height laws have the same
bulk parameter and reciprocal fluctuation scale. -/
theorem lintegral_exp_eq_rains_limit {q r : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hr : 0 < r)
    {μs νs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hOriginal : ∀ᶠ n in atTop, (μs n : Measure ℝ) =
      diagonalHeightMeasure q n (q * Real.exp (-rainsCriticalTilt q r n)) q)
    (hTilted : ∀ᶠ n in atTop, (νs n : Measure ℝ) =
      diagonalHeightMeasure q n q (q * Real.exp (rainsCriticalTilt q r n)))
    (hUpper : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ,
      ∀ᶠ n in atTop, (νs n : Measure ℝ) (Ioi R) ≤ ε) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (r * z)) ∂(μ : Measure ℝ)) =
      ENNReal.ofReal (Real.exp (r ^ 3 / 3)) := by
  have hC := ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp
    (rainsCenteredExponent_tendsto hq hq₁ r))
  apply lintegral_eq_of_weak_of_tilt_tails (νs := νs) hμ
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    (fun _ => Real.exp_nonneg _) hC ENNReal.ofReal_ne_top
  · filter_upwards [eventually_rainsCriticalTilt_valid hq₁ r, hOriginal, hTilted] with
      n ⟨hp, hm⟩ hO hT
    rw [hO, hT]
    exact diagonalHeightMeasure_tilt n hq hq₁ r hp hm
  · intro ε hε
    obtain ⟨R, hR⟩ := hUpper ε hε
    refine ⟨Real.exp (r * R), Real.exp_nonneg _, ?_⟩
    refine hR.mono fun n hn => (measure_mono ?_).trans hn
    intro z hz
    exact lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp hz) hr.le

end

end SixVertexJams.GeometricLPP
