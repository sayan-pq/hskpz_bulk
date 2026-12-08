import AggarwalHuang.HermitianBridgeMixtureBound
import AggarwalHuang.HermitianChordSpectrum
import AggarwalHuang.RecenteringGapEstimates
import SixVertexJams.DysonMotionScaling

/-!
# The fixed-time gap comparison for long bridges

An initial-support bound for the Dyson transition at its standard
time gives a fixed-time gap bound for the bridge after normalizing by
the chord's Gaussian variance.
-/

namespace AggarwalHuang

open MeasureTheory Metric Set
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

def spectralGapFailure (n : ℕ) (R η : ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ i j : Fin n, i < j ∧ j.val < n/2 ∧
    R*(onScaleRankHeight j-onScaleRankHeight i)+η*onScaleInverseRank i <
      z i.rev-z j.rev}

theorem isOpen_spectralGapFailure (n : ℕ) (R η : ℝ) :
    IsOpen (spectralGapFailure n R η) := by
  have h : spectralGapFailure n R η =
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i < j), ⋃ (_ : j.val < n/2),
        {z : Fin n → ℝ | R*(onScaleRankHeight j-onScaleRankHeight i)+η*onScaleInverseRank i <
          z i.rev-z j.rev} := by
    ext z
    simp [spectralGapFailure,and_left_comm]
  rw [h]
  apply isOpen_iUnion
  intro i
  apply isOpen_iUnion
  intro j
  apply isOpen_iUnion
  intro _
  apply isOpen_iUnion
  intro _
  exact isOpen_lt continuous_const ((continuous_apply _).sub (continuous_apply _))

theorem preimage_mul_spectralGapFailure {n : ℕ} {c : ℝ} (hc : 0 < c) (R η : ℝ) :
    (fun z : Fin n → ℝ => fun i => c*z i) ⁻¹' spectralGapFailure n (c*R) (c*η) =
      spectralGapFailure n R η := by
  ext z
  simp only [mem_preimage,spectralGapFailure,mem_setOf_eq]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  have h : c*R*(onScaleRankHeight j-onScaleRankHeight i)+c*η*onScaleInverseRank i =
      c*(R*(onScaleRankHeight j-onScaleRankHeight i)+η*onScaleInverseRank i) := by ring
  rw [h,← mul_sub,mul_lt_mul_iff_right₀ hc]

theorem dysonMotionMeasure_spectralGapFailure_scale {n : ℕ}
    {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) (x : closedChamber n) (R η : ℝ) :
    dysonMotionMeasure (c^2*τ) (scaleChamberPoint c hc.le x)
      (spectralGapFailure n (c*R) (c*η)) =
      dysonMotionMeasure τ x (spectralGapFailure n R η) := by
  have hScale : Measurable (fun z : Fin n → ℝ => fun i => c * z i) :=
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  rw [← dysonMotionMeasure_map_mul hc hτ, Measure.map_apply hScale
    (isOpen_spectralGapFailure _ _ _).measurableSet, preimage_mul_spectralGapFailure hc]

theorem dysonBridgeMarginal_spectralGap_le_of_boundedSupport {n : ℕ}
    {s t τ c B r R η : ℝ} (hs : 0 < s) (ht : 0 < t) (hτ : 0 < τ) (hc : 0 < c)
    (hVar : s*t/(s+t) = c^2*τ) (hB : 0 ≤ B) (hr : 0 < r)
    (X : HermitianCoordinates n) (y : closedChamber n)
    (hX : ∀ i, |hermitianCoordinateSpectrum X i| ≤ B) (hy : ∀ i, |y.val i| ≤ B)
    (q : ℝ≥0∞)
    (hDyson : ∀ x : closedChamber n, (∀ i, |x.val i| ≤ (B+r)/c) →
      dysonMotionMeasure τ x (spectralGapFailure n R η) ≤ q) :
    dysonBridgeMarginalMeasure s t
      ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩ y
      (spectralGapFailure n (c*R) (c*η)) ≤ q := by
  apply dysonBridgeMarginal_le_of_nearby_matrices hs ht X y
    (isOpen_spectralGapFailure _ _ _) q hr
  intro z hz
  let u := hermitianChordSpectrum s t X z
  have hZ (i : Fin n) : |hermitianCoordinateSpectrum (X+z) i| ≤ B+r := by
    have hd : dist (hermitianCoordinateSpectrum (X+z) i) (y.val i) ≤
        dist (hermitianCoordinateSpectrum (X+z)) y.val := dist_le_pi_dist _ _ _
    have hab : |hermitianCoordinateSpectrum (X+z) i - y.val i| ≤ r := by
      rw [← Real.dist_eq]
      exact hd.trans (mem_ball.mp hz).le
    calc
      _ = |(hermitianCoordinateSpectrum (X+z) i-y.val i)+y.val i| := by
        rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith [hy i])
  have hU (i : Fin n) : |u.val i| ≤ B+r :=
    hermitianChordSpectrum_abs_le hs ht (add_nonneg hB hr.le) X z
      (fun i => (hX i).trans (le_add_of_nonneg_right hr.le)) hZ i
  let a := scaleChamberPoint c⁻¹ (inv_nonneg.mpr hc.le) u
  have ha (i : Fin n) : |a.val i| ≤ (B+r)/c := by
    change |c⁻¹*u.val i| ≤ _
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hc.le),← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hU i) hc.le
  have hLift : scaleChamberPoint c hc.le a = u := by
    apply Subtype.ext
    funext i
    change c*(c⁻¹*u.val i) = u.val i
    rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  change dysonMotionMeasure (s*t/(s+t)) u (spectralGapFailure n (c*R) (c*η)) ≤ q
  rw [hVar,← hLift,dysonMotionMeasure_spectralGapFailure_scale hτ hc]
  exact hDyson a ha

end

end AggarwalHuang
