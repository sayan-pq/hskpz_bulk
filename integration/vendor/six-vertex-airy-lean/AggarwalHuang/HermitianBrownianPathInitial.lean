import AggarwalHuang.HermitianBrownianPath
import SixVertexJams.BrownianBridge

/-!
# Initial data and ordering of the actual Hermitian Brownian path

The coordinate Brownian paths vanish at time zero almost surely.
The constructed eigenvalue process therefore starts at its prescribed
closed source, and its time-zero marginal is exactly the Dirac law.
Every sample is ordered at every time.  A zero horizon gives a
constant path; positive horizons retain the already proved Dyson
marginals at all positive observation times.
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem hermitianBrownianDriverMeasure_initial_ae (n : ℕ) :
    ∀ᵐ f ∂hermitianBrownianDriverMeasure n, ∀ j,f j unitTimeZero=0 := by
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval (fun _ : HermitianCoordinate n => brownianUnitMeasure) j).quasiMeasurePreserving.ae
    brownianUnitMeasure_zero_ae

theorem hermitianBrownianEigenPath_initial_of_coordinate_zero {n : ℕ}
    (T : ℝ) (x : closedChamber n) (f : HermitianBrownianDrivers n)
    (hZero : ∀ j,f j unitTimeZero=0) :
    hermitianBrownianEigenPath T x f unitTimeZero=x.val := by
  have hC : hermitianBrownianCoordinateAt f unitTimeZero=0 := funext hZero
  change finiteIncreasingEigenvalues (hermitianOfCoordinates
    (diagonalHermitianCoordinates x.val+Real.sqrt T • hermitianBrownianCoordinateAt f unitTimeZero))=x.val
  rw [hC,smul_zero,add_zero]
  symm
  refine finiteIncreasingEigenvalues_eq_of_prod_eq _ x.val x.property ?_
  rw [hermitianOfCoordinates_diagonal,Matrix.charpoly_diagonal]

theorem hermitianBrownianEigenMeasure_initial_ae {n : ℕ} (T : ℝ) (x : closedChamber n) :
    ∀ᵐ p ∂hermitianBrownianEigenMeasure T x,p unitTimeZero=x.val := by
  rw [hermitianBrownianEigenMeasure,ae_map_iff
    (continuous_hermitianBrownianEigenPath T x).measurable.aemeasurable
    (isClosed_eq (continuous_eval_const (x := unitTimeZero)) continuous_const).measurableSet]
  filter_upwards [hermitianBrownianDriverMeasure_initial_ae n] with f hf
  exact hermitianBrownianEigenPath_initial_of_coordinate_zero T x f hf

theorem hermitianBrownianEigenMeasure_map_eval_zero {n : ℕ} (T : ℝ) (x : closedChamber n) :
    (hermitianBrownianEigenMeasure T x).map (fun p => p unitTimeZero)=Measure.dirac x.val := by
  rw [Measure.map_congr (hermitianBrownianEigenMeasure_initial_ae T x),Measure.map_const,
    measure_univ,one_smul]

theorem hermitianBrownianEigenMeasure_ordered_ae {n : ℕ} (T : ℝ) (x : closedChamber n) :
    ∀ᵐ p ∂hermitianBrownianEigenMeasure T x,∀ τ : UnitTime,Monotone (p τ) := by
  have hMeas : MeasurableSet {p : HermitianBrownianEigenPath n | ∀ τ : UnitTime,Monotone (p τ)} := by
    have hEq : {p : HermitianBrownianEigenPath n | ∀ τ : UnitTime,Monotone (p τ)}=
        ⋂ τ : UnitTime,(fun p : HermitianBrownianEigenPath n => p τ) ⁻¹' {z : Fin n → ℝ | Monotone z} := by
      ext p
      simp
    rw [hEq]
    exact (isClosed_iInter fun τ => isClosed_monotone.preimage (continuous_eval_const (x := τ))).measurableSet
  rw [hermitianBrownianEigenMeasure,ae_map_iff
    (continuous_hermitianBrownianEigenPath T x).measurable.aemeasurable hMeas]
  exact ae_of_all _ fun f τ => hermitianBrownianEigenPath_monotone T x f τ

/-- Including zero observation time requires the Dirac extension of
the positive-time Dyson transition density. -/
theorem hermitianBrownianEigenMeasure_map_eval_including_zero {n : ℕ} {T : ℝ}
    (hT : 0 < T) (x : closedChamber n) (τ : UnitTime) :
    (hermitianBrownianEigenMeasure T x).map (fun p => p τ)=
      if 0 < (τ:ℝ) then dysonMotionMeasure (T*(τ:ℝ)) x else Measure.dirac x.val := by
  by_cases hτ : 0 < (τ:ℝ)
  · rw [if_pos hτ]
    exact hermitianBrownianEigenMeasure_map_eval hT x hτ
  · rw [if_neg hτ]
    have hτZero : τ=unitTimeZero := Subtype.ext (le_antisymm (le_of_not_gt hτ) τ.property.1)
    rw [hτZero]
    exact hermitianBrownianEigenMeasure_map_eval_zero T x

theorem hermitianBrownianEigenPath_zero_horizon {n : ℕ} (x : closedChamber n)
    (f : HermitianBrownianDrivers n) (τ : UnitTime) :
    hermitianBrownianEigenPath 0 x f τ=x.val := by
  change finiteIncreasingEigenvalues (hermitianOfCoordinates
    (diagonalHermitianCoordinates x.val+Real.sqrt 0 • hermitianBrownianCoordinateAt f τ))=x.val
  rw [Real.sqrt_zero,zero_smul,add_zero]
  symm
  refine finiteIncreasingEigenvalues_eq_of_prod_eq _ x.val x.property ?_
  rw [hermitianOfCoordinates_diagonal,Matrix.charpoly_diagonal]

theorem hermitianBrownianEigenMeasure_zero_horizon_map_eval {n : ℕ} (x : closedChamber n)
    (τ : UnitTime) :
    (hermitianBrownianEigenMeasure 0 x).map (fun p => p τ)=Measure.dirac x.val := by
  rw [hermitianBrownianEigenMeasure,Measure.map_map (continuous_eval_const τ).measurable
    (continuous_hermitianBrownianEigenPath 0 x).measurable]
  have hEq : (fun p : HermitianBrownianEigenPath n => p τ) ∘ hermitianBrownianEigenPath 0 x=
      (fun _ : HermitianBrownianDrivers n => x.val) :=
    funext fun f => hermitianBrownianEigenPath_zero_horizon x f τ
  rw [hEq,Measure.map_const,measure_univ,one_smul]

end
end AggarwalHuang
