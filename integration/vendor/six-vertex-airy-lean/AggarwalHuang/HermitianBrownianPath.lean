import AHPortCompat
import AggarwalHuang.HermitianDysonJoint
import SixVertexJams.BrownianLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A continuous Hermitian Brownian eigenvalue process

Independent real Brownian coordinate paths produce the Hermitian
matrix Brownian motion started from any ordered closed spectrum.
Its increasing eigenvalues form a continuous path, and every positive
time marginal is the actual Dyson motion law.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem brownianUnitMeasure_eval_map (τ : UnitTime) :
    brownianUnitMeasure.map (fun p : UnitPath => p τ) = gaussianReal 0 (τ:ℝ).toNNReal := by
  have h := brownianUnitMeasure_linearCombination_gaussian (fun _ : Fin 1 => τ) (fun _ => (1:ℝ))
  simpa only [Fin.sum_univ_one,one_mul,min_self] using h

abbrev HermitianBrownianDrivers (n : ℕ) := HermitianCoordinate n → UnitPath

def hermitianBrownianDriverMeasure (n : ℕ) : Measure (HermitianBrownianDrivers n) :=
  Measure.pi (fun _ : HermitianCoordinate n => brownianUnitMeasure)

instance (n : ℕ) : IsProbabilityMeasure (hermitianBrownianDriverMeasure n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : HermitianCoordinate n => brownianUnitMeasure)))

def hermitianBrownianCoordinateAt {n : ℕ} (f : HermitianBrownianDrivers n) (τ : UnitTime) :
    HermitianCoordinate n → ℝ := fun j => f j τ

theorem continuous_hermitianBrownianCoordinateAt {n : ℕ} :
    Continuous (fun p : HermitianBrownianDrivers n × UnitTime => hermitianBrownianCoordinateAt p.1 p.2) := by
  apply continuous_pi
  intro j
  exact continuous_eval.comp (((continuous_apply j).comp continuous_fst).prodMk continuous_snd)

def hermitianBrownianAt {n : ℕ} (T : ℝ) (x : closedChamber n)
    (f : HermitianBrownianDrivers n) (τ : UnitTime) : HermitianMatrix (Fin n) :=
  hermitianOfCoordinates (diagonalHermitianCoordinates x.val+Real.sqrt T • hermitianBrownianCoordinateAt f τ)

theorem continuous_hermitianBrownianAt {n : ℕ} (T : ℝ) (x : closedChamber n) :
    Continuous (fun p : HermitianBrownianDrivers n × UnitTime => hermitianBrownianAt T x p.1 p.2) :=
  continuous_hermitianOfCoordinates.comp (continuous_const.add
    (continuous_hermitianBrownianCoordinateAt.const_smul (Real.sqrt T)))

abbrev HermitianBrownianEigenPath (n : ℕ) := C(UnitTime,Fin n → ℝ)

instance (n : ℕ) : MeasurableSpace (HermitianBrownianEigenPath n) := borel _
instance (n : ℕ) : BorelSpace (HermitianBrownianEigenPath n) := ⟨rfl⟩

set_option maxHeartbeats 1000000 in
def hermitianBrownianEigenPath {n : ℕ} (T : ℝ) (x : closedChamber n)
    (f : HermitianBrownianDrivers n) : HermitianBrownianEigenPath n :=
  ⟨fun τ => finiteIncreasingEigenvalues (hermitianBrownianAt T x f τ),
    by
      have hA : Continuous (fun τ : UnitTime => hermitianBrownianAt T x f τ) := by
        apply (continuous_hermitianOfCoordinates (n := n)).comp
        have hC : Continuous (fun τ : UnitTime => fun i : HermitianCoordinate n => f i τ) :=
          continuous_pi fun i => (f i).continuous
        exact continuous_const.add (hC.const_smul (Real.sqrt T))
      exact (continuous_finiteIncreasingEigenvalues (n := n)).comp hA⟩

theorem continuous_hermitianBrownianEigenPath {n : ℕ} (T : ℝ) (x : closedChamber n) :
    Continuous (hermitianBrownianEigenPath T x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_finiteIncreasingEigenvalues.comp (continuous_hermitianBrownianAt T x)

def hermitianBrownianEigenMeasure {n : ℕ} (T : ℝ) (x : closedChamber n) :
    Measure (HermitianBrownianEigenPath n) :=
  (hermitianBrownianDriverMeasure n).map (hermitianBrownianEigenPath T x)

instance {n : ℕ} (T : ℝ) (x : closedChamber n) : IsProbabilityMeasure (hermitianBrownianEigenMeasure T x) :=
  Measure.isProbabilityMeasure_map (continuous_hermitianBrownianEigenPath T x).measurable.aemeasurable

theorem hermitianBrownianCoordinateAt_map (n : ℕ) (τ : UnitTime) :
    (hermitianBrownianDriverMeasure n).map (fun f => hermitianBrownianCoordinateAt f τ) =
      gaussianCoordinateMeasure (HermitianCoordinate n) (τ:ℝ) := by
  unfold hermitianBrownianDriverMeasure hermitianBrownianCoordinateAt gaussianCoordinateMeasure
  rw [Measure.pi_map_pi (fun _ => (continuous_eval_const τ).measurable.aemeasurable)]
  simp only [brownianUnitMeasure_eval_map]

theorem hermitianBrownianIncrementAt_map {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (τ : UnitTime) :
    (hermitianBrownianDriverMeasure n).map
      (fun f => Real.sqrt T • hermitianBrownianCoordinateAt f τ) =
      gaussianCoordinateMeasure (HermitianCoordinate n) (T*(τ:ℝ)) := by
  have hScalar : brownianUnitMeasure.map (fun p : UnitPath => Real.sqrt T*p τ) =
      gaussianReal 0 (T*(τ:ℝ)).toNNReal := by
    have hEq : (fun p : UnitPath => Real.sqrt T*p τ) =
        (fun r : ℝ => Real.sqrt T*r) ∘ (fun p : UnitPath => p τ) := rfl
    have hMul : Measurable (fun r : ℝ => Real.sqrt T*r) := measurable_const.mul measurable_id
    rw [hEq,←Measure.map_map hMul
      (continuous_eval_const τ).measurable,brownianUnitMeasure_eval_map,
      gaussianReal_map_const_mul,mul_zero]
    apply congrArg (gaussianReal 0)
    apply NNReal.eq
    simp only [NNReal.coe_mul,
      Real.coe_toNNReal _ τ.property.1,Real.coe_toNNReal _ (mul_nonneg hT τ.property.1),
      Real.sq_sqrt hT]
    rfl
  unfold hermitianBrownianDriverMeasure gaussianCoordinateMeasure
  change (Measure.pi (fun _ : HermitianCoordinate n => brownianUnitMeasure)).map
    (fun f j => Real.sqrt T*f j τ) = _
  have hF : Measurable (fun p : UnitPath => Real.sqrt T * p τ) :=
    measurable_const.mul (continuous_eval_const τ).measurable
  rw [Measure.pi_map_pi (fun _ => hF.aemeasurable)]
  simp only [hScalar]

private theorem hermitianBrownian_initial_spectrum {n : ℕ} (x : closedChamber n) :
    hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val) = x.val := by
  symm
  change x.val=finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x.val))
  refine finiteIncreasingEigenvalues_eq_of_prod_eq _ x.val x.property ?_
  rw [hermitianOfCoordinates_diagonal,Matrix.charpoly_diagonal]

/-- Every positive observation time of the constructed continuous
eigenvalue process has exactly the Dyson motion marginal. -/
theorem hermitianBrownianEigenMeasure_map_eval {n : ℕ} {T : ℝ}
    (hT : 0 < T) (x : closedChamber n) {τ : UnitTime} (hτ : 0 < (τ:ℝ)) :
    (hermitianBrownianEigenMeasure T x).map (fun p => p τ) =
      dysonMotionMeasure (T*(τ:ℝ)) x := by
  let H : (HermitianCoordinate n → ℝ) → (Fin n → ℝ) :=
    fun z => hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val+z)
  have hH : Measurable H := continuous_hermitianCoordinateSpectrum.measurable.comp
    (measurable_const.add measurable_id)
  have hIncrement : Measurable (fun f : HermitianBrownianDrivers n =>
      Real.sqrt T • hermitianBrownianCoordinateAt f τ) :=
    (((continuous_hermitianBrownianCoordinateAt.comp
      (continuous_id.prodMk continuous_const)).const_smul (Real.sqrt T))).measurable
  have hEq : (fun p : HermitianBrownianEigenPath n => p τ) ∘ hermitianBrownianEigenPath T x =
      H ∘ (fun f : HermitianBrownianDrivers n => Real.sqrt T • hermitianBrownianCoordinateAt f τ) := rfl
  rw [hermitianBrownianEigenMeasure,Measure.map_map (continuous_eval_const τ).measurable
    (continuous_hermitianBrownianEigenPath T x).measurable,hEq,
    ←Measure.map_map hH hIncrement,hermitianBrownianIncrementAt_map hT.le]
  have hLaw := gaussianCoordinateMeasure_map_add_spectrum (mul_pos hT hτ)
    (diagonalHermitianCoordinates x.val)
  have hStart : (⟨hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val),
      monotone_finiteIncreasingEigenvalues _⟩ : closedChamber n)=x :=
    Subtype.ext (hermitianBrownian_initial_spectrum x)
  exact hLaw.trans (congrArg (dysonMotionMeasure (T*(τ:ℝ))) hStart)

theorem hermitianBrownianEigenPath_monotone {n : ℕ} (T : ℝ) (x : closedChamber n)
    (f : HermitianBrownianDrivers n) (τ : UnitTime) : Monotone (hermitianBrownianEigenPath T x f τ) :=
  monotone_finiteIncreasingEigenvalues _

end
end AggarwalHuang
