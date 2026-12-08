import Mathlib.LinearAlgebra.UnitaryGroup
import AHPortCompat
import SixVertexJams.HermitianUnitaryCoordinates
import SixVertexJams.GaussianSpectralMoments
import SixVertexJams.BrownianGaussianTools
import SixVertexJams.DyadicBrownianJointLaw

/-!
# Isotropic Gaussian law on the independent Hermitian coordinates
-/

namespace SixVertexJams.Dyson

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ComplexConjugate

noncomputable section

open SixVertexJams.Brownian

theorem map_gaussianPi_linearTest {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (a : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 v)).map (fun z => ∑ i, a i * z i) =
      gaussianReal 0 (∑ i, (a i ^ 2).toNNReal * v) := by
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 v)
  have hI : iIndepFun (fun (i : ι) (z : ι → ℝ) => z i) μ :=
    iIndepFun_pi (X := fun _ : ι => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  have hL (i : ι) : μ.map (fun z => z i) = gaussianReal 0 v :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 v) i).map_eq
  exact gaussianReal_sum_independent_centered hI (fun i => measurable_pi_apply i)
    (fun _ => v) hL a Finset.univ

/-- A product of centered normal coordinates is invariant under Hermitian
unitary conjugation. -/
theorem gaussianPi_map_unitaryHermitianCoordinates {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (v : ℝ≥0) :
    (Measure.pi (fun _ : HermitianCoordinate n => gaussianReal 0 v)).map
      (unitaryHermitianCoordinates U) = Measure.pi (fun _ => gaussianReal 0 v) := by
  let μ := Measure.pi (fun _ : HermitianCoordinate n => gaussianReal 0 v)
  let S := unitaryHermitianCoordinates U
  have hS : Measurable S := S.toLinearMap.continuous_of_finiteDimensional.measurable
  apply finiteRealMeasure_ext_of_linear_combinations
  intro a
  let b := S.symm a
  let L (w z : HermitianCoordinate n → ℝ) := ∑ i, w i * z i
  have hL : Measurable (L a) := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i)
  have he : L a ∘ S = L b := by
    funext z
    have h := sum_mul_unitaryHermitianCoordinates U b z
    change L (S b) (S z) = L b z at h
    rw [show S b = a from S.apply_symm_apply _] at h
    exact h
  have hV : (∑ i, (b i ^ 2).toNNReal * v) = ∑ i, (a i ^ 2).toNNReal * v := by
    have h := sum_sq_unitaryHermitianCoordinates U b
    change (∑ i, (S b i) ^ 2) = ∑ i, b i ^ 2 at h
    rw [show S b = a from S.apply_symm_apply _] at h
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
    rw [← Finset.sum_mul, ← Finset.sum_mul, h]
  change (μ.map S).map (L a) = μ.map (L a)
  rw [Measure.map_map hL hS, he, show μ.map (L b) = _ from map_gaussianPi_linearTest v b,
    show μ.map (L a) = _ from map_gaussianPi_linearTest v a, hV]

/-- Hermitian Gaussian transition on ordered eigenvalue vectors. The
underlying Gaussian coordinates have variance `t` and diagonal mean `x`. -/
def hermitianGaussianSpectralMeasure {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (Measure.pi fun i : HermitianCoordinate n => gaussianReal (diagonalHermitianCoordinates x i) t.toNNReal).map
    (fun z => finiteIncreasingEigenvalues (hermitianOfCoordinates z))

theorem continuous_hermitianGaussianSpectralSample {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (HermitianCoordinate n → ℝ) =>
      finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates p.1 + p.2))) := by
  apply continuous_finiteIncreasingEigenvalues.comp
  apply continuous_hermitianOfCoordinates.comp
  have hD : Continuous (diagonalHermitianCoordinates (n := n)) := by
    apply continuous_pi
    intro k
    cases k
    · exact continuous_apply _
    · exact continuous_const
  exact (hD.comp continuous_fst).add continuous_snd

instance (n : ℕ) (t : ℝ) (x : Fin n → ℝ) : IsProbabilityMeasure (hermitianGaussianSpectralMeasure t x) :=
  Measure.isProbabilityMeasure_map
    (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable.aemeasurable

end

end SixVertexJams.Dyson
