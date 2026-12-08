import AggarwalHuang.HermitianBrownianPath
import AggarwalHuang.BrownianUnitHolder
import AggarwalHuang.HermitianDyadicModulus
import AggarwalHuang.HermitianCoordinateCount

/-!
# A simultaneous modulus for the Hermitian Brownian eigenvalue process

The scalar Brownian modulus controls all independent real Hermitian
coordinates.  Their Euclidean norm bounds the matrix operator norm,
and the ordered eigenvalue perturbation inequality transfers the
same modulus simultaneously to every rank.
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

theorem finiteIncreasingEigenvalues_abs_sub_le_opNorm {n : ℕ}
    (A B : HermitianMatrix (Fin n)) (i : Fin n) :
    |finiteIncreasingEigenvalues A i-finiteIncreasingEigenvalues B i| ≤ ‖A.val-B.val‖ := by
  exact sortedEigenvalues_abs_sub_le_opNorm A B ((finCongr (Fintype.card_fin n)).symm i).rev

theorem hermitianBrownianAt_sub_eq {n : ℕ} (T : ℝ) (x : closedChamber n)
    (f : HermitianBrownianDrivers n) (s t : UnitTime) :
    (hermitianBrownianAt T x f t).val-(hermitianBrownianAt T x f s).val =
      Real.sqrt T • (hermitianOfCoordinates
        (hermitianBrownianCoordinateAt f t-hermitianBrownianCoordinateAt f s)).val := by
  unfold hermitianBrownianAt
  apply sub_eq_of_eq_add
  rw [←hermitianOfCoordinates_smul,←hermitianOfCoordinates_add]
  apply congrArg (fun z : HermitianCoordinate n → ℝ => (hermitianOfCoordinates z).val)
  change diagonalHermitianCoordinates x.val+Real.sqrt T • hermitianBrownianCoordinateAt f t =
    Real.sqrt T • (hermitianBrownianCoordinateAt f t-hermitianBrownianCoordinateAt f s)+
      (diagonalHermitianCoordinates x.val+Real.sqrt T • hermitianBrownianCoordinateAt f s)
  module

theorem hermitianBrownianDriverMeasure_matrix_modulus {n : ℕ} {T Q : ℝ}
    (hT : 0 ≤ T) (x : closedChamber n) (hQ : 5 ≤ Q) :
    let D := Fintype.card (HermitianCoordinate n)
    hermitianBrownianDriverMeasure n {f | ∃ s t : UnitTime,
      (19*Q*Real.sqrt ((D:ℝ)*T))*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) <
        ‖(hermitianBrownianAt T x f t).val-(hermitianBrownianAt T x f s).val‖} ≤
      ENNReal.ofReal (10*(D:ℝ)*Real.exp (-Q^2/2)) := by
  intro D
  let B : Set UnitPath := {p | ∃ s t : UnitTime,
    19*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|}
  let X (j : HermitianCoordinate n) (f : HermitianBrownianDrivers n) := f j
  let E (j : HermitianCoordinate n) := X j ⁻¹' B
  have hO : IsOpen B := by
    have hUnion : B=⋃ s : UnitTime,⋃ t : UnitTime,{p : UnitPath |
        19*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|} := by
      ext p
      simp only [B,mem_setOf_eq,mem_iUnion]
    rw [hUnion]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt continuous_const (by fun_prop)
  have hMass (j : HermitianCoordinate n) :
      hermitianBrownianDriverMeasure n (E j) ≤ ENNReal.ofReal (10*Real.exp (-Q^2/2)) := by
    have hX : Measurable (X j) := measurable_pi_apply j
    have hLaw : (hermitianBrownianDriverMeasure n).map (X j)=brownianUnitMeasure :=
      (measurePreserving_eval (fun _ : HermitianCoordinate n => brownianUnitMeasure) j).map_eq
    rw [show E j=X j ⁻¹' B from rfl,←Measure.map_apply hX hO.measurableSet,hLaw]
    exact brownianUnitMeasure_holder_oneThird_tail hQ
  have hSub : {f : HermitianBrownianDrivers n | ∃ s t : UnitTime,
      (19*Q*Real.sqrt ((D:ℝ)*T))*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) <
        ‖(hermitianBrownianAt T x f t).val-(hermitianBrownianAt T x f s).val‖} ⊆ ⋃ j,E j := by
    rintro f ⟨s,t,hBig⟩
    by_contra! hE
    let d := 19*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ)
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    let z := hermitianBrownianCoordinateAt f t-hermitianBrownianCoordinateAt f s
    have hδ (j : HermitianCoordinate n) : |z j| ≤ d := by
      by_contra! h
      exact hE (mem_iUnion.mpr ⟨j,s,t,h⟩)
    have hSum : (∑ j,z j^2) ≤ (D:ℝ)*d^2 := by
      calc
        _ ≤ ∑ _ : HermitianCoordinate n,d^2 := Finset.sum_le_sum fun j _ => by
          rw [←sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hd).mpr (hδ j)
        _ = _ := by simp [D,nsmul_eq_mul]
    have hMatrix : ‖(hermitianBrownianAt T x f t).val-(hermitianBrownianAt T x f s).val‖ ≤
        Real.sqrt T*(Real.sqrt (D:ℝ)*d) := by
      rw [hermitianBrownianAt_sub_eq,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      refine (hermitianOfCoordinates_opNorm_le z).trans ((Real.sqrt_le_sqrt hSum).trans_eq ?_)
      rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hd]
    have hCoeff : Real.sqrt T*(Real.sqrt (D:ℝ)*d)=
        (19*Q*Real.sqrt ((D:ℝ)*T))*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) := by
      rw [mul_comm (D:ℝ) T,Real.sqrt_mul hT]
      dsimp only [d]
      ring
    exact (not_lt_of_ge (hMatrix.trans_eq hCoeff)) hBig
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun j _ => hMass j).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  dsimp only [D]
  ring

def hermitianBrownianEigenModulusFailure (n : ℕ) (K : ℝ) : Set (HermitianBrownianEigenPath n) :=
  {p | ∃ i : Fin n,∃ s t : UnitTime,K*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t i-p s i|}

theorem isOpen_hermitianBrownianEigenModulusFailure (n : ℕ) (K : ℝ) :
    IsOpen (hermitianBrownianEigenModulusFailure n K) := by
  have hUnion : hermitianBrownianEigenModulusFailure n K=
      ⋃ i : Fin n,⋃ s : UnitTime,⋃ t : UnitTime,{p : HermitianBrownianEigenPath n |
        K*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t i-p s i|} := by
    ext p
    simp only [hermitianBrownianEigenModulusFailure,mem_setOf_eq,mem_iUnion]
  rw [hUnion]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (by fun_prop)

/-- All increasing ranks of the actual Dyson eigenvalue process
simultaneously obey the Brownian one-third modulus. -/
theorem hermitianBrownianEigenMeasure_modulus_bound {n : ℕ} {T Q : ℝ}
    (hT : 0 ≤ T) (x : closedChamber n) (hQ : 5 ≤ Q) :
    let D := Fintype.card (HermitianCoordinate n)
    hermitianBrownianEigenMeasure T x
      (hermitianBrownianEigenModulusFailure n (19*Q*Real.sqrt ((D:ℝ)*T))) ≤
      ENNReal.ofReal (10*(D:ℝ)*Real.exp (-Q^2/2)) := by
  intro D
  rw [hermitianBrownianEigenMeasure,Measure.map_apply
    (continuous_hermitianBrownianEigenPath T x).measurable
    (isOpen_hermitianBrownianEigenModulusFailure _ _).measurableSet]
  refine (measure_mono ?_).trans (hermitianBrownianDriverMeasure_matrix_modulus hT x hQ)
  rintro f ⟨i,s,t,h⟩
  exact ⟨s,t,h.trans_le (finiteIncreasingEigenvalues_abs_sub_le_opNorm _ _ i)⟩

theorem hermitianBrownianEigenMeasure_modulus_bound_dimension {n : ℕ} {T Q : ℝ}
    (hT : 0 ≤ T) (x : closedChamber n) (hQ : 5 ≤ Q) :
    hermitianBrownianEigenMeasure T x
      (hermitianBrownianEigenModulusFailure n (19*Q*Real.sqrt ((n:ℝ)^2*T))) ≤
      ENNReal.ofReal (10*(n:ℝ)^2*Real.exp (-Q^2/2)) := by
  simpa only [card_hermitianCoordinate_eq_sq,Nat.cast_pow] using
    hermitianBrownianEigenMeasure_modulus_bound hT x hQ

end
end AggarwalHuang
