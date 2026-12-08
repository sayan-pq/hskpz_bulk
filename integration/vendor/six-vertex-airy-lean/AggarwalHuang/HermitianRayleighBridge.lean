import AggarwalHuang.GaussianBridgeCombination
import SixVertexJams.HermitianBrownianBridge
import SixVertexJams.HermitianTraceCoordinates

/-!
# The law of a fixed-direction Rayleigh bridge

Hilbert–Schmidt coordinates turn the Rayleigh form into a real linear
combination of independent scalar bridges. The rank-one Hermitian matrix
for a unit vector has squared Hilbert–Schmidt norm one.
-/

namespace AggarwalHuang

open Matrix MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BigOperators ComplexConjugate

noncomputable section

private theorem hermitianOfCoordinates_add {n : ℕ} (a b : HermitianCoordinate n → ℝ) :
    (hermitianOfCoordinates (a + b)).val =
      (hermitianOfCoordinates a).val + (hermitianOfCoordinates b).val := by
  ext i j
  rw [Matrix.add_apply]
  have hUpper (i j : Fin n) (h : i < j) :
      upperHemCoords (a + b) i j h = upperHemCoords a i j h + upperHemCoords b i j h := by
    simp only [upperHemCoords, Pi.add_apply, Complex.ofReal_add]
    ring
  rcases lt_trichotomy i j with hij | hij | hji
  · simpa only [hermitianOfCoordinates, dif_pos hij] using! hUpper i j hij
  · subst j
    simp [hermitianOfCoordinates, Pi.add_apply, Complex.ofReal_add]
  · simp only [hermitianOfCoordinates, dif_neg (not_lt.mpr hji.le),
      dif_pos hji, hUpper, map_add]

/-- Polarization of the squared Euclidean coordinate norm. -/
theorem trace_mul_hermitianOfCoordinates {n : ℕ} (a b : HermitianCoordinate n → ℝ) :
    ((hermitianOfCoordinates a).val * (hermitianOfCoordinates b).val).trace.re =
      ∑ k, a k * b k := by
  let A := (hermitianOfCoordinates a).val
  let B := (hermitianOfCoordinates b).val
  have hS := trace_sq_hermitianOfCoordinates (a + b)
  rw [hermitianOfCoordinates_add, pow_two, add_mul, mul_add, mul_add,
    trace_add, trace_add, trace_add, Complex.add_re, Complex.add_re, Complex.add_re] at hS
  change (A * A).trace.re + (A * B).trace.re + ((B * A).trace.re + (B * B).trace.re) =
    ∑ k, (a k + b k) ^ 2 at hS
  rw [trace_mul_comm B A] at hS
  have ha : (A * A).trace.re = ∑ k, a k ^ 2 := by
    simpa only [pow_two] using trace_sq_hermitianOfCoordinates a
  have hb : (B * B).trace.re = ∑ k, b k ^ 2 := by
    simpa only [pow_two] using trace_sq_hermitianOfCoordinates b
  have hR : (∑ k, (a k + b k) ^ 2) =
      (∑ k, a k ^ 2) + 2 * (∑ k, a k * b k) + (∑ k, b k ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [ha, hb, hR] at hS
  change (A * B).trace.re = _
  linarith only [hS]

private def rankOneHermitian {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) : HermitianMatrix (Fin n) :=
  ⟨vecMulVec (⇑v) (star ⇑v), IsHermitian.ext_iff.mpr fun i j => by
    simp only [vecMulVec_apply, Pi.star_apply, StarMul.star_mul, star_star]⟩

private theorem rankOne_trace_mul {n : ℕ} (A : HermitianMatrix (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) :
    (A.val * (rankOneHermitian v).val).trace =
      dotProduct (star ⇑v) (A.val *ᵥ ⇑v) := by
  change (A.val * vecMulVec (⇑v) (star ⇑v)).trace = _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private theorem star_dotProduct_self_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    dotProduct (star ⇑v) (⇑v) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem rankOne_trace_sq {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    (((rankOneHermitian v).val) ^ 2).trace.re = ‖v‖ ^ 4 := by
  change ((vecMulVec (⇑v) (star ⇑v)) ^ 2).trace.re = _
  rw [pow_two, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul, trace_vecMulVec]
  change (dotProduct (star ⇑v) (⇑v) * dotProduct (⇑v) (star ⇑v)).re = _
  rw [dotProduct_comm (⇑v) (star ⇑v), star_dotProduct_self_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Real Hilbert–Schmidt coefficients of the Rayleigh functional. -/
def hermitianRayleighCoefficients {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    HermitianCoordinate n → ℝ :=
  coordinatesOfHermitian (rankOneHermitian v)

theorem sq_sum_hermitianRayleighCoefficients {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ∑ k, hermitianRayleighCoefficients v k ^ 2 = ‖v‖ ^ 4 := by
  rw [← trace_sq_hermitianOfCoordinates, hermitianRayleighCoefficients,
    hermitianOfCoordinates_coordinatesOfHermitian]
  exact rankOne_trace_sq v

private def coordinateDriverIndex {n : ℕ} : HermitianCoordinate n → Bool × Fin n × Fin n
  | .inl i => (false, i, i)
  | .inr (ij, b) => (b, ij.val.1, ij.val.2)

private theorem coordinateDriverIndex_injective {n : ℕ} :
    Function.Injective (coordinateDriverIndex (n := n)) := by
  intro x y h
  rcases x with i | ⟨ij, b⟩ <;> rcases y with j | ⟨kl, c⟩
  · exact congrArg Sum.inl (congrArg (fun p => p.2.1) h)
  · have h₁ : i = kl.val.1 := congrArg (fun p => p.2.1) h
    have h₂ : i = kl.val.2 := congrArg (fun p => p.2.2) h
    exact (kl.property.ne (h₁.symm.trans h₂)).elim
  · have h₁ : ij.val.1 = j := congrArg (fun p => p.2.1) h
    have h₂ : ij.val.2 = j := congrArg (fun p => p.2.2) h
    exact (ij.property.ne (h₁.trans h₂.symm)).elim
  · have h₁ : b = c := congrArg Prod.fst h
    have h₂ : ij = kl := Subtype.ext (congrArg Prod.snd h)
    subst kl
    subst c
    rfl

private def independentCoordinatePaths {n : ℕ} (f : HermitianBridgeDrivers n) :
    HermitianCoordinate n → UnitPath :=
  fun k => f (coordinateDriverIndex k)

private theorem continuous_independentCoordinatePaths (n : ℕ) :
    Continuous (independentCoordinatePaths (n := n)) :=
  continuous_pi fun _ => continuous_apply _

private theorem map_independentCoordinatePaths (n : ℕ) :
    (hermitianBridgeDriverMeasure n).map independentCoordinatePaths =
      Measure.pi (fun _ : HermitianCoordinate n => brownianUnitBridgeMeasure) := by
  let ι := Bool × Fin n × Fin n
  let μ := hermitianBridgeDriverMeasure n
  have hI : iIndepFun (fun (k : ι) (f : HermitianBridgeDrivers n) => f k) μ :=
    iIndepFun_pi (μ := fun _ : ι => brownianUnitBridgeMeasure)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hI' : iIndepFun (fun (k : HermitianCoordinate n) (f : HermitianBridgeDrivers n) =>
      f (coordinateDriverIndex k)) μ :=
    hI.precomp coordinateDriverIndex_injective
  change μ.map (fun f k => f (coordinateDriverIndex k)) = _
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k =>
    (measurable_pi_apply (coordinateDriverIndex k)).aemeasurable)).mp hI']
  apply congrArg Measure.pi
  funext k
  exact (measurePreserving_eval (fun _ : ι => brownianUnitBridgeMeasure)
    (coordinateDriverIndex k)).map_eq

private theorem hermitianBridgeAt_eq_hermitianOfCoordinates {n : ℕ}
    (f : HermitianBridgeDrivers n) (t : UnitTime) :
    hermitianBridgeAt f t = hermitianOfCoordinates (fun k => independentCoordinatePaths f k t) := by
  apply Subtype.ext
  ext i j
  rcases lt_trichotomy i j with hij | hij | hji
  · simp only [hermitianBridgeAt, if_pos hij, hermitianOfCoordinates, dif_pos hij]
    rfl
  · subst j
    simp [hermitianBridgeAt, hermitianOfCoordinates, independentCoordinatePaths, coordinateDriverIndex]
  · simp only [hermitianBridgeAt, if_neg (not_lt.mpr hji.le), if_pos hji,
      hermitianOfCoordinates, dif_neg (not_lt.mpr hji.le), dif_pos hji]
    rfl

/-- The continuous real Rayleigh quadratic form of the bridge at a fixed vector. -/
def hermitianRayleighPath {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (f : HermitianBridgeDrivers n) : UnitPath :=
  bridgeLinearCombination (hermitianRayleighCoefficients v) (independentCoordinatePaths f)

theorem continuous_hermitianRayleighPath {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    Continuous (hermitianRayleighPath v) :=
  (continuous_bridgeLinearCombination _).comp (continuous_independentCoordinatePaths n)

theorem hermitianRayleighPath_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (f : HermitianBridgeDrivers n) (t : UnitTime) :
    hermitianRayleighPath v f t = (dotProduct (star ⇑v) ((hermitianBridgeAt f t).val *ᵥ ⇑v)).re := by
  simp only [hermitianRayleighPath, bridgeLinearCombination,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← rankOne_trace_mul, hermitianBridgeAt_eq_hermitianOfCoordinates,
    ← hermitianOfCoordinates_coordinatesOfHermitian (rankOneHermitian v),
    trace_mul_hermitianOfCoordinates]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- For a unit vector, the real Rayleigh path has standard scalar
Brownian bridge law. -/
theorem map_hermitianRayleighPath_of_norm_one {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (hv : ‖v‖ = 1) :
    (hermitianBridgeDriverMeasure n).map (hermitianRayleighPath v) = brownianUnitBridgeMeasure := by
  change (hermitianBridgeDriverMeasure n).map
    (bridgeLinearCombination (hermitianRayleighCoefficients v) ∘ independentCoordinatePaths) = _
  rw [← Measure.map_map (continuous_bridgeLinearCombination _).measurable
    (continuous_independentCoordinatePaths n).measurable, map_independentCoordinatePaths]
  apply map_bridgeLinearCombination_of_sq_sum_one
  rw [sq_sum_hermitianRayleighCoefficients, hv, one_pow]

end

end AggarwalHuang
