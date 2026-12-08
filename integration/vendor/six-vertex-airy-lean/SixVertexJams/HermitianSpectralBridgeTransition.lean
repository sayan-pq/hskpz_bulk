import AHPortCompat
import SixVertexJams.HermitianBridgeTransition
import SixVertexJams.HermitianDysonTransition
import SixVertexJams.ClosedBridgeSuffix

/-!
# The adapted eigenvalue transition of a Hermitian bridge

The matrix innovation is isotropic in its real coordinates. Its
spectral law therefore depends on the previous matrix only through
its ordered eigenvalues.
-/

namespace SixVertexJams.Dyson

open Brownian MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal BoundedContinuousFunction

noncomputable section

/-- The increasing spectrum commutes with multiplication by a nonnegative scalar. -/
theorem finiteIncreasingEigenvalues_hermitianOfCoordinates_smul {n : ℕ}
    {a : ℝ} (ha : 0 ≤ a) (z : HermitianCoordinate n → ℝ) :
    finiteIncreasingEigenvalues (hermitianOfCoordinates (a • z)) =
      a • finiteIncreasingEigenvalues (hermitianOfCoordinates z) := by
  let x := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  let d := diagonalHermitianCoordinates x
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing (hermitianOfCoordinates z)
  let T := unitaryHermitianCoordinates U
  have hTd : T d = z := by
    apply hermitianOfCoordinates_injective
    rw [hermitianOfCoordinates_unitaryHermitianCoordinates]
    apply Subtype.ext
    change (U : Matrix (Fin n) (Fin n) ℂ) * (hermitianOfCoordinates d).val *
      star (U : Matrix (Fin n) (Fin n) ℂ) = _
    rw [hermitianOfCoordinates_diagonal]
    exact hU.symm
  have hd : a • d = diagonalHermitianCoordinates (a • x) := by
    funext i
    cases i <;> simp [d, diagonalHermitianCoordinates]
  rw [← hTd, ← T.map_smul, hermitianOfCoordinates_unitaryHermitianCoordinates,
    finiteIncreasingEigenvalues_unitaryConjugateHermitian, hd, hTd]
  symm
  apply finiteIncreasingEigenvalues_eq_of_prod_eq
  · intro i j h
    exact mul_le_mul_of_nonneg_left (monotone_finiteIncreasingEigenvalues _ h) ha
  · rw [hermitianOfCoordinates_diagonal, Matrix.charpoly_diagonal]

private theorem continuous_coordinatePaths_eval {n : ℕ} :
    Continuous (fun q : (HermitianCoordinate n → UnitPath) × UnitTime => fun i => q.1 i q.2) := by
  apply continuous_pi
  intro i
  exact continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

/-- Continuous path of increasingly ordered eigenvalues of a path of real Hermitian coordinates. -/
def spectralBridgeFamily {n : ℕ} (p : HermitianCoordinate n → UnitPath) : BridgeFamily n :=
  fun i => ⟨fun t => finiteIncreasingEigenvalues (hermitianOfCoordinates fun j => p j t) i,
    (continuous_apply i).comp (continuous_finiteIncreasingEigenvalues.comp
      (continuous_hermitianOfCoordinates.comp (continuous_coordinatePaths_eval.comp
        (continuous_const.prodMk continuous_id))))⟩

theorem continuous_spectralBridgeFamily {n : ℕ} : Continuous (@spectralBridgeFamily n) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_apply i).comp (continuous_finiteIncreasingEigenvalues.comp
    (continuous_hermitianOfCoordinates.comp continuous_coordinatePaths_eval))

/-- The Hermitian bridge eigenvalues, arranged increasingly and indexed by paths. -/
def hermitianBridgeFamilySample {n : ℕ} (f : HermitianBridgeDrivers n) : BridgeFamily n :=
  spectralBridgeFamily (hermitianBridgeCoordinatePaths f)

theorem continuous_hermitianBridgeFamilySample {n : ℕ} :
    Continuous (@hermitianBridgeFamilySample n) :=
  continuous_spectralBridgeFamily.comp continuous_hermitianBridgeCoordinatePaths

theorem observeBridgeFamily_hermitianBridgeFamilySample {n : ℕ} (f : HermitianBridgeDrivers n) (t : UnitTime) :
    observeBridgeFamily t (hermitianBridgeFamilySample f) =
      finiteIncreasingEigenvalues (hermitianBridgeAt f t) := by
  rw [hermitianBridgeAt_eq_hermitianOfCoordinates]
  rfl

theorem spectralBridgeFamily_prefix {n : ℕ} (f : HermitianBridgeDrivers n) (s : UnitTime) :
    spectralBridgeFamily (hermitianBridgePrefix s f) =
      fun i => bridgePrefix s (hermitianBridgeFamilySample f i) := by
  funext i
  apply ContinuousMap.ext
  intro t
  rfl

def hermitianBridgeFamilyMeasure (n : ℕ) : Measure (BridgeFamily n) :=
  (hermitianBridgeDriverMeasure n).map hermitianBridgeFamilySample

instance (n : ℕ) : IsProbabilityMeasure (hermitianBridgeFamilyMeasure n) :=
  Measure.isProbabilityMeasure_map continuous_hermitianBridgeFamilySample.measurable.aemeasurable

def hermitianBridgeFamilyLaw (n : ℕ) : ProbabilityMeasure (BridgeFamily n) :=
  ⟨hermitianBridgeFamilyMeasure n, inferInstance⟩

/-- Reindex the decreasing eigenvalue vectors as increasing coordinate paths. -/
def increasingFamilyOfHermitianEigenPath {n : ℕ} (p : HermitianEigenPath n) : BridgeFamily n :=
  fun i => ⟨fun t => p t (((finCongr (Fintype.card_fin n)).symm i).rev),
    (continuous_apply _).comp p.continuous⟩

theorem continuous_increasingFamilyOfHermitianEigenPath {n : ℕ} :
    Continuous (@increasingFamilyOfHermitianEigenPath n) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_apply _).comp continuous_eval

theorem hermitianBridgeFamilyMeasure_eq_map_eigenMeasure (n : ℕ) :
    hermitianBridgeFamilyMeasure n =
      (hermitianBridgeEigenMeasure n).map increasingFamilyOfHermitianEigenPath := by
  rw [hermitianBridgeFamilyMeasure, hermitianBridgeEigenMeasure,
    Measure.map_map continuous_increasingFamilyOfHermitianEigenPath.measurable
      continuous_hermitianBridgeEigenPath.measurable]
  congr 1

theorem hermitianBridgeFamilyMeasure_ordered_ae (n : ℕ) :
    ∀ᵐ p ∂hermitianBridgeFamilyMeasure n, ∀ t : UnitTime, Monotone (observeBridgeFamily t p) := by
  have hm : MeasurableSet {p : BridgeFamily n | ∀ t : UnitTime, Monotone (observeBridgeFamily t p)} := by
    have he : {p : BridgeFamily n | ∀ t : UnitTime, Monotone (observeBridgeFamily t p)} =
        ⋂ t : UnitTime, (observeBridgeFamily t) ⁻¹' {x : Fin n → ℝ | Monotone x} := by
      ext p
      simp
    rw [he]
    exact (isClosed_iInter fun t => isClosed_monotone.preimage
      (continuous_observeBridgeFamily t)).measurableSet
  rw [hermitianBridgeFamilyMeasure,
    ae_map_iff continuous_hermitianBridgeFamilySample.measurable.aemeasurable hm]
  exact ae_of_all _ fun f t => by
    rw [observeBridgeFamily_hermitianBridgeFamilySample]
    exact monotone_finiteIncreasingEigenvalues _

theorem hermitianBridgeFamilyMeasure_endpoints_ae (n : ℕ) :
    ∀ᵐ p ∂hermitianBridgeFamilyMeasure n,
      observeBridgeFamily unitTimeZero p = 0 ∧ observeBridgeFamily unitTimeOne p = 0 := by
  have h : ∀ᵐ f ∂hermitianBridgeDriverMeasure n,
      ∀ k, f k unitTimeZero = 0 ∧ f k unitTimeOne = 0 := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun _ : Bool × Fin n × Fin n => brownianUnitBridgeMeasure) k)
      |>.quasiMeasurePreserving.ae brownianUnitBridgeMeasure_endpoints_ae
  have hm : MeasurableSet {p : BridgeFamily n |
      observeBridgeFamily unitTimeZero p = 0 ∧ observeBridgeFamily unitTimeOne p = 0} :=
    ((isClosed_eq (continuous_observeBridgeFamily _) continuous_const).inter
      (isClosed_eq (continuous_observeBridgeFamily _) continuous_const)).measurableSet
  rw [hermitianBridgeFamilyMeasure,
    ae_map_iff continuous_hermitianBridgeFamilySample.measurable.aemeasurable hm]
  filter_upwards [h] with f hf
  have hz : finiteIncreasingEigenvalues (hermitianOfCoordinates (0 : HermitianCoordinate n → ℝ)) = 0 := by
    simpa only [zero_smul] using finiteIncreasingEigenvalues_hermitianOfCoordinates_smul
      (a := (0 : ℝ)) le_rfl (0 : HermitianCoordinate n → ℝ)
  have he (u : UnitTime) (hu : ∀ k, f k u = 0) :
      observeBridgeFamily u (hermitianBridgeFamilySample f) = 0 := by
    rw [observeBridgeFamily_hermitianBridgeFamilySample, hermitianBridgeAt_eq_hermitianOfCoordinates]
    have hw : hermitianBridgeCoordinateAt f u = 0 := by
      funext i
      exact hu (hermitianCoordinateDriver n i)
    rw [hw, hz]
  exact ⟨he _ fun k => (hf k).1, he _ fun k => (hf k).2⟩

theorem bridgeOneStepScale_nonneg (s t : UnitTime) : 0 ≤ bridgeOneStepScale s t :=
  div_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr s.property.2)

theorem bridgeOneStepVariance_pos {s t : UnitTime} (hst : s < t) (ht : (t : ℝ) < 1) :
    0 < bridgeOneStepVariance s t :=
  div_pos (mul_pos (sub_pos.mpr hst) (sub_pos.mpr ht)) (sub_pos.mpr ((show (s : ℝ) < (t : ℝ) from hst).trans ht))

private theorem centered_gaussian_spectral_bridgeStep {n : ℕ}
    (s t : UnitTime) (hst : s < t) (ht : (t : ℝ) < 1)
    (z : HermitianCoordinate n → ℝ) :
    (Measure.pi fun _ : HermitianCoordinate n =>
      gaussianReal 0 (bridgeOneStepVariance s t).toNNReal).map
      (fun w => finiteIncreasingEigenvalues (hermitianOfCoordinates
        (bridgeOneStepScale s t • z + w))) =
      hermitianGaussianSpectralMeasure (bridgeOneStepVariance s t)
        (bridgeOneStepScale s t • finiteIncreasingEigenvalues (hermitianOfCoordinates z)) := by
  let a := bridgeOneStepScale s t
  let v := bridgeOneStepVariance s t
  let X := a • z
  have hS : Measurable (fun w : HermitianCoordinate n → ℝ =>
    finiteIncreasingEigenvalues (hermitianOfCoordinates w)) :=
    (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable
  have ha : Measurable (fun w : HermitianCoordinate n → ℝ => X + w) :=
    measurable_const.add measurable_id
  have hv := bridgeOneStepVariance_pos hst ht
  change (Measure.pi fun _ : HermitianCoordinate n => gaussianReal 0 v.toNNReal).map
    ((fun w => finiteIncreasingEigenvalues (hermitianOfCoordinates w)) ∘ (fun w => X + w)) = _
  rw [← Measure.map_map hS ha, gaussianPi_map_add, gaussianHermitianSpectrumMeasure_eq_dysonMotionMeasure X hv]
  let y : closedChamber n := ⟨a • finiteIncreasingEigenvalues (hermitianOfCoordinates z),
    fun i j h => mul_le_mul_of_nonneg_left (monotone_finiteIncreasingEigenvalues _ h)
      (bridgeOneStepScale_nonneg s t)⟩
  change _ = hermitianGaussianSpectralMeasure _ y.val
  rw [hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure hv y]
  congr 1
  exact Subtype.ext (finiteIncreasingEigenvalues_hermitianOfCoordinates_smul
    (bridgeOneStepScale_nonneg s t) z)

/-- The Hermitian bridge's adapted spectral transition, tested against a
bounded continuous function of the past and another of the next spectrum. -/
theorem integral_hermitianBridgeFamily_prefix_observe {n : ℕ}
    (s t : UnitTime) (hst : s < t) (ht : (t : ℝ) < 1)
    (ψ : BridgeFamily n →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p, ψ (fun i => bridgePrefix s (p i)) * g (observeBridgeFamily t p)
      ∂hermitianBridgeFamilyMeasure n) =
    ∫ p, ψ (fun i => bridgePrefix s (p i)) *
      (∫ y, g y ∂hermitianGaussianSpectralMeasure (bridgeOneStepVariance s t)
        (bridgeOneStepScale s t • observeBridgeFamily s p))
      ∂hermitianBridgeFamilyMeasure n := by
  let K (p : BridgeFamily n) : BridgeFamily n := fun i => bridgePrefix s (p i)
  have hK : Continuous K := continuous_pi fun i =>
    (continuous_bridgePrefix s).comp (continuous_apply i)
  let V (w : HermitianCoordinate n → ℝ) := finiteIncreasingEigenvalues (hermitianOfCoordinates w)
  have hV : Continuous V := continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates
  let A := hermitianBridgeFamilySample (n := n)
  have hA : Measurable A := continuous_hermitianBridgeFamilySample.measurable
  let Ψ := ψ.compContinuous ⟨spectralBridgeFamily, continuous_spectralBridgeFamily⟩
  let G := g.compContinuous ⟨V, hV⟩
  let v := bridgeOneStepVariance s t
  let a := bridgeOneStepScale s t
  have hs : (s : ℝ) < 1 := (show (s : ℝ) < (t : ℝ) from hst).trans ht
  have hLeft : AEStronglyMeasurable (fun p => ψ (K p) * g (observeBridgeFamily t p))
      (hermitianBridgeFamilyMeasure n) :=
    ((ψ.continuous.comp hK).mul (g.continuous.comp (continuous_observeBridgeFamily t))).aestronglyMeasurable
  have hRight : AEStronglyMeasurable (fun p => ψ (K p) *
      (∫ y, g y ∂hermitianGaussianSpectralMeasure v (a • observeBridgeFamily s p)))
      (hermitianBridgeFamilyMeasure n) := by
    apply (ψ.continuous.comp hK).aestronglyMeasurable.mul
    have hF : StronglyMeasurable (fun q : (Fin n → ℝ) × (HermitianCoordinate n → ℝ) =>
        g (V (diagonalHermitianCoordinates q.1 + q.2))) :=
      (g.continuous.comp continuous_hermitianGaussianSpectralSample).stronglyMeasurable
    let ν := Measure.pi (fun _ : HermitianCoordinate n => gaussianReal 0 v.toNNReal)
    haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have hM : StronglyMeasurable (fun x : Fin n → ℝ =>
        ∫ w, g (V (diagonalHermitianCoordinates x + w)) ∂ν) :=
      hF.integral_prod_right'
    have he (x : Fin n → ℝ) :
        (∫ y, g y ∂hermitianGaussianSpectralMeasure v x) =
          ∫ w, g (V (diagonalHermitianCoordinates x + w)) ∂ν := by
      rw [hermitianGaussianSpectralMeasure_eq_centered_map]
      exact integral_map (hV.comp (continuous_const.add continuous_id)).measurable.aemeasurable
        g.continuous.aestronglyMeasurable
    simp_rw [he]
    exact (hM.comp_measurable ((continuous_observeBridgeFamily s).const_smul a).measurable).aestronglyMeasurable
  change (∫ p, ψ (K p) * g (observeBridgeFamily t p) ∂hermitianBridgeFamilyMeasure n) =
    ∫ p, ψ (K p) * (∫ y, g y ∂hermitianGaussianSpectralMeasure v (a • observeBridgeFamily s p))
      ∂hermitianBridgeFamilyMeasure n
  rw [hermitianBridgeFamilyMeasure, integral_map hA.aemeasurable hLeft,
    integral_map hA.aemeasurable hRight]
  have hObs (f : HermitianBridgeDrivers n) (u : UnitTime) :
      observeBridgeFamily u (A f) = V (hermitianBridgeCoordinateAt f u) := rfl
  have hHist (f : HermitianBridgeDrivers n) :
      ψ (K (A f)) = Ψ (hermitianBridgePrefix s f) := by
    exact (congrArg ψ (spectralBridgeFamily_prefix f s)).symm
  simp_rw [hObs, hHist]
  change (∫ f, Ψ (hermitianBridgePrefix s f) * G (hermitianBridgeCoordinateAt f t)
      ∂hermitianBridgeDriverMeasure n) = _
  rw [integral_hermitianBridge_prefix_mul_next s t hst.le hs Ψ G]
  apply integral_congr_ae
  exact ae_of_all _ fun f => by
    dsimp only
    congr 1
    let z := hermitianBridgeCoordinateAt f s
    change (∫ w, g (V (a • z + w)) ∂(Measure.pi fun _ : HermitianCoordinate n =>
      gaussianReal 0 v.toNNReal)) =
      ∫ y, g y ∂hermitianGaussianSpectralMeasure (bridgeOneStepVariance s t)
        (bridgeOneStepScale s t • finiteIncreasingEigenvalues (hermitianOfCoordinates z))
    rw [← centered_gaussian_spectral_bridgeStep s t hst ht]
    symm
    exact integral_map
      (hV.comp (continuous_const.add continuous_id)).measurable.aemeasurable
      g.continuous.aestronglyMeasurable

/-- The normalized chamber kernel is the adapted transition of the
increasing Hermitian bridge eigenvalues. -/
theorem integral_hermitianBridgeFamily_product_suffix {n : ℕ}
    {s t : UnitTime} (hst : s < t) (ht : (t : ℝ) < 1)
    (ψ : BridgeFamily n →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p, ψ (bridgeFamilyLeft s p) * g (observeBridgeFamily t p)
      ∂hermitianBridgeFamilyMeasure n) =
    ∫ p, ψ (bridgeFamilyLeft s p) *
      (∫ y, g y ∂dysonMotionMeasure (bridgeOneStepVariance s t)
        (scaleChamberPoint (bridgeOneStepScale s t) (bridgeOneStepScale_nonneg s t)
          (orderedVector (observeBridgeFamily s p))))
      ∂hermitianBridgeFamilyMeasure n := by
  have h := integral_hermitianBridgeFamily_prefix_observe s t hst ht ψ g
  change (∫ p, ψ (bridgeFamilyLeft s p) * g (observeBridgeFamily t p)
      ∂hermitianBridgeFamilyMeasure n) = _ at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [hermitianBridgeFamilyMeasure_ordered_ae n] with p hp
  rw [orderedVector_eq_of_monotone _ (hp s)]
  congr 1
  have hv := bridgeOneStepVariance_pos hst ht
  let y := scaleChamberPoint (bridgeOneStepScale s t) (bridgeOneStepScale_nonneg s t)
    (⟨observeBridgeFamily s p, hp s⟩ : closedChamber n)
  change (∫ z, g z ∂hermitianGaussianSpectralMeasure _ y.val) =
    ∫ z, g z ∂dysonMotionMeasure _ y
  rw [hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure hv y]

end

end SixVertexJams.Dyson
