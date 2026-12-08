import AHPortCompat
import SixVertexJams.HermitianHeatIntertwining
import SixVertexJams.DysonExponentialMoments
import SixVertexJams.DysonZeroBridgeDensity
import SixVertexJams.ClosedBridgeExtension
import SixVertexJams.WeylPolynomialHeat
import SixVertexJams.SymmetricMomentDeterminacy
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# The Gaussian Hermitian transition is the Dyson heat kernel
-/

namespace SixVertexJams.Dyson

open Set Matrix MeasureTheory MvPolynomial ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

open SixVertexJams.Brownian

theorem gaussianPi_map_add {ι : Type*} [Fintype ι] (x : ι → ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : ι => gaussianReal 0 v).map (fun z => x + z) =
      Measure.pi (fun i => gaussianReal (x i) v) := by
  have hm (i : ι) : Measurable (fun z : ℝ => x i + z) := measurable_const.add measurable_id
  haveI (i : ι) : IsProbabilityMeasure ((gaussianReal 0 v).map (fun z : ℝ => x i + z)) :=
    Measure.isProbabilityMeasure_map (hm i).aemeasurable
  change (Measure.pi fun _ : ι => gaussianReal 0 v).map (fun z i => x i + z i) = _
  rw [Measure.pi_map_pi (f := fun i z => x i + z) (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_add, zero_add]

theorem hermitianGaussianSpectralMeasure_eq_centered_map {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    hermitianGaussianSpectralMeasure t x =
      (Measure.pi fun _ : HermitianCoordinate n => gaussianReal 0 t.toNNReal).map
        (fun z => finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x + z))) := by
  unfold hermitianGaussianSpectralMeasure
  rw [← gaussianPi_map_add _ _]
  have hS : Measurable (fun z : HermitianCoordinate n → ℝ =>
      finiteIncreasingEigenvalues (hermitianOfCoordinates z)) :=
    (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable
  have hT : Measurable (fun z : HermitianCoordinate n → ℝ => diagonalHermitianCoordinates x + z) :=
    measurable_const.add measurable_id
  rw [Measure.map_map hS hT]
  rfl

theorem integral_eval_hermitianGaussianSpectralMeasure {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, eval z p ∂hermitianGaussianSpectralMeasure t x) =
      gaussianPolynomialShift (hermitianLiftPolynomial p hp) (diagonalHermitianCoordinates x) (Real.sqrt t) := by
  let S (z : HermitianCoordinate n → ℝ) := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  have hS : Measurable S := (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable
  let A (z : HermitianCoordinate n → ℝ) := diagonalHermitianCoordinates x + Real.sqrt t • z
  have hACont : Continuous A := by
    unfold A
    exact continuous_const.add (continuous_id.const_smul (Real.sqrt t))
  have hA : Measurable A := hACont.measurable
  have hMap : (standardGaussianVectorMeasure (HermitianCoordinate n)).map A =
      Measure.pi (fun i => gaussianReal (diagonalHermitianCoordinates x i) t.toNNReal) :=
    standardGaussianVectorMeasure_map_affine (diagonalHermitianCoordinates x) ht
  unfold hermitianGaussianSpectralMeasure
  rw [integral_map hS.aemeasurable p.continuous_eval.aestronglyMeasurable, ← hMap]
  have hP : AEStronglyMeasurable (fun z => eval (S z) p) ((standardGaussianVectorMeasure _).map A) :=
    (p.continuous_eval.comp (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates)).aestronglyMeasurable
  rw [integral_map hA.aemeasurable hP]
  unfold gaussianPolynomialShift
  apply integral_congr_ae
  exact ae_of_all _ fun z => (eval_hermitianLiftPolynomial p hp (A z)).symm

theorem hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure_of_strict {n : ℕ}
    {t : ℝ} (ht : 0 < t) (x : closedChamber n) (hx : StrictMono x.val) :
    hermitianGaussianSpectralMeasure t x.val = dysonMotionMeasure t x := by
  haveI : IsProbabilityMeasure (dysonMotionMeasure t x) := dysonMotionMeasure_isProbability ht x
  apply measure_eq_of_symmetricPolynomialMoments_monotone (c := (1 : ℝ))
  · unfold hermitianGaussianSpectralMeasure
    have hS : Measurable (fun z : HermitianCoordinate n → ℝ =>
        finiteIncreasingEigenvalues (hermitianOfCoordinates z)) :=
      (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable
    apply (ae_map_iff hS.aemeasurable isClosed_monotone.measurableSet).mpr
    exact ae_of_all _ fun z => monotone_finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  · exact (ae_mem_strictChamber_dysonMotionMeasure t x).mono fun z hz =>
      (show StrictMono z from hz).monotone
  · exact zero_lt_one
  · exact integrable_exp_norm_gaussianHermitianSpectrum (diagonalHermitianCoordinates x.val)
      t.toNNReal zero_le_one
  · exact integrable_exp_norm_dysonMotionMeasure ht x zero_le_one
  · intro p hp
    have hSym (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) : eval (z ∘ σ) p = eval z p := by
      rw [← eval_rename σ, hp σ]
    rw [integral_eval_hermitianGaussianSpectralMeasure p hp _ ht.le,
      integral_eval_dysonMotionMeasure ht x hx p hSym]
    apply (eq_div_iff (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)).mpr
    rw [mul_comm _ (Matrix.vandermonde x.val).det]
    exact vandermonde_mul_gaussianPolynomialShift_hermitianLiftPolynomial p hp _ ht.le

def hermitianGaussianSpectralLaw {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨hermitianGaussianSpectralMeasure t x, inferInstance⟩

theorem continuous_hermitianGaussianSpectralLaw {n : ℕ} (t : ℝ) :
    Continuous (hermitianGaussianSpectralLaw (n := n) t) := by
  let μ : ProbabilityMeasure (HermitianCoordinate n → ℝ) :=
    ⟨Measure.pi (fun _ => gaussianReal 0 t.toNNReal), inferInstance⟩
  let F (z : (Fin n → ℝ) × (HermitianCoordinate n → ℝ)) :=
    finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates z.1 + z.2))
  have hF : Continuous F := continuous_hermitianGaussianSpectralSample
  let G (x : Fin n → ℝ) := (diracProba x).prod μ
  have hG : Continuous G := ProbabilityMeasure.continuous_prod.comp
    (continuous_diracProba.prodMk continuous_const)
  have H (x : Fin n → ℝ) : (G x).map F = hermitianGaussianSpectralLaw t x := by
    apply Subtype.ext
    change ((Measure.dirac x).prod (μ : Measure (HermitianCoordinate n → ℝ))).map F =
      hermitianGaussianSpectralMeasure t x
    have hx : Measurable (Prod.mk x : (HermitianCoordinate n → ℝ) →
        (Fin n → ℝ) × (HermitianCoordinate n → ℝ)) := measurable_const.prodMk measurable_id
    rw [Measure.dirac_prod, Measure.map_map hF.measurable hx, hermitianGaussianSpectralMeasure_eq_centered_map]
    rfl
  have h := (ProbabilityMeasure.continuous_map hF).comp hG
  exact h.congr H

/-- Equality of the Gaussian Hermitian spectral transition and the normalized
Karlin–McGregor law at every weakly ordered initial configuration. -/
theorem hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure {n : ℕ}
    {t : ℝ} (ht : 0 < t) (x : closedChamber n) :
    hermitianGaussianSpectralMeasure t x.val = dysonMotionMeasure t x := by
  let xs (k : ℕ) : strictChamber n := strictBridgeEndpointApprox x k
  let xw (k : ℕ) : closedChamber n := ⟨(xs k).val, (xs k).property.monotone⟩
  have hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val) := tendsto_strictBridgeEndpointApprox x
  have hw : Tendsto xw atTop (𝓝 x) := tendsto_subtype_rng.mpr hx
  have h₁ := ((continuous_hermitianGaussianSpectralLaw t).tendsto x.val).comp hx
  have h₂ := ((continuous_dysonMotionLaw ht).tendsto x).comp hw
  have he (k : ℕ) : hermitianGaussianSpectralLaw t (xs k).val = dysonMotionLaw ht (xw k) := by
    apply Subtype.ext
    exact hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure_of_strict ht (xw k) (xs k).property
  have h := tendsto_nhds_unique (h₁.congr he) h₂
  exact congrArg Subtype.val h

set_option maxHeartbeats 1800000 in
/-- Arbitrary Hermitian means reduce to their ordered eigenvalues in the
isotropic Gaussian transition. -/
theorem gaussianHermitianSpectrumMeasure_eq_dysonMotionMeasure {n : ℕ}
    (z : HermitianCoordinate n → ℝ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun i => gaussianReal (z i) t.toNNReal).map
      (fun w => finiteIncreasingEigenvalues (hermitianOfCoordinates w)) =
    dysonMotionMeasure t ⟨finiteIncreasingEigenvalues (hermitianOfCoordinates z),
      monotone_finiteIncreasingEigenvalues _⟩ := by
  let x := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  let a := diagonalHermitianCoordinates x
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing (hermitianOfCoordinates z)
  let T := unitaryHermitianCoordinates U
  have ha : T a = z := by
    apply hermitianOfCoordinates_injective
    rw [hermitianOfCoordinates_unitaryHermitianCoordinates]
    apply Subtype.ext
    change (U : Matrix (Fin n) (Fin n) ℂ) * (hermitianOfCoordinates a).val *
        star (U : Matrix (Fin n) (Fin n) ℂ) = _
    rw [hermitianOfCoordinates_diagonal]
    exact hU.symm
  let μ := Measure.pi (fun _ : HermitianCoordinate n => gaussianReal 0 t.toNNReal)
  let F (w : HermitianCoordinate n → ℝ) := finiteIncreasingEigenvalues (hermitianOfCoordinates w)
  have hF : Measurable F := (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable
  have hT : Measurable T := T.toLinearMap.continuous_of_finiteDimensional.measurable
  have hμ : μ.map T = μ := gaussianPi_map_unitaryHermitianCoordinates U _
  have hZ : Measurable (fun w => z + w) := measurable_const.add measurable_id
  rw [← hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure ht, hermitianGaussianSpectralMeasure_eq_centered_map,
    ← gaussianPi_map_add z _, Measure.map_map hF hZ]
  change μ.map (fun w => F (z + w)) = μ.map (fun w => F (a + w))
  have hCompose : Measurable (fun w => F (z + w)) := hF.comp hZ
  have hFadd (w : HermitianCoordinate n → ℝ) : F (z + T w) = F (a + w) := by
    rw [← ha, ← map_add]
    unfold F
    rw [hermitianOfCoordinates_unitaryHermitianCoordinates, finiteIncreasingEigenvalues_unitaryConjugateHermitian]
  calc
    μ.map (fun w => F (z + w)) = (μ.map T).map (fun w => F (z + w)) :=
      congrArg (Measure.map (fun w => F (z + w))) hμ.symm
    _ = μ.map ((fun w => F (z + w)) ∘ T) := Measure.map_map hCompose hT
    _ = μ.map (fun w => F (a + w)) := congrArg (fun g => μ.map g) (funext hFadd)

end

end SixVertexJams.Dyson
