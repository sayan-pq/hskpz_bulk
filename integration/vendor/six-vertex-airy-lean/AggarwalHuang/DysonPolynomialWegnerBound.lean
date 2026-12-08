import AggarwalHuang.HermitianGaussianTraceRefresh
import AggarwalHuang.HermitianSpectrumScalarShift
import AggarwalHuang.GaussianShiftedParticleCount
import AggarwalHuang.DysonBridgeRandomSource

/-!
# A polynomial interval-count bound for arbitrary Hermitian sources

The independent trace component provides a common scalar Gaussian shift.
Conditioning on the remaining coordinates bounds every particle interval
probability by the scalar Gaussian density bound.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem integral_dysonCountIn_Ioc_spectral_source_le {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (X : HermitianCoordinates n) {a b : ℝ} (hab : a ≤ b) :
    (∫ y,(dysonCountIn (Ioc a b) y:ℝ)
      ∂dysonMotionMeasure t ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩) ≤
        (n:ℝ)*(b-a)*Real.sqrt (n:ℝ)*(Real.sqrt t)⁻¹ := by
  let μ := gaussianCoordinateMeasure (HermitianCoordinate n) t
  let ν := gaussianReal 0 t.toNNReal
  let N (y : Fin n → ℝ) := (dysonCountIn (Ioc a b) y:ℝ)
  let φ (z : HermitianCoordinates n) := hermitianCoordinateSpectrum (X+z)
  let f (p : HermitianCoordinates n × ℝ) := N (φ (hermitianTraceRefresh p))
  have hN : Measurable N :=
    (Measurable.of_discrete (f := fun k : ℕ => (k:ℝ))).comp (measurable_dysonCountIn measurableSet_Ioc)
  have hφ : Measurable φ :=
    (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  have hR : Measurable (@hermitianTraceRefresh n) := continuous_hermitianTraceRefresh.measurable
  have hf : Measurable f := hN.comp (hφ.comp hR)
  have hfInt : Integrable f (μ.prod ν) :=
    (integrable_const (n:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun p => by
      dsimp only [f,N]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show dysonCountIn (Ioc a b) (φ (hermitianTraceRefresh p)) ≤ n by
        simpa using dysonCountIn_le_card (Ioc a b) (φ (hermitianTraceRefresh p))))
  have hLaw := gaussianCoordinateMeasure_map_add_spectrum ht X
  change μ.map φ = _ at hLaw
  have hRefresh : (μ.prod ν).map hermitianTraceRefresh = μ :=
    gaussianCoordinateMeasure_prod_map_traceRefresh hn t
  have hIntegral :
      (∫ y,N y ∂dysonMotionMeasure t
        ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩) =
      ∫ p,f p ∂μ.prod ν := by
    calc
      _ = ∫ z,N (φ z) ∂μ := by
        rw [← hLaw,integral_map hφ.aemeasurable hN.aestronglyMeasurable]
      _ = ∫ z,(N ∘ φ) z ∂(μ.prod ν).map hermitianTraceRefresh := by rw [hRefresh]; rfl
      _ = _ := integral_map hR.aemeasurable (hN.comp hφ).aestronglyMeasurable
  change (∫ y,N y ∂_) ≤ _
  rw [hIntegral,integral_prod f hfInt]
  have hPoint (z : HermitianCoordinates n) :
      (∫ r,f (z,r) ∂ν) ≤ (n:ℝ)*(b-a)*Real.sqrt (n:ℝ)*(Real.sqrt t)⁻¹ := by
    have hEq (r : ℝ) : f (z,r) =
        (dysonCountIn (Ioc a b)
          (fun i => hermitianCoordinateSpectrum (X+hermitianTraceFreeCoordinates z) i+
            r/Real.sqrt (n:ℝ)):ℝ) := by
      dsimp only [f,N,φ,hermitianTraceRefresh]
      rw [← add_assoc,hermitianCoordinateSpectrum_add_scalar]
    simp_rw [hEq]
    have hV : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
    simpa only [ν,Real.coe_toNNReal _ ht.le] using
      integral_gaussian_shifted_particle_count_le
        (hermitianCoordinateSpectrum (X+hermitianTraceFreeCoordinates z)) hV
        (Real.sqrt_pos.mpr (by exact_mod_cast hn)) hab
  exact (integral_mono hfInt.integral_prod_left (integrable_const _) hPoint).trans_eq (by simp)

theorem integral_dysonCountIn_Ioc_le {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (x : closedChamber n) {a b : ℝ} (hab : a ≤ b) :
    (∫ y,(dysonCountIn (Ioc a b) y:ℝ) ∂dysonMotionMeasure t x) ≤
      (n:ℝ)*(b-a)*Real.sqrt (n:ℝ)*(Real.sqrt t)⁻¹ := by
  have h := integral_dysonCountIn_Ioc_spectral_source_le hn ht
    (diagonalHermitianCoordinates x.val) hab
  have hX : (⟨hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val),
      monotone_finiteIncreasingEigenvalues _⟩ : closedChamber n) = x :=
    Subtype.ext (hermitianCoordinateSpectrum_diagonal_closedChamber x)
  rwa [hX] at h

end
end AggarwalHuang
