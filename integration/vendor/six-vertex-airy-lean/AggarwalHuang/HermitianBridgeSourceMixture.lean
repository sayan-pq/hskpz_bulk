import AggarwalHuang.HermitianBridgeSourceApproximation

/-!
# The two exact mixtures under terminal spectral conditioning
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Metric
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

def conditionedHermitianTerminalSpectrumLaw {n : ℕ} {T : ℝ} (hT : 0 < T)
    (X : HermitianCoordinates n) (z : closedChamber n) (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure (closedChamber n) :=
  (conditionedHermitianTerminalLaw hT X z r hr).map
    (hermitianTerminalSpectrum X)

def hermitianBridgeObservationFamily {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) (z : closedChamber n) : ProbabilityMeasure (Fin n → ℝ) :=
  dysonBridgeMarginalLaw hs ht ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩ z

theorem continuous_hermitianBridgeObservationFamily {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) : Continuous (hermitianBridgeObservationFamily hs ht X) := by
  let x : closedChamber n := ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩
  let F (z : closedChamber n) : closedChamber n × closedChamber n := (x,z)
  have hF : Continuous F := continuous_const.prodMk continuous_id
  change Continuous ((fun p : closedChamber n × closedChamber n =>
    dysonBridgeMarginalLaw hs ht p.1 p.2) ∘ F)
  exact (continuous_dysonBridgeMarginalLaw (n := n) hs ht).comp hF

def hermitianBridgeApproxObservationLaw {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) (z : closedChamber n) (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure (Fin n → ℝ) :=
  continuousProbabilityMixture (hermitianBridgeObservationFamily hs ht X)
    (continuous_hermitianBridgeObservationFamily hs ht X)
    (conditionedHermitianTerminalSpectrumLaw (add_pos hs ht) X z r hr)

/-- The actual approximate source mixture equals the normalized
bridge-observation average over the terminal spectral neighborhood. -/
theorem dysonSourceMixture_hermitianBridgeApproxSourceLaw_apply {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (z : closedChamber n)
    (r : ℝ) (hr : 0 < r) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    (dysonSourceMixture (div_pos (mul_pos hs ht) (add_pos hs ht))
      (hermitianBridgeApproxSourceLaw hs ht X z r hr) : Measure (Fin n → ℝ)) E=
      (dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩
        (ball z.val r))⁻¹*
      (∫⁻ v in ball z.val r,∫⁻ w in E,ENNReal.ofReal (dysonBridgeDensity s t (hermitianCoordinateSpectrum X) w v)
        ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
        ∂dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩) := by
  let τ := s*t/(s+t)
  have hτ : 0 < τ := div_pos (mul_pos hs ht) (add_pos hs ht)
  have hMotion : Measurable (fun v : closedChamber n => dysonMotionMeasure τ v E) :=
    measurable_dysonMotionMeasure_source_apply hτ hE
  have hφ : Measurable (fun v : HermitianCoordinates n => hermitianCoordinateSpectrum (X+v)) :=
    (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  have hNorm : gaussianCoordinateMeasure (HermitianCoordinate n) (s+t)
      ((fun v : HermitianCoordinates n => hermitianCoordinateSpectrum (X+v)) ⁻¹' ball z.val r)=
      dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩ (ball z.val r) := by
    rw [← Measure.map_apply hφ isOpen_ball.measurableSet,gaussianCoordinateMeasure_map_add_spectrum (add_pos hs ht) X]
  rw [dysonSourceMixture_apply _ _ hE]
  change (∫⁻ v,dysonMotionMeasure τ v E ∂
    ((conditionedHermitianTerminalLaw (add_pos hs ht) X z r hr : Measure (HermitianCoordinates n)).map
      (hermitianChordSpectrum s t X)))=_
  rw [lintegral_map hMotion (continuous_hermitianChordSpectrum s t X).measurable]
  change (∫⁻ v,dysonMotionMeasure τ (hermitianChordSpectrum s t X v) E ∂
    ((gaussianCoordinateMeasure (HermitianCoordinate n) (s+t)
      ((fun v : HermitianCoordinates n => hermitianCoordinateSpectrum (X+v)) ⁻¹' ball z.val r))⁻¹ •
    (gaussianCoordinateMeasure (HermitianCoordinate n) (s+t)).restrict
      ((fun v : HermitianCoordinates n => hermitianCoordinateSpectrum (X+v)) ⁻¹' ball z.val r)))=_
  rw [lintegral_smul_measure,hNorm,← dysonBridgeMarginal_mixture_rectangle_eq hs ht X hE isOpen_ball.measurableSet,
    smul_eq_mul]

/-- The same conditioned matrix gives the bridge-observation mixture
over its actual terminal spectrum. -/
theorem hermitianBridgeApproxObservationLaw_apply {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (z : closedChamber n)
    (r : ℝ) (hr : 0 < r) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    (hermitianBridgeApproxObservationLaw hs ht X z r hr : Measure (Fin n → ℝ)) E=
      (dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩
        (ball z.val r))⁻¹*
      (∫⁻ v in ball z.val r,∫⁻ w in E,ENNReal.ofReal (dysonBridgeDensity s t (hermitianCoordinateSpectrum X) w v)
        ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
        ∂dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩) := by
  let K := hermitianBridgeObservationFamily hs ht X
  have hK : Continuous K := continuous_hermitianBridgeObservationFamily hs ht X
  have hKE : Measurable (fun v : closedChamber n => (K v : Measure (Fin n → ℝ)) E) :=
    (probKernel K (continuous_probMeasurable K hK)).measurable_coe hE
  let μ := gaussianCoordinateMeasure (HermitianCoordinate n) (s+t)
  let φ (v : HermitianCoordinates n) := hermitianCoordinateSpectrum (X+v)
  let P := dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩
  let H (v : Fin n → ℝ) := ∫⁻ w in E,ENNReal.ofReal
    (dysonBridgeDensity s t (hermitianCoordinateSpectrum X) w v)
    ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
  have hφ : Measurable φ :=
    (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  have hH : Measurable H :=
    (measurable_dysonBridgeDensity hs ht (hermitianCoordinateSpectrum X)).ennreal_ofReal.lintegral_prod_left'
  have hRow (v : HermitianCoordinates n) : (K (hermitianTerminalSpectrum X v) : Measure (Fin n → ℝ)) E=H (φ v) :=
    dysonBridgeDensity_apply _ _ hE
  have hMap : μ.map φ=P := gaussianCoordinateMeasure_map_add_spectrum (add_pos hs ht) X
  have hNorm : μ (φ ⁻¹' ball z.val r)=P (ball z.val r) := by
    rw [← Measure.map_apply hφ isOpen_ball.measurableSet,hMap]
  have hRestriction : (μ.restrict (φ ⁻¹' ball z.val r)).map φ=P.restrict (ball z.val r) := by
    rw [← Measure.restrict_map hφ isOpen_ball.measurableSet,hMap]
  have hIntegral : (∫⁻ v in φ ⁻¹' ball z.val r,H (φ v) ∂μ)=∫⁻ v in ball z.val r,H v ∂P := by
    rw [← lintegral_map hH hφ,hRestriction]
  rw [hermitianBridgeApproxObservationLaw,continuousProbabilityMixture_apply _ _ _ hE]
  change (∫⁻ v,(K v : Measure (Fin n → ℝ)) E ∂
    ((conditionedHermitianTerminalLaw (add_pos hs ht) X z r hr : Measure (HermitianCoordinates n)).map
      (hermitianTerminalSpectrum X)))=_
  rw [lintegral_map hKE (continuous_hermitianTerminalSpectrum X).measurable]
  change (∫⁻ v,(K (hermitianTerminalSpectrum X v) : Measure (Fin n → ℝ)) E ∂
    ((μ (φ ⁻¹' ball z.val r))⁻¹ • μ.restrict (φ ⁻¹' ball z.val r)))=_
  rw [lintegral_smul_measure,hNorm,smul_eq_mul]
  exact congrArg (fun q : ℝ≥0∞ => (P (ball z.val r))⁻¹*q)
    ((lintegral_congr hRow).trans hIntegral)

/-- Gaussian regression identifies the actual conditioned bridge
observation with the Dyson mixture over the actual chord source. -/
theorem dysonSourceMixture_hermitianBridgeApproxSourceLaw_eq_observation {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (z : closedChamber n)
    (r : ℝ) (hr : 0 < r) :
    dysonSourceMixture (div_pos (mul_pos hs ht) (add_pos hs ht))
      (hermitianBridgeApproxSourceLaw hs ht X z r hr)=
        hermitianBridgeApproxObservationLaw hs ht X z r hr := by
  apply Subtype.ext
  ext E hE
  exact (dysonSourceMixture_hermitianBridgeApproxSourceLaw_apply hs ht X z r hr hE).trans
    (hermitianBridgeApproxObservationLaw_apply hs ht X z r hr hE).symm

end
end AggarwalHuang
