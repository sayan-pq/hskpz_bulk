import AggarwalHuang.DysonBridgeMixture
import AggarwalHuang.GaussianEndpointRegression
import SixVertexJams.HermitianDysonTransition

/-!
# Two Gaussian Hermitian increments and the Dyson bridge law

The joint spectrum on a rectangle can be computed in either time
order, by the normalized Dyson kernel or by Gaussian regression
given the terminal matrix.
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

abbrev HermitianCoordinates (n : ℕ) := HermitianCoordinate n → ℝ

def hermitianCoordinateSpectrum {n : ℕ} (z : HermitianCoordinates n) : Fin n → ℝ :=
  finiteIncreasingEigenvalues (hermitianOfCoordinates z)

theorem continuous_hermitianCoordinateSpectrum {n : ℕ} :
    Continuous (@hermitianCoordinateSpectrum n) :=
  continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates

theorem gaussianCoordinateMeasure_map_add_spectrum {n : ℕ} {t : ℝ} (ht : 0 < t)
    (X : HermitianCoordinates n) :
    (gaussianCoordinateMeasure (HermitianCoordinate n) t).map
        (fun w => hermitianCoordinateSpectrum (X+w)) =
      dysonMotionMeasure t ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩ := by
  unfold gaussianCoordinateMeasure
  have h : Continuous (fun w : HermitianCoordinates n => X + w) := continuous_const.add continuous_id
  change (Measure.pi _).map (hermitianCoordinateSpectrum ∘ fun w => X+w) = _
  rw [← Measure.map_map continuous_hermitianCoordinateSpectrum.measurable h.measurable,gaussianPi_map_add]
  exact gaussianHermitianSpectrumMeasure_eq_dysonMotionMeasure X ht

def twoIncrementSpectra {n : ℕ}
    (X : HermitianCoordinates n) (p : HermitianCoordinates n × HermitianCoordinates n) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (hermitianCoordinateSpectrum (X+p.1),hermitianCoordinateSpectrum (X+p.1+p.2))

theorem continuous_twoIncrementSpectra {n : ℕ} (X : HermitianCoordinates n) :
    Continuous (twoIncrementSpectra X) :=
  (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_fst)).prodMk
    (continuous_hermitianCoordinateSpectrum.comp ((continuous_const.add continuous_fst).add continuous_snd))

theorem hermitian_twoIncrementSpectra_rectangle {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) {E F : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (((gaussianCoordinateMeasure (HermitianCoordinate n) s).prod
      (gaussianCoordinateMeasure (HermitianCoordinate n) t)).map (twoIncrementSpectra X)) (E ×ˢ F) =
      ∫⁻ z in F, ∫⁻ y in E, ENNReal.ofReal (dysonBridgeDensity s t (hermitianCoordinateSpectrum X) y z)
        ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
        ∂dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩ := by
  let φ (a : HermitianCoordinates n) := hermitianCoordinateSpectrum (X+a)
  let x : closedChamber n := ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩
  let μ := gaussianCoordinateMeasure (HermitianCoordinate n) s
  let ν := gaussianCoordinateMeasure (HermitianCoordinate n) t
  let vol := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  let W (y z : Fin n → ℝ) := ENNReal.ofReal (chamberHeatDensity t y z)
  let G (y : Fin n → ℝ) := ∫⁻ z in F, W y z ∂vol
  have hφ : Measurable φ :=
    (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  have hWt : Measurable (Function.uncurry W) :=
    (((continuous_normalizedHeatKernel_endpoints ht).mul
      ((continuous_vandermonde_det.comp continuous_snd).pow _)).measurable.ennreal_ofReal)
  have hG : Measurable G := hWt.lintegral_prod_right'
  have hStep (a : HermitianCoordinates n) :
      ν ((Prod.mk a) ⁻¹' ((twoIncrementSpectra X) ⁻¹' (E ×ˢ F))) =
      (φ ⁻¹' E).indicator (fun w => G (φ w)) a := by
    by_cases ha : φ a ∈ E
    · rw [indicator_of_mem (show a ∈ φ ⁻¹' E from ha)]
      let ψ (b : HermitianCoordinates n) := hermitianCoordinateSpectrum (X+a+b)
      have hψ : Measurable ψ :=
        (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
      have hS : (Prod.mk a) ⁻¹' ((twoIncrementSpectra X) ⁻¹' (E ×ˢ F)) = ψ ⁻¹' F := by
        ext z
        change (φ a ∈ E ∧ ψ z ∈ F) ↔ ψ z ∈ F
        simp only [ha,true_and]
      rw [hS,← Measure.map_apply hψ hF]
      have h := gaussianCoordinateMeasure_map_add_spectrum ht (X+a)
      change ν.map ψ = dysonMotionMeasure t ⟨φ a,monotone_finiteIncreasingEigenvalues _⟩ at h
      rw [h]
      exact withDensity_apply _ hF
    · rw [indicator_of_notMem (show a ∉ φ ⁻¹' E from ha)]
      have hS : (Prod.mk a) ⁻¹' ((twoIncrementSpectra X) ⁻¹' (E ×ˢ F)) = ∅ := by
        ext z
        change (φ a ∈ E ∧ _) ↔ False
        simp only [ha,false_and]
      rw [hS,measure_empty]
  change (μ.prod ν).map (twoIncrementSpectra X) (E ×ˢ F) = _
  rw [Measure.map_apply (continuous_twoIncrementSpectra X).measurable (hE.prod hF),
    Measure.prod_apply ((hE.prod hF).preimage (continuous_twoIncrementSpectra X).measurable)]
  simp_rw [hStep]
  rw [lintegral_indicator (hE.preimage hφ),← lintegral_map hG hφ]
  have hμ : μ.map φ = dysonMotionMeasure s x := gaussianCoordinateMeasure_map_add_spectrum hs X
  rw [← Measure.restrict_map hφ hE,hμ,dysonMotion_bridgeMarginal_mixture_rectangle hs ht x hF]
  change (∫⁻ y, G y ∂(vol.withDensity (fun y => ENNReal.ofReal (chamberHeatDensity s x.val y))).restrict E) = _
  rw [restrict_withDensity hE,lintegral_withDensity_eq_lintegral_mul _
    (measurable_chamberHeatDensity hs _).ennreal_ofReal hG]
  rfl

def regressedSpectra {n : ℕ} (s t : ℝ)
    (X : HermitianCoordinates n) (p : HermitianCoordinates n × HermitianCoordinates n) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (hermitianCoordinateSpectrum (X+(s/(s+t)) • p.2+p.1),hermitianCoordinateSpectrum (X+p.2))

def hermitianChordSpectrum {n : ℕ} (s t : ℝ) (X z : HermitianCoordinates n) : closedChamber n :=
  ⟨hermitianCoordinateSpectrum (X+(s/(s+t)) • z),monotone_finiteIncreasingEigenvalues _⟩

theorem continuous_regressedSpectra {n : ℕ} (s t : ℝ) (X : HermitianCoordinates n) :
    Continuous (regressedSpectra s t X) := by
  have hL : Continuous (fun p : HermitianCoordinates n × HermitianCoordinates n =>
      X + (s / (s + t)) • p.2 + p.1) :=
    (continuous_const.add (continuous_snd.const_smul (s / (s + t)))).add continuous_fst
  have hR : Continuous (fun p : HermitianCoordinates n × HermitianCoordinates n => X + p.2) :=
    continuous_const.add continuous_snd
  exact (continuous_hermitianCoordinateSpectrum.comp hL).prodMk
    (continuous_hermitianCoordinateSpectrum.comp hR)

theorem map_twoIncrementSpectra_eq_regressed {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) :
    ((gaussianCoordinateMeasure (HermitianCoordinate n) s).prod
      (gaussianCoordinateMeasure (HermitianCoordinate n) t)).map (twoIncrementSpectra X) =
    ((gaussianCoordinateMeasure (HermitianCoordinate n) (s*t/(s+t))).prod
      (gaussianCoordinateMeasure (HermitianCoordinate n) (s+t))).map (regressedSpectra s t X) := by
  have hF : twoIncrementSpectra X = regressedSpectra s t X ∘ gaussianCoordinateRegression s t := by
    funext p
    apply Prod.ext
    · change hermitianCoordinateSpectrum (X+p.1) =
        hermitianCoordinateSpectrum (X+(s/(s+t)) • (p.1+p.2)+
          ((t/(s+t)) • p.1-(s/(s+t)) • p.2))
      congr 1
      funext i
      change X i+p.1 i = X i+(s/(s+t))*(p.1 i+p.2 i)+
        ((t/(s+t))*p.1 i-(s/(s+t))*p.2 i)
      field_simp [(add_pos hs ht).ne']
      ring
    · change hermitianCoordinateSpectrum (X+p.1+p.2) =
        hermitianCoordinateSpectrum (X+(p.1+p.2))
      rw [add_assoc]
  rw [hF,← Measure.map_map (continuous_regressedSpectra s t X).measurable
    (continuous_gaussianCoordinateRegression s t).measurable,
    gaussianCoordinateMeasure_map_endpointRegression _ hs ht]

end

end AggarwalHuang
