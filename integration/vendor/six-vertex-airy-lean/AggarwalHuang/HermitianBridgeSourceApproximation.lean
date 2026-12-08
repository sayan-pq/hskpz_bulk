import AggarwalHuang.HermitianBridgeMixtureBound
import AggarwalHuang.HermitianChordSpectrum
import AggarwalHuang.ContinuousCouplingUpdate
import AggarwalHuang.BridgeUnitTransforms
import AggarwalHuang.BridgeSectionBottomTail
import AggarwalHuang.CompactSourceMixtureLimit

/-!
# Actual random sources obtained by terminal spectral conditioning

Gaussian regression gives an exact Dyson mixture on every positive
terminal spectral neighborhood. The source is the spectrum of the
actual matrix chord, with its actual conditional distribution.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Metric
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem continuous_hermitianChordSpectrum {n : ℕ} (s t : ℝ) (X : HermitianCoordinates n) :
    Continuous (hermitianChordSpectrum s t X) :=
  (continuous_hermitianCoordinateSpectrum.comp
    (continuous_const.add (continuous_id.const_smul (s/(s+t))))).subtype_mk _

def hermitianTerminalSpectrum {n : ℕ} (X z : HermitianCoordinates n) : closedChamber n :=
  ⟨hermitianCoordinateSpectrum (X+z),monotone_finiteIncreasingEigenvalues _⟩

theorem continuous_hermitianTerminalSpectrum {n : ℕ} (X : HermitianCoordinates n) :
    Continuous (hermitianTerminalSpectrum X) :=
  (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).subtype_mk _

/-- The exact regression identity for a bridge observation and a
terminal spectral event. -/
theorem dysonBridgeMarginal_mixture_rectangle_eq {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) {E F : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (∫⁻ z in F,∫⁻ y in E,ENNReal.ofReal (dysonBridgeDensity s t (hermitianCoordinateSpectrum X) y z)
      ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
      ∂dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩)=
      ∫⁻ z in (fun z : HermitianCoordinates n => hermitianCoordinateSpectrum (X+z)) ⁻¹' F,
        dysonMotionMeasure (s*t/(s+t)) (hermitianChordSpectrum s t X z) E
        ∂gaussianCoordinateMeasure (HermitianCoordinate n) (s+t) := by
  rw [← hermitian_twoIncrementSpectra_rectangle hs ht X hE hF,map_twoIncrementSpectra_eq_regressed hs ht]
  let μ := gaussianCoordinateMeasure (HermitianCoordinate n) (s*t/(s+t))
  let ν := gaussianCoordinateMeasure (HermitianCoordinate n) (s+t)
  let φ (z : HermitianCoordinates n) := hermitianCoordinateSpectrum (X+z)
  have hφ : Measurable φ :=
    (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  rw [Measure.map_apply (continuous_regressedSpectra s t X).measurable (hE.prod hF),
    Measure.prod_apply_symm ((hE.prod hF).preimage (continuous_regressedSpectra s t X).measurable)]
  have hSection (z : HermitianCoordinates n) :
      μ ((fun a => (a,z)) ⁻¹' (regressedSpectra s t X ⁻¹' (E ×ˢ F)))=
      (φ ⁻¹' F).indicator (fun z => dysonMotionMeasure (s*t/(s+t)) (hermitianChordSpectrum s t X z) E) z := by
    by_cases hz : z ∈ φ ⁻¹' F
    · rw [indicator_of_mem hz]
      let ψ (a : HermitianCoordinates n) := hermitianCoordinateSpectrum (X+(s/(s+t)) • z+a)
      have hψ : Measurable ψ :=
        (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
      have hEq : (fun a => (a,z)) ⁻¹' (regressedSpectra s t X ⁻¹' (E ×ˢ F))=ψ ⁻¹' E := by
        ext a
        change (ψ a ∈ E ∧ z ∈ φ ⁻¹' F) ↔ ψ a ∈ E
        simp only [hz,and_true]
      rw [hEq,← Measure.map_apply hψ hE]
      have h := gaussianCoordinateMeasure_map_add_spectrum
        (div_pos (mul_pos hs ht) (add_pos hs ht)) (X+(s/(s+t)) • z)
      change μ.map ψ=dysonMotionMeasure (s*t/(s+t)) (hermitianChordSpectrum s t X z) at h
      rw [h]
    · rw [indicator_of_notMem hz]
      have hEq : (fun a => (a,z)) ⁻¹' (regressedSpectra s t X ⁻¹' (E ×ˢ F))=∅ := by
        ext a
        change (_ ∧ z ∈ φ ⁻¹' F) ↔ False
        simp only [hz,and_false]
      rw [hEq,measure_empty]
  exact (lintegral_congr hSection).trans (lintegral_indicator (hF.preimage hφ) _)

theorem gaussianTerminal_spectralBall_pos {n : ℕ} {T : ℝ} (hT : 0 < T)
    (X : HermitianCoordinates n) (y : closedChamber n) {r : ℝ} (hr : 0 < r) :
    0 < gaussianCoordinateMeasure (HermitianCoordinate n) T
      ((fun z : HermitianCoordinates n => hermitianCoordinateSpectrum (X+z)) ⁻¹' ball y.val r) := by
  have hφ : Measurable (fun z : HermitianCoordinates n => hermitianCoordinateSpectrum (X+z)) :=
    (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  rw [← Measure.map_apply hφ isOpen_ball.measurableSet,gaussianCoordinateMeasure_map_add_spectrum hT X]
  exact dysonMotionMeasure_ball_pos hT _ y hr

/-- The actual Gaussian terminal matrix, conditioned only on its
spectrum lying near the specified terminal vector. -/
def conditionedHermitianTerminalLaw {n : ℕ} {T : ℝ} (hT : 0 < T)
    (X : HermitianCoordinates n) (y : closedChamber n) (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure (HermitianCoordinates n) :=
  ⟨normalizedRestriction (gaussianCoordinateMeasure (HermitianCoordinate n) T)
    ((fun z : HermitianCoordinates n => hermitianCoordinateSpectrum (X+z)) ⁻¹' ball y.val r),
    normalizedRestriction_isProbability _ (gaussianTerminal_spectralBall_pos hT X y hr)⟩

/-- The actual chord-spectrum distribution under terminal spectral
conditioning, before passage to the prescribed terminal endpoint. -/
def hermitianBridgeApproxSourceLaw {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) (y : closedChamber n) (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure (closedChamber n) :=
  (conditionedHermitianTerminalLaw (add_pos hs ht) X y r hr).map
    (hermitianChordSpectrum s t X)

theorem ae_hermitianBridgeApproxSourceLaw_abs_le {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) (y : closedChamber n) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hX : ∀ i,|hermitianCoordinateSpectrum X i| ≤ R)
    (hY : ∀ i,|y.val i|+r ≤ R) :
    ∀ᵐ z ∂(hermitianBridgeApproxSourceLaw hs ht X y r hr : Measure (closedChamber n)),
      ∀ i,|z.val i| ≤ R := by
  have hSet : MeasurableSet {z : closedChamber n | ∀ i,|z.val i| ≤ R} := by
    have hEq : {z : closedChamber n | ∀ i,|z.val i| ≤ R}=
        ⋂ i : Fin n,{z : closedChamber n | |z.val i| ≤ R} := by ext z; simp
    rw [hEq]
    exact (isClosed_iInter fun i => isClosed_le
      (((continuous_apply i).comp continuous_subtype_val).abs) continuous_const).measurableSet
  apply (ae_map_iff (continuous_hermitianChordSpectrum s t X).measurable.aemeasurable hSet).mpr
  have hBall : MeasurableSet ((fun z : HermitianCoordinates n => hermitianCoordinateSpectrum (X+z)) ⁻¹' ball y.val r) :=
    isOpen_ball.measurableSet.preimage
      (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  have hAE : ∀ᵐ z ∂(conditionedHermitianTerminalLaw (add_pos hs ht) X y r hr : Measure (HermitianCoordinates n)),
      hermitianCoordinateSpectrum (X+z) ∈ ball y.val r := ae_cond_mem hBall
  filter_upwards [hAE] with z hz
  apply hermitianChordSpectrum_abs_le hs ht hR X z hX
  intro i
  have hDist : |hermitianCoordinateSpectrum (X+z) i-y.val i| ≤ r := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans (mem_ball.mp hz).le
  calc
    _ = |(hermitianCoordinateSpectrum (X+z) i-y.val i)+y.val i| := by rw [sub_add_cancel]
    _ ≤ |hermitianCoordinateSpectrum (X+z) i-y.val i|+|y.val i| := abs_add_le _ _
    _ ≤ R := by linarith only [hDist,hY i]

/-- A fixed compact source box works for every shrinking terminal
spectral neighborhood of radius at most one. -/
theorem exists_compact_hermitianBridgeApproxSource_support {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (y : closedChamber n) :
    ∃ C : Set (closedChamber n),IsCompact C ∧
      ∀ (r : ℝ) (hr : 0 < r),r ≤ 1 →
        ∀ᵐ z ∂(hermitianBridgeApproxSourceLaw hs ht X y r hr : Measure (closedChamber n)),z ∈ C := by
  let R := 1+(∑ i,|hermitianCoordinateSpectrum X i|)+(∑ i,|y.val i|)
  have hSumX : 0 ≤ ∑ i,|hermitianCoordinateSpectrum X i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSumY : 0 ≤ ∑ i,|y.val i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 ≤ R := by dsimp only [R]; linarith only [hSumX,hSumY]
  let Box : Set (Fin n → ℝ) := Set.pi univ (fun _ => Icc (-R) R)
  let C : Set (closedChamber n) := Subtype.val ⁻¹' Box
  have hBox : IsCompact Box := by
    have hEq : Box={z : Fin n → ℝ | ∀ i,z i ∈ Icc (-R) R} := by
      ext z
      constructor
      · intro hz i
        exact hz i (mem_univ i)
      · intro hz i _
        exact hz i
    rw [hEq]
    exact isCompact_pi_infinite fun (_ : Fin n) => (isCompact_Icc : IsCompact (Icc (-R) R))
  have hCompact : IsCompact C :=
    (isClosed_monotone : IsClosed (closedChamber n)).isClosedEmbedding_subtypeVal.isCompact_preimage hBox
  refine ⟨C,hCompact,?_⟩
  intro r hr hrOne
  have hX (i : Fin n) : |hermitianCoordinateSpectrum X i| ≤ R := by
    have h := Finset.single_le_sum (f := fun i => |hermitianCoordinateSpectrum X i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp only [R]
    linarith only [h,hSumY]
  have hY (i : Fin n) : |y.val i|+r ≤ R := by
    have h := Finset.single_le_sum (f := fun i => |y.val i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp only [R]
    linarith only [h,hSumX,hrOne]
  exact (ae_hermitianBridgeApproxSourceLaw_abs_le hs ht X y hr hR hX hY).mono fun z hz i _ =>
    abs_le.mp (hz i)

end
end AggarwalHuang
